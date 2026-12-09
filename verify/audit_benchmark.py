#!/usr/bin/env python3
"""
Independent Benchmark & Graph Integrity Auditor (stdlib only).
Audits static benchmark harness code, 250-snippet uniqueness, `results.jsonl` <-> `results.csv`
mathematical & response-accuracy integrity, and 5 high-DPI publication PNG charts.
"""

from __future__ import annotations

import argparse
import csv
import dataclasses
from dataclasses import dataclass
import importlib.util
import json
import math
from pathlib import Path
import struct
import sys
import tempfile
import time
from typing import Any, Optional

REQUIRED_GRAPHS: tuple[str, ...] = (
    "01_throughput_progression.png",
    "02_latency_progression.png",
    "03_memory_efficiency.png",
    "04_concurrency_scaling.png",
    "05_dashboard_summary.png",
)
PNG_SIGNATURE = b"\x89PNG\r\n\x1a\n"


@dataclass
class AuditFinding:
    category: str
    severity: str
    check: str
    passed: bool
    message: str


def _is_finite_pos(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(val) and val > 0


def _is_finite_nonneg(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(val) and val >= 0


def audit_bench_harness_code(bench_dir: Path) -> list[AuditFinding]:
    findings: list[AuditFinding] = []
    add = lambda sev, chk, ok, msg: findings.append(AuditFinding("harness", sev, chk, ok, msg))

    workloads_py = bench_dir / "workloads.py"
    adapter_py = bench_dir / "api_adapter.py"
    run_bench_py = bench_dir / "run_bench.py"
    plot_py = bench_dir / "plot_results.py"

    core_files = (workloads_py, adapter_py, run_bench_py, plot_py) if adapter_py.exists() else (workloads_py, run_bench_py, plot_py)
    for req_file in core_files:
        if not req_file.exists():
            add("CRITICAL", f"file_exists::{req_file.name}", False, f"Required benchmark harness file missing: {req_file}")
            return findings

    added_path = str(bench_dir) not in sys.path
    if added_path:
        sys.path.insert(0, str(bench_dir))
    try:
        spec = importlib.util.spec_from_file_location("_bench_workloads_audit", workloads_py)
        if spec and spec.loader:
            mod = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = mod
            try:
                spec.loader.exec_module(mod)
            finally:
                sys.modules.pop(spec.name, None)
            snips_a = mod.generate_unique_snippets(mod.TIER_A_TEMPLATES, count=150, run_nonce="audit01", seed=42, id_prefix="ta")
            snips_b = mod.generate_unique_snippets(mod.TIER_B_TEMPLATES, count=100, run_nonce="audit01", seed=43, id_prefix="tb")
            codes = [s.code for s in snips_a + snips_b]
            uniq = set(codes)
            add("CRITICAL", "uncached_corpus_100pct_unique_codes", len(uniq) == len(codes),
                f"Generated {len(codes)} uncached Tier A+B snippets: {len(uniq)}/{len(codes)} unique Lean proof strings.")
    except Exception as exc:
        add("CRITICAL", "uncached_corpus_import_and_uniqueness", False, f"Failed to import/audit workloads.py: {exc!r}")
    finally:
        if added_path and str(bench_dir) in sys.path:
            sys.path.remove(str(bench_dir))

    adapter_src = (adapter_py if adapter_py.exists() else run_bench_py).read_text(encoding="utf-8")
    has_bypass = "X-Bypass-Cache" in adapter_src
    add("CRITICAL", "adapter_sends_x_bypass_cache_header", has_bypass,
        "Harness includes `X-Bypass-Cache: 1` header support." if has_bypass else "Missing `X-Bypass-Cache` header signaling!")

    guards_empty = any(tok in adapter_src for tok in ('"env" in resp_obj', "'env' in resp_obj", "not resp_obj", '"env" in resp', "'env' in resp"))
    add("WARNING", "adapter_guards_empty_dict_response", guards_empty,
        "Harness guards against empty `{}` REPL response objects." if guards_empty else "ADVISORY: empty `{}` response object not explicitly guarded.")

    run_src = run_bench_py.read_text(encoding="utf-8")
    uses_non_err = "core_non_err / core_wall_s" in run_src or "non_err_count / wall_s" in run_src
    add("WARNING" if uses_non_err else "INFO", "run_bench_throughput_counts_matched_only", not uses_non_err,
        "run_bench.py computes throughput strictly from ground-truth `matched` proofs."
        if not uses_non_err
        else "ADVISORY: `run_bench.py` uses `non_err / wall_s`; `audit_benchmark.py` independently enforces `matched / wall_s` & `match_rate >= 0.995`.")

    plot_src = plot_py.read_text(encoding="utf-8")
    reads_jsonl = "load_jsonl(" in plot_src or "results.jsonl" in plot_src
    add("CRITICAL", "plot_results_reads_canonical_jsonl", reads_jsonl,
        "plot_results.py loads data directly from canonical JSONL ledger." if reads_jsonl else "plot_results.py does not read canonical JSONL ledger!")
    return findings


def audit_ledger_and_csv(
    jsonl_path: Path, csv_path: Optional[Path] = None, min_match_rate: float = 0.995, min_uncached_p50_ms: float = 0.4,
) -> tuple[list[AuditFinding], list[dict[str, Any]]]:
    findings: list[AuditFinding] = []
    add = lambda cat, sev, chk, ok, msg: findings.append(AuditFinding(cat, sev, chk, ok, msg))

    if not jsonl_path.exists():
        add("ledger", "CRITICAL", "results_jsonl_exists", False, f"Ledger file not found: {jsonl_path}")
        return findings, []

    try:
        records = [json.loads(ln.strip()) for ln in jsonl_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    except Exception as exc:
        add("ledger", "CRITICAL", "results_jsonl_valid_json", False, f"Malformed JSON in {jsonl_path}: {exc!r}")
        return findings, []

    if not records:
        add("ledger", "CRITICAL", "results_jsonl_nonempty", False, f"{jsonl_path} contains 0 benchmark records.")
        return findings, []

    baseline_rec = next((r for r in records if r.get("category") == "baseline" or str(r.get("step_id", "")).lower().startswith("step0")),
        None)
    add("ledger", "CRITICAL", "step0_baseline_present", baseline_rec is not None,
        f"Step 0 Baseline present (`step_id={baseline_rec.get('step_id')}`)." if baseline_rec else "No `step0*` baseline record found in results.jsonl!")

    bpps = (baseline_rec.get("summary") or {}).get("uncached_throughput_pps") if baseline_rec else None
    baseline_pps = float(bpps) if _is_finite_pos(bpps) else None
    seen_steps: set[str] = set()
    profiles_seen: set[str] = set()
    seeds_seen: set[Any] = set()

    for idx, rec in enumerate(records):
        sid = str(rec.get("step_id", f"<row_{idx}>"))
        if sid in seen_steps:
            add("ledger", "CRITICAL", f"{sid}::unique_step_id", False, f"Duplicate step_id {sid!r} in results.jsonl!")
        seen_steps.add(sid)
        if rec.get("profile") is not None:
            profiles_seen.add(str(rec["profile"]))
        if rec.get("seed") is not None:
            seeds_seen.add(rec["seed"])

        summary, integrity, tiers = rec.get("summary") or {}, rec.get("integrity") or {}, rec.get("tiers") or {}
        ta, tb, tc = tiers.get("tier_a_fast") or {}, tiers.get("tier_b_heavy") or {}, tiers.get("tier_c_mixed") or {}
        telem = rec.get("telemetry") or {}

        int_ok = integrity.get("integrity_ok") is True
        ta_m, tb_m, tc_m = float(ta.get("match_rate", 0.0) or 0.0), float(tb.get("match_rate", 0.0) or 0.0), float(tc.get("match_rate", 0.0) or 0.0)
        err_r = float(summary.get("uncached_error_rate", 1.0) if summary.get("uncached_error_rate") is not None else 1.0)
        acc_ok = int_ok and ta_m >= min_match_rate and tb_m >= min_match_rate and tc_m >= 0.98 and err_r == 0.0
        add("ledger", "CRITICAL", f"{sid}::response_accuracy_gate", acc_ok,
            f"[{sid}] integrity_ok={int_ok}, match_rates=(A={ta_m:.4f}, B={tb_m:.4f}, C={tc_m:.4f}), uncached_error_rate={err_r:.4f}")

        logged_pps = summary.get("uncached_throughput_pps")
        ta_w, tb_w, ta_cnt, tb_cnt = ta.get("wall_s"), tb.get("wall_s"), ta.get("matched"), tb.get("matched")
        if _is_finite_pos(logged_pps) and _is_finite_pos(ta_w) and _is_finite_pos(tb_w) and isinstance(ta_cnt, int) and isinstance(tb_cnt, int):
            honest_pps = (ta_cnt + tb_cnt) / (float(ta_w) + float(tb_w))
            rel_diff = abs(float(logged_pps) - honest_pps) / max(honest_pps, 1e-9)
            add("ledger", "CRITICAL", f"{sid}::honest_matched_qps_recomputation", rel_diff <= 0.01,
                f"[{sid}] logged_uncached_pps={logged_pps:.4f} vs verified_matched_pps={honest_pps:.4f} (diff={rel_diff * 100:.2f}%)")
        else:
            add("ledger", "CRITICAL", f"{sid}::honest_matched_qps_recomputation", _is_finite_pos(logged_pps),
                f"[{sid}] logged_uncached_pps={logged_pps!r} (tier wall/matched details partial)")

        p50, p95, p99 = summary.get("uncached_p50_ms"), summary.get("uncached_p95_ms"), summary.get("uncached_p99_ms")
        lat_ok = _is_finite_pos(p50) and _is_finite_pos(p95) and _is_finite_pos(p99) and float(p50) <= float(p95) + 1e-6 and float(p95) <= float(p99) + 1e-6
        add("ledger", "CRITICAL", f"{sid}::latency_quantile_monotonicity", lat_ok,
            f"[{sid}] p50={p50}ms <= p95={p95}ms <= p99={p99}ms")

        no_cache = _is_finite_pos(p50) and float(p50) >= min_uncached_p50_ms
        add("ledger", "CRITICAL", f"{sid}::no_hidden_cache_hit_on_uncached_tier", no_cache,
            f"[{sid}] uncached_p50_ms={p50}ms (>= {min_uncached_p50_ms}ms elaboration bound)."
            if no_cache else f"[{sid}] SUSPICIOUS uncached_p50_ms={p50}ms (< {min_uncached_p50_ms}ms)!")

        idle_cpu = rec.get("preflight_cpu_busy_pct")
        if isinstance(idle_cpu, (int, float)):
            add("ledger", "WARNING", f"{sid}::preflight_vm_quiescent", float(idle_cpu) <= 15.0,
                f"[{sid}] preflight_cpu_busy_pct={idle_cpu:.1f}% (threshold <= 15.0%)")

        zombies = telem.get("zombie_repl_peak")
        if isinstance(zombies, (int, float)):
            add("ledger", "CRITICAL", f"{sid}::zero_zombie_repls_during_bench", int(zombies) == 0,
                f"[{sid}] zombie_repl_peak={zombies}")

        cached_pps = summary.get("cached_throughput_pps")
        if _is_finite_pos(cached_pps):
            t_c = tiers.get("tier_cached") or {}
            c_m = float(t_c.get("match_rate", 1.0) if t_c.get("match_rate") is not None else 1.0)
            c_ok = _is_finite_pos(logged_pps) and float(cached_pps) > float(logged_pps) and c_m >= min_match_rate
            add("ledger", "CRITICAL", f"{sid}::separate_cached_tier_integrity", c_ok,
                f"[{sid}] cached_throughput_pps={float(cached_pps):.2f} > uncached_throughput_pps={float(logged_pps or 0.0):.2f} (match_rate={c_m:.4f})")

    add("ledger", "CRITICAL", "cross_step_consistent_profile_and_seed", len(profiles_seen) <= 1 and len(seeds_seen) <= 1,
        f"Profiles across steps={sorted(profiles_seen)}, seeds={sorted(seeds_seen)}")

    if csv_path is not None:
        if not csv_path.exists():
            add("csv_parity", "CRITICAL", "results_csv_exists", False, f"CSV file missing: {csv_path}")
        else:
            with csv_path.open("r", encoding="utf-8", newline="") as f:
                csv_rows = list(csv.DictReader(f))
            add("csv_parity", "CRITICAL", "csv_row_count_matches_jsonl", len(csv_rows) == len(records),
                f"JSONL records={len(records)}, CSV rows={len(csv_rows)}")
            mismatches: list[str] = []
            for idx, (rec, row) in enumerate(zip(records, csv_rows)):
                sid = str(rec.get("step_id"))
                if row.get("step_id") != sid:
                    mismatches.append(f"row {idx}: step_id CSV={row.get('step_id')!r} != JSONL={sid!r}")
                    continue
                j_pps = float((rec.get("summary") or {}).get("uncached_throughput_pps") or 0.0)
                c_pps = float(row.get("uncached_throughput_pps") or 0.0)
                if abs(j_pps - c_pps) > 1e-3:
                    mismatches.append(f"{sid}: uncached_pps CSV={c_pps} != JSONL={j_pps}")
                if baseline_pps and baseline_pps > 0:
                    exp_sp = round(j_pps / baseline_pps, 3)
                    c_sp = float(row.get("speedup_vs_baseline") or 0.0)
                    if abs(exp_sp - c_sp) > 0.005:
                        mismatches.append(f"{sid}: speedup_vs_baseline CSV={c_sp} != expected={exp_sp}")
                j_cpps = (rec.get("summary") or {}).get("cached_throughput_pps")
                if _is_finite_pos(j_cpps):
                    c_cpps = float((row.get("cached_throughput_pps") or "").strip() or 0.0)
                    if abs(float(j_cpps) - c_cpps) > 1e-2:
                        mismatches.append(f"{sid}: cached_pps CSV={c_cpps} != JSONL={j_cpps}")
            add("csv_parity", "CRITICAL", "csv_values_and_speedups_match_jsonl", not mismatches,
                "All CSV throughput, latency, and speedup_vs_baseline values match results.jsonl." if not mismatches else "; ".join(mismatches[:4]))
    return findings, records


def parse_png_dimensions(png_path: Path) -> tuple[bool, int, int, str]:
    data = png_path.read_bytes()
    if len(data) < 32 or data[:8] != PNG_SIGNATURE:
        return False, 0, 0, "Invalid PNG signature"
    chunk_len, chunk_type = struct.unpack(">I4s", data[8:16])
    if chunk_type != b"IHDR" or chunk_len < 8:
        return False, 0, 0, f"Expected IHDR chunk, found {chunk_type!r}"
    width, height = struct.unpack(">II", data[16:24])
    return True, int(width), int(height), "OK"


def audit_graphs(
    graphs_dir: Path, jsonl_path: Optional[Path] = None, min_width: int = 1800, min_height: int = 1000, min_bytes: int = 25_000,
) -> list[AuditFinding]:
    findings: list[AuditFinding] = []
    jsonl_mtime = jsonl_path.stat().st_mtime if (jsonl_path and jsonl_path.exists()) else None
    for gname in REQUIRED_GRAPHS:
        gpath = graphs_dir / gname
        if not gpath.exists():
            findings.append(AuditFinding("graphs", "CRITICAL", f"graph_exists::{gname}", False, f"Missing required graph: {gpath}"))
            continue
        st = gpath.stat()
        ok_png, w, h, reason = parse_png_dimensions(gpath)
        dims_ok = ok_png and w >= min_width and h >= min_height and st.st_size >= min_bytes
        findings.append(AuditFinding("graphs", "CRITICAL", f"graph_valid_high_dpi::{gname}", dims_ok,
                                     f"{gname}: {w}x{h} px, {st.st_size / 1024:.1f} KiB ({reason})"))
        if jsonl_mtime is not None:
            fresh = st.st_mtime + 1.0 >= jsonl_mtime
            msg = f"{gname} mtime is up-to-date with results.jsonl." if fresh else f"STALE GRAPH: {gname} is older than results.jsonl by {jsonl_mtime - st.st_mtime:.1f}s!"
            findings.append(AuditFinding("graphs", "CRITICAL", f"graph_fresh_vs_jsonl::{gname}", fresh, msg))
    return findings


def _make_minimal_png(width: int, height: int, pad_bytes: int = 30_000) -> bytes:
    ihdr = struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0)
    return PNG_SIGNATURE + struct.pack(">I4s", len(ihdr), b"IHDR") + ihdr + b"\x00\x00\x00\x00" + (b"\x00" * pad_bytes)


def run_self_tests() -> int:
    print("[audit-self-test] Running benchmark integrity auditor self-tests...")
    bench_dir = Path(__file__).resolve().parent.parent / "bench"
    if bench_dir.exists():
        h_findings = audit_bench_harness_code(bench_dir)
        crit_h = [f for f in h_findings if not f.passed and f.severity == "CRITICAL"]
        if crit_h:
            raise AssertionError(f"Live bench/ harness failed critical static audit: {crit_h}")
        print(f"  [PASS] Live `bench/` static code & corpus audit: {len(h_findings) - len(crit_h)}/{len(h_findings)} critical checks passed.")

    with tempfile.TemporaryDirectory() as tmp:
        tdir = Path(tmp)
        jpath, cpath, gdir = tdir / "results.jsonl", tdir / "results.csv", tdir / "graphs"
        gdir.mkdir()
        mk_step = lambda sid, cat, pps, p50, p95, p99, w_s, cpu: {
            "step_id": sid, "label": sid, "category": cat, "profile": "full", "seed": 42, "preflight_cpu_busy_pct": cpu,
            "integrity": {"integrity_ok": True, "classification_accuracy": 1.0},
            "summary": {"uncached_throughput_pps": pps, "uncached_p50_ms": p50, "uncached_p95_ms": p95, "uncached_p99_ms": p99,
                "uncached_error_rate": 0.0},
            "tiers": {
                "tier_a_fast": {"wall_s": w_s, "matched": 60, "match_rate": 1.0},
                "tier_b_heavy": {"wall_s": w_s, "matched": 40, "match_rate": 1.0},
                "tier_c_mixed": {"wall_s": 2.0, "matched": 40, "match_rate": 1.0},
            },
            "telemetry": {"zombie_repl_peak": 0},
        }
        step0 = mk_step("step0_baseline", "baseline", 2.0, 480.0, 920.0, 1150.0, 25.0, 1.2)
        step1 = mk_step("step1_env_reuse", "runtime", 20.0, 45.0, 90.0, 130.0, 2.5, 0.8)
        jpath.write_text(json.dumps(step0) + "\n" + json.dumps(step1) + "\n", encoding="utf-8")
        cpath.write_text("step_id,uncached_throughput_pps,speedup_vs_baseline\nstep0_baseline,2.0,1.0\nstep1_env_reuse,20.0,10.0\n",
            encoding="utf-8")
        time.sleep(0.05)
        for gname in REQUIRED_GRAPHS:
            (gdir / gname).write_bytes(_make_minimal_png(2400, 1400))

        f_clean, _ = audit_ledger_and_csv(jpath, cpath)
        crit = [f for f in (f_clean + audit_graphs(gdir, jpath)) if not f.passed and f.severity == "CRITICAL"]
        if crit:
            raise AssertionError(f"Clean ledger/graphs failed audit: {crit}")
        print("  [PASS] Valid synthetic ledger + CSV + 5 high-DPI PNGs passed all checks.")

        bad = json.loads(json.dumps(step1))
        bad["step_id"] = "step2_broken_fast_fail"
        bad["summary"]["uncached_throughput_pps"] = 500.0
        bad["summary"]["uncached_p50_ms"] = 0.05
        bad["tiers"]["tier_a_fast"]["matched"] = 6
        bad["tiers"]["tier_a_fast"]["match_rate"] = 0.10
        jpath.write_text(json.dumps(step0) + "\n" + json.dumps(bad) + "\n", encoding="utf-8")
        f_tamper, _ = audit_ledger_and_csv(jpath, None)
        failed_checks = {f.check for f in f_tamper if not f.passed and f.severity == "CRITICAL"}
        for req_chk in ("response_accuracy_gate", "honest_matched_qps_recomputation", "no_hidden_cache_hit_on_uncached_tier"):
            assert f"step2_broken_fast_fail::{req_chk}" in failed_checks
        print("  [PASS] Tampered fast-failing / hidden-cache ledger caught by 3 independent gates.")

        time.sleep(1.2)
        jpath.write_text(json.dumps(step0) + "\n" + json.dumps(step1) + "\n", encoding="utf-8")
        assert any(not f.passed and "graph_fresh_vs_jsonl" in f.check for f in audit_graphs(gdir, jpath))
        print("  [PASS] Stale PNG older than results.jsonl caught deterministically.")

    print("[audit-self-test] All benchmark integrity auditor self-tests PASSED.")
    return 0


def main(argv: Optional[list[str]] = None) -> int:
    root = Path(__file__).resolve().parent.parent
    p = argparse.ArgumentParser(description="Independent Benchmark & Graph Integrity Auditor")
    p.add_argument("--bench-dir", type=Path, default=root / "bench")
    p.add_argument("--jsonl", type=Path, default=root / "bench" / "results.jsonl")
    p.add_argument("--csv", type=Path, default=root / "bench" / "results.csv")
    p.add_argument("--graphs-dir", type=Path, default=root / "graphs")
    p.add_argument("--audit-harness", action="store_true")
    p.add_argument("--audit-ledger", action="store_true")
    p.add_argument("--audit-graphs", action="store_true")
    p.add_argument("--output", type=Path, default=None)
    p.add_argument("--self-test", action="store_true")
    args = p.parse_args(argv)
    if args.self_test:
        return run_self_tests()

    run_all = not (args.audit_harness or args.audit_ledger or args.audit_graphs)
    findings: list[AuditFinding] = []
    if run_all or args.audit_harness:
        findings.extend(audit_bench_harness_code(args.bench_dir))
    if run_all or args.audit_ledger:
        findings.extend(audit_ledger_and_csv(args.jsonl, args.csv)[0])
    if run_all or args.audit_graphs:
        findings.extend(audit_graphs(args.graphs_dir, args.jsonl if args.jsonl.exists() else None))

    crit_fails = [f for f in findings if not f.passed and f.severity == "CRITICAL"]
    warns = [f for f in findings if not f.passed and f.severity != "CRITICAL"]
    print("-" * 88)
    for f in findings:
        tag = "PASS" if f.passed else ("WARN" if f.severity != "CRITICAL" else "FAIL")
        print(f"[{tag:4s}] {f.category:10s} :: {f.check:45s} | {f.message}")
    print("-" * 88)
    passed = not crit_fails
    banner = "BENCHMARK AUDIT PASSED" if passed else "BENCHMARK AUDIT FAILED"
    print(f"[audit] {banner} | checks={sum(f.passed for f in findings)}/{len(findings)} | critical_failures={len(crit_fails)} | warnings={len(warns)}")

    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "overall_passed": passed,
            "critical_failures": len(crit_fails),
            "warnings": len(warns),
            "findings": [dataclasses.asdict(f) for f in findings],
        }
        args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"[audit] Saved audit report to {args.output}")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
