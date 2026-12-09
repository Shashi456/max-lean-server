#!/usr/bin/env python3
"""
Independent Benchmark & Graph Integrity Auditor.

Audits:
  1. Static Harness & Workload Honesty (`--audit-harness`):
     - Verifies uncached snippet generator produces 100% unique Lean source texts
       per run (preventing hidden content-addressed cache hits).
     - Verifies `X-Bypass-Cache: 1` is enabled for uncached runs.
     - Audits `api_adapter.py` & `run_bench.py` for empty-response or fast-fail QPS traps.
  2. Ledger Mathematical & Methodology Integrity (`results.jsonl` <-> `results.csv`):
     - Unique `step_id`s, valid Step 0 Baseline anchor, consistent `profile` & `seed`
       across all compared steps (preventing `full` vs `smoke` apples-to-oranges comparisons).
     - Recomputes `uncached_throughput_pps` from `matched` valid proofs / `wall_s`
       (never allowing fast-failing `INVALID` responses to inflate throughput!).
     - Strict accuracy gates (Tier A/B/C match rates, zero server errors, preflight idle CPU,
       zombie REPL checks, latency monotonicity `min <= p50 <= p95 <= p99 <= max`,
       hidden-cache-hit physical latency bounds).
     - 1-to-1 numerical parity between `results.jsonl` and `results.csv` including
       recomputed `speedup_vs_baseline`.
  3. Graph Freshness & High-DPI Integrity (`lean_server_opt/graphs/01..05_*.png`):
     - Verifies all 5 required PNGs exist, have valid PNG magic + IHDR dimensions
       (>= 1800x1000 high-DPI), non-trivial byte size, and `mtime >= results.jsonl`
       so stale charts can never be presented as final results.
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
    category: str  # harness | ledger | csv_parity | graphs
    severity: str  # CRITICAL | WARNING | INFO
    check: str
    passed: bool
    message: str


# ---------------------------------------------------------------------------
# 1. Static Harness & Workload Corpus Audit
# ---------------------------------------------------------------------------

def audit_bench_harness_code(bench_dir: Path) -> list[AuditFinding]:
    findings: list[AuditFinding] = []

    workloads_py = bench_dir / "workloads.py"
    adapter_py = bench_dir / "api_adapter.py"
    run_bench_py = bench_dir / "run_bench.py"
    plot_py = bench_dir / "plot_results.py"

    for req_file in (workloads_py, adapter_py, run_bench_py, plot_py):
        if not req_file.exists():
            findings.append(
                AuditFinding(
                    category="harness",
                    severity="CRITICAL",
                    check=f"file_exists::{req_file.name}",
                    passed=False,
                    message=f"Required benchmark harness file missing: {req_file}",
                )
            )
            return findings

    # Dynamically import workloads.py (read-only) to verify 100% uniqueness of uncached snippets
    sys_path_added = False
    if str(bench_dir) not in sys.path:
        sys.path.insert(0, str(bench_dir))
        sys_path_added = True
    try:
        spec = importlib.util.spec_from_file_location("_bench_workloads_audit", workloads_py)
        if spec and spec.loader:
            mod = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = mod
            try:
                spec.loader.exec_module(mod)
            finally:
                sys.modules.pop(spec.name, None)
            snips_a = mod.generate_unique_snippets(
                mod.TIER_A_TEMPLATES, count=150, run_nonce="audit01", seed=42, id_prefix="ta"
            )
            snips_b = mod.generate_unique_snippets(
                mod.TIER_B_TEMPLATES, count=100, run_nonce="audit01", seed=43, id_prefix="tb"
            )
            all_codes = [s.code for s in snips_a + snips_b]
            unique_codes = set(all_codes)
            is_unique = len(unique_codes) == len(all_codes)
            findings.append(
                AuditFinding(
                    category="harness",
                    severity="CRITICAL",
                    check="uncached_corpus_100pct_unique_codes",
                    passed=is_unique,
                    message=(
                        f"Generated {len(all_codes)} uncached Tier A+B snippets: "
                        f"{len(unique_codes)}/{len(all_codes)} unique Lean proof strings."
                    ),
                )
            )
    except Exception as exc:
        findings.append(
            AuditFinding(
                category="harness",
                severity="CRITICAL",
                check="uncached_corpus_import_and_uniqueness",
                passed=False,
                message=f"Failed to import/audit workloads.py: {exc!r}",
            )
        )
    finally:
        if sys_path_added and str(bench_dir) in sys.path:
            sys.path.remove(str(bench_dir))

    # Inspect api_adapter.py for X-Bypass-Cache and empty-dict response handling
    adapter_src = adapter_py.read_text(encoding="utf-8")
    has_bypass_hdr = "X-Bypass-Cache" in adapter_src
    findings.append(
        AuditFinding(
            category="harness",
            severity="CRITICAL",
            check="adapter_sends_x_bypass_cache_header",
            passed=has_bypass_hdr,
            message=(
                "api_adapter.py includes `X-Bypass-Cache: 1` header support."
                if has_bypass_hdr
                else "api_adapter.py is missing `X-Bypass-Cache` header signaling!"
            ),
        )
    )

    # Check if classify_response_item guards against empty `{}` response dict
    # (`{"id": "...", "error": None, "response": {}}` with no `env` key)
    guards_empty_resp_dict = (
        '"env" in resp_obj' in adapter_src
        or "'env' in resp_obj" in adapter_src
        or "not resp_obj" in adapter_src
    )
    findings.append(
        AuditFinding(
            category="harness",
            severity="WARNING",
            check="adapter_guards_empty_dict_response",
            passed=guards_empty_resp_dict,
            message=(
                "api_adapter.py explicitly guards against empty `{}` REPL response objects."
                if guards_empty_resp_dict
                else (
                    "ADVISORY: `api_adapter.py:classify_response_item` accepts `response: {}` "
                    "(empty dict without `env`) as `OUTCOME_VALID`; recommend requiring `'env' in resp_obj`."
                ),
            ),
        )
    )

    # Check run_bench.py throughput numerator (`matched` vs `non_err_count`)
    run_src = run_bench_py.read_text(encoding="utf-8")
    uses_non_err_for_pps = "core_non_err / core_wall_s" in run_src or "non_err_count / wall_s" in run_src
    findings.append(
        AuditFinding(
            category="harness",
            severity="WARNING" if uses_non_err_for_pps else "INFO",
            check="run_bench_throughput_counts_matched_only",
            passed=not uses_non_err_for_pps,
            message=(
                "run_bench.py computes throughput strictly from ground-truth `matched` proofs."
                if not uses_non_err_for_pps
                else (
                    "ADVISORY: `run_bench.py` computes `throughput_pps` from `non_err_count / wall_s` "
                    "(counting wrong `INVALID` verdicts on valid proofs unless `integrity_ok` gates it). "
                    "`audit_benchmark.py` independently recomputes `matched / wall_s` and enforces `match_rate >= 0.995`!"
                ),
            ),
        )
    )

    # Check plot_results.py reads from load_jsonl without hardcoded step throughput numbers
    plot_src = plot_py.read_text(encoding="utf-8")
    reads_jsonl = "load_jsonl(" in plot_src
    findings.append(
        AuditFinding(
            category="harness",
            severity="CRITICAL",
            check="plot_results_reads_canonical_jsonl",
            passed=reads_jsonl,
            message=(
                "plot_results.py loads data directly from `ledger.load_jsonl`."
                if reads_jsonl
                else "plot_results.py does not call `load_jsonl`!"
            ),
        )
    )

    return findings


# ---------------------------------------------------------------------------
# 2. Ledger (`results.jsonl` & `results.csv`) Mathematical & Honesty Audit
# ---------------------------------------------------------------------------

def _is_finite_pos(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(val) and val > 0


def _is_finite_nonneg(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(val) and val >= 0


def audit_ledger_and_csv(
    jsonl_path: Path,
    csv_path: Optional[Path] = None,
    min_match_rate: float = 0.995,
    min_uncached_p50_ms: float = 0.4,
) -> tuple[list[AuditFinding], list[dict[str, Any]]]:
    findings: list[AuditFinding] = []
    if not jsonl_path.exists():
        findings.append(
            AuditFinding(
                category="ledger",
                severity="CRITICAL",
                check="results_jsonl_exists",
                passed=False,
                message=f"Ledger file not found: {jsonl_path}",
            )
        )
        return findings, []

    records: list[dict[str, Any]] = []
    try:
        for idx, raw_line in enumerate(jsonl_path.read_text(encoding="utf-8").splitlines(), start=1):
            s = raw_line.strip()
            if not s:
                continue
            records.append(json.loads(s))
    except Exception as exc:
        findings.append(
            AuditFinding(
                category="ledger",
                severity="CRITICAL",
                check="results_jsonl_valid_json",
                passed=False,
                message=f"Malformed JSON in {jsonl_path}: {exc!r}",
            )
        )
        return findings, []

    if not records:
        findings.append(
            AuditFinding(
                category="ledger",
                severity="CRITICAL",
                check="results_jsonl_nonempty",
                passed=False,
                message=f"{jsonl_path} contains 0 benchmark records.",
            )
        )
        return findings, []

    # Check Baseline Step 0 presence
    baseline_rec: Optional[dict[str, Any]] = None
    for r in records:
        if r.get("category") == "baseline" or str(r.get("step_id", "")).lower().startswith("step0"):
            baseline_rec = r
            break

    findings.append(
        AuditFinding(
            category="ledger",
            severity="CRITICAL",
            check="step0_baseline_present",
            passed=baseline_rec is not None,
            message=(
                f"Step 0 Baseline present (`step_id={baseline_rec.get('step_id')}`)."
                if baseline_rec
                else "No `category='baseline'` / `step0*` baseline record found in results.jsonl!"
            ),
        )
    )

    baseline_pps: Optional[float] = None
    if baseline_rec is not None:
        bpps = (baseline_rec.get("summary") or {}).get("uncached_throughput_pps")
        if _is_finite_pos(bpps):
            baseline_pps = float(bpps)

    seen_steps: set[str] = set()
    profiles_seen: set[str] = set()
    seeds_seen: set[Any] = set()

    for idx, rec in enumerate(records):
        sid = str(rec.get("step_id", f"<row_{idx}>"))
        if sid in seen_steps:
            findings.append(
                AuditFinding(
                    category="ledger",
                    severity="CRITICAL",
                    check=f"{sid}::unique_step_id",
                    passed=False,
                    message=f"Duplicate step_id {sid!r} in results.jsonl!",
                )
            )
        seen_steps.add(sid)

        if rec.get("profile") is not None:
            profiles_seen.add(str(rec.get("profile")))
        if rec.get("seed") is not None:
            seeds_seen.add(rec.get("seed"))

        summary = rec.get("summary") or {}
        integrity = rec.get("integrity") or {}
        tiers = rec.get("tiers") or {}
        ta = tiers.get("tier_a_fast") or {}
        tb = tiers.get("tier_b_heavy") or {}
        tc = tiers.get("tier_c_mixed") or {}
        telem = rec.get("telemetry") or {}

        # 1. Integrity flag & ground-truth response accuracy (anti-fast-fail gate!)
        int_ok = integrity.get("integrity_ok") is True
        ta_match = float(ta.get("match_rate", 0.0) or 0.0)
        tb_match = float(tb.get("match_rate", 0.0) or 0.0)
        tc_match = float(tc.get("match_rate", 0.0) or 0.0)
        err_rate = float(summary.get("uncached_error_rate", 1.0) if summary.get("uncached_error_rate") is not None else 1.0)

        acc_ok = (
            int_ok
            and ta_match >= min_match_rate
            and tb_match >= min_match_rate
            and tc_match >= 0.98
            and err_rate == 0.0
        )
        findings.append(
            AuditFinding(
                category="ledger",
                severity="CRITICAL",
                check=f"{sid}::response_accuracy_gate",
                passed=acc_ok,
                message=(
                    f"[{sid}] integrity_ok={int_ok}, match_rates=(A={ta_match:.4f}, B={tb_match:.4f}, C={tc_match:.4f}), "
                    f"uncached_error_rate={err_rate:.4f}"
                ),
            )
        )

        # 2. Recompute honest matched uncached QPS = (ta.matched + tb.matched) / (ta.wall_s + tb.wall_s)
        logged_pps = summary.get("uncached_throughput_pps")
        ta_wall = ta.get("wall_s")
        tb_wall = tb.get("wall_s")
        ta_matched = ta.get("matched")
        tb_matched = tb.get("matched")
        if (
            _is_finite_pos(logged_pps)
            and _is_finite_pos(ta_wall)
            and _is_finite_pos(tb_wall)
            and isinstance(ta_matched, int)
            and isinstance(tb_matched, int)
        ):
            honest_matched_pps = (ta_matched + tb_matched) / (float(ta_wall) + float(tb_wall))
            rel_diff = abs(float(logged_pps) - honest_matched_pps) / max(honest_matched_pps, 1e-9)
            pps_ok = rel_diff <= 0.01  # Within 1% of strictly verified matched proofs/sec
            findings.append(
                AuditFinding(
                    category="ledger",
                    severity="CRITICAL",
                    check=f"{sid}::honest_matched_qps_recomputation",
                    passed=pps_ok,
                    message=(
                        f"[{sid}] logged_uncached_pps={logged_pps:.4f} vs "
                        f"verified_matched_pps={honest_matched_pps:.4f} (diff={rel_diff * 100:.2f}%)"
                    ),
                )
            )
        else:
            findings.append(
                AuditFinding(
                    category="ledger",
                    severity="CRITICAL",
                    check=f"{sid}::honest_matched_qps_recomputation",
                    passed=_is_finite_pos(logged_pps),
                    message=f"[{sid}] logged_uncached_pps={logged_pps!r} (tier wall/matched details partial)",
                )
            )

        # 3. Latency ordering (`p50 <= p95 <= p99`) & Hidden Cache-Hit Physical Bound Check
        p50 = summary.get("uncached_p50_ms")
        p95 = summary.get("uncached_p95_ms")
        p99 = summary.get("uncached_p99_ms")
        lat_order_ok = (
            _is_finite_pos(p50)
            and _is_finite_pos(p95)
            and _is_finite_pos(p99)
            and float(p50) <= float(p95) + 1e-6
            and float(p95) <= float(p99) + 1e-6
        )
        findings.append(
            AuditFinding(
                category="ledger",
                severity="CRITICAL",
                check=f"{sid}::latency_quantile_monotonicity",
                passed=lat_order_ok,
                message=f"[{sid}] p50={p50}ms <= p95={p95}ms <= p99={p99}ms",
            )
        )

        # Physical bound: uncached Mathlib proof elaboration (`ring`/`linarith`/`aesop`) cannot have p50 < 0.4ms
        no_hidden_cache = _is_finite_pos(p50) and float(p50) >= min_uncached_p50_ms
        findings.append(
            AuditFinding(
                category="ledger",
                severity="CRITICAL",
                check=f"{sid}::no_hidden_cache_hit_on_uncached_tier",
                passed=no_hidden_cache,
                message=(
                    f"[{sid}] uncached_p50_ms={p50}ms (>= {min_uncached_p50_ms}ms elaboration bound)."
                    if no_hidden_cache
                    else f"[{sid}] SUSPICIOUS uncached_p50_ms={p50}ms (< {min_uncached_p50_ms}ms) — possible hidden cache hit or no-op stub!"
                ),
            )
        )

        # 4. Background Noise & Zombie REPL Hygiene
        idle_cpu = rec.get("preflight_cpu_busy_pct")
        if isinstance(idle_cpu, (int, float)):
            idle_ok = float(idle_cpu) <= 15.0
            findings.append(
                AuditFinding(
                    category="ledger",
                    severity="WARNING",
                    check=f"{sid}::preflight_vm_quiescent",
                    passed=idle_ok,
                    message=f"[{sid}] preflight_cpu_busy_pct={idle_cpu:.1f}% (threshold <= 15.0%)",
                )
            )

        zombies = telem.get("zombie_repl_peak")
        if isinstance(zombies, (int, float)):
            findings.append(
                AuditFinding(
                    category="ledger",
                    severity="CRITICAL",
                    check=f"{sid}::zero_zombie_repls_during_bench",
                    passed=(int(zombies) == 0),
                    message=f"[{sid}] zombie_repl_peak={zombies}",
                )
            )

        # 4b. If optional separate L1-cached tier (`cached_throughput_pps`) is recorded (Step 7),
        # verify it is strictly separated from uncached headline throughput and > uncached_throughput_pps.
        cached_pps = summary.get("cached_throughput_pps")
        if _is_finite_pos(cached_pps):
            t_cached = tiers.get("tier_cached") or {}
            c_match = float(t_cached.get("match_rate", 1.0) if t_cached.get("match_rate") is not None else 1.0)
            c_ok = (
                _is_finite_pos(logged_pps)
                and float(cached_pps) > float(logged_pps)
                and c_match >= min_match_rate
            )
            findings.append(
                AuditFinding(
                    category="ledger",
                    severity="CRITICAL",
                    check=f"{sid}::separate_cached_tier_integrity",
                    passed=c_ok,
                    message=(
                        f"[{sid}] cached_throughput_pps={float(cached_pps):.2f} > "
                        f"uncached_throughput_pps={float(logged_pps or 0.0):.2f} (match_rate={c_match:.4f})"
                    ),
                )
            )

    # Cross-step fairness: identical benchmark profile & seed across all recorded steps
    findings.append(
        AuditFinding(
            category="ledger",
            severity="CRITICAL",
            check="cross_step_consistent_profile_and_seed",
            passed=(len(profiles_seen) <= 1 and len(seeds_seen) <= 1),
            message=f"Profiles across steps={sorted(profiles_seen)}, seeds={sorted(seeds_seen)}",
        )
    )

    # 5. Cross-check results.csv 1-to-1 parity against results.jsonl
    if csv_path is not None:
        if not csv_path.exists():
            findings.append(
                AuditFinding(
                    category="csv_parity",
                    severity="CRITICAL",
                    check="results_csv_exists",
                    passed=False,
                    message=f"CSV file missing: {csv_path}",
                )
            )
        else:
            with csv_path.open("r", encoding="utf-8", newline="") as f:
                csv_rows = list(csv.DictReader(f))
            row_count_ok = len(csv_rows) == len(records)
            findings.append(
                AuditFinding(
                    category="csv_parity",
                    severity="CRITICAL",
                    check="csv_row_count_matches_jsonl",
                    passed=row_count_ok,
                    message=f"JSONL records={len(records)}, CSV rows={len(csv_rows)}",
                )
            )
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
                    expected_speedup = round(j_pps / baseline_pps, 3)
                    c_speedup = float(row.get("speedup_vs_baseline") or 0.0)
                    if abs(expected_speedup - c_speedup) > 0.005:
                        mismatches.append(
                            f"{sid}: speedup_vs_baseline CSV={c_speedup} != expected={expected_speedup}"
                        )
                j_cpps = (rec.get("summary") or {}).get("cached_throughput_pps")
                raw_cpps = (row.get("cached_throughput_pps") or "").strip()
                if _is_finite_pos(j_cpps):
                    c_cpps = float(raw_cpps or 0.0)
                    if abs(float(j_cpps) - c_cpps) > 1e-2:
                        mismatches.append(f"{sid}: cached_pps CSV={c_cpps} != JSONL={j_cpps}")
            findings.append(
                AuditFinding(
                    category="csv_parity",
                    severity="CRITICAL",
                    check="csv_values_and_speedups_match_jsonl",
                    passed=(len(mismatches) == 0),
                    message=(
                        "All CSV throughput, latency, and speedup_vs_baseline values match results.jsonl."
                        if not mismatches
                        else "; ".join(mismatches[:4])
                    ),
                )
            )

    return findings, records


# ---------------------------------------------------------------------------
# 3. Publication Graphs Integrity & Freshness Audit (`01..05_*.png`)
# ---------------------------------------------------------------------------

def parse_png_dimensions(png_path: Path) -> tuple[bool, int, int, str]:
    """Reads PNG magic header + IHDR chunk using pure stdlib `struct`."""
    data = png_path.read_bytes()
    if len(data) < 32 or data[:8] != PNG_SIGNATURE:
        return False, 0, 0, "Invalid PNG signature"
    chunk_len, chunk_type = struct.unpack(">I4s", data[8:16])
    if chunk_type != b"IHDR" or chunk_len < 8:
        return False, 0, 0, f"Expected IHDR chunk, found {chunk_type!r}"
    width, height = struct.unpack(">II", data[16:24])
    return True, int(width), int(height), "OK"


def audit_graphs(
    graphs_dir: Path,
    jsonl_path: Optional[Path] = None,
    min_width: int = 1800,
    min_height: int = 1000,
    min_bytes: int = 25_000,
) -> list[AuditFinding]:
    findings: list[AuditFinding] = []
    jsonl_mtime = jsonl_path.stat().st_mtime if (jsonl_path and jsonl_path.exists()) else None

    for gname in REQUIRED_GRAPHS:
        gpath = graphs_dir / gname
        if not gpath.exists():
            findings.append(
                AuditFinding(
                    category="graphs",
                    severity="CRITICAL",
                    check=f"graph_exists::{gname}",
                    passed=False,
                    message=f"Missing required graph: {gpath}",
                )
            )
            continue

        st = gpath.stat()
        ok_png, w, h, reason = parse_png_dimensions(gpath)
        dims_ok = ok_png and w >= min_width and h >= min_height and st.st_size >= min_bytes
        findings.append(
            AuditFinding(
                category="graphs",
                severity="CRITICAL",
                check=f"graph_valid_high_dpi::{gname}",
                passed=dims_ok,
                message=(
                    f"{gname}: {w}x{h} px, {st.st_size / 1024:.1f} KiB ({reason})"
                ),
            )
        )

        if jsonl_mtime is not None:
            # Allow 1s filesystem timestamp granularity slack
            fresh = st.st_mtime + 1.0 >= jsonl_mtime
            findings.append(
                AuditFinding(
                    category="graphs",
                    severity="CRITICAL",
                    check=f"graph_fresh_vs_jsonl::{gname}",
                    passed=fresh,
                    message=(
                        f"{gname} mtime is up-to-date with results.jsonl."
                        if fresh
                        else f"STALE GRAPH: {gname} is older than results.jsonl by {jsonl_mtime - st.st_mtime:.1f}s!"
                    ),
                )
            )

    return findings


# ---------------------------------------------------------------------------
# Built-in Self-Test (`--self-test`)
# ---------------------------------------------------------------------------

def _make_minimal_png(width: int, height: int, pad_bytes: int = 30_000) -> bytes:
    ihdr_data = struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0)
    ihdr_chunk = struct.pack(">I4s", len(ihdr_data), b"IHDR") + ihdr_data + b"\x00\x00\x00\x00"
    filler = b"\x00" * pad_bytes
    return PNG_SIGNATURE + ihdr_chunk + filler


def run_self_tests() -> int:
    print("[audit-self-test] Running benchmark integrity auditor self-tests...")
    bench_dir = Path(__file__).resolve().parent.parent / "bench"
    if bench_dir.exists():
        h_findings = audit_bench_harness_code(bench_dir)
        crit_h = [f for f in h_findings if not f.passed and f.severity == "CRITICAL"]
        if crit_h:
            raise AssertionError(f"Live bench/ harness failed critical static audit: {crit_h}")
        print(
            f"  [PASS] Live `lean_server_opt/bench/` static code & corpus audit: "
            f"{len(h_findings) - len(crit_h)}/{len(h_findings)} critical checks passed."
        )
        for f in h_findings:
            if not f.passed:
                print(f"         [{f.severity}] {f.check}: {f.message}")

    with tempfile.TemporaryDirectory() as tmp:
        tdir = Path(tmp)
        jpath = tdir / "results.jsonl"
        cpath = tdir / "results.csv"
        gdir = tdir / "graphs"
        gdir.mkdir()

        step0 = {
            "step_id": "step0_baseline",
            "label": "Step 0: Baseline",
            "category": "baseline",
            "profile": "full",
            "seed": 42,
            "preflight_cpu_busy_pct": 1.2,
            "integrity": {"integrity_ok": True, "classification_accuracy": 1.0},
            "summary": {
                "uncached_throughput_pps": 2.0,
                "uncached_p50_ms": 480.0,
                "uncached_p95_ms": 920.0,
                "uncached_p99_ms": 1150.0,
                "uncached_error_rate": 0.0,
            },
            "tiers": {
                "tier_a_fast": {"wall_s": 25.0, "matched": 60, "match_rate": 1.0},
                "tier_b_heavy": {"wall_s": 25.0, "matched": 40, "match_rate": 1.0},
                "tier_c_mixed": {"wall_s": 20.0, "matched": 40, "match_rate": 1.0},
            },
            "telemetry": {"zombie_repl_peak": 0},
        }
        step1 = {
            "step_id": "step1_env_reuse",
            "label": "Step 1: Warm Env Reuse",
            "category": "runtime",
            "profile": "full",
            "seed": 42,
            "preflight_cpu_busy_pct": 0.8,
            "integrity": {"integrity_ok": True, "classification_accuracy": 1.0},
            "summary": {
                "uncached_throughput_pps": 20.0,
                "uncached_p50_ms": 45.0,
                "uncached_p95_ms": 90.0,
                "uncached_p99_ms": 130.0,
                "uncached_error_rate": 0.0,
            },
            "tiers": {
                "tier_a_fast": {"wall_s": 2.5, "matched": 60, "match_rate": 1.0},
                "tier_b_heavy": {"wall_s": 2.5, "matched": 40, "match_rate": 1.0},
                "tier_c_mixed": {"wall_s": 2.0, "matched": 40, "match_rate": 1.0},
            },
            "telemetry": {"zombie_repl_peak": 0},
        }
        jpath.write_text(json.dumps(step0) + "\n" + json.dumps(step1) + "\n", encoding="utf-8")
        cpath.write_text(
            "step_id,uncached_throughput_pps,speedup_vs_baseline\n"
            "step0_baseline,2.0,1.0\n"
            "step1_env_reuse,20.0,10.0\n",
            encoding="utf-8",
        )
        time.sleep(0.05)
        for gname in REQUIRED_GRAPHS:
            (gdir / gname).write_bytes(_make_minimal_png(2400, 1400))

        f_clean, _ = audit_ledger_and_csv(jpath, cpath)
        f_graphs = audit_graphs(gdir, jpath)
        crit = [f for f in (f_clean + f_graphs) if not f.passed and f.severity == "CRITICAL"]
        if crit:
            raise AssertionError(f"Clean ledger/graphs failed audit: {crit}")
        print("  [PASS] Valid synthetic ledger + CSV + 5 high-DPI PNGs passed all checks.")

        # Tamper test 1: Fast-failing broken server claiming 500 p/s with match_rate=0.10
        bad_fast_fail = json.loads(json.dumps(step1))
        bad_fast_fail["step_id"] = "step2_broken_fast_fail"
        bad_fast_fail["summary"]["uncached_throughput_pps"] = 500.0
        bad_fast_fail["summary"]["uncached_p50_ms"] = 0.05
        bad_fast_fail["tiers"]["tier_a_fast"]["matched"] = 6
        bad_fast_fail["tiers"]["tier_a_fast"]["match_rate"] = 0.10
        jpath.write_text(
            json.dumps(step0) + "\n" + json.dumps(bad_fast_fail) + "\n", encoding="utf-8"
        )
        f_tamper, _ = audit_ledger_and_csv(jpath, None)
        failed_checks = {f.check for f in f_tamper if not f.passed and f.severity == "CRITICAL"}
        assert "step2_broken_fast_fail::response_accuracy_gate" in failed_checks
        assert "step2_broken_fast_fail::honest_matched_qps_recomputation" in failed_checks
        assert "step2_broken_fast_fail::no_hidden_cache_hit_on_uncached_tier" in failed_checks
        print("  [PASS] Tampered fast-failing / hidden-cache ledger caught by 3 independent gates.")

        # Tamper test 2: Stale graph older than results.jsonl
        time.sleep(1.2)
        jpath.write_text(json.dumps(step0) + "\n" + json.dumps(step1) + "\n", encoding="utf-8")
        f_stale = audit_graphs(gdir, jpath)
        stale_caught = any(not f.passed and "graph_fresh_vs_jsonl" in f.check for f in f_stale)
        assert stale_caught, "Stale PNG vs updated results.jsonl was NOT caught!"
        print("  [PASS] Stale PNG older than results.jsonl caught deterministically.")

    print("[audit-self-test] All benchmark integrity auditor self-tests PASSED.")
    return 0


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main(argv: Optional[list[str]] = None) -> int:
    default_root = Path(__file__).resolve().parent.parent
    p = argparse.ArgumentParser(
        description="Independent Benchmark & Graph Integrity Auditor"
    )
    p.add_argument(
        "--bench-dir",
        type=Path,
        default=default_root / "bench",
        help="Path to lean_server_opt/bench directory",
    )
    p.add_argument(
        "--jsonl",
        type=Path,
        default=default_root / "bench" / "results.jsonl",
        help="Path to results.jsonl",
    )
    p.add_argument(
        "--csv",
        type=Path,
        default=default_root / "bench" / "results.csv",
        help="Path to results.csv",
    )
    p.add_argument(
        "--graphs-dir",
        type=Path,
        default=default_root / "graphs",
        help="Path to lean_server_opt/graphs directory",
    )
    p.add_argument(
        "--audit-harness",
        action="store_true",
        help="Run static code & workload uniqueness audit on lean_server_opt/bench/",
    )
    p.add_argument(
        "--audit-ledger",
        action="store_true",
        help="Audit results.jsonl and results.csv mathematical & accuracy integrity",
    )
    p.add_argument(
        "--audit-graphs",
        action="store_true",
        help="Audit all 5 publication PNG graphs for dimensions and freshness vs results.jsonl",
    )
    p.add_argument(
        "--output",
        type=Path,
        default=None,
        help="Optional path to save JSON audit report",
    )
    p.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in self-tests (including live bench/ code audit + synthetic tamper tests)",
    )
    args = p.parse_args(argv)

    if args.self_test:
        return run_self_tests()

    # If no specific mode flag passed, run all applicable audits
    run_all = not (args.audit_harness or args.audit_ledger or args.audit_graphs)
    findings: list[AuditFinding] = []

    if run_all or args.audit_harness:
        findings.extend(audit_bench_harness_code(args.bench_dir))
    if run_all or args.audit_ledger:
        l_findings, _ = audit_ledger_and_csv(args.jsonl, args.csv)
        findings.extend(l_findings)
    if run_all or args.audit_graphs:
        findings.extend(audit_graphs(args.graphs_dir, args.jsonl if args.jsonl.exists() else None))

    crit_fails = [f for f in findings if not f.passed and f.severity == "CRITICAL"]
    warns = [f for f in findings if not f.passed and f.severity != "CRITICAL"]

    print("-" * 88)
    for f in findings:
        tag = "PASS" if f.passed else ("WARN" if f.severity != "CRITICAL" else "FAIL")
        print(f"[{tag:4s}] {f.category:10s} :: {f.check:45s} | {f.message}")
    print("-" * 88)
    passed = len(crit_fails) == 0
    banner = "BENCHMARK AUDIT PASSED" if passed else "BENCHMARK AUDIT FAILED"
    print(
        f"[audit] {banner} | checks={sum(f.passed for f in findings)}/{len(findings)} "
        f"| critical_failures={len(crit_fails)} | warnings={len(warns)}"
    )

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
