#!/usr/bin/env python3
"""Reproducible benchmark runner for Kimina Lean Server optimization steps."""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import json
import math
import random
import statistics
import subprocess
import sys
import threading
import time
import uuid
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from api_adapter import AdapterConfig, KiminaClient, OUTCOME_SERVER_ERROR, OUTCOME_TIMEOUT, OUTCOME_VALID, ProofSnippet, VerificationResult
from ledger import audit_ledger, export_csv, format_markdown_summary, upsert_record
from telemetry import TelemetryMonitor, collect_hardware_snapshot, measure_idle_cpu_pct, scan_lean_processes
from workloads import (
    TIER_A_TEMPLATES, TIER_B_TEMPLATES, TIER_C_MIXED_TEMPLATES,
    generate_cached_pool, generate_timeout_snippet, generate_unique_snippets, generate_validation_corpus,
)

PROFILES: Dict[str, Dict[str, Any]] = {
    "standard": {"warmup_count": 48, "tier_a_count": 96, "tier_b_count": 48, "tier_c_count": 22, "timeout_budget_s": 6.0, "recovery_probes": 4, "sweep_min_reqs": 16, "sweep_max_reqs": 192, "batch_sizes": [1, 4, 16, 32, 48, 96], "batch_repeats": 2, "cached_unique": 12, "cached_total": 240},
    "quick": {"warmup_count": 8, "tier_a_count": 48, "tier_b_count": 24, "tier_c_count": 11, "timeout_budget_s": 5.0, "recovery_probes": 3, "sweep_min_reqs": 8, "sweep_max_reqs": 96, "batch_sizes": [1, 4, 16, 48], "batch_repeats": 1, "cached_unique": 8, "cached_total": 96},
    "smoke": {"warmup_count": 4, "tier_a_count": 16, "tier_b_count": 12, "tier_c_count": 11, "timeout_budget_s": 2.0, "recovery_probes": 2, "sweep_min_reqs": 4, "sweep_max_reqs": 16, "batch_sizes": [1, 4, 8], "batch_repeats": 1, "cached_unique": 5, "cached_total": 30},
}


def percentile(values: Sequence[float], q: float) -> Optional[float]:
    if not values:
        return None
    s = sorted(values)
    k = (len(s) - 1) * (q / 100.0)
    lo, hi = math.floor(k), math.ceil(k)
    return round(s[lo] + (s[hi] - s[lo]) * (k - lo), 3)


def auto_concurrency_levels(vcpus: int, profile_name: str) -> List[int]:
    if profile_name == "smoke":
        return [1, 4, 8]
    for limit, lvls in ((4, [1, 2, 4, 8, 16]), (8, [1, 2, 4, 8, 16, 32]), (16, [1, 4, 8, 16, 32, 64]), (32, [1, 4, 8, 16, 32, 64, 96]), (64, [1, 4, 8, 16, 32, 64, 96, 128])):
        if vcpus <= limit:
            return lvls
    return [1, 4, 8, 16, 32, 48, 64, 96, 128]


def summarize_results(results: Sequence[VerificationResult], wall_s: float, telemetry_summary: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    total, lats = len(results), [r.latency_ms for r in results]
    srv = [r.server_time_ms for r in results if r.server_time_ms is not None]
    matched = sum(1 for r in results if r.matched)
    server_errors = sum(1 for r in results if r.actual_outcome == OUTCOME_SERVER_ERROR)
    outcomes: Dict[str, int] = {}
    mismatches: List[Dict[str, Any]] = []
    for r in results:
        outcomes[r.actual_outcome] = outcomes.get(r.actual_outcome, 0) + 1
        if not r.matched and len(mismatches) < 10:
            mismatches.append({"snippet_id": r.snippet_id, "expected": r.expected_outcome, "actual": r.actual_outcome, "http_status": r.http_status, "detail": (r.error_detail or "")[:240]})
    summary: Dict[str, Any] = {
        "count": total, "wall_s": round(wall_s, 4),
        "throughput_pps": round(matched / wall_s, 4) if wall_s > 0 else 0.0,
        "raw_throughput_pps": round(total / wall_s, 4) if wall_s > 0 else 0.0,
        "p50_ms": percentile(lats, 50), "p95_ms": percentile(lats, 95), "p99_ms": percentile(lats, 99),
        "mean_ms": round(statistics.mean(lats), 3) if lats else None,
        "min_ms": round(min(lats), 3) if lats else None, "max_ms": round(max(lats), 3) if lats else None,
        "server_time_mean_ms": round(statistics.mean(srv), 3) if srv else None,
        "matched": matched, "match_rate": round(matched / total, 5) if total else 1.0,
        "server_errors": server_errors, "error_rate": round(server_errors / total, 5) if total else 0.0,
        "timeouts": sum(1 for r in results if r.actual_outcome == OUTCOME_TIMEOUT),
        "outcomes": outcomes, "sample_mismatches": mismatches,
    }
    if telemetry_summary is not None:
        summary["telemetry"] = telemetry_summary
    return summary


def execute_concurrent_single(
    client: KiminaClient, snippets: Sequence[ProofSnippet], concurrency: int, bypass_cache: bool = True, collect_telemetry: bool = True
) -> Tuple[List[VerificationResult], float, Optional[Dict[str, Any]]]:
    mon = TelemetryMonitor(interval_s=0.30) if collect_telemetry else None
    if mon:
        mon.start()
    t0 = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, concurrency)) as ex:
        results = [f.result() for f in concurrent.futures.as_completed([ex.submit(client.verify_one, s, s.timeout_s, bypass_cache) for s in snippets])]
    return results, time.perf_counter() - t0, (mon.stop() if mon else None)


def execute_batch_sweep(client: KiminaClient, batch_sizes: Sequence[int], repeats: int, run_nonce: str, seed: int) -> List[Dict[str, Any]]:
    combined, rows = TIER_A_TEMPLATES + TIER_B_TEMPLATES[:6], []
    for b_idx, bs in enumerate(batch_sizes):
        total = bs * repeats
        snips = generate_unique_snippets(combined, total, f"{run_nonce}_b{bs}", seed + 500 + b_idx, f"tier_d_batch_{bs}", f"batch{bs}")
        timeout_s = max(45.0, min(180.0, 20.0 + bs * 2.5))
        t0, all_res, batch_lats = time.perf_counter(), [], []
        for r_i in range(repeats):
            b_call = client.verify_batch(snips[r_i * bs : (r_i + 1) * bs], timeout_s=timeout_s, bypass_cache=True)
            batch_lats.append(b_call.wall_latency_ms)
            all_res.extend(b_call.results)
        wall_s = time.perf_counter() - t0
        stat = summarize_results(all_res, wall_s)
        rows.append({
            "batch_size": bs, "batches": repeats, "total_proofs": total, "wall_s": stat["wall_s"],
            "throughput_pps": stat["throughput_pps"], "batch_wall_p50_ms": percentile(batch_lats, 50),
            "batch_wall_max_ms": round(max(batch_lats), 3) if batch_lats else None,
            "per_proof_effective_ms": round((wall_s * 1000.0) / max(1, total), 3),
            "match_rate": stat["match_rate"], "error_rate": stat["error_rate"],
        })
    return rows


def measure_timeout_and_recovery(client: KiminaClient, run_nonce: str, timeout_budget_s: float, recovery_probes: int) -> Dict[str, Any]:
    zombies_before = sum(1 for p in scan_lean_processes() if p.role == "repl" and p.state == "Z")
    t_res = client.verify_one(generate_timeout_snippet(run_nonce, 0, timeout_budget_s), timeout_s=timeout_budget_s, bypass_cache=True)
    probe_snips = generate_unique_snippets(TIER_A_TEMPLATES[:4], recovery_probes, f"{run_nonce}_rec", 777, "recovery_probe", "rec")
    t0, probes, first_valid_s = time.perf_counter(), [], None
    for ps in probe_snips:
        pr = client.verify_one(ps, timeout_s=30.0, bypass_cache=True)
        probes.append(pr)
        if first_valid_s is None and pr.actual_outcome == OUTCOME_VALID:
            first_valid_s = time.perf_counter() - t0
    time.sleep(0.5)
    return {
        "timeout_budget_s": timeout_budget_s, "timeout_actual_outcome": t_res.actual_outcome,
        "timeout_matched": t_res.actual_outcome == OUTCOME_TIMEOUT, "timeout_latency_ms": round(t_res.latency_ms, 2),
        "timeout_detail": (t_res.error_detail or "")[:200],
        "worker_recovery_s": round(first_valid_s, 4) if first_valid_s is not None else None,
        "recovery_probes_passed": sum(1 for r in probes if r.actual_outcome == OUTCOME_VALID),
        "recovery_probes_total": len(probes), "recovery_probe_latencies_ms": [round(r.latency_ms, 2) for r in probes],
        "zombies_before": zombies_before, "zombies_after": sum(1 for p in scan_lean_processes() if p.role == "repl" and p.state == "Z"),
    }


def measure_cold_start(client: KiminaClient, restart_cmd: str, run_nonce: str, max_wait_s: float = 180.0) -> Dict[str, Any]:
    t0 = time.perf_counter()
    proc = subprocess.run(restart_cmd, shell=True, capture_output=True, text=True, timeout=60)
    if proc.returncode != 0:
        return {"cold_start_s": None, "health_ready_s": None, "error": f"restart_cmd exited {proc.returncode}: {proc.stderr[:300]}"}
    health_s: Optional[float] = None
    while time.perf_counter() < t0 + max_wait_s:
        if client.check_health(timeout_s=2.0)[0]:
            health_s = time.perf_counter() - t0
            break
        time.sleep(0.25)
    if health_s is None:
        return {"cold_start_s": None, "health_ready_s": None, "error": f"Server did not become healthy within {max_wait_s}s"}
    res = client.verify_one(generate_unique_snippets(TIER_A_TEMPLATES[:1], 1, f"{run_nonce}_cold", 1, "cold_start", "cold")[0], timeout_s=max_wait_s, bypass_cache=True)
    return {"cold_start_s": round(time.perf_counter() - t0, 4) if res.actual_outcome == OUTCOME_VALID else None, "health_ready_s": round(health_s, 4), "first_proof_outcome": res.actual_outcome, "first_proof_ms": round(res.latency_ms, 2)}


def run_corpus_validation(client: KiminaClient, run_nonce: str) -> int:
    print(f"[validate] Detected API schema: {json.dumps(client.detect_schema())}")
    snips, passed = generate_validation_corpus(run_nonce), 0
    for s in snips:
        res = client.verify_one(s, timeout_s=s.timeout_s, bypass_cache=True)
        passed += int(res.matched)
        extra = f" | detail={res.error_detail[:120]}" if (not res.matched and res.error_detail) else ""
        print(f"  [{'OK  ' if res.matched else 'FAIL'}] {s.tier:13s} {s.template_name:28s} expected={s.expected_outcome:7s} actual={res.actual_outcome:12s} lat={res.latency_ms:7.1f}ms{extra}")
    print(f"[validate] Summary: {passed}/{len(snips)} templates matched expected outcomes ({len(snips) - passed} failed).")
    return 0 if passed == len(snips) else 2


class _InMemoryMockPool:
    """In-memory mock Kimina v2 transport for `--dry-run-mock` without TCP binding."""

    def __init__(self, base_delay_ms: float = 10.0, enable_cache: bool = True) -> None:
        self.base_delay_ms, self.enable_cache = base_delay_ms, enable_cache
        self._cache: Dict[str, Dict[str, Any]] = {}
        self._lock = threading.Lock()

    def request_json(self, method: str, path: str, payload: Optional[Dict[str, Any]], headers: Dict[str, str], timeout_s: float) -> Tuple[int, Dict[str, str], Any, float, Optional[str]]:
        t0 = time.perf_counter()
        if method == "GET":
            if path in ("/health", "/api/health"):
                return 200, {}, {"status": "ok", "mock": True}, (time.perf_counter() - t0) * 1000.0, None
            if path == "/openapi.json":
                props = {k: {"type": t} for k, t in (("snippets", "array"), ("timeout", "integer"), ("reuse", "boolean"), ("bypass_cache", "boolean"))}
                return 200, {}, {"openapi": "3.1.0", "paths": {"/api/check": {"post": {"requestBody": {"content": {"application/json": {"schema": {"properties": props}}}}}}}}, (time.perf_counter() - t0) * 1000.0, None
            return 404, {}, {"detail": "not found"}, (time.perf_counter() - t0) * 1000.0, None

        req = json.loads(json.dumps(payload or {}))
        bypass = {k.lower(): v for k, v in headers.items()}.get("x-bypass-cache") == "1" or bool(req.get("bypass_cache"))
        req_to = float(req.get("timeout", 30.0))
        snips = req.get("snippets") or [{"id": c["custom_id"], "code": c["proof"]} for c in req.get("codes", [])]
        out, hit_any = [], False
        for sn in snips:
            sid, code = str(sn["id"]), str(sn["code"])
            if self.enable_cache and not bypass:
                with self._lock:
                    cached = self._cache.get(code)
                if cached is not None:
                    hit_any = True
                    time.sleep(0.001)
                    out.append({**cached, "id": sid, "time": 0.001})
                    continue
            st0 = time.perf_counter()
            if "_spin" in code and "#eval" in code:
                time.sleep(min(0.18, req_to * 0.08))
                item: Dict[str, Any] = {"id": sid, "response": None, "error": f"Timeout after {req_to}s"}
            elif "intentional_syntax_error_token" in code:
                time.sleep(self.base_delay_ms / 1000.0)
                item = {"id": sid, "response": {"messages": [{"severity": "error", "data": "unexpected token '==='"}]}}
            elif (": n = n +" in code) or ("(x +" in code and "* y) ^ 2 = x ^ 2 +" in code and "2 *" not in code):
                time.sleep(self.base_delay_ms / 1000.0)
                item = {"id": sid, "response": {"messages": [{"severity": "error", "data": "type mismatch / ring failed"}]}}
            elif "sorry" in code:
                time.sleep(self.base_delay_ms / 1000.0)
                item = {"id": sid, "response": {"messages": [{"severity": "warning", "data": "declaration uses 'sorry'"}], "sorries": [{"goal": "True"}]}}
            else:
                time.sleep((self.base_delay_ms * (2.0 if len(code) > 220 else 1.0) * random.uniform(0.85, 1.25)) / 1000.0)
                item = {"id": sid, "response": {"env": 1, "messages": []}}
            item["time"] = time.perf_counter() - st0
            if self.enable_cache and not bypass and item.get("error") is None:
                with self._lock:
                    self._cache[code] = item
            out.append(item)
        return 200, {"x-cache": "HIT" if hit_any else "MISS"}, json.loads(json.dumps({"results": out})), (time.perf_counter() - t0) * 1000.0, None


_MEAN_KEYS = ("cpu_mean_pct", "cpu_sys_mean_pct", "cpu_iowait_mean_pct", "host_ram_used_mean_gb", "repl_workers_mean", "stack_rss_mean_gb", "stack_pss_mean_gb", "per_worker_rss_mb_mean", "per_worker_pss_mb_mean")
_MAX_KEYS = ("cpu_peak_pct", "host_ram_total_gb", "host_ram_used_peak_gb", "host_swap_peak_gb", "stack_rss_peak_gb", "stack_pss_peak_gb", "per_worker_rss_mb_peak", "per_worker_pss_mb_peak")
_INT_KEYS = ("repl_workers_peak", "zombie_repl_peak", "server_procs_peak", "est_worker_capacity_80pct_ram", "ksm_pages_sharing_peak")


def aggregate_telemetry(telem_list: Sequence[Optional[Dict[str, Any]]]) -> Dict[str, Any]:
    valid = [t for t in telem_list if t and t.get("sample_count", 0) > 0]
    if not valid:
        return {}
    nums = lambda k: [t[k] for t in valid if isinstance(t.get(k), (int, float))]
    return {
        **{k: round(statistics.mean(v), 3) if (v := nums(k)) else None for k in _MEAN_KEYS},
        **{k: round(max(v), 3) if (v := nums(k)) else None for k in _MAX_KEYS},
        **{k: max(int(x) for x in v) if (v := nums(k)) else None for k in _INT_KEYS},
    }


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Kimina Lean Server rigorous benchmark harness")
    for flag, kw in (
        ("--url", {"default": "http://127.0.0.1:8000"}),
        ("--api-mode", {"default": "auto", "choices": ["auto", "kimina_v2", "kimina_v1"]}),
        ("--endpoint", {"default": "auto"}),
        ("--auth-token", {"default": None}),
        ("--no-reuse", {"action": "store_true"}),
        ("--step-id", {"default": "step00_baseline"}),
        ("--label", {"default": "Step 0: Baseline Kimina"}),
        ("--category", {"default": "baseline", "choices": ["baseline", "runtime", "os", "server", "caching", "combined"]}),
        ("--git-sha-or-config", {"default": "default"}),
        ("--notes", {"default": ""}),
        ("--profile", {"default": "standard", "choices": list(PROFILES)}),
        ("--seed", {"type": int, "default": 42}),
        ("--concurrency", {"type": int, "default": 0}),
        ("--concurrencies", {"default": ""}),
        ("--batch-sizes", {"default": ""}),
        ("--include-cached", {"action": "store_true"}),
        ("--skip-sweep", {"action": "store_true"}),
        ("--skip-timeout-test", {"action": "store_true"}),
        ("--cold-start-s", {"type": float, "default": None}),
        ("--restart-cmd", {"default": None}),
        ("--validate-corpus", {"action": "store_true"}),
        ("--dry-run-mock", {"action": "store_true"}),
        ("--output-jsonl", {"default": str(SCRIPT_DIR / "results.jsonl")}),
        ("--output-csv", {"default": str(SCRIPT_DIR / "results.csv")}),
        ("--save-run-detail", {"action": "store_true"}),
        ("--replace-step", {"action": "store_true"}),
        ("--no-ledger-write", {"action": "store_true"}),
    ):
        p.add_argument(flag, **kw)
    return p.parse_args()


def main() -> int:
    args = parse_args()
    client = KiminaClient(AdapterConfig(args.url, args.api_mode, args.endpoint, args.auth_token, reuse=not args.no_reuse))
    if args.dry_run_mock:
        client.pool = _InMemoryMockPool(10.0, True)  # type: ignore[assignment]
        print("[bench] Using in-memory mock Kimina v2 transport (--dry-run-mock)")
    run_nonce = uuid.uuid4().hex[:8]
    if args.validate_corpus:
        return run_corpus_validation(client, run_nonce)

    hw = collect_hardware_snapshot()
    vcpus, phys = int(hw.get("vcpus") or 4), int(hw.get("physical_cores") or 2)
    prof = PROFILES[args.profile]
    steady_conc = args.concurrency if args.concurrency > 0 else min(max(8, phys), 64)
    if args.profile == "smoke" and args.concurrency == 0:
        steady_conc = min(8, steady_conc)
    sweep_levels = [int(x) for x in args.concurrencies.split(",") if x.strip()] if args.concurrencies else auto_concurrency_levels(vcpus, args.profile)
    batch_sizes = [int(x) for x in args.batch_sizes.split(",") if x.strip()] if args.batch_sizes else list(prof["batch_sizes"])

    print(f"[bench] Step={args.step_id} ({args.label}) | profile={args.profile} | nonce={run_nonce}")
    print(f"[bench] Host={hw['hostname']} vCPUs={vcpus} (phys={hw['physical_cores']}) RAM={hw['ram_total_gb']}GB | steady_conc={steady_conc}")

    warnings: List[str] = []
    if (idle_busy := measure_idle_cpu_pct(0.4)) is not None and idle_busy > 15.0:
        warnings.append(f"Pre-flight host CPU busy={idle_busy:.1f}% (>15% threshold; background noise possible)")
        print(f"[bench] WARNING: {warnings[-1]}")
    cold_info = measure_cold_start(client, args.restart_cmd, run_nonce) if args.restart_cmd else {"cold_start_s": args.cold_start_s}
    healthy, h_st, h_data, h_ms, h_err = client.check_health()
    if not healthy:
        warnings.append(f"Health probe warning: {h_err}")
    print(f"[bench] {'Health OK (HTTP ' + str(h_st) + f', {h_ms:.1f}ms): {h_data}' if healthy else 'WARNING: Health check failed (' + str(h_err) + ')'}")
    schema_info = client.detect_schema()
    print(f"[bench] API Schema: {json.dumps(schema_info)}")

    w_snips = generate_unique_snippets(TIER_A_TEMPLATES, prof["warmup_count"], f"{run_nonce}_warm", args.seed + 1, "warmup", "warm")
    warm_sum = summarize_results(*execute_concurrent_single(client, w_snips, min(steady_conc, len(w_snips)), True, False)[:2])
    print(f"[bench] Warmup ({len(w_snips)} proofs): {warm_sum['wall_s']:.2f}s | match={warm_sum['match_rate']*100:.1f}% | p50={warm_sum['p50_ms']}ms")

    tier_runs: Dict[str, Tuple[List[VerificationResult], float, Dict[str, Any]]] = {}
    phase_telems: List[Optional[Dict[str, Any]]] = []
    for key, label, tmpls, cnt, soff, pfx, conc in (
        ("tier_a_fast", "Tier A Fast ", TIER_A_TEMPLATES, prof["tier_a_count"], 10, "ta", steady_conc),
        ("tier_b_heavy", "Tier B Heavy", TIER_B_TEMPLATES, prof["tier_b_count"], 20, "tb", steady_conc),
        ("tier_c_mixed", "Tier C Mixed", TIER_C_MIXED_TEMPLATES, prof["tier_c_count"], 30, "tc", min(steady_conc, 16)),
    ):
        res, wall, tel = execute_concurrent_single(client, generate_unique_snippets(tmpls, cnt, f"{run_nonce}_{pfx}", args.seed + soff, id_prefix=pfx), conc)
        s = summarize_results(res, wall, tel)
        tier_runs[key] = (res, wall, s)
        phase_telems.append(tel)
        print(f"[bench] {label} ({len(res):3d} proofs @ c={conc}): {s['throughput_pps']:6.2f} p/s | p50={s['p50_ms']}ms p95={s['p95_ms']}ms p99={s['p99_ms']}ms | match={s['match_rate']*100:.1f}%")

    timeout_rec = {} if args.skip_timeout_test else measure_timeout_and_recovery(client, run_nonce, prof["timeout_budget_s"], prof["recovery_probes"])
    if timeout_rec:
        print(f"[bench] Timeout/Recovery: outcome={timeout_rec['timeout_actual_outcome']} ({timeout_rec['timeout_latency_ms']}ms) | recovery={timeout_rec['worker_recovery_s']}s | probes={timeout_rec['recovery_probes_passed']}/{timeout_rec['recovery_probes_total']} | zombies={timeout_rec['zombies_after']}")
        if timeout_rec["zombies_after"] > timeout_rec["zombies_before"]:
            warnings.append(f"Zombie REPL count increased: {timeout_rec['zombies_before']} -> {timeout_rec['zombies_after']}")

    concurrency_sweep, batch_sweep = [], []
    if not args.skip_sweep:
        sweep_tmpls = TIER_A_TEMPLATES + TIER_B_TEMPLATES[:4]
        for s_idx, c_lvl in enumerate(sweep_levels):
            req_cnt = min(prof["sweep_max_reqs"], max(prof["sweep_min_reqs"], c_lvl * 2))
            s_res, s_wall, s_tel = execute_concurrent_single(client, generate_unique_snippets(sweep_tmpls, req_cnt, f"{run_nonce}_c{c_lvl}", args.seed + 100 + s_idx, f"tier_d_c{c_lvl}", f"c{c_lvl}"), c_lvl)
            s_sum = summarize_results(s_res, s_wall, s_tel)
            phase_telems.append(s_tel)
            concurrency_sweep.append({
                "concurrency": c_lvl, "count": req_cnt,
                **{k: s_sum[k] for k in ("wall_s", "throughput_pps", "p50_ms", "p95_ms", "p99_ms", "mean_ms", "match_rate", "error_rate")},
                **{k: (s_tel or {}).get(k) for k in ("cpu_mean_pct", "stack_pss_peak_gb", "repl_workers_peak")},
            })
            print(f"[bench] Tier D Sweep c={c_lvl:3d} ({req_cnt:3d} proofs): {s_sum['throughput_pps']:6.2f} p/s | p50={s_sum['p50_ms']}ms p95={s_sum['p95_ms']}ms | err={s_sum['error_rate']*100:.1f}%")
        batch_sweep = execute_batch_sweep(client, batch_sizes, prof["batch_repeats"], run_nonce, args.seed)
        for b in batch_sweep:
            print(f"[bench] Tier D Batch bs={b['batch_size']:2d} ({b['total_proofs']:3d} proofs): {b['throughput_pps']:6.2f} p/s | batch_p50={b['batch_wall_p50_ms']}ms | match={b['match_rate']*100:.1f}%")

    tier_cached_sum: Optional[Dict[str, Any]] = None
    if args.include_cached:
        c_snips = generate_cached_pool(prof["cached_unique"], prof["cached_total"], run_nonce, args.seed + 999)
        execute_concurrent_single(client, c_snips[: prof["cached_unique"]], min(steady_conc, prof["cached_unique"]), False, False)
        c_res, c_wall, c_tel = execute_concurrent_single(client, c_snips, steady_conc, False, True)
        tier_cached_sum = summarize_results(c_res, c_wall, c_tel)
        print(f"[bench] Cached/Deduped ({len(c_res)} proofs, pool={prof['cached_unique']}): {tier_cached_sum['throughput_pps']:7.2f} p/s | p50={tier_cached_sum['p50_ms']}ms p95={tier_cached_sum['p95_ms']}ms | match={tier_cached_sum['match_rate']*100:.1f}%")

    (ta_res, ta_wall, ta_sum), (tb_res, tb_wall, tb_sum), (tc_res, _, tc_sum) = tier_runs["tier_a_fast"], tier_runs["tier_b_heavy"], tier_runs["tier_c_mixed"]
    core_res, core_wall = ta_res + tb_res, ta_wall + tb_wall
    core_lats = [r.latency_ms for r in core_res]
    core_matched = sum(1 for r in core_res if r.matched)
    core_err = sum(1 for r in core_res if r.actual_outcome == OUTCOME_SERVER_ERROR)
    all_classified = core_res + tc_res
    total_matched = sum(1 for r in all_classified if r.matched)
    for bad, msg in ((ta_sum["match_rate"] < 0.99, f"Tier A pass rate={ta_sum['match_rate']:.4f}"), (tb_sum["match_rate"] < 0.99, f"Tier B pass rate={tb_sum['match_rate']:.4f}"), (tc_sum["match_rate"] < 0.95, f"Tier C accuracy={tc_sum['match_rate']:.4f}"), (core_err > 0, f"Uncached server_errors={core_err}/{len(core_res)}")):
        if bad:
            warnings.append(msg)
    integrity_ok = ta_sum["match_rate"] >= 0.99 and tb_sum["match_rate"] >= 0.99 and tc_sum["match_rate"] >= 0.95 and core_err == 0

    record: Dict[str, Any] = {
        "schema_version": 1, "step_id": args.step_id, "label": args.label, "category": args.category,
        "git_sha_or_config": args.git_sha_or_config, "notes": args.notes,
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "run_nonce": run_nonce, "profile": args.profile, "seed": args.seed, "steady_concurrency": steady_conc,
        "api_schema": schema_info, "hardware": hw, "preflight_cpu_busy_pct": idle_busy,
        "summary": {
            "uncached_throughput_pps": round(core_matched / core_wall, 4) if core_wall > 0 else 0.0,
            "uncached_p50_ms": percentile(core_lats, 50), "uncached_p95_ms": percentile(core_lats, 95), "uncached_p99_ms": percentile(core_lats, 99),
            "uncached_mean_ms": round(statistics.mean(core_lats), 3) if core_lats else None,
            "uncached_error_rate": round(core_err / max(1, len(core_res)), 5),
            "uncached_core_proofs": len(core_res), "uncached_core_matched": core_matched, "uncached_core_wall_s": round(core_wall, 4),
        },
        "tiers": {"warmup": warm_sum, "tier_a_fast": ta_sum, "tier_b_heavy": tb_sum, "tier_c_mixed": tc_sum, **({"tier_cached": tier_cached_sum} if tier_cached_sum is not None else {})},
        "concurrency_sweep": concurrency_sweep, "batch_sweep": batch_sweep,
        "lifecycle": {"cold_start_s": cold_info.get("cold_start_s"), "health_ready_s": cold_info.get("health_ready_s"), "worker_recovery_s": timeout_rec.get("worker_recovery_s"), "timeout_probe": timeout_rec},
        "telemetry": aggregate_telemetry(phase_telems),
        "integrity": {"integrity_ok": integrity_ok, "classification_accuracy": round(total_matched / max(1, len(all_classified)), 5), "total_checked": len(all_classified), "total_matched": total_matched, "cache_bypassed_for_uncached": True, "unique_theorem_nonces": True, "warnings": warnings},
    }

    if args.save_run_detail:
        runs_dir = Path(args.output_jsonl).resolve().parent / "runs"
        runs_dir.mkdir(parents=True, exist_ok=True)
        raw_detail = {
            k: [{"id": r.snippet_id, "expected": r.expected_outcome, "actual": r.actual_outcome, "matched": r.matched, "latency_ms": round(r.latency_ms, 3), "server_time_ms": round(r.server_time_ms, 3) if r.server_time_ms is not None else None, "http_status": r.http_status, "error_detail": r.error_detail} for r in tier_runs[k][0]]
            for k in ("tier_a_fast", "tier_b_heavy", "tier_c_mixed")
        }
        detail_path = runs_dir / f"{args.step_id}.json"
        detail_path.write_text(json.dumps({"record": record, "per_request": raw_detail}, indent=2), encoding="utf-8")
        print(f"[bench] Saved raw per-request detail -> {detail_path}")

    if not args.no_ledger_write:
        records = upsert_record(Path(args.output_jsonl), record, replace_same_step_id=args.replace_step)
        export_csv(records, Path(args.output_csv))
        ok_audit, issues = audit_ledger(records)
        print(f"[bench] Recorded step to {args.output_jsonl} and regenerated {args.output_csv}")
        if not ok_audit:
            print(f"[bench] LEDGER AUDIT WARNINGS: {issues}")
        print("\n" + format_markdown_summary(records))
    else:
        print(json.dumps(record, indent=2))
    return 0 if integrity_ok else 1


if __name__ == "__main__":
    sys.exit(main())
