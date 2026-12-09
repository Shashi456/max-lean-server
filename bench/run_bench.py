#!/usr/bin/env python3
"""
Rigorous, reproducible benchmark runner for Kimina Lean Server optimization.

Intended to be executed directly on the target Linux VM over http://127.0.0.1:<port>
to eliminate WAN/SSH network jitter, while capturing live /proc CPU, RAM, and
per-worker RSS/PSS telemetry alongside proof verification throughput and latency.

Usage examples:
  # Validate all Mathlib proof templates against the live server before Step 0:
  python3 run_bench.py --url http://127.0.0.1:8000 --validate-corpus

  # Run full apples-to-apples benchmark for an optimization step:
  python3 run_bench.py \\
    --url http://127.0.0.1:8000 \\
    --step-id step00_baseline \\
    --label "Step 0: Baseline Kimina" \\
    --category baseline \\
    --git-sha-or-config "kimina-main@abc1234 default" \\
    --profile standard

  # Local end-to-end dry run using an in-process mock Kimina HTTP server:
  python3 run_bench.py --dry-run-mock --step-id dryrun_0 --label "Mock Dry Run" --profile smoke
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import json
import math
import os
import random
import statistics
import subprocess
import sys
import threading
import time
import uuid
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

# Allow running directly as `python3 bench/run_bench.py`
SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from api_adapter import (
    AdapterConfig,
    BatchCallResult,
    KiminaClient,
    OUTCOME_INVALID,
    OUTCOME_SERVER_ERROR,
    OUTCOME_SORRY,
    OUTCOME_TIMEOUT,
    OUTCOME_VALID,
    ProofSnippet,
    VerificationResult,
)
from ledger import audit_ledger, export_csv, format_markdown_summary, upsert_record
from telemetry import (
    TelemetryMonitor,
    collect_hardware_snapshot,
    measure_idle_cpu_pct,
    scan_lean_processes,
)
from workloads import (
    TIER_A_TEMPLATES,
    TIER_B_TEMPLATES,
    TIER_C_MIXED_TEMPLATES,
    generate_cached_pool,
    generate_timeout_snippet,
    generate_unique_snippets,
    generate_validation_corpus,
)


PROFILES: Dict[str, Dict[str, Any]] = {
    "standard": {
        "warmup_count": 48,
        "tier_a_count": 96,
        "tier_b_count": 48,
        "tier_c_count": 22,
        "timeout_budget_s": 6.0,
        "recovery_probes": 4,
        "sweep_min_reqs": 16,
        "sweep_max_reqs": 192,
        "batch_sizes": [1, 4, 16, 32, 48, 96],
        "batch_repeats": 2,
        "cached_unique": 12,
        "cached_total": 240,
    },
    "quick": {
        "warmup_count": 8,
        "tier_a_count": 48,
        "tier_b_count": 24,
        "tier_c_count": 11,
        "timeout_budget_s": 5.0,
        "recovery_probes": 3,
        "sweep_min_reqs": 8,
        "sweep_max_reqs": 96,
        "batch_sizes": [1, 4, 16, 48],
        "batch_repeats": 1,
        "cached_unique": 8,
        "cached_total": 96,
    },
    "smoke": {
        "warmup_count": 4,
        "tier_a_count": 16,
        "tier_b_count": 12,
        "tier_c_count": 11,
        "timeout_budget_s": 2.0,
        "recovery_probes": 2,
        "sweep_min_reqs": 4,
        "sweep_max_reqs": 16,
        "batch_sizes": [1, 4, 8],
        "batch_repeats": 1,
        "cached_unique": 5,
        "cached_total": 30,
    },
}


def percentile(values: Sequence[float], q: float) -> Optional[float]:
    if not values:
        return None
    s = sorted(values)
    if len(s) == 1:
        return round(s[0], 3)
    k = (len(s) - 1) * (q / 100.0)
    lo = math.floor(k)
    hi = math.ceil(k)
    if lo == hi:
        return round(s[int(k)], 3)
    frac = k - lo
    return round(s[lo] + (s[hi] - s[lo]) * frac, 3)


def auto_concurrency_levels(vcpus: int, profile_name: str) -> List[int]:
    """Choose sensible concurrency sweep levels scaled to VM vCPUs (and physical core count)."""
    if profile_name == "smoke":
        return [1, 4, 8]
    if vcpus <= 4:
        return [1, 2, 4, 8, 16]
    if vcpus <= 8:
        return [1, 2, 4, 8, 16, 32]
    if vcpus <= 16:
        return [1, 4, 8, 16, 32, 64]
    if vcpus <= 32:
        return [1, 4, 8, 16, 32, 64, 96]
    if vcpus <= 64:
        return [1, 4, 8, 16, 32, 64, 96, 128]
    return [1, 4, 8, 16, 32, 48, 64, 96, 128]


def summarize_results(
    results: Sequence[VerificationResult],
    wall_s: float,
    telemetry_summary: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    total = len(results)
    latencies = [r.latency_ms for r in results]
    srv_times = [r.server_time_ms for r in results if r.server_time_ms is not None]
    matched = sum(1 for r in results if r.matched)
    server_errors = sum(1 for r in results if r.actual_outcome == OUTCOME_SERVER_ERROR)
    timeouts = sum(1 for r in results if r.actual_outcome == OUTCOME_TIMEOUT)

    outcomes: Dict[str, int] = {}
    mismatches: List[Dict[str, Any]] = []
    for r in results:
        outcomes[r.actual_outcome] = outcomes.get(r.actual_outcome, 0) + 1
        if not r.matched and len(mismatches) < 10:
            mismatches.append(
                {
                    "snippet_id": r.snippet_id,
                    "expected": r.expected_outcome,
                    "actual": r.actual_outcome,
                    "http_status": r.http_status,
                    "detail": (r.error_detail or "")[:240],
                }
            )

    # Throughput counts ONLY verified ground-truth-matched proofs per second (`matched / wall_s`)
    # so a broken fast-failing server can never record inflated throughput; `raw_throughput_pps`
    # is preserved separately for diagnostics.
    pps = round(matched / wall_s, 4) if wall_s > 0 else 0.0
    raw_pps = round(total / wall_s, 4) if wall_s > 0 else 0.0

    summary: Dict[str, Any] = {
        "count": total,
        "wall_s": round(wall_s, 4),
        "throughput_pps": pps,
        "raw_throughput_pps": raw_pps,
        "p50_ms": percentile(latencies, 50),
        "p95_ms": percentile(latencies, 95),
        "p99_ms": percentile(latencies, 99),
        "mean_ms": round(statistics.mean(latencies), 3) if latencies else None,
        "min_ms": round(min(latencies), 3) if latencies else None,
        "max_ms": round(max(latencies), 3) if latencies else None,
        "server_time_mean_ms": round(statistics.mean(srv_times), 3) if srv_times else None,
        "matched": matched,
        "match_rate": round(matched / total, 5) if total else 1.0,
        "server_errors": server_errors,
        "error_rate": round(server_errors / total, 5) if total else 0.0,
        "timeouts": timeouts,
        "outcomes": outcomes,
        "sample_mismatches": mismatches,
    }
    if telemetry_summary is not None:
        summary["telemetry"] = telemetry_summary
    return summary


def execute_concurrent_single(
    client: KiminaClient,
    snippets: Sequence[ProofSnippet],
    concurrency: int,
    bypass_cache: bool = True,
    collect_telemetry: bool = True,
) -> Tuple[List[VerificationResult], float, Optional[Dict[str, Any]]]:
    """Run single-snippet HTTP requests concurrently using a ThreadPoolExecutor."""
    mon = TelemetryMonitor(interval_s=0.30) if collect_telemetry else None
    if mon:
        mon.start()
    t0 = time.perf_counter()
    results: List[VerificationResult] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, concurrency)) as ex:
        futs = [ex.submit(client.verify_one, s, s.timeout_s, bypass_cache) for s in snippets]
        for fut in concurrent.futures.as_completed(futs):
            results.append(fut.result())
    wall_s = time.perf_counter() - t0
    telem = mon.stop() if mon else None
    return results, wall_s, telem


def execute_batch_sweep(
    client: KiminaClient,
    batch_sizes: Sequence[int],
    repeats: int,
    run_nonce: str,
    seed: int,
) -> List[Dict[str, Any]]:
    """Measure batch API throughput across varying batch sizes (fresh uncached proofs)."""
    combined_templates = TIER_A_TEMPLATES + TIER_B_TEMPLATES[:6]
    rows: List[Dict[str, Any]] = []
    for b_idx, bs in enumerate(batch_sizes):
        total_snips = bs * repeats
        snips = generate_unique_snippets(
            combined_templates,
            count=total_snips,
            run_nonce=f"{run_nonce}_b{bs}",
            seed=seed + 500 + b_idx,
            tier_override=f"tier_d_batch_{bs}",
            id_prefix=f"batch{bs}",
        )
        batch_timeout = max(45.0, min(180.0, 20.0 + bs * 2.5))
        t0 = time.perf_counter()
        all_res: List[VerificationResult] = []
        batch_latencies_ms: List[float] = []
        for r_i in range(repeats):
            chunk = snips[r_i * bs : (r_i + 1) * bs]
            b_call: BatchCallResult = client.verify_batch(chunk, timeout_s=batch_timeout, bypass_cache=True)
            batch_latencies_ms.append(b_call.wall_latency_ms)
            all_res.extend(b_call.results)
        wall_s = time.perf_counter() - t0
        stat = summarize_results(all_res, wall_s)
        rows.append(
            {
                "batch_size": bs,
                "batches": repeats,
                "total_proofs": total_snips,
                "wall_s": stat["wall_s"],
                "throughput_pps": stat["throughput_pps"],
                "batch_wall_p50_ms": percentile(batch_latencies_ms, 50),
                "batch_wall_max_ms": round(max(batch_latencies_ms), 3) if batch_latencies_ms else None,
                "per_proof_effective_ms": round((wall_s * 1000.0) / max(1, total_snips), 3),
                "match_rate": stat["match_rate"],
                "error_rate": stat["error_rate"],
            }
        )
    return rows


def measure_timeout_and_recovery(
    client: KiminaClient,
    run_nonce: str,
    timeout_budget_s: float,
    recovery_probes: int,
) -> Dict[str, Any]:
    """
    Send a controlled infinite-loop proof with a tight timeout, then immediately
    probe fast valid proofs to measure worker recovery latency and check for zombie REPLs.
    """
    procs_before = scan_lean_processes()
    zombies_before = sum(1 for p in procs_before if p.role == "repl" and p.state == "Z")

    timeout_snip = generate_timeout_snippet(run_nonce, idx=0, timeout_s=timeout_budget_s)
    t_res = client.verify_one(timeout_snip, timeout_s=timeout_budget_s, bypass_cache=True)

    # Immediately fire recovery probes sequentially to measure time until healthy fast execution
    probe_snips = generate_unique_snippets(
        TIER_A_TEMPLATES[:4],
        count=recovery_probes,
        run_nonce=f"{run_nonce}_rec",
        seed=777,
        tier_override="recovery_probe",
        id_prefix="rec",
    )
    t_rec0 = time.perf_counter()
    probe_results: List[VerificationResult] = []
    first_valid_s: Optional[float] = None
    for ps in probe_snips:
        pr = client.verify_one(ps, timeout_s=30.0, bypass_cache=True)
        probe_results.append(pr)
        if first_valid_s is None and pr.actual_outcome == OUTCOME_VALID:
            first_valid_s = time.perf_counter() - t_rec0

    # Brief pause to let OS reap killed child before checking for leaked zombies
    time.sleep(0.5)
    procs_after = scan_lean_processes()
    zombies_after = sum(1 for p in procs_after if p.role == "repl" and p.state == "Z")

    return {
        "timeout_budget_s": timeout_budget_s,
        "timeout_actual_outcome": t_res.actual_outcome,
        "timeout_matched": (t_res.actual_outcome == OUTCOME_TIMEOUT),
        "timeout_latency_ms": round(t_res.latency_ms, 2),
        "timeout_detail": (t_res.error_detail or "")[:200],
        "worker_recovery_s": round(first_valid_s, 4) if first_valid_s is not None else None,
        "recovery_probes_passed": sum(1 for r in probe_results if r.actual_outcome == OUTCOME_VALID),
        "recovery_probes_total": len(probe_results),
        "recovery_probe_latencies_ms": [round(r.latency_ms, 2) for r in probe_results],
        "zombies_before": zombies_before,
        "zombies_after": zombies_after,
    }


def measure_cold_start(
    client: KiminaClient,
    restart_cmd: str,
    run_nonce: str,
    max_wait_s: float = 180.0,
) -> Dict[str, Any]:
    """Restart the server via `restart_cmd` and measure time-to-health and time-to-first-proof."""
    t0 = time.perf_counter()
    proc = subprocess.run(restart_cmd, shell=True, capture_output=True, text=True, timeout=60)
    if proc.returncode != 0:
        return {
            "cold_start_s": None,
            "health_ready_s": None,
            "error": f"restart_cmd exited {proc.returncode}: {proc.stderr[:300]}",
        }

    health_ready_s: Optional[float] = None
    deadline = t0 + max_wait_s
    while time.perf_counter() < deadline:
        ok, _, _, _, _ = client.check_health(timeout_s=2.0)
        if ok:
            health_ready_s = time.perf_counter() - t0
            break
        time.sleep(0.25)

    if health_ready_s is None:
        return {
            "cold_start_s": None,
            "health_ready_s": None,
            "error": f"Server did not become healthy within {max_wait_s}s",
        }

    first_snip = generate_unique_snippets(
        TIER_A_TEMPLATES[:1],
        count=1,
        run_nonce=f"{run_nonce}_cold",
        seed=1,
        tier_override="cold_start",
        id_prefix="cold",
    )[0]
    res = client.verify_one(first_snip, timeout_s=max_wait_s, bypass_cache=True)
    ttfp_s = time.perf_counter() - t0
    return {
        "cold_start_s": round(ttfp_s, 4) if res.actual_outcome == OUTCOME_VALID else None,
        "health_ready_s": round(health_ready_s, 4),
        "first_proof_outcome": res.actual_outcome,
        "first_proof_ms": round(res.latency_ms, 2),
    }


def run_corpus_validation(client: KiminaClient, run_nonce: str) -> int:
    """Validate every template in workloads.py once against the server."""
    schema_info = client.detect_schema()
    print(f"[validate] Detected API schema: {json.dumps(schema_info)}")
    snips = generate_validation_corpus(run_nonce)
    passed = 0
    failed = 0
    for s in snips:
        res = client.verify_one(s, timeout_s=s.timeout_s, bypass_cache=True)
        status_tag = "OK  " if res.matched else "FAIL"
        if res.matched:
            passed += 1
        else:
            failed += 1
        extra = f" | detail={res.error_detail[:120]}" if (not res.matched and res.error_detail) else ""
        print(
            f"  [{status_tag}] {s.tier:13s} {s.template_name:28s} "
            f"expected={s.expected_outcome:7s} actual={res.actual_outcome:12s} "
            f"lat={res.latency_ms:7.1f}ms{extra}"
        )
    print(f"[validate] Summary: {passed}/{len(snips)} templates matched expected outcomes ({failed} failed).")
    return 0 if failed == 0 else 2


# ---------------------------------------------------------------------------
# Lightweight in-process mock Kimina server for `--dry-run-mock` testing
# ---------------------------------------------------------------------------

class _InMemoryMockPool:
    """
    In-memory HTTP-equivalent transport implementing the exact same JSON
    request/response contract as `_ThreadLocalConnPool` without requiring TCP
    socket binding (so `--dry-run-mock` works cleanly inside no-network sandboxes).
    """

    def __init__(self, base_delay_ms: float = 12.0, enable_cache: bool = True) -> None:
        self.base_delay_ms = base_delay_ms
        self.enable_cache = enable_cache
        self._cache: Dict[str, Dict[str, Any]] = {}
        self._lock = threading.Lock()

    def request_json(
        self,
        method: str,
        path: str,
        payload: Optional[Dict[str, Any]],
        headers: Dict[str, str],
        timeout_s: float,
    ) -> Tuple[int, Dict[str, str], Any, float, Optional[str]]:
        t0 = time.perf_counter()
        if method == "GET":
            if path in ("/health", "/api/health"):
                return 200, {}, {"status": "ok", "mock": True}, (time.perf_counter() - t0) * 1000.0, None
            if path == "/openapi.json":
                spec = {
                    "openapi": "3.1.0",
                    "paths": {
                        "/api/check": {
                            "post": {
                                "requestBody": {
                                    "content": {
                                        "application/json": {
                                            "schema": {
                                                "properties": {
                                                    "snippets": {"type": "array"},
                                                    "timeout": {"type": "integer"},
                                                    "reuse": {"type": "boolean"},
                                                    "bypass_cache": {"type": "boolean"},
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    },
                }
                return 200, {}, spec, (time.perf_counter() - t0) * 1000.0, None
            return 404, {}, {"detail": "not found"}, (time.perf_counter() - t0) * 1000.0, None

        # Round-trip through JSON to verify serialization/deserialization fidelity
        req = json.loads(json.dumps(payload or {}))
        hdr_low = {k.lower(): v for k, v in headers.items()}
        bypass = hdr_low.get("x-bypass-cache") == "1" or bool(req.get("bypass_cache", False))
        req_timeout_s = float(req.get("timeout", 30.0))
        snippets = req.get("snippets") or [
            {"id": c["custom_id"], "code": c["proof"]} for c in req.get("codes", [])
        ]

        out = []
        cache_hit_any = False
        for sn in snippets:
            sid = str(sn["id"])
            code = str(sn["code"])
            if self.enable_cache and not bypass:
                with self._lock:
                    cached = self._cache.get(code)
                if cached is not None:
                    cache_hit_any = True
                    time.sleep(0.001)
                    out.append({**cached, "id": sid, "time": 0.001})
                    continue

            st0 = time.perf_counter()
            if "_spin" in code and "#eval" in code:
                time.sleep(min(0.18, req_timeout_s * 0.08))
                item = {
                    "id": sid,
                    "response": None,
                    "error": f"Timeout after {req_timeout_s}s",
                    "time": time.perf_counter() - st0,
                }
            elif "intentional_syntax_error_token" in code:
                time.sleep(self.base_delay_ms / 1000.0)
                item = {
                    "id": sid,
                    "response": {"messages": [{"severity": "error", "data": "unexpected token '==='"}]},
                    "time": time.perf_counter() - st0,
                }
            elif (": n = n +" in code) or ("(x +" in code and "* y) ^ 2 = x ^ 2 +" in code and "2 *" not in code):
                time.sleep(self.base_delay_ms / 1000.0)
                item = {
                    "id": sid,
                    "response": {"messages": [{"severity": "error", "data": "type mismatch / ring failed"}]},
                    "time": time.perf_counter() - st0,
                }
            elif "sorry" in code:
                time.sleep(self.base_delay_ms / 1000.0)
                item = {
                    "id": sid,
                    "response": {
                        "messages": [{"severity": "warning", "data": "declaration uses 'sorry'"}],
                        "sorries": [{"goal": "True"}],
                    },
                    "time": time.perf_counter() - st0,
                }
            else:
                mult = 2.0 if len(code) > 220 else 1.0
                jitter = random.uniform(0.85, 1.25)
                time.sleep((self.base_delay_ms * mult * jitter) / 1000.0)
                item = {"id": sid, "response": {"env": 1, "messages": []}, "time": time.perf_counter() - st0}

            if self.enable_cache and not bypass and item.get("error") is None:
                with self._lock:
                    self._cache[code] = item
            out.append(item)

        resp_obj = json.loads(json.dumps({"results": out}))
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        resp_hdrs = {"x-cache": "HIT" if cache_hit_any else "MISS"}
        return 200, resp_hdrs, resp_obj, elapsed_ms, None


def aggregate_telemetry(telem_list: Sequence[Optional[Dict[str, Any]]]) -> Dict[str, Any]:
    """Merge phase telemetry summaries into a single step-level resource summary."""
    valid = [t for t in telem_list if t and t.get("sample_count", 0) > 0]
    if not valid:
        return {}

    def _mean_field(k: str) -> Optional[float]:
        vals = [t[k] for t in valid if isinstance(t.get(k), (int, float))]
        return round(statistics.mean(vals), 3) if vals else None

    def _max_field(k: str) -> Optional[float]:
        vals = [t[k] for t in valid if isinstance(t.get(k), (int, float))]
        return round(max(vals), 3) if vals else None

    def _max_int(k: str) -> Optional[int]:
        vals = [int(t[k]) for t in valid if isinstance(t.get(k), (int, float))]
        return max(vals) if vals else None

    return {
        "cpu_mean_pct": _mean_field("cpu_mean_pct"),
        "cpu_peak_pct": _max_field("cpu_peak_pct"),
        "cpu_sys_mean_pct": _mean_field("cpu_sys_mean_pct"),
        "cpu_iowait_mean_pct": _mean_field("cpu_iowait_mean_pct"),
        "host_ram_total_gb": _max_field("host_ram_total_gb"),
        "host_ram_used_mean_gb": _mean_field("host_ram_used_mean_gb"),
        "host_ram_used_peak_gb": _max_field("host_ram_used_peak_gb"),
        "host_swap_peak_gb": _max_field("host_swap_peak_gb"),
        "repl_workers_mean": _mean_field("repl_workers_mean"),
        "repl_workers_peak": _max_int("repl_workers_peak"),
        "zombie_repl_peak": _max_int("zombie_repl_peak"),
        "server_procs_peak": _max_int("server_procs_peak"),
        "stack_rss_mean_gb": _mean_field("stack_rss_mean_gb"),
        "stack_rss_peak_gb": _max_field("stack_rss_peak_gb"),
        "stack_pss_mean_gb": _mean_field("stack_pss_mean_gb"),
        "stack_pss_peak_gb": _max_field("stack_pss_peak_gb"),
        "per_worker_rss_mb_mean": _mean_field("per_worker_rss_mb_mean"),
        "per_worker_rss_mb_peak": _max_field("per_worker_rss_mb_peak"),
        "per_worker_pss_mb_mean": _mean_field("per_worker_pss_mb_mean"),
        "per_worker_pss_mb_peak": _max_field("per_worker_pss_mb_peak"),
        "est_worker_capacity_80pct_ram": _max_int("est_worker_capacity_80pct_ram"),
        "ksm_pages_sharing_peak": _max_int("ksm_pages_sharing_peak"),
    }


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Kimina Lean Server rigorous benchmark harness")
    p.add_argument("--url", default="http://127.0.0.1:8000", help="Server base URL")
    p.add_argument("--api-mode", default="auto", choices=["auto", "kimina_v2", "kimina_v1"])
    p.add_argument("--endpoint", default="auto", help="Endpoint path (auto, /api/check, /verify)")
    p.add_argument("--auth-token", default=None, help="Optional Bearer token (or env KIMINA_API_KEY)")
    p.add_argument("--no-reuse", action="store_true", help="Send reuse=false (default: reuse=true)")
    p.add_argument("--step-id", default="step00_baseline", help="Unique step ID (e.g. step00_baseline)")
    p.add_argument("--label", default="Step 0: Baseline Kimina", help="Human-readable chart label")
    p.add_argument(
        "--category",
        default="baseline",
        choices=["baseline", "runtime", "os", "server", "caching", "combined"],
    )
    p.add_argument("--git-sha-or-config", default="default", help="Git SHA or config summary")
    p.add_argument("--notes", default="", help="Optional notes about this optimization step")
    p.add_argument("--profile", default="standard", choices=list(PROFILES.keys()))
    p.add_argument("--seed", type=int, default=42, help="Deterministic RNG seed for workload generation")
    p.add_argument("--concurrency", type=int, default=0, help="Steady-state Tier A/B/C concurrency (0 = auto)")
    p.add_argument("--concurrencies", default="", help="Comma-separated Tier D concurrency sweep levels")
    p.add_argument("--batch-sizes", default="", help="Comma-separated Tier D batch sizes")
    p.add_argument("--include-cached", action="store_true", help="Also run separate cached/deduped phase")
    p.add_argument("--skip-sweep", action="store_true", help="Skip Tier D concurrency & batch sweeps")
    p.add_argument("--skip-timeout-test", action="store_true", help="Skip controlled timeout/recovery probe")
    p.add_argument("--cold-start-s", type=float, default=None, help="Manually supply measured cold-start (s)")
    p.add_argument("--restart-cmd", default=None, help="Optional command to restart server and measure cold-start")
    p.add_argument("--validate-corpus", action="store_true", help="Validate every template once and exit")
    p.add_argument("--dry-run-mock", action="store_true", help="Run against in-process mock Kimina server")
    p.add_argument("--output-jsonl", default=str(SCRIPT_DIR / "results.jsonl"))
    p.add_argument("--output-csv", default=str(SCRIPT_DIR / "results.csv"))
    p.add_argument("--save-run-detail", action="store_true", help="Save full per-request detail to runs/<step_id>.json")
    p.add_argument("--replace-step", action="store_true", help="Replace existing record with same step_id in JSONL")
    p.add_argument("--no-ledger-write", action="store_true", help="Print JSON summary without writing results.jsonl")
    return p.parse_args()


def main() -> int:
    args = parse_args()
    base_url = args.url

    cfg = AdapterConfig(
        base_url=base_url,
        api_mode=args.api_mode,
        endpoint=args.endpoint,
        auth_token=args.auth_token,
        reuse=(not args.no_reuse),
    )
    client = KiminaClient(cfg)
    if args.dry_run_mock:
        client.pool = _InMemoryMockPool(base_delay_ms=10.0, enable_cache=True)  # type: ignore[assignment]
        print("[bench] Using in-memory mock Kimina v2 transport (--dry-run-mock)")

    if True:
        run_nonce = uuid.uuid4().hex[:8]

        if args.validate_corpus:
            return run_corpus_validation(client, run_nonce)

        hw = collect_hardware_snapshot()
        vcpus = int(hw.get("vcpus") or 4)
        phys_cores = int(hw.get("physical_cores") or max(1, vcpus // 2))
        prof = PROFILES[args.profile]
        steady_conc = args.concurrency if args.concurrency > 0 else min(max(8, phys_cores), 64)
        if args.profile == "smoke" and args.concurrency == 0:
            steady_conc = min(8, steady_conc)

        sweep_levels = (
            [int(x.strip()) for x in args.concurrencies.split(",") if x.strip()]
            if args.concurrencies
            else auto_concurrency_levels(vcpus, args.profile)
        )
        batch_sizes = (
            [int(x.strip()) for x in args.batch_sizes.split(",") if x.strip()]
            if args.batch_sizes
            else list(prof["batch_sizes"])
        )

        print(f"[bench] Step={args.step_id} ({args.label}) | profile={args.profile} | nonce={run_nonce}")
        print(
            f"[bench] Host={hw['hostname']} vCPUs={vcpus} (phys={hw['physical_cores']}) "
            f"RAM={hw['ram_total_gb']}GB | steady_conc={steady_conc}"
        )

        # Pre-flight checks
        warnings: List[str] = []
        idle_busy = measure_idle_cpu_pct(0.4)
        if idle_busy is not None and idle_busy > 15.0:
            w = f"Pre-flight host CPU busy={idle_busy:.1f}% (>15% threshold; background noise possible)"
            warnings.append(w)
            print(f"[bench] WARNING: {w}")

        cold_start_info: Dict[str, Any] = {"cold_start_s": args.cold_start_s}
        if args.restart_cmd:
            print(f"[bench] Measuring cold start via: {args.restart_cmd}")
            cold_start_info = measure_cold_start(client, args.restart_cmd, run_nonce)
            print(f"[bench] Cold start result: {json.dumps(cold_start_info)}")

        healthy, h_status, h_data, h_ms, h_err = client.check_health()
        if not healthy:
            warnings.append(f"Health probe warning: {h_err}")
            print(f"[bench] WARNING: Health check failed ({h_err}); continuing to schema probe.")
        else:
            print(f"[bench] Health OK (HTTP {h_status}, {h_ms:.1f}ms): {h_data}")

        schema_info = client.detect_schema()
        print(f"[bench] API Schema: {json.dumps(schema_info)}")

        # 1. Warm-up (excluded from steady-state measurements)
        warm_snips = generate_unique_snippets(
            TIER_A_TEMPLATES,
            count=prof["warmup_count"],
            run_nonce=f"{run_nonce}_warm",
            seed=args.seed + 1,
            tier_override="warmup",
            id_prefix="warm",
        )
        warm_res, warm_wall_s, _ = execute_concurrent_single(
            client, warm_snips, concurrency=min(steady_conc, len(warm_snips)), bypass_cache=True, collect_telemetry=False
        )
        warm_summary = summarize_results(warm_res, warm_wall_s)
        print(
            f"[bench] Warmup ({len(warm_snips)} proofs): {warm_summary['wall_s']:.2f}s | "
            f"match={warm_summary['match_rate']*100:.1f}% | p50={warm_summary['p50_ms']}ms"
        )

        phase_telems: List[Optional[Dict[str, Any]]] = []
        all_uncached_core_results: List[VerificationResult] = []
        raw_phase_results: Dict[str, List[Dict[str, Any]]] = {}

        # 2. Tier A: Fast Mathlib (uncached)
        tier_a_snips = generate_unique_snippets(
            TIER_A_TEMPLATES,
            count=prof["tier_a_count"],
            run_nonce=f"{run_nonce}_ta",
            seed=args.seed + 10,
            id_prefix="ta",
        )
        ta_res, ta_wall, ta_tel = execute_concurrent_single(
            client, tier_a_snips, concurrency=steady_conc, bypass_cache=True, collect_telemetry=True
        )
        tier_a_summary = summarize_results(ta_res, ta_wall, ta_tel)
        phase_telems.append(ta_tel)
        all_uncached_core_results.extend(ta_res)
        print(
            f"[bench] Tier A Fast  ({len(ta_res):3d} proofs @ c={steady_conc}): "
            f"{tier_a_summary['throughput_pps']:6.2f} p/s | p50={tier_a_summary['p50_ms']}ms "
            f"p95={tier_a_summary['p95_ms']}ms p99={tier_a_summary['p99_ms']}ms | "
            f"match={tier_a_summary['match_rate']*100:.1f}%"
        )

        # 3. Tier B: Heavy Mathlib (uncached)
        tier_b_snips = generate_unique_snippets(
            TIER_B_TEMPLATES,
            count=prof["tier_b_count"],
            run_nonce=f"{run_nonce}_tb",
            seed=args.seed + 20,
            id_prefix="tb",
        )
        tb_res, tb_wall, tb_tel = execute_concurrent_single(
            client, tier_b_snips, concurrency=steady_conc, bypass_cache=True, collect_telemetry=True
        )
        tier_b_summary = summarize_results(tb_res, tb_wall, tb_tel)
        phase_telems.append(tb_tel)
        all_uncached_core_results.extend(tb_res)
        print(
            f"[bench] Tier B Heavy ({len(tb_res):3d} proofs @ c={steady_conc}): "
            f"{tier_b_summary['throughput_pps']:6.2f} p/s | p50={tier_b_summary['p50_ms']}ms "
            f"p95={tier_b_summary['p95_ms']}ms p99={tier_b_summary['p99_ms']}ms | "
            f"match={tier_b_summary['match_rate']*100:.1f}%"
        )

        # 4. Tier C: Mixed headers & adversarial/edge cases (uncached)
        tier_c_snips = generate_unique_snippets(
            TIER_C_MIXED_TEMPLATES,
            count=prof["tier_c_count"],
            run_nonce=f"{run_nonce}_tc",
            seed=args.seed + 30,
            id_prefix="tc",
        )
        tc_res, tc_wall, tc_tel = execute_concurrent_single(
            client, tier_c_snips, concurrency=min(steady_conc, 16), bypass_cache=True, collect_telemetry=True
        )
        tier_c_summary = summarize_results(tc_res, tc_wall, tc_tel)
        phase_telems.append(tc_tel)
        print(
            f"[bench] Tier C Mixed ({len(tc_res):3d} proofs @ c={min(steady_conc,16)}): "
            f"{tier_c_summary['throughput_pps']:6.2f} p/s | p50={tier_c_summary['p50_ms']}ms "
            f"p95={tier_c_summary['p95_ms']}ms | accuracy={tier_c_summary['match_rate']*100:.1f}%"
        )

        # Controlled timeout & worker recovery probe
        timeout_recovery: Dict[str, Any] = {}
        if not args.skip_timeout_test:
            timeout_recovery = measure_timeout_and_recovery(
                client,
                run_nonce=run_nonce,
                timeout_budget_s=prof["timeout_budget_s"],
                recovery_probes=prof["recovery_probes"],
            )
            print(
                f"[bench] Timeout/Recovery: outcome={timeout_recovery['timeout_actual_outcome']} "
                f"({timeout_recovery['timeout_latency_ms']}ms) | "
                f"recovery={timeout_recovery['worker_recovery_s']}s | "
                f"probes={timeout_recovery['recovery_probes_passed']}/{timeout_recovery['recovery_probes_total']} | "
                f"zombies={timeout_recovery['zombies_after']}"
            )
            if timeout_recovery["zombies_after"] > timeout_recovery["zombies_before"]:
                warnings.append(
                    f"Zombie REPL count increased after timeout probe: "
                    f"{timeout_recovery['zombies_before']} -> {timeout_recovery['zombies_after']}"
                )

        # 5. Tier D: Concurrency sweep & Batch API sweep (uncached)
        concurrency_sweep: List[Dict[str, Any]] = []
        batch_sweep: List[Dict[str, Any]] = []
        if not args.skip_sweep:
            sweep_templates = TIER_A_TEMPLATES + TIER_B_TEMPLATES[:4]
            for s_idx, c_lvl in enumerate(sweep_levels):
                req_cnt = min(prof["sweep_max_reqs"], max(prof["sweep_min_reqs"], c_lvl * 2))
                s_snips = generate_unique_snippets(
                    sweep_templates,
                    count=req_cnt,
                    run_nonce=f"{run_nonce}_c{c_lvl}",
                    seed=args.seed + 100 + s_idx,
                    tier_override=f"tier_d_c{c_lvl}",
                    id_prefix=f"c{c_lvl}",
                )
                s_res, s_wall, s_tel = execute_concurrent_single(
                    client, s_snips, concurrency=c_lvl, bypass_cache=True, collect_telemetry=True
                )
                s_sum = summarize_results(s_res, s_wall, s_tel)
                phase_telems.append(s_tel)
                concurrency_sweep.append(
                    {
                        "concurrency": c_lvl,
                        "count": req_cnt,
                        "wall_s": s_sum["wall_s"],
                        "throughput_pps": s_sum["throughput_pps"],
                        "p50_ms": s_sum["p50_ms"],
                        "p95_ms": s_sum["p95_ms"],
                        "p99_ms": s_sum["p99_ms"],
                        "mean_ms": s_sum["mean_ms"],
                        "match_rate": s_sum["match_rate"],
                        "error_rate": s_sum["error_rate"],
                        "cpu_mean_pct": (s_tel or {}).get("cpu_mean_pct"),
                        "stack_pss_peak_gb": (s_tel or {}).get("stack_pss_peak_gb"),
                        "repl_workers_peak": (s_tel or {}).get("repl_workers_peak"),
                    }
                )
                print(
                    f"[bench] Tier D Sweep c={c_lvl:3d} ({req_cnt:3d} proofs): "
                    f"{s_sum['throughput_pps']:6.2f} p/s | p50={s_sum['p50_ms']}ms "
                    f"p95={s_sum['p95_ms']}ms | err={s_sum['error_rate']*100:.1f}%"
                )

            batch_sweep = execute_batch_sweep(
                client,
                batch_sizes=batch_sizes,
                repeats=prof["batch_repeats"],
                run_nonce=run_nonce,
                seed=args.seed,
            )
            for b_row in batch_sweep:
                print(
                    f"[bench] Tier D Batch bs={b_row['batch_size']:2d} ({b_row['total_proofs']:3d} proofs): "
                    f"{b_row['throughput_pps']:6.2f} p/s | batch_p50={b_row['batch_wall_p50_ms']}ms | "
                    f"match={b_row['match_rate']*100:.1f}%"
                )

        # 6. Optional SEPARATE Cached / Deduped workload (NEVER mixed into uncached!)
        tier_cached_summary: Optional[Dict[str, Any]] = None
        if args.include_cached:
            c_snips = generate_cached_pool(
                unique_count=prof["cached_unique"],
                total_requests=prof["cached_total"],
                run_nonce=run_nonce,
                seed=args.seed + 999,
            )
            # Prime the cache with one pass of the unique pool first
            prime_snips = c_snips[: prof["cached_unique"]]
            execute_concurrent_single(
                client, prime_snips, concurrency=min(steady_conc, len(prime_snips)), bypass_cache=False, collect_telemetry=False
            )
            c_res, c_wall, c_tel = execute_concurrent_single(
                client, c_snips, concurrency=steady_conc, bypass_cache=False, collect_telemetry=True
            )
            tier_cached_summary = summarize_results(c_res, c_wall, c_tel)
            print(
                f"[bench] Cached/Deduped ({len(c_res)} proofs, pool={prof['cached_unique']}): "
                f"{tier_cached_summary['throughput_pps']:7.2f} p/s | "
                f"p50={tier_cached_summary['p50_ms']}ms p95={tier_cached_summary['p95_ms']}ms | "
                f"match={tier_cached_summary['match_rate']*100:.1f}%"
            )

        # Compute headline steady-state uncached summary across Tier A + Tier B
        core_wall_s = ta_wall + tb_wall
        core_latencies = [r.latency_ms for r in all_uncached_core_results]
        core_matched = sum(1 for r in all_uncached_core_results if r.matched)
        core_err = sum(1 for r in all_uncached_core_results if r.actual_outcome == OUTCOME_SERVER_ERROR)

        all_classified = all_uncached_core_results + tc_res
        total_matched = sum(1 for r in all_classified if r.matched)
        class_acc = round(total_matched / max(1, len(all_classified)), 5)

        if tier_a_summary["match_rate"] < 0.99:
            warnings.append(f"Tier A valid pass rate={tier_a_summary['match_rate']:.4f} (<0.99)")
        if tier_b_summary["match_rate"] < 0.99:
            warnings.append(f"Tier B valid pass rate={tier_b_summary['match_rate']:.4f} (<0.99)")
        if tier_c_summary["match_rate"] < 0.95:
            warnings.append(f"Tier C classification accuracy={tier_c_summary['match_rate']:.4f} (<0.95)")
        if core_err > 0:
            warnings.append(f"Uncached core server_errors={core_err}/{len(all_uncached_core_results)}")

        integrity_ok = (
            tier_a_summary["match_rate"] >= 0.99
            and tier_b_summary["match_rate"] >= 0.99
            and tier_c_summary["match_rate"] >= 0.95
            and core_err == 0
        )

        merged_telem = aggregate_telemetry(phase_telems)

        record: Dict[str, Any] = {
            "schema_version": 1,
            "step_id": args.step_id,
            "label": args.label,
            "category": args.category,
            "git_sha_or_config": args.git_sha_or_config,
            "notes": args.notes,
            "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "run_nonce": run_nonce,
            "profile": args.profile,
            "seed": args.seed,
            "steady_concurrency": steady_conc,
            "api_schema": schema_info,
            "hardware": hw,
            "preflight_cpu_busy_pct": idle_busy,
            "summary": {
                "uncached_throughput_pps": round(core_matched / core_wall_s, 4) if core_wall_s > 0 else 0.0,
                "uncached_p50_ms": percentile(core_latencies, 50),
                "uncached_p95_ms": percentile(core_latencies, 95),
                "uncached_p99_ms": percentile(core_latencies, 99),
                "uncached_mean_ms": round(statistics.mean(core_latencies), 3) if core_latencies else None,
                "uncached_error_rate": round(core_err / max(1, len(all_uncached_core_results)), 5),
                "uncached_core_proofs": len(all_uncached_core_results),
                "uncached_core_matched": core_matched,
                "uncached_core_wall_s": round(core_wall_s, 4),
            },
            "tiers": {
                "warmup": warm_summary,
                "tier_a_fast": tier_a_summary,
                "tier_b_heavy": tier_b_summary,
                "tier_c_mixed": tier_c_summary,
                **({"tier_cached": tier_cached_summary} if tier_cached_summary is not None else {}),
            },
            "concurrency_sweep": concurrency_sweep,
            "batch_sweep": batch_sweep,
            "lifecycle": {
                "cold_start_s": cold_start_info.get("cold_start_s"),
                "health_ready_s": cold_start_info.get("health_ready_s"),
                "worker_recovery_s": timeout_recovery.get("worker_recovery_s"),
                "timeout_probe": timeout_recovery,
            },
            "telemetry": merged_telem,
            "integrity": {
                "integrity_ok": integrity_ok,
                "classification_accuracy": class_acc,
                "total_checked": len(all_classified),
                "total_matched": total_matched,
                "cache_bypassed_for_uncached": True,
                "unique_theorem_nonces": True,
                "warnings": warnings,
            },
        }

        if args.save_run_detail:
            runs_dir = Path(args.output_jsonl).resolve().parent / "runs"
            runs_dir.mkdir(parents=True, exist_ok=True)
            for tag, res_list in (("tier_a_fast", ta_res), ("tier_b_heavy", tb_res), ("tier_c_mixed", tc_res)):
                raw_phase_results[tag] = [
                    {
                        "id": r.snippet_id,
                        "expected": r.expected_outcome,
                        "actual": r.actual_outcome,
                        "matched": r.matched,
                        "latency_ms": round(r.latency_ms, 3),
                        "server_time_ms": round(r.server_time_ms, 3) if r.server_time_ms is not None else None,
                        "http_status": r.http_status,
                        "error_detail": r.error_detail,
                    }
                    for r in res_list
                ]
            detail_path = runs_dir / f"{args.step_id}.json"
            detail_path.write_text(
                json.dumps({"record": record, "per_request": raw_phase_results}, indent=2),
                encoding="utf-8",
            )
            print(f"[bench] Saved raw per-request detail -> {detail_path}")

        if not args.no_ledger_write:
            jsonl_path = Path(args.output_jsonl)
            csv_path = Path(args.output_csv)
            records = upsert_record(jsonl_path, record, replace_same_step_id=args.replace_step)
            export_csv(records, csv_path)
            ok_audit, issues = audit_ledger(records)
            print(f"[bench] Recorded step to {jsonl_path} and regenerated {csv_path}")
            if not ok_audit:
                print(f"[bench] LEDGER AUDIT WARNINGS: {issues}")
            print("\n" + format_markdown_summary(records))
        else:
            print(json.dumps(record, indent=2))

        return 0 if integrity_ok else 1


if __name__ == "__main__":
    sys.exit(main())
