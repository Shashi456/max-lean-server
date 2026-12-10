#!/usr/bin/env python3
"""Head-to-head Mathlib RL Checker benchmark (Stock vs Turbo Tier-1 + 100% Stock Tier-2).

Runs identical Mathlib RL rollouts (single-proof mix + pass@32 shared-prefix rollouts)
against two live RL checker URLs (or a single URL in --label mode) and proves:
  - 100% verdict & reward parity between Stock and Turbo RL checkers
  - 0 `tier1_accepted_tier2_rejected_total` drift
  - End-to-end throughput (proofs/s), Tier-1 ms, and Tier-2 stock kernel replay ms.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import statistics
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any


def http_json(url: str, method: str = "GET", body: dict[str, Any] | None = None, timeout: float = 120.0) -> dict[str, Any]:
    data = json.dumps(body, separators=(",", ":")).encode("utf-8") if body is not None else None
    req = urllib.request.Request(
        url,
        data=data,
        method=method,
        headers={"Content-Type": "application/json"} if data is not None else {},
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def percentile(vals: list[float], p: float) -> float:
    if not vals:
        return 0.0
    s = sorted(vals)
    k = (len(s) - 1) * (p / 100.0)
    f = int(k)
    c = min(f + 1, len(s) - 1)
    return s[f] + (s[c] - s[f]) * (k - f)


def build_mathlib_rl_suite() -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Return (single_problems, pass32_problems) with valid + invalid candidates."""
    shared_prefix = (
        "import Mathlib\n"
        "def rlSq (x : ℤ) : ℤ := x * x\n"
        "def rlSumSq (x y : ℤ) : ℤ := rlSq x + rlSq y\n"
        "def rlCube (x : ℤ) : ℤ := x * x * x\n"
        "lemma rlSq_nonneg (x : ℤ) : 0 ≤ rlSq x := by unfold rlSq; nlinarith\n"
        "lemma rlSumSq_nonneg (x y : ℤ) : 0 ≤ rlSumSq x y := by unfold rlSumSq; linarith [rlSq_nonneg x, rlSq_nonneg y]\n"
        "lemma rlSq_add (x y : ℤ) : rlSq (x + y) = rlSq x + 2 * x * y + rlSq y := by unfold rlSq; ring\n"
        "lemma rlSq_sub (x y : ℤ) : rlSq (x - y) = rlSq x - 2 * x * y + rlSq y := by unfold rlSq; ring\n"
        "lemma rlCube_add (x y : ℤ) : rlCube (x + y) = rlCube x + 3 * x^2 * y + 3 * x * y^2 + rlCube y := by unfold rlCube; ring\n"
    )

    single_defs = [
        (
            "rl_ring_sq",
            "import Mathlib\ntheorem target (x y : ℤ) : (x + y)^2 = x^2 + 2 * x * y + y^2 := by sorry\n",
            "import Mathlib\ntheorem target (x y : ℤ) : (x + y)^2 = x^2 + 2 * x * y + y^2 := by ring\n",
            "import Mathlib\ntheorem target (x y : ℤ) : (x + y)^2 = x^2 + 2 * x * y + y^2 := by exact rfl\n",
        ),
        (
            "rl_ring_cube",
            "import Mathlib\ntheorem target (a b : ℤ) : (a - b) * (a^2 + a * b + b^2) = a^3 - b^3 := by sorry\n",
            "import Mathlib\ntheorem target (a b : ℤ) : (a - b) * (a^2 + a * b + b^2) = a^3 - b^3 := by ring\n",
            "import Mathlib\ntheorem target (a b : ℤ) : (a - b) * (a^2 + a * b + b^2) = a^3 - b^3 := by omega\n",
        ),
        (
            "rl_linarith_real",
            "import Mathlib\ntheorem target (a b c : ℝ) (h1 : a ≤ b) (h2 : b + 1 ≤ c) : a + 1 ≤ c := by sorry\n",
            "import Mathlib\ntheorem target (a b c : ℝ) (h1 : a ≤ b) (h2 : b + 1 ≤ c) : a + 1 ≤ c := by linarith\n",
            "import Mathlib\ntheorem target (a b c : ℝ) (h1 : a ≤ b) (h2 : b + 1 ≤ c) : a + 1 ≤ c := by ring\n",
        ),
        (
            "rl_nlinarith_sq",
            "import Mathlib\ntheorem target (x y : ℝ) : 2 * x * y ≤ x^2 + y^2 := by sorry\n",
            "import Mathlib\ntheorem target (x y : ℝ) : 2 * x * y ≤ x^2 + y^2 := by nlinarith [sq_nonneg (x - y)]\n",
            "import Mathlib\ntheorem target (x y : ℝ) : 2 * x * y ≤ x^2 + y^2 := by linarith\n",
        ),
        (
            "rl_omega_nat",
            "import Mathlib\ntheorem target (n m k : ℕ) (h1 : n + 3 ≤ m) (h2 : m + 2 ≤ k) : n + 5 ≤ k := by sorry\n",
            "import Mathlib\ntheorem target (n m k : ℕ) (h1 : n + 3 ≤ m) (h2 : m + 2 ≤ k) : n + 5 ≤ k := by omega\n",
            "import Mathlib\ntheorem target (n m k : ℕ) (h1 : n + 3 ≤ m) (h2 : m + 2 ≤ k) : n + 5 ≤ k := by rfl\n",
        ),
        (
            "rl_norm_num",
            "import Mathlib\ntheorem target : (17 : ℚ) / 5 + 13 / 5 = 6 := by sorry\n",
            "import Mathlib\ntheorem target : (17 : ℚ) / 5 + 13 / 5 = 6 := by norm_num\n",
            "import Mathlib\ntheorem target : (17 : ℚ) / 5 + 13 / 5 = 6 := by omega\n",
        ),
        (
            "rl_simp_list",
            "import Mathlib\ntheorem target (xs ys zs : List ℕ) : (xs ++ ys ++ zs).length = xs.length + ys.length + zs.length := by sorry\n",
            "import Mathlib\ntheorem target (xs ys zs : List ℕ) : (xs ++ ys ++ zs).length = xs.length + ys.length + zs.length := by simp [Nat.add_assoc]\n",
            "import Mathlib\ntheorem target (xs ys zs : List ℕ) : (xs ++ ys ++ zs).length = xs.length + ys.length + zs.length := by ring\n",
        ),
        (
            "rl_field_simp",
            "import Mathlib\ntheorem target (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) : 1 / x + 1 / y = (x + y) / (x * y) := by sorry\n",
            "import Mathlib\ntheorem target (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) : 1 / x + 1 / y = (x + y) / (x * y) := by field_simp; ring\n",
            "import Mathlib\ntheorem target (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) : 1 / x + 1 / y = (x + y) / (x * y) := by linarith\n",
        ),
    ]

    singles = [
        {"problem_id": pid, "formal_statement": stmt, "good_code": good, "bad_code": bad}
        for pid, stmt, good, bad in single_defs
    ]

    pass32_defs = [
        (
            "rl_p32_sumsq_id",
            shared_prefix + "theorem target (x y : ℤ) : rlSq (x + y) + rlSq (x - y) = 2 * rlSumSq x y := by sorry\n",
            [
                shared_prefix + "theorem target (x y : ℤ) : rlSq (x + y) + rlSq (x - y) = 2 * rlSumSq x y := by rw [rlSq_add, rlSq_sub]; unfold rlSumSq; ring\n",
                shared_prefix + "theorem target (x y : ℤ) : rlSq (x + y) + rlSq (x - y) = 2 * rlSumSq x y := by unfold rlSumSq rlSq; ring\n",
                shared_prefix + "theorem target (x y : ℤ) : rlSq (x + y) + rlSq (x - y) = 2 * rlSumSq x y := by simp [rlSq, rlSumSq]; ring\n",
                shared_prefix + "theorem target (x y : ℤ) : rlSq (x + y) + rlSq (x - y) = 2 * rlSumSq x y := by linarith [rlSq_add x y, rlSq_sub x y, show rlSumSq x y = rlSq x + rlSq y from rfl]\n",
            ],
            shared_prefix + "theorem target (x y : ℤ) : rlSq (x + y) + rlSq (x - y) = 2 * rlSumSq x y := by omega\n",
        ),
        (
            "rl_p32_amgm",
            shared_prefix + "theorem target (x y : ℤ) : 2 * x * y ≤ rlSumSq x y := by sorry\n",
            [
                shared_prefix + "theorem target (x y : ℤ) : 2 * x * y ≤ rlSumSq x y := by have h := rlSq_nonneg (x - y); rw [rlSq_sub] at h; unfold rlSumSq; linarith\n",
                shared_prefix + "theorem target (x y : ℤ) : 2 * x * y ≤ rlSumSq x y := by unfold rlSumSq rlSq; nlinarith [sq_nonneg (x - y)]\n",
                shared_prefix + "theorem target (x y : ℤ) : 2 * x * y ≤ rlSumSq x y := by have h : 0 ≤ (x - y) * (x - y) := mul_self_nonneg (x - y); unfold rlSumSq rlSq; linarith\n",
                shared_prefix + "theorem target (x y : ℤ) : 2 * x * y ≤ rlSumSq x y := by linarith [rlSq_nonneg (x - y), rlSq_sub x y, show rlSumSq x y = rlSq x + rlSq y from rfl]\n",
            ],
            shared_prefix + "theorem target (x y : ℤ) : 2 * x * y ≤ rlSumSq x y := by ring\n",
        ),
        (
            "rl_p32_cube_diff",
            shared_prefix + "theorem target (x y : ℤ) : rlCube (x + y) - rlCube x - rlCube y = 3 * x * y * (x + y) := by sorry\n",
            [
                shared_prefix + "theorem target (x y : ℤ) : rlCube (x + y) - rlCube x - rlCube y = 3 * x * y * (x + y) := by rw [rlCube_add]; ring\n",
                shared_prefix + "theorem target (x y : ℤ) : rlCube (x + y) - rlCube x - rlCube y = 3 * x * y * (x + y) := by unfold rlCube; ring\n",
                shared_prefix + "theorem target (x y : ℤ) : rlCube (x + y) - rlCube x - rlCube y = 3 * x * y * (x + y) := by simp [rlCube]; ring\n",
                shared_prefix + "theorem target (x y : ℤ) : rlCube (x + y) - rlCube x - rlCube y = 3 * x * y * (x + y) := by linarith [rlCube_add x y, show 3 * x^2 * y + 3 * x * y^2 = 3 * x * y * (x + y) by ring]\n",
            ],
            shared_prefix + "theorem target (x y : ℤ) : rlCube (x + y) - rlCube x - rlCube y = 3 * x * y * (x + y) := by exact rfl\n",
        ),
        (
            "rl_p32_quad_bound",
            shared_prefix + "theorem target (x y : ℤ) : 0 ≤ rlSq (x + y) + rlSumSq x y := by sorry\n",
            [
                shared_prefix + "theorem target (x y : ℤ) : 0 ≤ rlSq (x + y) + rlSumSq x y := by linarith [rlSq_nonneg (x + y), rlSumSq_nonneg x y]\n",
                shared_prefix + "theorem target (x y : ℤ) : 0 ≤ rlSq (x + y) + rlSumSq x y := by exact add_nonneg (rlSq_nonneg (x + y)) (rlSumSq_nonneg x y)\n",
                shared_prefix + "theorem target (x y : ℤ) : 0 ≤ rlSq (x + y) + rlSumSq x y := by unfold rlSumSq rlSq; nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]\n",
                shared_prefix + "theorem target (x y : ℤ) : 0 ≤ rlSq (x + y) + rlSumSq x y := by positivity [rlSq_nonneg (x + y), rlSumSq_nonneg x y]\n",
            ],
            shared_prefix + "theorem target (x y : ℤ) : 0 ≤ rlSq (x + y) + rlSumSq x y := by ring\n",
        ),
    ]
    pass32 = [
        {"problem_id": pid, "formal_statement": stmt, "good_variants": goods, "bad_code": bad}
        for pid, stmt, goods, bad in pass32_defs
    ]
    return singles, pass32


def run_benchmark(base_url: str, label: str, single_rounds: int, concurrency: int) -> dict[str, Any]:
    singles, pass32 = build_mathlib_rl_suite()
    health_before = http_json(f"{base_url}/health")

    # 1. Register all targets
    t_reg0 = time.perf_counter()
    for p in singles + pass32:
        reg = http_json(
            f"{base_url}/rl/register",
            method="POST",
            body={
                "problem_id": p["problem_id"],
                "code": p["formal_statement"],
                "targets": [{"name": "target", "kind": "thm"}],
                "replace": True,
            },
        )
        assert reg.get("problem_id") == p["problem_id"], f"register failed: {reg}"
    reg_s = time.perf_counter() - t_reg0

    # Warmup (1 call per single problem)
    for p in singles[:2]:
        http_json(
            f"{base_url}/rl/check",
            method="POST",
            body={"problem_id": p["problem_id"], "candidates": [{"id": "w", "code": p["good_code"]}]},
        )

    # 2. Single-proof concurrent workload (uncached unique comment/helper salt per proof -> forces fresh elab + Tier-2 replay)
    single_jobs: list[tuple[str, str, str, str]] = []
    for r in range(single_rounds):
        for p in singles:
            # 75% valid, 25% invalid
            is_good = (r % 4) != 3
            raw_code = p["good_code"] if is_good else p["bad_code"]
            # Unique harmless lemma name avoids cache hits while keeping target theorem identical
            salted = raw_code.replace(
                "import Mathlib\n",
                f"import Mathlib\nprivate lemma _salt_{r}_{p['problem_id']} : True := trivial\n",
                1,
            )
            cid = f"s_{r}_{p['problem_id']}"
            single_jobs.append((cid, p["problem_id"], salted, "accepted" if is_good else "rejected"))

    single_verdicts: dict[str, tuple[str, float | None]] = {}
    single_lat_ms: list[float] = []
    single_t1_ms: list[float] = []
    single_t2_ms: list[float] = []

    def do_single(job: tuple[str, str, str, str]) -> tuple[str, dict[str, Any], float]:
        cid, pid, code, _ = job
        t0 = time.perf_counter()
        res = http_json(
            f"{base_url}/rl/check",
            method="POST",
            body={"problem_id": pid, "candidates": [{"id": cid, "code": code}]},
        )
        dt = (time.perf_counter() - t0) * 1000.0
        return cid, res["results"][0], dt

    t_s0 = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=concurrency) as ex:
        for cid, item, dt in ex.map(do_single, single_jobs):
            single_lat_ms.append(dt)
            if isinstance(item.get("tier1_ms"), (int, float)):
                single_t1_ms.append(float(item["tier1_ms"]))
            if isinstance(item.get("tier2_ms"), (int, float)) and item["tier2_ms"] > 0:
                single_t2_ms.append(float(item["tier2_ms"]))
            single_verdicts[cid] = (item.get("status") or item.get("outcome"), item.get("reward"))
    single_wall_s = time.perf_counter() - t_s0

    # Check expected outcomes on single suite
    single_mismatches = 0
    for cid, _, _, exp in single_jobs:
        if single_verdicts[cid][0] != exp:
            single_mismatches += 1

    # 3. pass@32 shared-prefix batch rollouts (4 problems × 32 candidates = 128 proofs, unique per-candidate salt AFTER shared prefix!)
    p32_verdicts: dict[str, tuple[str, float | None]] = {}
    p32_t1_ms: list[float] = []
    p32_t2_ms: list[float] = []
    p32_batches = []
    for p in pass32:
        cands = []
        for k in range(32):
            is_good = (k % 4) != 3
            base_code = p["good_variants"][k % len(p["good_variants"])] if is_good else p["bad_code"]
            # Insert candidate-unique helper AFTER shared prefix and right before `theorem target` so shared prefix stays 100% identical!
            salted = base_code.replace(
                "theorem target",
                f"private def _rollout_{k} : Nat := {k}\ntheorem target",
                1,
            )
            cands.append({"id": f"{p['problem_id']}_k{k}", "code": salted, "_exp": "accepted" if is_good else "rejected"})
        p32_batches.append((p["problem_id"], cands))

    def do_p32_batch(batch: tuple[str, list[dict[str, Any]]]) -> tuple[str, list[dict[str, Any]], float]:
        pid, cands = batch
        t0 = time.perf_counter()
        res = http_json(
            f"{base_url}/rl/check",
            method="POST",
            body={
                "problem_id": pid,
                "candidates": [{"id": c["id"], "code": c["code"]} for c in cands],
            },
            timeout=180.0,
        )
        return pid, res["results"], (time.perf_counter() - t0) * 1000.0

    t_p0 = time.perf_counter()
    p32_batch_ms: list[float] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(p32_batches)) as ex:
        for pid, items, dt in ex.map(do_p32_batch, p32_batches):
            p32_batch_ms.append(dt)
            for it in items:
                p32_verdicts[it["id"]] = (it.get("status") or it.get("outcome"), it.get("reward"))
                if isinstance(it.get("tier1_ms"), (int, float)):
                    p32_t1_ms.append(float(it["tier1_ms"]))
                if isinstance(it.get("tier2_ms"), (int, float)) and it["tier2_ms"] > 0:
                    p32_t2_ms.append(float(it["tier2_ms"]))
    p32_wall_s = time.perf_counter() - t_p0
    p32_total = sum(len(c) for _, c in p32_batches)
    p32_mismatches = 0
    for _, cands in p32_batches:
        for c in cands:
            if p32_verdicts.get(c["id"], ("missing", None))[0] != c["_exp"]:
                p32_mismatches += 1

    health_after = http_json(f"{base_url}/health")
    rl_stats = health_after.get("rl") or health_after.get("rl_checker") or {}

    return {
        "label": label,
        "base_url": base_url,
        "register_s": round(reg_s, 3),
        "single": {
            "count": len(single_jobs),
            "wall_s": round(single_wall_s, 3),
            "throughput_ps": round(len(single_jobs) / single_wall_s, 2),
            "p50_ms": round(percentile(single_lat_ms, 50), 2),
            "p95_ms": round(percentile(single_lat_ms, 95), 2),
            "tier1_p50_ms": round(percentile(single_t1_ms, 50), 2),
            "tier1_p95_ms": round(percentile(single_t1_ms, 95), 2),
            "tier2_p50_ms": round(percentile(single_t2_ms, 50), 2),
            "tier2_p95_ms": round(percentile(single_t2_ms, 95), 2),
            "expected_mismatches": single_mismatches,
        },
        "pass32_shared_prefix": {
            "count": p32_total,
            "wall_s": round(p32_wall_s, 3),
            "throughput_ps": round(p32_total / p32_wall_s, 2),
            "batch_p50_ms": round(percentile(p32_batch_ms, 50), 2),
            "tier1_p50_ms": round(percentile(p32_t1_ms, 50), 2),
            "tier1_p95_ms": round(percentile(p32_t1_ms, 95), 2),
            "tier2_p50_ms": round(percentile(p32_t2_ms, 50), 2),
            "tier2_p95_ms": round(percentile(p32_t2_ms, 95), 2),
            "expected_mismatches": p32_mismatches,
        },
        "tier1_accepted_tier2_rejected_total": rl_stats.get("tier1_accepted_tier2_rejected_total", 0),
        "rl_health_after": rl_stats,
        "verdicts": {**single_verdicts, **p32_verdicts},
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--url", required=True)
    ap.add_argument("--label", required=True)
    ap.add_argument("--single-rounds", type=int, default=16, help="Rounds × 8 problems (default 128 proofs)")
    ap.add_argument("--concurrency", type=int, default=16)
    ap.add_argument("--compare-json", default=None, help="Optional baseline JSON to check 100% verdict parity against")
    ap.add_argument("--output", required=True)
    args = ap.parse_args()

    res = run_benchmark(args.url, args.label, args.single_rounds, args.concurrency)

    if args.compare_json:
        base = json.loads(Path(args.compare_json).read_text(encoding="utf-8"))
        b_v = base["verdicts"]
        t_v = res["verdicts"]
        diffs = []
        for k in sorted(set(b_v) | set(t_v)):
            if list(b_v.get(k, [])) != list(t_v.get(k, [])):
                diffs.append({"id": k, "baseline": b_v.get(k), "candidate": t_v.get(k)})
        res["parity_vs_baseline"] = {
            "baseline_label": base["label"],
            "total_compared": len(b_v),
            "diffs": len(diffs),
            "sample_diffs": diffs[:10],
            "single_speedup_x": round(res["single"]["throughput_ps"] / max(base["single"]["throughput_ps"], 1e-6), 2),
            "pass32_speedup_x": round(
                res["pass32_shared_prefix"]["throughput_ps"] / max(base["pass32_shared_prefix"]["throughput_ps"], 1e-6),
                2,
            ),
        }

    Path(args.output).parent.mkdir(parents=True, exist_ok=True)
    Path(args.output).write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    summary = {k: v for k, v in res.items() if k not in ("verdicts", "rl_health_after")}
    print(json.dumps(summary, indent=2))
    if res["single"]["expected_mismatches"] or res["pass32_shared_prefix"]["expected_mismatches"]:
        return 1
    if res.get("parity_vs_baseline", {}).get("diffs", 0) > 0:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
