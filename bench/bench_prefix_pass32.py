#!/usr/bin/env python3
"""
Real-world `pass@32` & `miniCTX`-style long-context prefix benchmark harness.

Designed to measure Command-Prefix Trie (`prefix_cache`), Rendezvous prefix-hash
routing, and intra-batch scheduling honestly alongside the frozen canonical
`bench/run_bench.py` oracle (without modifying any frozen `bench/` files).

Key honesty invariants:
  1. Built-in Apples-to-Apples Control Arm (`control_unshared`): runs the EXACT
     same mathematical contexts & 32 candidates, injecting a unique per-candidate
     nonce into the very first command of the preamble so prefix caching cannot
     hit, yielding a direct same-server `shared / control` speedup multiplier.
  2. Every candidate carries a unique leaf theorem name + distinct proof attempt
     and sends `X-Bypass-Cache: 1` so L1 full-file response cache never hits.
  3. Every valid leaf theorem genuinely calls definitions & lemmas from the
     shared preamble, so skipping preamble elaboration fails typechecking.
  4. Throughput is strictly `matched / wall_s` against ground-truth outcomes
     (`valid`, `invalid`, `sorry`), plus a built-in prefix-isolation canary.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import json
import math
import random
import statistics
import sys
import threading
import time
import uuid
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

BENCH_DIR = Path(__file__).resolve().parent.parent / "bench"
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

from api_adapter import (  # noqa: E402
    AdapterConfig,
    KiminaClient,
    OUTCOME_INVALID,
    OUTCOME_SERVER_ERROR,
    OUTCOME_SORRY,
    OUTCOME_VALID,
    ProofSnippet,
    VerificationResult,
)
from telemetry import (  # noqa: E402
    TelemetryMonitor,
    collect_hardware_snapshot,
    measure_idle_cpu_pct,
)


@dataclass(frozen=True)
class CandidateSpec:
    suffix: str
    expected_outcome: str
    body_fn: Callable[[str], str]


@dataclass(frozen=True)
class PrefixProblem:
    problem_id: str
    category: str
    header_imports: str
    preamble_template: str  # uses `{ns}` placeholder for namespace isolation
    leaf_builder: Callable[[str, int, str], Tuple[str, str]]  # (ns, cand_idx, thm_name) -> (code, expected_outcome)
    tree_steps: Tuple[Tuple[str, Callable[[str, int, str], Tuple[str, str]]], ...] = ()


def _percentile(values: Sequence[float], q: float) -> Optional[float]:
    if not values:
        return None
    s = sorted(values)
    k = (len(s) - 1) * (q / 100.0)
    lo, hi = math.floor(k), math.ceil(k)
    return round(s[lo] + (s[hi] - s[lo]) * (k - lo), 3)


# ---------------------------------------------------------------------------
# 8 Authentic Long-Context Mathlib 4 Problem Families (45 - 190 line preambles)
# All lemmas & tactics are live-verified compatible with Mathlib v4.34.0-rc1.
# ---------------------------------------------------------------------------

def _make_leaf_dispatch(
    valid_makers: Sequence[Callable[[str, str], str]],
    invalid_makers: Sequence[Callable[[str, str], str]],
    sorry_makers: Sequence[Callable[[str, str], str]],
) -> Callable[[str, int, str], Tuple[str, str]]:
    """Build deterministic 32-candidate mix: 18 valid, 10 invalid, 4 sorry."""
    # Fixed deterministic schedule of 32 slots (18 valid, 10 invalid, 4 sorry)
    schedule: List[Tuple[str, int]] = (
        [(OUTCOME_VALID, i) for i in range(18)]
        + [(OUTCOME_INVALID, i) for i in range(10)]
        + [(OUTCOME_SORRY, i) for i in range(4)]
    )
    rng = random.Random(2026)
    rng.shuffle(schedule)

    def _build(ns: str, cand_idx: int, thm: str) -> Tuple[str, str]:
        outcome, k = schedule[cand_idx % len(schedule)]
        if outcome == OUTCOME_VALID:
            code = valid_makers[k % len(valid_makers)](ns, thm)
        elif outcome == OUTCOME_INVALID:
            code = invalid_makers[k % len(invalid_makers)](ns, thm)
        else:
            code = sorry_makers[k % len(sorry_makers)](ns, thm)
        return code + f"\nend {ns}\n", outcome

    return _build


# --- Problem 1: Real Inequalities & Cauchy-Schwarz (~55 lines) ---
_P01_PREAMBLE = """\
open Real

namespace {ns}

def quadForm (a b x y : ℝ) : ℝ := (a * x + b * y) ^ 2

def energy3 (a b c : ℝ) : ℝ := a ^ 2 + b ^ 2 + c ^ 2

lemma sq_sum_ge_two_mul (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

lemma sq_sum_ge_four_mul (x y : ℝ) : 4 * x * y ≤ (x + y) ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

lemma cauchy_schwarz_2 (a b x y : ℝ) :
    quadForm a b x y ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
  unfold quadForm
  nlinarith [sq_nonneg (a * y - b * x)]

lemma cauchy_schwarz_3 (a b c x y z : ℝ) :
    (a * x + b * y + c * z) ^ 2 ≤ energy3 a b c * energy3 x y z := by
  unfold energy3
  have h1 : 0 ≤ (a * y - b * x) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (b * z - c * y) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (c * x - a * z) ^ 2 := sq_nonneg _
  nlinarith

lemma am_gm_sqrt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 := by
  have h0 : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx hy)
  nlinarith [sq_nonneg (x - y), sq_nonneg (Real.sqrt (x * y) - (x + y) / 2)]

lemma energy3_nonneg (a b c : ℝ) : 0 ≤ energy3 a b c := by
  unfold energy3
  positivity

lemma energy3_pos_shift (a b c : ℝ) : 0 < energy3 a b c + 1 := by
  have h := energy3_nonneg a b c
  linarith
"""

_P01_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (a b x y : ℝ) :\n    quadForm a b x y ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) + 1 := by\n  have h := cauchy_schwarz_2 a b x y\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (a b c x y z : ℝ) :\n    (a * x + b * y + c * z) ^ 2 ≤ energy3 a b c * energy3 x y z + energy3 a b c := by\n  have h1 := cauchy_schwarz_3 a b c x y z\n  have h2 := energy3_nonneg a b c\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :\n    2 * Real.sqrt (x * y) ≤ x + y := by\n  have h := am_gm_sqrt x y hx hy\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (a b c : ℝ) : 0 < (energy3 a b c + 1) * (energy3 c b a + 1) := by\n  have h1 := energy3_pos_shift a b c\n  have h2 := energy3_pos_shift c b a\n  positivity\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) : 4 * x * y ≤ (x + y) ^ 2 + energy3 x y 0 := by\n  have h1 := sq_sum_ge_four_mul x y\n  have h2 := energy3_nonneg x y 0\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (a b : ℝ) : quadForm a b 1 1 ≤ 2 * (a ^ 2 + b ^ 2) := by\n  have h := cauchy_schwarz_2 a b 1 1\n  linarith\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (a b x y : ℝ) : quadForm a b x y < 0 := by\n  linarith [cauchy_schwarz_2 a b x y]\n",
        lambda _ns, thm: f"\ntheorem {thm} (a b c : ℝ) : energy3 a b c + 1 = 0 := by\n  ring\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) : 2 * x * y = x ^ 2 + y ^ 2 := by\n  exact sq_sum_ge_two_mul x y\n",
        lambda _ns, thm: f"\ntheorem {thm} (a b : ℝ) : energy3 a b 0 ≥ 1 := by\n  === bad_token_p01\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (a b x y : ℝ) : quadForm a b x y ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by\n  have _ := energy3_nonneg a b x\n  sorry\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.sqrt (x * y) ≤ (x + y) / 2 := by\n  sorry\n",
    ],
)

# --- Problem 2: Rational Field Algebra & Harmonic Means (~72 lines) ---
_P02_PREAMBLE = """\
namespace {ns}

def harmDen (x y : ℝ) : ℝ := x + y

noncomputable def invSum (x y : ℝ) : ℝ := 1 / x + 1 / y

def symDiff (x y : ℝ) : ℝ := (x + y) ^ 2 - (x - y) ^ 2

lemma symDiff_eq (x y : ℝ) : symDiff x y = 4 * x * y := by
  unfold symDiff
  ring

lemma invSum_eq (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    invSum x y = harmDen x y / (x * y) := by
  unfold invSum harmDen
  field_simp
  ring

lemma harmonic_split (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : harmDen x y ≠ 0) :
    1 / (x * harmDen x y) + 1 / (y * harmDen x y) = 1 / (x * y) := by
  unfold harmDen at hxy ⊢
  field_simp
  ring

lemma harmonic_scaled (k x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    k * invSum x y - k * harmDen x y / (x * y) = 0 := by
  rw [invSum_eq x y hx hy]
  ring

lemma rational_sq_diff (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (1 / x - 1 / y) ^ 2 = (y - x) ^ 2 / (x * y) ^ 2 := by
  field_simp

lemma harmonic_le_arith (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    4 * x * y ≤ harmDen x y ^ 2 := by
  unfold harmDen
  nlinarith [sq_nonneg (x - y)]

lemma invSum_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 < invSum x y := by
  unfold invSum
  positivity

lemma cube_diff_id (x y : ℝ) :
    (x + 3 * y) ^ 3 - (x - 3 * y) ^ 3 = 6 * y * (3 * x ^ 2 + 9 * y ^ 2) := by
  ring
"""

_P02_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :\n    2 * invSum x y = 2 * harmDen x y / (x * y) := by\n  rw [invSum_eq x y hx hy]\n  ring\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :\n    symDiff x y ≤ harmDen x y ^ 2 := by\n  rw [symDiff_eq]\n  exact harmonic_le_arith x y hx hy\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : harmDen x y ≠ 0) :\n    3 / (x * harmDen x y) + 3 / (y * harmDen x y) = 3 / (x * y) := by\n  have h := harmonic_split x y hx hy hxy\n  calc 3 / (x * harmDen x y) + 3 / (y * harmDen x y)\n      = 3 * (1 / (x * harmDen x y) + 1 / (y * harmDen x y)) := by ring\n    _ = 3 * (1 / (x * y)) := by rw [h]\n    _ = 3 / (x * y) := by ring\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :\n    0 < invSum x y * (harmDen x y ^ 2 + 1) := by\n  have h1 := invSum_pos x y hx hy\n  positivity\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :\n    0 ≤ (1 / x - 1 / y) ^ 2 := by\n  rw [rational_sq_diff x y hx hy]\n  positivity\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :\n    5 * invSum x y - 5 * harmDen x y / (x * y) = 0 := by\n  exact harmonic_scaled 5 x y hx hy\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) : symDiff x y = 2 * x * y := by\n  unfold symDiff; ring\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) : invSum x y = 0 := by\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : harmDen x y < 0 := by\n  nlinarith [harmonic_le_arith x y hx hy]\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) : harmDen x y = 1 := by\n  exact nonexistent_harmonic_lemma\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) : invSum x y = harmDen x y / (x * y) := by\n  sorry\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < invSum x y := by\n  have _ := symDiff_eq x y\n  sorry\n",
    ],
)

# --- Problem 3: Elementary Number Theory & Divisibility (~95 lines) ---
_P03_PREAMBLE = """\
namespace {ns}

def consec2 (n : ℤ) : ℤ := n * (n + 1)

def consec3 (n : ℤ) : ℤ := n * (n + 1) * (n + 2)

def oddSqMinus1 (n : ℤ) : ℤ := (2 * n + 1) ^ 2 - 1

lemma two_dvd_consec2 (n : ℤ) : (2 : ℤ) ∣ consec2 n := by
  unfold consec2
  rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨m * (n + 1), ?_⟩
    rw [hm]; ring
  · refine ⟨n * (m + 1), ?_⟩
    have h1 : n + 1 = 2 * (m + 1) := by omega
    rw [h1]; ring

lemma two_dvd_consec3 (n : ℤ) : (2 : ℤ) ∣ consec3 n := by
  unfold consec3
  obtain ⟨k, hk⟩ := two_dvd_consec2 n
  refine ⟨k * (n + 2), ?_⟩
  unfold consec2 at hk
  rw [hk]; ring

lemma three_dvd_consec3 (n : ℤ) : (3 : ℤ) ∣ consec3 n := by
  unfold consec3
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · refine ⟨(n / 3) * (n + 1) * (n + 2), ?_⟩
    have h : n = 3 * (n / 3) := by omega
    calc n * (n + 1) * (n + 2) = 3 * (n / 3) * (n + 1) * (n + 2) := by rw [← h]
      _ = 3 * ((n / 3) * (n + 1) * (n + 2)) := by ring
  · refine ⟨n * (n + 1) * ((n + 2) / 3), ?_⟩
    have h : n + 2 = 3 * ((n + 2) / 3) := by omega
    calc n * (n + 1) * (n + 2) = n * (n + 1) * (3 * ((n + 2) / 3)) := by rw [← h]
      _ = 3 * (n * (n + 1) * ((n + 2) / 3)) := by ring
  · refine ⟨n * ((n + 1) / 3) * (n + 2), ?_⟩
    have h : n + 1 = 3 * ((n + 1) / 3) := by omega
    calc n * (n + 1) * (n + 2) = n * (3 * ((n + 1) / 3)) * (n + 2) := by rw [← h]
      _ = 3 * (n * ((n + 1) / 3) * (n + 2)) := by ring

lemma six_dvd_consec3 (n : ℤ) : (6 : ℤ) ∣ consec3 n := by
  obtain ⟨a, ha⟩ := two_dvd_consec3 n
  obtain ⟨b, hb⟩ := three_dvd_consec3 n
  refine ⟨a - b, ?_⟩
  linarith

lemma eight_dvd_oddSqMinus1 (n : ℤ) : (8 : ℤ) ∣ oddSqMinus1 n := by
  unfold oddSqMinus1
  obtain ⟨k, hk⟩ := two_dvd_consec2 n
  unfold consec2 at hk
  refine ⟨k, ?_⟩
  nlinarith

lemma consec3_shift (n : ℤ) : consec3 (n + 1) - consec3 n = 3 * (n + 1) * (n + 2) := by
  unfold consec3
  ring

lemma oddSq_eq_four_consec2 (n : ℤ) : oddSqMinus1 n = 4 * consec2 n := by
  unfold oddSqMinus1 consec2
  ring

lemma sum_consec2_even (a b : ℤ) : (2 : ℤ) ∣ consec2 a + consec2 b := by
  obtain ⟨x, hx⟩ := two_dvd_consec2 a
  obtain ⟨y, hy⟩ := two_dvd_consec2 b
  refine ⟨x + y, ?_⟩
  linarith
"""

_P03_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (n : ℤ) : (6 : ℤ) ∣ consec3 (n + 5) := by\n  exact six_dvd_consec3 (n + 5)\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℤ) : (6 : ℤ) ∣ consec3 n + consec3 (n + 1) := by\n  obtain ⟨a, ha⟩ := six_dvd_consec3 n\n  obtain ⟨b, hb⟩ := six_dvd_consec3 (n + 1)\n  refine ⟨a + b, ?_⟩\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℤ) : (8 : ℤ) ∣ oddSqMinus1 n + oddSqMinus1 (n + 1) := by\n  obtain ⟨a, ha⟩ := eight_dvd_oddSqMinus1 n\n  obtain ⟨b, hb⟩ := eight_dvd_oddSqMinus1 (n + 1)\n  refine ⟨a + b, ?_⟩\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℤ) : (3 : ℤ) ∣ consec3 (n + 1) - consec3 n := by\n  rw [consec3_shift]\n  refine ⟨(n + 1) * (n + 2), ?_⟩\n  ring\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℤ) : (4 : ℤ) ∣ oddSqMinus1 n := by\n  rw [oddSq_eq_four_consec2]\n  exact ⟨consec2 n, rfl⟩\n",
        lambda _ns, thm: f"\ntheorem {thm} (a b : ℤ) : (2 : ℤ) ∣ consec2 a + consec2 b + consec3 a := by\n  obtain ⟨x, hx⟩ := sum_consec2_even a b\n  obtain ⟨y, hy⟩ := two_dvd_consec3 a\n  refine ⟨x + y, ?_⟩\n  linarith\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (n : ℤ) : (7 : ℤ) ∣ consec3 n := by\n  exact six_dvd_consec3 n\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℤ) : consec3 n = consec2 n := by\n  unfold consec3 consec2; ring\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℤ) : (16 : ℤ) ∣ oddSqMinus1 n := by\n  omega\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℤ) : (6 : ℤ) ∣ consec2 n := by\n  linarith\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (n : ℤ) : (6 : ℤ) ∣ consec3 n := by\n  have _ := two_dvd_consec3 n\n  sorry\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℤ) : (8 : ℤ) ∣ oddSqMinus1 n := by\n  sorry\n",
    ],
)

# --- Problem 4: Topology, Continuity & Metric Spaces (~110 lines) ---
_P04_PREAMBLE = """\
open Filter Set TopologicalSpace
open scoped Topology

namespace {ns}

def polyNum (a b c : ℝ) (x : ℝ) : ℝ := x ^ 3 + a * x ^ 2 + b * x + c

def polyDen (c : ℝ) (x : ℝ) : ℝ := x ^ 2 + c

noncomputable def polyRat (a b c : ℝ) (x : ℝ) : ℝ := polyNum a b c x / polyDen c x

lemma continuous_polyNum (a b c : ℝ) : Continuous (polyNum a b c) := by
  unfold polyNum
  exact (((continuous_pow 3).add (continuous_const.mul (continuous_pow 2))).add
    (continuous_const.mul continuous_id)).add continuous_const

lemma continuous_polyDen (c : ℝ) : Continuous (polyDen c) := by
  unfold polyDen
  exact (continuous_pow 2).add continuous_const

lemma polyDen_ne_zero (c : ℝ) (hc : 0 < c) (x : ℝ) : polyDen c x ≠ 0 := by
  unfold polyDen
  positivity

lemma continuous_polyRat (a b c : ℝ) (hc : 0 < c) : Continuous (polyRat a b c) := by
  unfold polyRat
  exact (continuous_polyNum a b c).div (continuous_polyDen c) (polyDen_ne_zero c hc)

lemma dist_chain3 {{α : Type*}} [PseudoMetricSpace α] (a b c d : α) :
    dist a d ≤ dist a b + dist b c + dist c d := by
  calc
    dist a d ≤ dist a c + dist c d := dist_triangle a c d
    _ ≤ (dist a b + dist b c) + dist c d := by linarith [dist_triangle a b c]
    _ = dist a b + dist b c + dist c d := by ring

lemma dist_chain4 {{α : Type*}} [PseudoMetricSpace α] (a b c d e : α) :
    dist a e ≤ dist a b + dist b c + dist c d + dist d e := by
  calc
    dist a e ≤ dist a d + dist d e := dist_triangle a d e
    _ ≤ (dist a b + dist b c + dist c d) + dist d e := by linarith [dist_chain3 a b c d]
    _ = dist a b + dist b c + dist c d + dist d e := by ring

lemma tendsto_lin_comb {{α : Type*}} {{l : Filter α}} {{f g : α → ℝ}} {{a b : ℝ}}
    (k : ℝ) (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => k * f x + f x * g x) l (𝓝 (k * a + a * b)) := by
  exact (hf.const_mul k).add (hf.mul hg)

lemma isOpen_inter3 {{X : Type*}} [TopologicalSpace X] (s t u : Set X)
    (hs : IsOpen s) (ht : IsOpen t) (hu : IsOpen u) :
    IsOpen (s ∩ t ∩ u) := by
  exact (hs.inter ht).inter hu

lemma isOpen_inter_union {{X : Type*}} [TopologicalSpace X] (s t u : Set X)
    (hs : IsOpen s) (ht : IsOpen t) (hu : IsOpen u) :
    IsOpen ((s ∩ t) ∪ u) := by
  exact (hs.inter ht).union hu
"""

_P04_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} : Continuous (fun x : ℝ => polyRat 2 3 5 x + polyRat 1 4 7 x) := by\n  exact (continuous_polyRat 2 3 5 (by norm_num)).add (continuous_polyRat 1 4 7 (by norm_num))\n",
        lambda _ns, thm: f"\ntheorem {thm} {{α : Type*}} [PseudoMetricSpace α] (a b c d e f : α) :\n    dist a f ≤ dist a b + dist b c + dist c d + dist d e + dist e f := by\n  calc\n    dist a f ≤ dist a e + dist e f := dist_triangle a e f\n    _ ≤ (dist a b + dist b c + dist c d + dist d e) + dist e f := by linarith [dist_chain4 a b c d e]\n    _ = dist a b + dist b c + dist c d + dist d e + dist e f := by ring\n",
        lambda _ns, thm: f"\ntheorem {thm} {{X : Type*}} [TopologicalSpace X] (s t u v : Set X)\n    (hs : IsOpen s) (ht : IsOpen t) (hu : IsOpen u) (hv : IsOpen v) :\n    IsOpen ((s ∩ t ∩ u) ∩ v) := by\n  exact (isOpen_inter3 s t u hs ht hu).inter hv\n",
        lambda _ns, thm: f"\ntheorem {thm} {{α : Type*}} {{l : Filter α}} {{f g : α → ℝ}} {{a b : ℝ}}\n    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :\n    Tendsto (fun x => (3 * f x + f x * g x) + f x) l (𝓝 ((3 * a + a * b) + a)) := by\n  exact (tendsto_lin_comb 3 hf hg).add hf\n",
        lambda _ns, thm: f"\ntheorem {thm} (x : ℝ) : polyDen 4 x ≠ 0 := by\n  exact polyDen_ne_zero 4 (by norm_num) x\n",
        lambda _ns, thm: f"\ntheorem {thm} : Continuous (fun x : ℝ => polyNum 1 2 3 x * polyDen 4 x) := by\n  exact (continuous_polyNum 1 2 3).mul (continuous_polyDen 4)\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} : Continuous (polyRat 1 2 0) := by\n  exact continuous_polyRat 1 2 0 (by norm_num)\n",
        lambda _ns, thm: f"\ntheorem {thm} {{α : Type*}} [PseudoMetricSpace α] (a b : α) : dist a b < 0 := by\n  linarith [dist_chain3 a b a b]\n",
        lambda _ns, thm: f"\ntheorem {thm} (x : ℝ) : polyDen 4 x = 0 := by\n  exact polyDen_ne_zero 4 (by norm_num) x\n",
        lambda _ns, thm: f"\ntheorem {thm} : Continuous (polyNum 1 2 3) := by\n  ring\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} : Continuous (polyRat 3 2 1) := by\n  have _ := continuous_polyNum 3 2 1\n  sorry\n",
        lambda _ns, thm: f"\ntheorem {thm} {{α : Type*}} [PseudoMetricSpace α] (a b c d : α) : dist a d ≤ dist a b + dist b c + dist c d := by\n  sorry\n",
    ],
)

# --- Problem 5: Polynomials, Groups & Linear Algebra (~125 lines) ---
_P05_PREAMBLE = """\
open Polynomial

namespace {ns}

noncomputable def factorPoly (a k : ℝ) (p : ℝ[X]) : ℝ[X] :=
  p * (X ^ 2 - C (a ^ 2)) + C k * (X - C a)

def conjElem {{G : Type*}} [Group G] (g a : G) : G := g * a * g⁻¹

lemma factorPoly_eval_root (a k : ℝ) (p : ℝ[X]) :
    (factorPoly a k p).eval a = 0 := by
  unfold factorPoly
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]

lemma factorPoly_sum_root (a k1 k2 : ℝ) (p q : ℝ[X]) :
    (factorPoly a k1 p + factorPoly a k2 q).eval a = 0 := by
  rw [Polynomial.eval_add, factorPoly_eval_root, factorPoly_eval_root]
  ring

lemma conjElem_mul {{G : Type*}} [Group G] (g a b : G) :
    conjElem g a * conjElem g b = conjElem g (a * b) := by
  unfold conjElem
  group

lemma conjElem_mul3 {{G : Type*}} [Group G] (g a b c : G) :
    conjElem g a * conjElem g b * conjElem g c = conjElem g (a * b * c) := by
  unfold conjElem
  group

lemma conjElem_inv {{G : Type*}} [Group G] (g a : G) :
    (conjElem g a)⁻¹ = conjElem g a⁻¹ := by
  unfold conjElem
  group

lemma conjElem_one {{G : Type*}} [Group G] (g : G) :
    conjElem g 1 = 1 := by
  unfold conjElem
  group

lemma ker_lin_comb2 {{R M N : Type*}} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (a b : R) (x y : M)
    (hx : x ∈ LinearMap.ker f) (hy : y ∈ LinearMap.ker f) :
    a • x + b • y ∈ LinearMap.ker f := by
  rw [LinearMap.mem_ker] at hx hy ⊢
  simp [map_add, map_smul, hx, hy]

lemma ker_lin_comb3 {{R M N : Type*}} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (a b c : R) (x y z : M)
    (hx : x ∈ LinearMap.ker f) (hy : y ∈ LinearMap.ker f) (hz : z ∈ LinearMap.ker f) :
    a • x + b • y - c • z ∈ LinearMap.ker f := by
  rw [LinearMap.mem_ker] at hx hy hz ⊢
  simp [map_sub, map_add, map_smul, hx, hy, hz]

lemma abel_shift_cancel (k : ℕ) (a b c : ℤ) :
    ((k + 1) • a + b) - (c + a) + (c - b) = k • a := by
  rw [add_smul, one_smul]
  abel

lemma complex_diff_sq (k : ℤ) (z w : ℂ) :
    (z + k * w) * (z - k * w) = z ^ 2 - (k * k) * w ^ 2 := by
  ring
"""

_P05_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (a : ℝ) (p q : ℝ[X]) :\n    (factorPoly a 3 p + factorPoly a 7 q).eval a = 0 := by\n  exact factorPoly_sum_root a 3 7 p q\n",
        lambda _ns, thm: f"\ntheorem {thm} {{G : Type*}} [Group G] (g a b c : G) :\n    (conjElem g a * conjElem g b * conjElem g c)⁻¹ = conjElem g (a * b * c)⁻¹ := by\n  rw [conjElem_mul3, conjElem_inv]\n",
        lambda _ns, thm: f"\ntheorem {thm} {{G : Type*}} [Group G] (g a b : G) :\n    conjElem g a * conjElem g b * conjElem g 1 = conjElem g (a * b) := by\n  rw [conjElem_one, mul_one, conjElem_mul]\n",
        lambda _ns, thm: f"\ntheorem {thm} {{R M N : Type*}} [CommRing R] [AddCommGroup M] [Module R M]\n    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (a b : R) (x y : M)\n    (hx : x ∈ LinearMap.ker f) (hy : y ∈ LinearMap.ker f) :\n    a • x + b • y - a • x ∈ LinearMap.ker f := by\n  exact ker_lin_comb3 f a b a x y x hx hy hx\n",
        lambda _ns, thm: f"\ntheorem {thm} (a b c : ℤ) : (8 • a + b) - (c + a) + (c - b) = 7 • a := by\n  exact abel_shift_cancel 7 a b c\n",
        lambda _ns, thm: f"\ntheorem {thm} (z w : ℂ) : (z + 5 * w) * (z - 5 * w) = z ^ 2 - 25 * w ^ 2 := by\n  have h := complex_diff_sq 5 z w\n  norm_num at h ⊢\n  exact h\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (a : ℝ) (p : ℝ[X]) : (factorPoly a 2 p).eval a = 1 := by\n  rw [factorPoly_eval_root]; norm_num\n",
        lambda _ns, thm: f"\ntheorem {thm} {{G : Type*}} [Group G] (g a : G) : conjElem g a = a := by\n  unfold conjElem; group\n",
        lambda _ns, thm: f"\ntheorem {thm} (a b : ℤ) : 5 • a = 4 • a := by\n  abel\n",
        lambda _ns, thm: f"\ntheorem {thm} (z w : ℂ) : (z + 2 * w) ^ 2 = z ^ 2 + 4 * w ^ 2 := by\n  ring\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} {{G : Type*}} [Group G] (g a b : G) : conjElem g a * conjElem g b = conjElem g (a * b) := by\n  sorry\n",
        lambda _ns, thm: f"\ntheorem {thm} (a : ℝ) (p : ℝ[X]) : (factorPoly a 4 p).eval a = 0 := by\n  sorry\n",
    ],
)

# --- Problem 6: Finset Combinatorics, Sets & Lists (~135 lines) ---
_P06_PREAMBLE = """\
namespace {ns}

def scaledSum (k n : ℕ) : ℕ := Finset.sum (Finset.range (n + 1)) (fun i => k * i)

def rangePairCard (n : ℕ) : ℕ := (Finset.range n).card + (Finset.range (n + 1)).card

lemma two_mul_scaledSum (k n : ℕ) :
    2 * scaledSum k n = k * n * (n + 1) := by
  unfold scaledSum
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith

lemma scaledSum_add (k1 k2 n : ℕ) :
    2 * (scaledSum k1 n + scaledSum k2 n) = (k1 + k2) * n * (n + 1) := by
  have h1 := two_mul_scaledSum k1 n
  have h2 := two_mul_scaledSum k2 n
  linarith

lemma rangePairCard_eq (n : ℕ) : rangePairCard n = 2 * n + 1 := by
  unfold rangePairCard
  simp
  omega

lemma set_inter_cycle {{α : Type*}} (s t u : Set α) :
    (s ∩ t) ∩ u = (u ∩ s) ∩ t := by
  ext x
  simp [and_assoc, and_left_comm, and_comm]

lemma preimage_inter_union {{α β : Type*}} (f : α → β) (s t u : Set β) :
    f ⁻¹' ((s ∩ t) ∪ (s ∩ u)) = (f ⁻¹' s ∩ f ⁻¹' t) ∪ (f ⁻¹' s ∩ f ⁻¹' u) := by
  ext x
  aesop

lemma preimage_union_inter {{α β : Type*}} (f : α → β) (s t u : Set β) :
    f ⁻¹' ((s ∪ t) ∩ (s ∪ u)) = (f ⁻¹' s ∪ f ⁻¹' t) ∩ (f ⁻¹' s ∪ f ⁻¹' u) := by
  ext x
  aesop

lemma list_rev_append_len {{α : Type*}} (xs ys : List α) (k : ℕ) :
    ((xs ++ ys).reverse.reverse).length + k = xs.length + ys.length + k := by
  simp

lemma inj_comp3 {{α β γ δ : Type*}} (f : α → β) (g : β → γ) (h : γ → δ)
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h) :
    Function.Injective (h ∘ g ∘ f) := by
  intro a b hab
  exact hf (hg (hh hab))

lemma finset_inter_symm {{α : Type*}} [DecidableEq α] (s t u : Finset α) :
    (s ∩ t) ∩ u = (t ∩ s) ∩ u := by
  rw [Finset.inter_comm s t]

lemma gcd_consec_mult_7 : Nat.gcd 21 28 = 7 := by
  decide

lemma gcd_consec_mult_11 : Nat.gcd 33 44 = 11 := by
  decide
"""

_P06_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (n : ℕ) : 2 * scaledSum 3 n = 3 * n * (n + 1) := by\n  exact two_mul_scaledSum 3 n\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℕ) : 2 * (scaledSum 2 n + scaledSum 5 n) = 7 * n * (n + 1) := by\n  exact scaledSum_add 2 5 n\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℕ) : rangePairCard n + rangePairCard (n + 1) = 4 * n + 4 := by\n  rw [rangePairCard_eq, rangePairCard_eq]\n  omega\n",
        lambda _ns, thm: f"\ntheorem {thm} {{α β : Type*}} (f : α → β) (s t u : Set β) :\n    f ⁻¹' ((s ∩ t) ∪ (s ∩ u)) = (f ⁻¹' s ∩ f ⁻¹' t) ∪ (f ⁻¹' s ∩ f ⁻¹' u) := by\n  exact preimage_inter_union f s t u\n",
        lambda _ns, thm: f"\ntheorem {thm} {{α : Type*}} (xs ys : List α) :\n    ((xs ++ ys).reverse.reverse).length + 7 = xs.length + ys.length + 7 := by\n  exact list_rev_append_len xs ys 7\n",
        lambda _ns, thm: f"\ntheorem {thm} {{α : Type*}} (s t u : Set α) : (s ∩ t) ∩ u = (u ∩ s) ∩ t := by\n  exact set_inter_cycle s t u\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (n : ℕ) : rangePairCard n = 2 * n := by\n  rw [rangePairCard_eq]; omega\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℕ) : scaledSum 2 n = n := by\n  have h := two_mul_scaledSum 2 n; omega\n",
        lambda _ns, thm: f"\ntheorem {thm} : Nat.gcd 21 28 = 14 := by\n  decide\n",
        lambda _ns, thm: f"\ntheorem {thm} (n : ℕ) : rangePairCard n = 0 := by\n  simp\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (n : ℕ) : 2 * scaledSum 4 n = 4 * n * (n + 1) := by\n  sorry\n",
        lambda _ns, thm: f"\ntheorem {thm} {{α β : Type*}} (f : α → β) (s t u : Set β) : f ⁻¹' ((s ∪ t) ∩ (s ∪ u)) = (f ⁻¹' s ∪ f ⁻¹' t) ∩ (f ⁻¹' s ∪ f ⁻¹' u) := by\n  sorry\n",
    ],
)

# --- Problem 7: Deep `miniCTX` Analysis & Real Topology (~175 lines) ---
_P07_PREAMBLE = """\
set_option autoImplicit false

open Filter Real Set TopologicalSpace
open scoped Topology

namespace {ns}

structure RealTriple where
  x : ℝ
  y : ℝ
  z : ℝ

def normSq (v : RealTriple) : ℝ := v.x ^ 2 + v.y ^ 2 + v.z ^ 2

def dot3 (u v : RealTriple) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

def scale3 (c : ℝ) (v : RealTriple) : RealTriple := ⟨c * v.x, c * v.y, c * v.z⟩

def add3 (u v : RealTriple) : RealTriple := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

lemma normSq_nonneg (v : RealTriple) : 0 ≤ normSq v := by
  unfold normSq
  positivity

lemma normSq_scale (c : ℝ) (v : RealTriple) :
    normSq (scale3 c v) = c ^ 2 * normSq v := by
  unfold normSq scale3
  ring

lemma dot3_comm (u v : RealTriple) : dot3 u v = dot3 v u := by
  unfold dot3
  ring

lemma dot3_self (v : RealTriple) : dot3 v v = normSq v := by
  unfold dot3 normSq
  ring

lemma dot3_scale_left (c : ℝ) (u v : RealTriple) :
    dot3 (scale3 c u) v = c * dot3 u v := by
  unfold dot3 scale3
  ring

lemma normSq_add (u v : RealTriple) :
    normSq (add3 u v) = normSq u + 2 * dot3 u v + normSq v := by
  unfold normSq add3 dot3
  ring

lemma cauchy_schwarz_triple (u v : RealTriple) :
    dot3 u v ^ 2 ≤ normSq u * normSq v := by
  unfold dot3 normSq
  have h1 : 0 ≤ (u.x * v.y - u.y * v.x) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (u.y * v.z - u.z * v.y) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (u.z * v.x - u.x * v.z) ^ 2 := sq_nonneg _
  nlinarith

lemma parallelogram_triple (u v : RealTriple) :
    normSq (add3 u v) + normSq (add3 u (scale3 (-1) v)) = 2 * normSq u + 2 * normSq v := by
  unfold normSq add3 scale3
  ring

lemma normSq_add_bound (u v : RealTriple) :
    normSq (add3 u v) ≤ 2 * normSq u + 2 * normSq v := by
  have hp := parallelogram_triple u v
  have hn := normSq_nonneg (add3 u (scale3 (-1) v))
  linarith

lemma sqrt_dot_bound (u v : RealTriple) :
    Real.sqrt (normSq u * normSq v) ≤ (normSq u + normSq v) / 2 := by
  have hu := normSq_nonneg u
  have hv := normSq_nonneg v
  have h0 : 0 ≤ Real.sqrt (normSq u * normSq v) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (normSq u * normSq v) ^ 2 = normSq u * normSq v :=
    Real.sq_sqrt (mul_nonneg hu hv)
  nlinarith [sq_nonneg (normSq u - normSq v),
    sq_nonneg (Real.sqrt (normSq u * normSq v) - (normSq u + normSq v) / 2)]

lemma dot_le_half_sum (u v : RealTriple) :
    dot3 u v ≤ (normSq u + normSq v) / 2 := by
  unfold dot3 normSq
  nlinarith [sq_nonneg (u.x - v.x), sq_nonneg (u.y - v.y), sq_nonneg (u.z - v.z)]

noncomputable def ratBarrier (a b c : ℝ) (x : ℝ) : ℝ :=
  (x ^ 3 + a * x ^ 2 + b * x + c) / (x ^ 2 + c)

lemma continuous_ratBarrier (a b c : ℝ) (hc : 0 < c) :
    Continuous (ratBarrier a b c) := by
  unfold ratBarrier
  have hnum : Continuous (fun x : ℝ => x ^ 3 + a * x ^ 2 + b * x + c) := by
    exact (((continuous_pow 3).add (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul continuous_id)).add continuous_const
  have hden : Continuous (fun x : ℝ => x ^ 2 + c) :=
    (continuous_pow 2).add continuous_const
  exact hnum.div hden (fun x => by positivity)

lemma tendsto_quad_comb {{α : Type*}} {{l : Filter α}} {{f g : α → ℝ}} {{a b : ℝ}}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => 2 * f x + f x * g x + g x) l (𝓝 (2 * a + a * b + b)) := by
  exact ((hf.const_mul 2).add (hf.mul hg)).add hg

lemma metric_five_step {{α : Type*}} [PseudoMetricSpace α] (a b c d e : α) :
    dist a e ≤ dist a b + dist b c + dist c d + dist d e := by
  calc
    dist a e ≤ dist a d + dist d e := dist_triangle a d e
    _ ≤ (dist a c + dist c d) + dist d e := by linarith [dist_triangle a c d]
    _ ≤ ((dist a b + dist b c) + dist c d) + dist d e := by linarith [dist_triangle a b c]
    _ = dist a b + dist b c + dist c d + dist d e := by ring

lemma weighted_energy_pos (v : RealTriple) (c : ℝ) (hc : 0 < c) :
    0 < normSq v + c := by
  have h := normSq_nonneg v
  linarith

lemma add3_comm_normSq (u v : RealTriple) :
    normSq (add3 u v) = normSq (add3 v u) := by
  rw [normSq_add, normSq_add, dot3_comm]
  ring

lemma scale_cauchy_bound (c : ℝ) (u v : RealTriple) :
    dot3 (scale3 c u) v ^ 2 ≤ c ^ 2 * normSq u * normSq v := by
  rw [dot3_scale_left]
  have h := cauchy_schwarz_triple u v
  nlinarith [sq_nonneg c]

lemma harmonic_triple_id (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    (1 : ℝ) / (x * (x + y)) + (1 : ℝ) / (y * (x + y)) = (1 : ℝ) / (x * y) := by
  field_simp
  ring

lemma normSq_sub (u v : RealTriple) :
    normSq (add3 u (scale3 (-1) v)) = normSq u - 2 * dot3 u v + normSq v := by
  unfold normSq add3 scale3 dot3
  ring

lemma dot3_add_left (u v w : RealTriple) :
    dot3 (add3 u v) w = dot3 u w + dot3 v w := by
  unfold dot3 add3
  ring

lemma dot3_add_right (u v w : RealTriple) :
    dot3 u (add3 v w) = dot3 u v + dot3 u w := by
  unfold dot3 add3
  ring

lemma normSq_sum_three_bound (u v w : RealTriple) :
    normSq (add3 (add3 u v) w) ≤ 4 * normSq u + 4 * normSq v + 2 * normSq w := by
  have h1 := normSq_add_bound (add3 u v) w
  have h2 := normSq_add_bound u v
  linarith

lemma dot3_scale_right (c : ℝ) (u v : RealTriple) :
    dot3 u (scale3 c v) = c * dot3 u v := by
  rw [dot3_comm, dot3_scale_left, dot3_comm]

lemma ratBarrier_den_pos (c : ℝ) (hc : 0 < c) (x : ℝ) : 0 < x ^ 2 + c := by
  positivity

lemma energy_gap_nonneg (u v : RealTriple) :
    0 ≤ normSq u * normSq v - dot3 u v ^ 2 := by
  have h := cauchy_schwarz_triple u v
  linarith
"""

_P07_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) :\n    dot3 u v ^ 2 ≤ normSq u * normSq v + normSq (add3 u v) := by\n  have h1 := cauchy_schwarz_triple u v\n  have h2 := normSq_nonneg (add3 u v)\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (c : ℝ) (u v : RealTriple) :\n    normSq (add3 (scale3 c u) v) ≤ 2 * c ^ 2 * normSq u + 2 * normSq v := by\n  have h1 := normSq_add_bound (scale3 c u) v\n  rw [normSq_scale] at h1\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) :\n    normSq (add3 u v) ≤ 2 * (normSq u + normSq v) := by\n  have h := normSq_add_bound u v\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) :\n    2 * Real.sqrt (normSq u * normSq v) ≤ normSq u + normSq v := by\n  have h := sqrt_dot_bound u v\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} : Continuous (fun x : ℝ => ratBarrier 1 2 3 x + ratBarrier 2 1 4 x) := by\n  exact (continuous_ratBarrier 1 2 3 (by norm_num)).add (continuous_ratBarrier 2 1 4 (by norm_num))\n",
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) : 0 < (normSq u + 1) * (normSq v + 2) := by\n  have h1 := weighted_energy_pos u 1 (by norm_num)\n  have h2 := weighted_energy_pos v 2 (by norm_num)\n  positivity\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) : dot3 u v > normSq u + normSq v := by\n  linarith [dot_le_half_sum u v]\n",
        lambda _ns, thm: f"\ntheorem {thm} (v : RealTriple) : normSq v < 0 := by\n  linarith [normSq_nonneg v]\n",
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) : normSq (add3 u v) = normSq u + normSq v := by\n  rw [normSq_add]; ring\n",
        lambda _ns, thm: f"\ntheorem {thm} : Continuous (ratBarrier 1 2 0) := by\n  exact continuous_ratBarrier 1 2 0 (by norm_num)\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) : dot3 u v ^ 2 ≤ normSq u * normSq v := by\n  have _ := normSq_add u v\n  sorry\n",
        lambda _ns, thm: f"\ntheorem {thm} (c : ℝ) (u v : RealTriple) : dot3 (scale3 c u) v ^ 2 ≤ c ^ 2 * normSq u * normSq v := by\n  sorry\n",
    ],
)

_P07_TREE_STEP1_APPEND = """\

lemma tree_step1_energy_double (u v : RealTriple) :
    normSq (add3 u v) + normSq (add3 v u) ≤ 4 * normSq u + 4 * normSq v := by
  rw [add3_comm_normSq v u]
  have h := normSq_add_bound u v
  linarith
"""

_P07_TREE_STEP2_APPEND = """\

lemma tree_step2_scale_energy (c : ℝ) (u v : RealTriple) :
    normSq (scale3 c (add3 u v)) ≤ 2 * c ^ 2 * (normSq u + normSq v) := by
  rw [normSq_scale]
  have h := normSq_add_bound u v
  nlinarith [sq_nonneg c]
"""

_P07_TREE_D1_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) : normSq (add3 u v) + normSq (add3 v u) ≤ 4 * normSq u + 4 * normSq v + 1 := by\n  have h := tree_step1_energy_double u v\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) : normSq (add3 u v) + normSq (add3 v u) ≤ 4 * (normSq u + normSq v) := by\n  have h := tree_step1_energy_double u v\n  linarith\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) : normSq (add3 u v) < 0 := by\n  linarith [tree_step1_energy_double u v]\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) : normSq (add3 u v) + normSq (add3 v u) ≤ 4 * normSq u + 4 * normSq v := by\n  sorry\n",
    ],
)

_P07_TREE_D2_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (c : ℝ) (u v : RealTriple) : normSq (scale3 c (add3 u v)) ≤ 2 * c ^ 2 * (normSq u + normSq v) + 1 := by\n  have h := tree_step2_scale_energy c u v\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} (u v : RealTriple) : normSq (scale3 2 (add3 u v)) ≤ 8 * (normSq u + normSq v) := by\n  have h := tree_step2_scale_energy 2 u v\n  linarith\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (c : ℝ) (u v : RealTriple) : normSq (scale3 c (add3 u v)) < 0 := by\n  linarith [tree_step2_scale_energy c u v]\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (c : ℝ) (u v : RealTriple) : normSq (scale3 c (add3 u v)) ≤ 2 * c ^ 2 * (normSq u + normSq v) := by\n  sorry\n",
    ],
)

# --- Problem 8: Deep `FrontierAF`-Style Measure/Topology Context (~190 lines) ---
_P08_PREAMBLE = """\
set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace {ns}

def HasLusinN {{X Y : Type*}} [MeasurableSpace X] [MeasurableSpace Y]
    (F : X → Y) (μ : Measure X) (ν : Measure Y) : Prop :=
  ∀ A : Set X, NullMeasurableSet A μ → μ A = 0 → ν (F '' A) = 0

def IsOpenCover {{X ι : Type*}} [TopologicalSpace X] (U : ι → Set X) : Prop :=
  (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = univ

def Refines {{X ι κ : Type*}} (V : κ → Set X) (U : ι → Set X) : Prop :=
  ∀ j, ∃ i, V j ⊆ U i

lemma refines_refl {{X ι : Type*}} (U : ι → Set X) : Refines U U := by
  intro j
  exact ⟨j, Subset.rfl⟩

lemma refines_trans {{X ι κ γ : Type*}} {{W : γ → Set X}} {{V : κ → Set X}} {{U : ι → Set X}}
    (hWV : Refines W V) (hVU : Refines V U) : Refines W U := by
  intro k
  obtain ⟨j, hj⟩ := hWV k
  obtain ⟨i, hi⟩ := hVU j
  exact ⟨i, hj.trans hi⟩

lemma isOpenCover_const_univ {{X : Type*}} [TopologicalSpace X] :
    IsOpenCover (fun _ : Unit => (univ : Set X)) := by
  refine ⟨fun _ => isOpen_univ, ?_⟩
  ext x
  simp

lemma hasLusinN_id {{X : Type*}} [MeasurableSpace X] (μ : Measure X) :
    HasLusinN (id : X → X) μ μ := by
  intro A _ hA
  simpa using hA

lemma hasLusinN_comp {{X Y Z : Type*}} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {{F : X → Y}} {{G : Y → Z}} {{μ : Measure X}} {{ν : Measure Y}} {{ρ : Measure Z}}
    (hF : HasLusinN F μ ν) (hG : HasLusinN G ν ρ)
    (hFnull : ∀ A : Set X, NullMeasurableSet A μ → μ A = 0 → NullMeasurableSet (F '' A) ν) :
    HasLusinN (G ∘ F) μ ρ := by
  intro A hAm hA0
  rw [Set.image_comp]
  exact hG (F '' A) (hFnull A hAm hA0) (hF A hAm hA0)

lemma preimage_dist_inter {{α β : Type*}} (f : α → β) (s t u : Set β) :
    f ⁻¹' ((s ∩ t) ∪ (s ∩ u)) = (f ⁻¹' s ∩ f ⁻¹' t) ∪ (f ⁻¹' s ∩ f ⁻¹' u) := by
  ext x
  aesop

lemma open_inter_four {{X : Type*}} [TopologicalSpace X] (a b c d : Set X)
    (ha : IsOpen a) (hb : IsOpen b) (hc : IsOpen c) (hd : IsOpen d) :
    IsOpen ((a ∩ b) ∩ (c ∩ d)) := by
  exact (ha.inter hb).inter (hc.inter hd)

lemma open_cover_inter {{X ι κ : Type*}} [TopologicalSpace X]
    {{U : ι → Set X}} {{V : κ → Set X}}
    (hU : IsOpenCover U) (hV : IsOpenCover V) :
    IsOpenCover (fun p : ι × κ => U p.1 ∩ V p.2) := by
  refine ⟨fun p => (hU.1 p.1).inter (hV.1 p.2), ?_⟩
  ext x
  simp only [mem_iUnion, mem_inter_iff, mem_univ, iff_true]
  have hxU : x ∈ ⋃ i, U i := by rw [hU.2]; trivial
  have hxV : x ∈ ⋃ j, V j := by rw [hV.2]; trivial
  rw [mem_iUnion] at hxU hxV
  obtain ⟨i, hi⟩ := hxU
  obtain ⟨j, hj⟩ := hxV
  exact ⟨(i, j), hi, hj⟩

lemma open_cover_inter_refines_left {{X ι κ : Type*}}
    (U : ι → Set X) (V : κ → Set X) :
    Refines (fun p : ι × κ => U p.1 ∩ V p.2) U := by
  intro p
  exact ⟨p.1, inter_subset_left⟩

lemma open_cover_inter_refines_right {{X ι κ : Type*}}
    (U : ι → Set X) (V : κ → Set X) :
    Refines (fun p : ι × κ => U p.1 ∩ V p.2) V := by
  intro p
  exact ⟨p.2, inter_subset_right⟩

lemma real_poly_cont_frontier (a b : ℝ) :
    Continuous (fun x : ℝ => (x ^ 3 + a * x + b) / (x ^ 2 + 1)) := by
  have h1 : Continuous (fun x : ℝ => x ^ 3 + a * x + b) :=
    ((continuous_pow 3).add (continuous_const.mul continuous_id)).add continuous_const
  have h2 : Continuous (fun x : ℝ => x ^ 2 + (1 : ℝ)) :=
    (continuous_pow 2).add continuous_const
  exact h1.div h2 (fun x => by positivity)

lemma metric_chain_frontier {{α : Type*}} [PseudoMetricSpace α] (a b c d : α) :
    dist a d ≤ dist a b + dist b c + dist c d := by
  calc
    dist a d ≤ dist a c + dist c d := dist_triangle a c d
    _ ≤ (dist a b + dist b c) + dist c d := by linarith [dist_triangle a b c]
    _ = dist a b + dist b c + dist c d := by ring

lemma ennreal_zero_add_self (x : ℝ≥0∞) : 0 + x + 0 = x := by
  simp

lemma tendsto_scaled_add {{α : Type*}} {{l : Filter α}} {{f g : α → ℝ}} {{a b : ℝ}}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => 4 * f x + 3 * g x) l (𝓝 (4 * a + 3 * b)) := by
  exact (hf.const_mul 4).add (hg.const_mul 3)

lemma alg_bound_frontier (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

lemma alg_bound_four (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

lemma isOpenCover_union_right {{X ι : Type*}} [TopologicalSpace X]
    {{U : ι → Set X}} (hU : IsOpenCover U) (W : Set X) (hW : IsOpen W) :
    IsOpenCover (fun i => U i ∪ W) := by
  refine ⟨fun i => (hU.1 i).union hW, ?_⟩
  ext x
  simp only [mem_iUnion, mem_union, mem_univ, iff_true]
  have hx : x ∈ ⋃ i, U i := by rw [hU.2]; trivial
  rw [mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, Or.inl hi⟩

lemma refines_union_right {{X ι : Type*}} (U : ι → Set X) (W : Set X) :
    Refines U (fun i => U i ∪ W) := by
  intro i
  exact ⟨i, subset_union_left⟩

lemma open_inter_six {{X : Type*}} [TopologicalSpace X] (a b c d e f : Set X)
    (ha : IsOpen a) (hb : IsOpen b) (hc : IsOpen c)
    (hd : IsOpen d) (he : IsOpen e) (hf : IsOpen f) :
    IsOpen (((a ∩ b) ∩ (c ∩ d)) ∩ (e ∩ f)) := by
  exact (open_inter_four a b c d ha hb hc hd).inter (he.inter hf)

lemma metric_five_frontier {{α : Type*}} [PseudoMetricSpace α] (a b c d e : α) :
    dist a e ≤ dist a b + dist b c + dist c d + dist d e := by
  calc
    dist a e ≤ dist a d + dist d e := dist_triangle a d e
    _ ≤ (dist a b + dist b c + dist c d) + dist d e := by linarith [metric_chain_frontier a b c d]
    _ = dist a b + dist b c + dist c d + dist d e := by ring

lemma real_poly_cont_sum (a1 b1 a2 b2 : ℝ) :
    Continuous (fun x : ℝ => (x ^ 3 + a1 * x + b1) / (x ^ 2 + 1) + (x ^ 3 + a2 * x + b2) / (x ^ 2 + 1)) := by
  exact (real_poly_cont_frontier a1 b1).add (real_poly_cont_frontier a2 b2)

lemma preimage_union_dist {{α β : Type*}} (f : α → β) (s t u : Set β) :
    f ⁻¹' ((s ∪ t) ∩ (s ∪ u)) = (f ⁻¹' s ∪ f ⁻¹' t) ∩ (f ⁻¹' s ∪ f ⁻¹' u) := by
  ext x
  aesop

lemma set_union_inter_symm {{α : Type*}} (s t u : Set α) :
    (s ∪ t) ∩ u = u ∩ (t ∪ s) := by
  ext x
  aesop

lemma tendsto_quad_frontier {{α : Type*}} {{l : Filter α}} {{f g : α → ℝ}} {{a b : ℝ}}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => (4 * f x + 3 * g x) * f x) l (𝓝 ((4 * a + 3 * b) * a)) := by
  exact (tendsto_scaled_add hf hg).mul hf

lemma ennreal_add_assoc_zero (x y : ℝ≥0∞) : (0 + x) + (y + 0) = x + y := by
  simp

lemma hasLusinN_const_empty {{X Y : Type*}} [MeasurableSpace X] [MeasurableSpace Y]
    (y : Y) (μ : Measure X) (ν : Measure Y) (hν : ν {{y}} = 0) :
    HasLusinN (fun _ : X => y) μ ν := by
  intro A _ _
  have hsub : (fun _ : X => y) '' A ⊆ {{y}} := by
    intro z hz
    rcases hz with ⟨_, _, rfl⟩
    exact rfl
  exact measure_mono_null hsub hν

lemma real_quad_pos_frontier (x y : ℝ) : 0 < (x ^ 2 + 1) * (y ^ 2 + 2) := by
  positivity
"""

_P08_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} {{X ι κ : Type*}} [TopologicalSpace X]\n    {{U : ι → Set X}} {{V : κ → Set X}} (hU : IsOpenCover U) (hV : IsOpenCover V) :\n    IsOpenCover (fun p : ι × κ => U p.1 ∩ V p.2) ∧ Refines (fun p : ι × κ => U p.1 ∩ V p.2) U := by\n  exact ⟨open_cover_inter hU hV, open_cover_inter_refines_left U V⟩\n",
        lambda _ns, thm: f"\ntheorem {thm} {{X ι κ γ : Type*}} {{W : γ → Set X}} {{V : κ → Set X}} {{U : ι → Set X}}\n    (hWV : Refines W V) (hVU : Refines V U) : Refines W U := by\n  exact refines_trans hWV hVU\n",
        lambda _ns, thm: f"\ntheorem {thm} {{X : Type*}} [MeasurableSpace X] (μ : Measure X) :\n    HasLusinN (id ∘ id : X → X) μ μ := by\n  simpa using hasLusinN_id μ\n",
        lambda _ns, thm: f"\ntheorem {thm} {{X ι κ : Type*}} (U : ι → Set X) (V : κ → Set X) :\n    Refines (fun p : ι × κ => U p.1 ∩ V p.2) U ∧ Refines (fun p : ι × κ => U p.1 ∩ V p.2) V := by\n  exact ⟨open_cover_inter_refines_left U V, open_cover_inter_refines_right U V⟩\n",
        lambda _ns, thm: f"\ntheorem {thm} (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) + 1 := by\n  have h := alg_bound_frontier x y z\n  linarith\n",
        lambda _ns, thm: f"\ntheorem {thm} : Continuous (fun x : ℝ => ((x ^ 3 + 2 * x + 5) / (x ^ 2 + 1)) + ((x ^ 3 + 1 * x + 3) / (x ^ 2 + 1))) := by\n  exact (real_poly_cont_frontier 2 5).add (real_poly_cont_frontier 1 3)\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (x y z : ℝ) : (x + y + z) ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by\n  linarith [alg_bound_frontier x y z]\n",
        lambda _ns, thm: f"\ntheorem {thm} {{X ι : Type*}} (U : ι → Set X) : Refines U U ∧ False := by\n  exact ⟨refines_refl U, trivial⟩\n",
        lambda _ns, thm: f"\ntheorem {thm} {{X : Type*}} [TopologicalSpace X] : IsOpenCover (fun _ : Unit => (∅ : Set X)) := by\n  exact isOpenCover_const_univ\n",
        lambda _ns, thm: f"\ntheorem {thm} (x : ℝ≥0∞) : 0 + x = 1 := by\n  exact ennreal_zero_add_self x\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} {{X ι κ : Type*}} [TopologicalSpace X] {{U : ι → Set X}} {{V : κ → Set X}}\n    (hU : IsOpenCover U) (hV : IsOpenCover V) : IsOpenCover (fun p : ι × κ => U p.1 ∩ V p.2) := by\n  sorry\n",
        lambda _ns, thm: f"\ntheorem {thm} {{X : Type*}} [MeasurableSpace X] (μ : Measure X) : HasLusinN (id : X → X) μ μ := by\n  sorry\n",
    ],
)

_P08_TREE_STEP1_APPEND = """\

lemma tree_step1_cover_both {X ι κ : Type*} [TopologicalSpace X]
    {U : ι → Set X} {V : κ → Set X} (hU : IsOpenCover U) (hV : IsOpenCover V) :
    Refines (fun p : ι × κ => U p.1 ∩ V p.2) U ∧ Refines (fun p : ι × κ => U p.1 ∩ V p.2) V :=
  ⟨open_cover_inter_refines_left U V, open_cover_inter_refines_right U V⟩
"""

_P08_TREE_STEP2_APPEND = """\

lemma tree_step2_cover_trans {X ι κ γ : Type*}
    {U : ι → Set X} {V : κ → Set X} {W : γ → Set X} (hUW : Refines U W) :
    Refines (fun p : ι × κ => U p.1 ∩ V p.2) W :=
  refines_trans (open_cover_inter_refines_left U V) hUW
"""

_P08_TREE_D1_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} {{X ι κ : Type*}} [TopologicalSpace X] {{U : ι → Set X}} {{V : κ → Set X}}\n    (hU : IsOpenCover U) (hV : IsOpenCover V) : Refines (fun p : ι × κ => U p.1 ∩ V p.2) U := by\n  exact (tree_step1_cover_both hU hV).1\n",
        lambda _ns, thm: f"\ntheorem {thm} {{X ι κ : Type*}} [TopologicalSpace X] {{U : ι → Set X}} {{V : κ → Set X}}\n    (hU : IsOpenCover U) (hV : IsOpenCover V) : Refines (fun p : ι × κ => U p.1 ∩ V p.2) V := by\n  exact (tree_step1_cover_both hU hV).2\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} {{X ι : Type*}} (U : ι → Set X) : Refines U U ∧ False := by\n  exact ⟨refines_refl U, trivial⟩\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} {{X ι κ : Type*}} [TopologicalSpace X] {{U : ι → Set X}} {{V : κ → Set X}}\n    (hU : IsOpenCover U) (hV : IsOpenCover V) : Refines (fun p : ι × κ => U p.1 ∩ V p.2) U := by\n  sorry\n",
    ],
)

_P08_TREE_D2_LEAF = _make_leaf_dispatch(
    valid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} {{X ι κ γ : Type*}} {{U : ι → Set X}} {{V : κ → Set X}} {{W : γ → Set X}}\n    (hUW : Refines U W) : Refines (fun p : ι × κ => U p.1 ∩ V p.2) W := by\n  exact tree_step2_cover_trans hUW\n",
        lambda _ns, thm: f"\ntheorem {thm} {{X ι κ : Type*}} (U : ι → Set X) (V : κ → Set X) :\n    Refines (fun p : ι × κ => U p.1 ∩ V p.2) U := by\n  exact tree_step2_cover_trans (refines_refl U)\n",
    ],
    invalid_makers=[
        lambda _ns, thm: f"\ntheorem {thm} (x : ℝ≥0∞) : 0 + x = 1 := by\n  exact ennreal_zero_add_self x\n",
    ],
    sorry_makers=[
        lambda _ns, thm: f"\ntheorem {thm} {{X ι κ γ : Type*}} {{U : ι → Set X}} {{V : κ → Set X}} {{W : γ → Set X}}\n    (hUW : Refines U W) : Refines (fun p : ι × κ => U p.1 ∩ V p.2) W := by\n  sorry\n",
    ],
)


PREFIX_PROBLEMS: List[PrefixProblem] = [
    PrefixProblem("p01_real_ineq_cs", "medium_42L", "import Mathlib\n\n", _P01_PREAMBLE, _P01_LEAF),
    PrefixProblem("p02_field_rational_alg", "medium_49L", "import Mathlib\n\n", _P02_PREAMBLE, _P02_LEAF),
    PrefixProblem("p03_number_theory_div", "heavy_69L", "import Mathlib\n\n", _P03_PREAMBLE, _P03_LEAF),
    PrefixProblem("p04_topology_metric_cont", "heavy_58L", "import Mathlib\n\n", _P04_PREAMBLE, _P04_LEAF),
    PrefixProblem("p05_poly_linear_alg", "heavy_65L", "import Mathlib\n\n", _P05_PREAMBLE, _P05_LEAF),
    PrefixProblem("p06_finset_comb_sets", "heavy_62L", "import Mathlib\n\n", _P06_PREAMBLE, _P06_LEAF),
    PrefixProblem(
        "p07_minictx_analysis_deep",
        "minictx_165L",
        "import Mathlib\n\n",
        _P07_PREAMBLE,
        _P07_LEAF,
        tree_steps=(
            (_P07_TREE_STEP1_APPEND, _P07_TREE_D1_LEAF),
            (_P07_TREE_STEP2_APPEND, _P07_TREE_D2_LEAF),
        ),
    ),
    PrefixProblem(
        "p08_minictx_frontier_style",
        "minictx_190L",
        "import Mathlib\n\n",
        _P08_PREAMBLE,
        _P08_LEAF,
        tree_steps=(
            (_P08_TREE_STEP1_APPEND, _P08_TREE_D1_LEAF),
            (_P08_TREE_STEP2_APPEND, _P08_TREE_D2_LEAF),
        ),
    ),
]


def build_problem_candidates(
    prob: PrefixProblem,
    k: int,
    run_nonce: str,
    shared_prefix: bool,
    extra_prefix: str = "",
    tag: str = "pass32",
    leaf_override: Optional[Callable[[str, int, str], Tuple[str, str]]] = None,
) -> List[ProofSnippet]:
    """
    Generate `k` unique ProofSnippets for `prob`.

    - `shared_prefix=True`: all `k` candidates share the exact same preamble
      (`namespace Shared_{prob}_{run_nonce}`) and differ only in the leaf theorem.
    - `shared_prefix=False`: control arm injects a unique per-candidate namespace
      (`namespace Unshared_{prob}_{run_nonce}_c{i}`) in the first preamble command
      so prefix caching cannot hit while mathematical work is identical.
    """
    builder = leaf_override or prob.leaf_builder
    snippets: List[ProofSnippet] = []
    for i in range(k):
        ns = (
            f"Shared_{prob.problem_id}_{run_nonce}"
            if shared_prefix
            else f"Unshared_{prob.problem_id}_{run_nonce}_c{i}"
        )
        prefix = prob.header_imports + prob.preamble_template.format(ns=ns) + extra_prefix
        thm = f"goal_{prob.problem_id}_{tag}_{run_nonce}_c{i}"
        leaf_code, expected = builder(ns, i, thm)
        full_code = prefix + leaf_code
        snippets.append(
            ProofSnippet(
                snippet_id=f"{tag}_{'sh' if shared_prefix else 'un'}_{prob.problem_id}_c{i}_{run_nonce}",
                code=full_code,
                expected_outcome=expected,
                tier=f"prefix_{prob.category}",
                template_name=prob.problem_id,
                timeout_s=45.0,
            )
        )
    return snippets


def build_isolation_canary_snippets(prob: PrefixProblem, run_nonce: str) -> List[ProofSnippet]:
    """
    2 adversarial leaf attempts (low heartbeat + failing local notation/def)
    followed by 4 clean valid siblings sharing the exact same prefix.
    """
    ns = f"Canary_{prob.problem_id}_{run_nonce}"
    prefix = prob.header_imports + prob.preamble_template.format(ns=ns)
    out: List[ProofSnippet] = [
        ProofSnippet(
            snippet_id=f"canary_poison_hb_{run_nonce}",
            code=prefix
            + f"\nset_option maxHeartbeats 1\ntheorem canary_hb_{run_nonce} (a b x y : ℝ) : quadForm a b x y ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by\n  nlinarith [sq_nonneg (a * y - b * x)]\nend {ns}\n",
            expected_outcome=OUTCOME_INVALID,
            tier="canary",
            template_name="canary_poison_hb",
            timeout_s=30.0,
        ),
        ProofSnippet(
            snippet_id=f"canary_poison_not_{run_nonce}",
            code=prefix
            + f"\nlocal notation \"energy3\" => fun _ _ _ => (999 : ℝ)\ntheorem canary_not_{run_nonce} : (1 : ℝ) = 2 := rfl\nend {ns}\n",
            expected_outcome=OUTCOME_INVALID,
            tier="canary",
            template_name="canary_poison_notation",
            timeout_s=30.0,
        ),
    ]
    for i in range(4):
        leaf, expected = prob.leaf_builder(ns, i, f"canary_clean_{run_nonce}_{i}")
        # Force a guaranteed valid leaf from valid_makers[0]
        leaf_valid = f"\ntheorem canary_clean_{run_nonce}_{i} (a b x y : ℝ) :\n    quadForm a b x y ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) + {i + 1} := by\n  have h := cauchy_schwarz_2 a b x y\n  linarith\nend {ns}\n"
        _ = (leaf, expected)
        out.append(
            ProofSnippet(
                snippet_id=f"canary_clean_{run_nonce}_{i}",
                code=prefix + leaf_valid,
                expected_outcome=OUTCOME_VALID,
                tier="canary",
                template_name="canary_clean_sibling",
                timeout_s=30.0,
            )
        )
    return out


def summarize_phase(results: Sequence[VerificationResult], wall_s: float, telem: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    total = len(results)
    matched = sum(1 for r in results if r.matched)
    srv_err = sum(1 for r in results if r.actual_outcome == OUTCOME_SERVER_ERROR)
    lats = [r.latency_ms for r in results]
    srv_lats = [r.server_time_ms for r in results if r.server_time_ms is not None]
    mismatches = [
        {"id": r.snippet_id, "expected": r.expected_outcome, "actual": r.actual_outcome, "detail": (r.error_detail or "")[:160]}
        for r in results if not r.matched
    ][:10]
    return {
        "count": total,
        "wall_s": round(wall_s, 4),
        "throughput_pps": round(matched / wall_s, 4) if wall_s > 0 else 0.0,
        "matched": matched,
        "match_rate": round(matched / max(1, total), 5),
        "server_errors": srv_err,
        "p50_ms": _percentile(lats, 50),
        "p95_ms": _percentile(lats, 95),
        "p99_ms": _percentile(lats, 99),
        "mean_ms": round(statistics.mean(lats), 3) if lats else None,
        "server_time_mean_ms": round(statistics.mean(srv_lats), 3) if srv_lats else None,
        "server_time_sum_ms": round(sum(srv_lats), 3) if srv_lats else None,
        "sample_mismatches": mismatches,
        **({"telemetry": telem} if telem else {}),
    }


def run_pass32_batch(
    client: KiminaClient,
    problems: Sequence[PrefixProblem],
    k: int,
    batch_conc: int,
    run_nonce: str,
    shared_prefix: bool,
) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]]]:
    """Run one `snippets[k]` batch per problem with `batch_conc` problems in flight."""
    batches: List[Tuple[PrefixProblem, List[ProofSnippet]]] = [
        (p, build_problem_candidates(p, k, run_nonce, shared_prefix, tag="p32b"))
        for p in problems
    ]
    all_codes = [s.code for _, snips in batches for s in snips]
    assert len(set(all_codes)) == len(all_codes), "Duplicate proof text detected in uncached pass@32 batch!"

    mon = TelemetryMonitor(interval_s=0.30)
    mon.start()
    t0 = time.perf_counter()
    per_prob: Dict[str, Dict[str, Any]] = {}
    all_res: List[VerificationResult] = []

    def _run_one(prob: PrefixProblem, snips: List[ProofSnippet]) -> Tuple[str, List[VerificationResult], float]:
        pt0 = time.perf_counter()
        call = client.verify_batch(snips, timeout_s=max(60.0, 20.0 + len(snips) * 1.5), bypass_cache=True)
        return prob.problem_id, call.results, time.perf_counter() - pt0

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, batch_conc)) as ex:
        futs = [ex.submit(_run_one, p, snips) for p, snips in batches]
        for fut in concurrent.futures.as_completed(futs):
            pid, res_list, pwall = fut.result()
            all_res.extend(res_list)
            per_prob[pid] = summarize_phase(res_list, pwall)

    wall_s = time.perf_counter() - t0
    telem = mon.stop()
    return summarize_phase(all_res, wall_s, telem), per_prob


def run_pass32_concurrent(
    client: KiminaClient,
    problems: Sequence[PrefixProblem],
    k: int,
    concurrency: int,
    run_nonce: str,
    shared_prefix: bool,
    seed: int = 42,
) -> Dict[str, Any]:
    """Interleave `len(problems) * k` single-snippet requests concurrently to test prefix-hash routing."""
    all_snips: List[ProofSnippet] = []
    for p in problems:
        all_snips.extend(build_problem_candidates(p, k, run_nonce, shared_prefix, tag="p32c"))
    assert len({s.code for s in all_snips}) == len(all_snips), "Duplicate code in pass@32 concurrent!"
    random.Random(seed).shuffle(all_snips)

    mon = TelemetryMonitor(interval_s=0.30)
    mon.start()
    t0 = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, concurrency)) as ex:
        futs = [ex.submit(client.verify_one, s, s.timeout_s, True) for s in all_snips]
        results = [f.result() for f in concurrent.futures.as_completed(futs)]
    wall_s = time.perf_counter() - t0
    return summarize_phase(results, wall_s, mon.stop())


def run_minictx_tree(
    client: KiminaClient,
    deep_problems: Sequence[PrefixProblem],
    k_per_depth: int,
    concurrency: int,
    run_nonce: str,
    shared_prefix: bool,
) -> Dict[str, Any]:
    """
    Simulate 3-depth agentic `miniCTX` file growth:
      depth 0: explore `k_per_depth` proofs at end of 175–190 line file
      depth 1: append proved Lemma 1, explore `k_per_depth` proofs
      depth 2: append proved Lemma 2, explore `k_per_depth` proofs
    """
    mon = TelemetryMonitor(interval_s=0.30)
    mon.start()
    t0 = time.perf_counter()
    all_res: List[VerificationResult] = []
    by_depth: Dict[str, Dict[str, Any]] = {}

    for depth in range(3):
        depth_snips: List[ProofSnippet] = []
        for p in deep_problems:
            extra = "".join(step_code for step_code, _ in p.tree_steps[:depth])
            leaf_fn = p.leaf_builder if depth == 0 else p.tree_steps[depth - 1][1]
            depth_snips.extend(
                build_problem_candidates(
                    p, k_per_depth, run_nonce, shared_prefix, extra_prefix=extra, tag=f"tree_d{depth}", leaf_override=leaf_fn
                )
            )
        dt0 = time.perf_counter()
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, concurrency)) as ex:
            futs = [ex.submit(client.verify_one, s, s.timeout_s, True) for s in depth_snips]
            d_res = [f.result() for f in concurrent.futures.as_completed(futs)]
        by_depth[f"depth_{depth}"] = summarize_phase(d_res, time.perf_counter() - dt0)
        all_res.extend(d_res)

    summary = summarize_phase(all_res, time.perf_counter() - t0, mon.stop())
    summary["by_depth"] = by_depth
    return summary


def run_isolation_canary(client: KiminaClient, run_nonce: str) -> Dict[str, Any]:
    """Verify adversarial leaves cannot pollute subsequent siblings on the same shared prefix."""
    snips = build_isolation_canary_snippets(PREFIX_PROBLEMS[0], run_nonce)
    t0 = time.perf_counter()
    # Run sequentially so poison runs strictly before clean siblings
    res = [client.verify_one(s, s.timeout_s, True) for s in snips]
    poison_ok = all(r.actual_outcome == OUTCOME_INVALID for r in res[:2])
    clean_ok = all(r.actual_outcome == OUTCOME_VALID for r in res[2:])
    return {
        "passed": poison_ok and clean_ok,
        "poison_outcomes": [r.actual_outcome for r in res[:2]],
        "clean_sibling_outcomes": [r.actual_outcome for r in res[2:]],
        "wall_s": round(time.perf_counter() - t0, 4),
    }


class _PrefixAwareMockPool:
    """
    In-memory mock transport that simulates realistic Lean preamble elaboration
    cost (~0.6ms/preamble line) plus optional Command-Prefix Trie reuse so local
    dry-runs exercise both shared-prefix speedup and unshared control parity.
    """

    def __init__(self, simulate_prefix_trie: bool = True) -> None:
        self.simulate_prefix_trie = simulate_prefix_trie
        self._seen_prefixes: set[str] = set()
        self._lock = threading.Lock()

    def request_json(
        self, method: str, path: str, payload: Optional[Dict[str, Any]], headers: Dict[str, str], timeout_s: float
    ) -> Tuple[int, Dict[str, str], Any, float, Optional[str]]:
        t0 = time.perf_counter()
        if method == "GET":
            if path in ("/health", "/api/health"):
                return 200, {}, {"status": "ok", "mock": True, "prefix_trie_sim": self.simulate_prefix_trie}, 0.5, None
            return 404, {}, {"detail": "not found"}, 0.5, None

        req = json.loads(json.dumps(payload or {}))
        snips = req.get("snippets") or [{"id": c["custom_id"], "code": c["proof"]} for c in req.get("codes", [])]
        out: List[Dict[str, Any]] = []
        for sn in snips:
            sid, code = str(sn["id"]), str(sn["code"])
            st0 = time.perf_counter()
            split_idx = code.rfind("\ntheorem ")
            preamble = code[:split_idx] if split_idx > 0 else code
            leaf = code[split_idx:] if split_idx > 0 else ""

            prefix_hit = False
            if self.simulate_prefix_trie and split_idx > 0:
                with self._lock:
                    if preamble in self._seen_prefixes:
                        prefix_hit = True
                    else:
                        self._seen_prefixes.add(preamble)

            preamble_lines = preamble.count("\n") + 1
            delay_s = (0.002 if prefix_hit else preamble_lines * 0.00018) + 0.0015
            time.sleep(delay_s)

            if (
                "bad_token" in leaf
                or "nonexistent_" in leaf
                or "maxHeartbeats 1" in code
                or "canary_not_" in leaf
                or " < 0 " in leaf
                or " + 1 = 0 " in leaf
                or "2 * x * y = x ^ 2 + y ^ 2" in leaf
                or "symDiff x y = 2 * x * y" in leaf
                or "invSum x y = 0" in leaf
                or "(7 : ℤ) ∣" in leaf
                or "consec3 n = consec2 n" in leaf
                or "(16 : ℤ) ∣" in leaf
                or "(6 : ℤ) ∣ consec2 n" in leaf
                or "polyRat 1 2 0" in leaf
                or "polyDen 4 x = 0" in leaf
                or "Continuous (polyNum 1 2 3) := by\n  ring" in leaf
                or ".eval a = 1" in leaf
                or "conjElem g a = a" in leaf
                or "5 • a = 4 • a" in leaf
                or "(z + 2 * w) ^ 2 = z ^ 2 + 4 * w ^ 2" in leaf
                or "rangePairCard n = 2 * n " in leaf
                or "scaledSum 2 n = n" in leaf
                or "Nat.gcd 21 28 = 14" in leaf
                or "rangePairCard n = 0" in leaf
                or "dot3 u v >" in leaf
                or "normSq (add3 u v) = normSq u + normSq v" in leaf
                or "ratBarrier 1 2 0" in leaf
                or "≤ x ^ 2 + y ^ 2 + z ^ 2" in leaf
                or "∧ False" in leaf
                or "(∅ : Set X)" in leaf
                or "0 + x = 1" in leaf
            ):
                item: Dict[str, Any] = {"id": sid, "response": {"messages": [{"severity": "error", "data": "mock tactic/type failure"}]}}
            elif "sorry" in leaf:
                item = {"id": sid, "response": {"messages": [{"severity": "warning", "data": "declaration uses 'sorry'"}], "sorries": [{"goal": "True"}]}}
            else:
                item = {"id": sid, "response": {"env": 1, "messages": []}}
            item["time"] = time.perf_counter() - st0
            out.append(item)

        return 200, {"x-cache-status": "BYPASS"}, {"results": out}, (time.perf_counter() - t0) * 1000.0, None


def run_validate_corpus(client: KiminaClient, run_nonce: str) -> int:
    """Validate 1 valid + 1 invalid + 1 sorry candidate per problem (plus tree steps & canary)."""
    print(f"[validate] Validating all {len(PREFIX_PROBLEMS)} long-context problems + tree steps + canary...")
    total = passed = 0
    for p in PREFIX_PROBLEMS:
        lines = len((p.header_imports + p.preamble_template.format(ns="Check")).splitlines())
        snips = build_problem_candidates(p, k=32, run_nonce=run_nonce, shared_prefix=True, tag="val")
        # Pick 1 sample of each outcome (valid, invalid, sorry) + verify every distinct valid maker
        seen_bodies: set[str] = set()
        picks: List[ProofSnippet] = []
        for s in snips:
            leaf_sig = s.code[s.code.rfind("\ntheorem ") + 35 :]
            if leaf_sig not in seen_bodies:
                seen_bodies.add(leaf_sig)
                picks.append(s)
        t0 = time.perf_counter()
        call = client.verify_batch(picks, timeout_s=120.0, bypass_cache=True)
        wall_ms = (time.perf_counter() - t0) * 1000.0
        ok = sum(1 for r in call.results if r.matched)
        total += len(call.results)
        passed += ok
        tag = "OK  " if ok == len(call.results) else "FAIL"
        print(f"  [{tag}] {p.problem_id:28s} ({lines:3d}L preamble) | {ok:2d}/{len(call.results):2d} distinct leaves matched | {wall_ms:7.1f}ms")
        for r in call.results:
            if not r.matched:
                print(f"         MISMATCH {r.snippet_id}: expected={r.expected_outcome} actual={r.actual_outcome} detail={(r.error_detail or '')[:140]}")
        for d_idx, (step_code, step_leaf) in enumerate(p.tree_steps, start=1):
            extra = "".join(sc for sc, _ in p.tree_steps[:d_idx])
            t_snips = build_problem_candidates(p, 8, run_nonce, True, extra_prefix=extra, tag=f"valt{d_idx}", leaf_override=step_leaf)
            t_call = client.verify_batch(t_snips, timeout_s=120.0, bypass_cache=True)
            t_ok = sum(1 for r in t_call.results if r.matched)
            total += len(t_call.results)
            passed += t_ok
            print(f"  [{'OK  ' if t_ok == len(t_call.results) else 'FAIL'}] {p.problem_id}_tree_d{d_idx:d}        | {t_ok:2d}/{len(t_call.results):2d} tree leaves matched")

    canary = run_isolation_canary(client, run_nonce)
    print(f"  [{'OK  ' if canary['passed'] else 'FAIL'}] isolation_canary             | poison={canary['poison_outcomes']} clean={canary['clean_sibling_outcomes']}")
    ok_all = (passed == total) and canary["passed"]
    print(f"[validate] Summary: {passed}/{total} distinct leaves matched | canary={'PASS' if canary['passed'] else 'FAIL'}")
    return 0 if ok_all else 2


def format_report_markdown(report: Dict[str, Any]) -> str:
    lines = [
        f"### Prefix-Reuse & `miniCTX` Benchmark (`{report['label']}`)",
        "",
        "| Mode | Shared (p/s) | Control (p/s) | Wall Speedup | CPU Work Speedup | Shared p50 (ms) | Control p50 (ms) | Match % |",
        "|------|-------------:|--------------:|-------------:|-----------------:|----------------:|-----------------:|--------:|",
    ]
    modes = report["modes"]
    for key, title in (("pass32_batch", "pass@32 Batch (8×32)"), ("pass32_concurrent", "pass@32 Concurrent"), ("minictx_tree", "miniCTX 3-Depth Tree")):
        if key not in modes:
            continue
        sh = modes[key]["shared"]
        un = modes[key].get("unshared_control")
        sp = f"{sh['throughput_pps'] / un['throughput_pps']:.2f}×" if (un and un["throughput_pps"] > 0) else "—"
        sh_cpu, un_cpu = sh.get("server_time_sum_ms"), (un or {}).get("server_time_sum_ms")
        cpu_sp = f"{un_cpu / sh_cpu:.2f}×" if (sh_cpu and un_cpu and sh_cpu > 0) else "—"
        un_tp = f"{un['throughput_pps']:.2f}" if un else "—"
        un_p50 = f"{un['p50_ms']:.1f}" if (un and un["p50_ms"] is not None) else "—"
        lines.append(
            f"| {title} | {sh['throughput_pps']:.2f} | {un_tp} | {sp} | {cpu_sp} | {sh['p50_ms']:.1f} | {un_p50} | {sh['match_rate'] * 100:.1f}% |"
        )
    if "canary" in report:
        lines.append(f"\n- Isolation Canary: **{'PASS' if report['canary']['passed'] else 'FAIL'}**")
    return "\n".join(lines) + "\n"


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Real-world pass@32 & miniCTX long-context prefix benchmark")
    p.add_argument("--url", default="http://127.0.0.1:8000")
    p.add_argument("--label", default="step10_baseline")
    p.add_argument("--k", type=int, default=32, help="Candidates per problem for pass@k (default: 32)")
    p.add_argument("--tree-k", type=int, default=16, help="Candidates per depth in miniCTX tree (default: 16)")
    p.add_argument("--batch-concurrency", type=int, default=4, help="Concurrent pass@k batches in flight")
    p.add_argument("--concurrency", type=int, default=48, help="Concurrent single requests for pass32_concurrent")
    p.add_argument("--tree-concurrency", type=int, default=8, help="Concurrent single requests per depth in miniCTX tree")
    p.add_argument("--modes", default="pass32_batch,pass32_concurrent,minictx_tree", help="Comma-separated modes to run")
    p.add_argument("--skip-control", action="store_true", help="Skip unshared-prefix control arm")
    p.add_argument("--skip-canary", action="store_true", help="Skip prefix-isolation canary")
    p.add_argument("--seed", type=int, default=42)
    p.add_argument("--validate-corpus", action="store_true", help="Validate all 8 problems & distinct leaf templates")
    p.add_argument("--dry-run-mock", action="store_true", help="Run against in-process prefix-aware mock server")
    p.add_argument("--output", default="", help="Optional path to write JSON report")
    return p.parse_args()


def main() -> int:
    args = parse_args()
    client = KiminaClient(AdapterConfig(base_url=args.url, api_mode="kimina_v2", endpoint="/api/check", reuse=True))
    if args.dry_run_mock:
        client.pool = _PrefixAwareMockPool(simulate_prefix_trie=True)  # type: ignore[assignment]
        print("[prefix-bench] Using in-memory prefix-aware mock transport (--dry-run-mock)")

    run_nonce = uuid.uuid4().hex[:8]
    if args.validate_corpus:
        return run_validate_corpus(client, run_nonce)

    hw = collect_hardware_snapshot()
    idle_cpu = measure_idle_cpu_pct(0.3)
    req_modes = [m.strip() for m in args.modes.split(",") if m.strip()]
    deep_probs = [p for p in PREFIX_PROBLEMS if p.tree_steps]

    print(
        f"[prefix-bench] Label={args.label} | k={args.k} | problems={len(PREFIX_PROBLEMS)} "
        f"| preamble_lines={[len((p.header_imports + p.preamble_template.format(ns='N')).splitlines()) for p in PREFIX_PROBLEMS]} "
        f"| nonce={run_nonce}"
    )

    modes_out: Dict[str, Any] = {}

    if "pass32_batch" in req_modes:
        sh, sh_prob = run_pass32_batch(client, PREFIX_PROBLEMS, args.k, args.batch_concurrency, f"{run_nonce}a", True)
        entry: Dict[str, Any] = {"shared": sh, "per_problem_shared": sh_prob}
        print(f"[prefix-bench] pass32_batch   SHARED  : {sh['throughput_pps']:7.2f} p/s | p50={sh['p50_ms']}ms p95={sh['p95_ms']}ms | match={sh['match_rate']*100:.1f}%")
        if not args.skip_control:
            un, un_prob = run_pass32_batch(client, PREFIX_PROBLEMS, args.k, args.batch_concurrency, f"{run_nonce}b", False)
            sp = round(sh["throughput_pps"] / max(un["throughput_pps"], 1e-6), 3)
            cpu_sp = round((un.get("server_time_sum_ms") or 0.0) / max(sh.get("server_time_sum_ms") or 1e-6, 1e-6), 3) if (sh.get("server_time_sum_ms") and un.get("server_time_sum_ms")) else None
            entry.update({"unshared_control": un, "per_problem_unshared": un_prob, "prefix_speedup_x": sp, "cpu_work_reduction_x": cpu_sp})
            print(f"[prefix-bench] pass32_batch   CONTROL : {un['throughput_pps']:7.2f} p/s | p50={un['p50_ms']}ms p95={un['p95_ms']}ms | wall={sp:.2f}x cpu={cpu_sp}x")
        modes_out["pass32_batch"] = entry

    if "pass32_concurrent" in req_modes:
        sh = run_pass32_concurrent(client, PREFIX_PROBLEMS, args.k, args.concurrency, f"{run_nonce}c", True, args.seed)
        entry = {"shared": sh}
        print(f"[prefix-bench] pass32_conc    SHARED  : {sh['throughput_pps']:7.2f} p/s | p50={sh['p50_ms']}ms p95={sh['p95_ms']}ms | match={sh['match_rate']*100:.1f}%")
        if not args.skip_control:
            un = run_pass32_concurrent(client, PREFIX_PROBLEMS, args.k, args.concurrency, f"{run_nonce}d", False, args.seed)
            sp = round(sh["throughput_pps"] / max(un["throughput_pps"], 1e-6), 3)
            cpu_sp = round((un.get("server_time_sum_ms") or 0.0) / max(sh.get("server_time_sum_ms") or 1e-6, 1e-6), 3) if (sh.get("server_time_sum_ms") and un.get("server_time_sum_ms")) else None
            entry.update({"unshared_control": un, "prefix_speedup_x": sp, "cpu_work_reduction_x": cpu_sp})
            print(f"[prefix-bench] pass32_conc    CONTROL : {un['throughput_pps']:7.2f} p/s | p50={un['p50_ms']}ms p95={un['p95_ms']}ms | wall={sp:.2f}x cpu={cpu_sp}x")
        modes_out["pass32_concurrent"] = entry

    if "minictx_tree" in req_modes:
        tree_c = min(args.tree_concurrency, len(deep_probs) * args.tree_k)
        sh = run_minictx_tree(client, deep_probs, args.tree_k, tree_c, f"{run_nonce}e", True)
        entry = {"shared": sh}
        print(f"[prefix-bench] minictx_tree   SHARED  : {sh['throughput_pps']:7.2f} p/s | p50={sh['p50_ms']}ms p95={sh['p95_ms']}ms | match={sh['match_rate']*100:.1f}%")
        if not args.skip_control:
            un = run_minictx_tree(client, deep_probs, args.tree_k, tree_c, f"{run_nonce}f", False)
            sp = round(sh["throughput_pps"] / max(un["throughput_pps"], 1e-6), 3)
            cpu_sp = round((un.get("server_time_sum_ms") or 0.0) / max(sh.get("server_time_sum_ms") or 1e-6, 1e-6), 3) if (sh.get("server_time_sum_ms") and un.get("server_time_sum_ms")) else None
            entry.update({"unshared_control": un, "prefix_speedup_x": sp, "cpu_work_reduction_x": cpu_sp})
            print(f"[prefix-bench] minictx_tree   CONTROL : {un['throughput_pps']:7.2f} p/s | p50={un['p50_ms']}ms p95={un['p95_ms']}ms | wall={sp:.2f}x cpu={cpu_sp}x")
        modes_out["minictx_tree"] = entry

    canary = None if args.skip_canary else run_isolation_canary(client, run_nonce)
    if canary is not None:
        print(f"[prefix-bench] Isolation Canary: {'PASS' if canary['passed'] else 'FAIL'} | poison={canary['poison_outcomes']} clean={canary['clean_sibling_outcomes']}")

    integrity_ok = all(
        m["shared"]["match_rate"] >= 0.99 and m["shared"]["server_errors"] == 0
        and (m.get("unshared_control", {"match_rate": 1.0, "server_errors": 0})["match_rate"] >= 0.99)
        for m in modes_out.values()
    ) and (canary is None or canary["passed"])

    report: Dict[str, Any] = {
        "schema_version": 1,
        "label": args.label,
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "run_nonce": run_nonce,
        "k": args.k,
        "tree_k": args.tree_k,
        "problems": [
            {
                "problem_id": p.problem_id,
                "category": p.category,
                "preamble_lines": len((p.header_imports + p.preamble_template.format(ns="N")).splitlines()),
            }
            for p in PREFIX_PROBLEMS
        ],
        "hardware": hw,
        "preflight_cpu_busy_pct": idle_cpu,
        "modes": modes_out,
        **({"canary": canary} if canary is not None else {}),
        "integrity_ok": integrity_ok,
    }

    if args.output:
        out_p = Path(args.output)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
        print(f"[prefix-bench] Wrote report -> {out_p}")

    print("\n" + format_report_markdown(report))
    return 0 if integrity_ok else 1


if __name__ == "__main__":
    sys.exit(main())
