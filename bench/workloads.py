#!/usr/bin/env python3
"""
Real Mathlib 4 benchmark workload corpus across 4 tiers + separate cached suite.

Design invariants for honest, reproducible benchmarking:
  1. Every uncached proof receives a unique theorem identifier incorporating the
     run nonce AND request index (plus small mathematically equivalent parameter
     variations drawn from a fixed deterministic seed) so NO response cache or
     AST-keyed deduplicator can hit during uncached throughput runs, while every
     optimization step evaluates the EXACT same mathematical difficulty distribution.
  2. Every snippet carries an `expected_outcome` (`valid`, `invalid`, `sorry`,
     `timeout`) checked on every response.
  3. Proofs are authored using stable Mathlib 4 tactics & core lemmas compatible
     across Lean v4.12 .. v4.34, matching real `FrontierAF/` (`import Mathlib` +
     `open ...`) and `Dataset/` (`import Mathlib.*` + `namespace`) patterns.
  4. Includes a `--validate-corpus` entry point so all templates can be verified
     against Step 0 Baseline on the exact VM Mathlib version before recording runs.
"""

from __future__ import annotations

import random
from dataclasses import dataclass
from typing import Callable, Dict, List, Sequence

from api_adapter import (
    OUTCOME_INVALID,
    OUTCOME_SORRY,
    OUTCOME_TIMEOUT,
    OUTCOME_VALID,
    ProofSnippet,
)


@dataclass(frozen=True)
class ProofTemplate:
    name: str
    tier: str
    sub_bucket: str
    expected_outcome: str
    render: Callable[[str, int, random.Random], str]
    timeout_s: float = 30.0


# ---------------------------------------------------------------------------
# Tier A: Fast Mathlib (`import Mathlib` + quick tactics)
# ---------------------------------------------------------------------------

def _a_ring_poly(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(2, 19)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (x y : ℤ) :\n"
        f"    (x + {k} * y) ^ 3 - (x - {k} * y) ^ 3 =\n"
        f"    2 * {k} * y * (3 * x ^ 2 + {k * k} * y ^ 2) := by\n"
        f"  ring\n"
    )


def _a_ring_real(thm: str, idx: int, rng: random.Random) -> str:
    a = rng.randint(2, 11)
    b = rng.randint(2, 11)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (x y : ℝ) :\n"
        f"    ({a} * x + {b} * y) ^ 2 + ({a} * x - {b} * y) ^ 2 =\n"
        f"    {2 * a * a} * x ^ 2 + {2 * b * b} * y ^ 2 := by\n"
        f"  ring\n"
    )


def _a_omega_nat(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(3, 25)
    m = rng.randint(2, 9)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (a b c : ℕ) (h1 : a + b ≤ {k} * c) (h2 : {m} ≤ b) :\n"
        f"    a + {m} ≤ {k} * c := by\n"
        f"  omega\n"
    )


def _a_omega_int(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(2, 15)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (x y z : ℤ) (h1 : 2 * x + y ≤ z + {k}) (h2 : z ≤ x + y) :\n"
        f"    x ≤ {k} := by\n"
        f"  omega\n"
    )


def _a_linarith_real(thm: str, idx: int, rng: random.Random) -> str:
    a = rng.randint(2, 12)
    b = rng.randint(2, 12)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (x y z : ℝ)\n"
        f"    (h1 : 2 * x + y ≤ {a}) (h2 : x - y ≤ {b}) (h3 : 0 ≤ z) :\n"
        f"    3 * x - z ≤ {a + b} := by\n"
        f"  linarith\n"
    )


def _a_norm_num_rat(thm: str, idx: int, rng: random.Random) -> str:
    a = rng.randint(1, 20)
    b = rng.randint(2, 17)
    c = rng.randint(1, 20)
    d = rng.randint(2, 17)
    num = a * d + b * c
    den = b * d
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} : ({a} : ℚ) / {b} + ({c} : ℚ) / {d} = ({num} : ℚ) / {den} := by\n"
        f"  norm_num\n"
    )


def _a_positivity(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 30)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (x y : ℝ) :\n"
        f"    (0 : ℝ) < (x ^ 2 + {k}) * (y ^ 2 + 1) := by\n"
        f"  positivity\n"
    )


def _a_abel(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(2, 12)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (a b c : ℤ) :\n"
        f"    ({k} • a + b) - (c + a) + (c - b) = {k - 1} • a := by\n"
        f"  abel\n"
    )


def _a_simp_list(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 9)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} {{α : Type*}} (xs ys : List α) :\n"
        f"    ((xs ++ ys).reverse.reverse).length + {k} = xs.length + ys.length + {k} := by\n"
        f"  simp\n"
    )


def _a_simp_set(thm: str, idx: int, rng: random.Random) -> str:
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} {{α : Type*}} (s t u : Set α) :\n"
        f"    (s ∩ t) ∩ u = (u ∩ s) ∩ t := by\n"
        f"  ext x; simp [and_assoc, and_left_comm, and_comm]\n"
    )


def _a_gcongr(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 20)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)\n"
        f"    (hc : 0 ≤ c) (hcd : c ≤ d) :\n"
        f"    a * c + {k} ≤ b * d + {k} := by\n"
        f"  gcongr\n"
        f"  linarith\n"
    )


def _a_complex_ring(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(2, 9)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (z w : ℂ) :\n"
        f"    (z + {k} * w) * (z - {k} * w) = z ^ 2 - {k * k} * w ^ 2 := by\n"
        f"  ring\n"
    )


def _a_decide_gcd(thm: str, idx: int, rng: random.Random) -> str:
    p = rng.choice([7, 11, 13, 17, 19, 23])
    m = rng.randint(2, 6)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} : Nat.gcd ({p * m}) ({p * (m + 1)}) = {p} := by\n"
        f"  decide\n"
    )


def _a_func_inj(thm: str, idx: int, rng: random.Random) -> str:
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} {{α β γ : Type*}} (f : α → β) (g : β → γ)\n"
        f"    (hf : Function.Injective f) (hg : Function.Injective g) :\n"
        f"    Function.Injective (g ∘ f) := by\n"
        f"  intro a b h\n"
        f"  exact hf (hg h)\n"
    )


def _a_finset_card(thm: str, idx: int, rng: random.Random) -> str:
    n = rng.randint(5, 30)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} : (Finset.range {n}).card + (Finset.range {n + 1}).card = {2 * n + 1} := by\n"
        f"  simp\n"
    )


def _a_sq_ineq(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 10)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (x y : ℝ) : {4 * k * k} * x * y ≤ ({k} * x + {k} * y) ^ 2 := by\n"
        f"  nlinarith [sq_nonneg ({k} * x - {k} * y)]\n"
    )


# ---------------------------------------------------------------------------
# Tier B: Medium/Heavy Mathlib (`import Mathlib` + multi-step proofs)
# ---------------------------------------------------------------------------

def _b_cauchy_schwarz_3(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 7)
    return (
        f"import Mathlib\n\n"
        f"open Real\n\n"
        f"theorem {thm} (a b c x y z : ℝ) :\n"
        f"    ({k} * (a * x + b * y + c * z)) ^ 2 ≤\n"
        f"    ({k * k}) * (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by\n"
        f"  have h1 : 0 ≤ (a * y - b * x) ^ 2 := sq_nonneg _\n"
        f"  have h2 : 0 ≤ (b * z - c * y) ^ 2 := sq_nonneg _\n"
        f"  have h3 : 0 ≤ (c * x - a * z) ^ 2 := sq_nonneg _\n"
        f"  nlinarith\n"
    )


def _b_field_simp_harmonic(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 9)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :\n"
        f"    ({k} : ℝ) / x + ({k} : ℝ) / y - ({k} : ℝ) * (x + y) / (x * y) = 0 ∧\n"
        f"    ({k} : ℝ) / (x * (x + y)) + ({k} : ℝ) / (y * (x + y)) = ({k} : ℝ) / (x * y) := by\n"
        f"  constructor\n"
        f"  · field_simp\n"
        f"    ring\n"
        f"  · field_simp\n"
        f"    ring\n"
    )


def _b_topology_continuous(thm: str, idx: int, rng: random.Random) -> str:
    a = rng.randint(1, 10)
    b = rng.randint(1, 10)
    c = rng.randint(1, 10)
    return (
        f"import Mathlib\n\n"
        f"open Filter Set TopologicalSpace\n"
        f"open scoped Topology\n\n"
        f"theorem {thm} :\n"
        f"    Continuous (fun x : ℝ => (x ^ 3 + {a} * x ^ 2 + {b} * x + {c}) / (x ^ 2 + {c})) := by\n"
        f"  have hnum : Continuous (fun x : ℝ => x ^ 3 + {a} * x ^ 2 + {b} * x + {c}) := by\n"
        f"    exact (((continuous_pow 3).add (continuous_const.mul (continuous_pow 2))).add\n"
        f"      (continuous_const.mul continuous_id)).add continuous_const\n"
        f"  have hden : Continuous (fun x : ℝ => x ^ 2 + ({c} : ℝ)) := by\n"
        f"    exact (continuous_pow 2).add continuous_const\n"
        f"  exact hnum.div hden (fun x => by positivity)\n"
    )


def _b_number_theory_div6(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(0, 12)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (n : ℤ) :\n"
        f"    (6 : ℤ) ∣ (n + {k}) * (n + {k + 1}) * (n + {k + 2}) := by\n"
        f"  have h2 : (2 : ℤ) ∣ (n + {k}) * (n + {k + 1}) * (n + {k + 2}) := by\n"
        f"    rcases Int.even_or_odd (n + {k}) with ⟨m, hm⟩ | ⟨m, hm⟩\n"
        f"    · refine ⟨m * (n + {k + 1}) * (n + {k + 2}), ?_⟩\n"
        f"      rw [hm]; ring\n"
        f"    · refine ⟨(n + {k}) * (m + 1) * (n + {k + 2}), ?_⟩\n"
        f"      have h1 : n + {k + 1} = 2 * (m + 1) := by omega\n"
        f"      rw [h1]; ring\n"
        f"  have h3 : (3 : ℤ) ∣ (n + {k}) * (n + {k + 1}) * (n + {k + 2}) := by\n"
        f"    have hmod : (n + {k}) % 3 = 0 ∨ (n + {k}) % 3 = 1 ∨ (n + {k}) % 3 = 2 := by omega\n"
        f"    rcases hmod with h0 | h1 | h2\n"
        f"    · refine ⟨((n + {k}) / 3) * (n + {k + 1}) * (n + {k + 2}), ?_⟩\n"
        f"      have : n + {k} = 3 * ((n + {k}) / 3) := by omega\n"
        f"      conv_lhs => rw [this]\n"
        f"      ring\n"
        f"    · refine ⟨(n + {k}) * (n + {k + 1}) * ((n + {k + 2}) / 3), ?_⟩\n"
        f"      have : n + {k + 2} = 3 * ((n + {k + 2}) / 3) := by omega\n"
        f"      conv_lhs => rw [this]\n"
        f"      ring\n"
        f"    · refine ⟨(n + {k}) * ((n + {k + 1}) / 3) * (n + {k + 2}), ?_⟩\n"
        f"      have : n + {k + 1} = 3 * ((n + {k + 1}) / 3) := by omega\n"
        f"      conv_lhs => rw [this]\n"
        f"      ring\n"
        f"  obtain ⟨a, ha⟩ := h2\n"
        f"  obtain ⟨b, hb⟩ := h3\n"
        f"  refine ⟨a - b, ?_⟩\n"
        f"  linarith\n"
    )


def _b_polynomial_root(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 9)
    return (
        f"import Mathlib\n\n"
        f"open Polynomial\n\n"
        f"theorem {thm} (a : ℝ) (p : ℝ[X]) :\n"
        f"    (p * (X ^ 2 - C (a ^ 2)) + C ({k} : ℝ) * (X - C a)).eval a = 0 := by\n"
        f"  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,\n"
        f"    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]\n"
    )


def _b_finset_sum_induction(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 8)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (n : ℕ) :\n"
        f"    2 * Finset.sum (Finset.range (n + 1)) (fun i => {k} * i) = {k} * n * (n + 1) := by\n"
        f"  induction n with\n"
        f"  | zero => simp\n"
        f"  | succ m ih =>\n"
        f"    rw [Finset.sum_range_succ]\n"
        f"    linarith\n"
    )


def _b_metric_quad_triangle(thm: str, idx: int, rng: random.Random) -> str:
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} {{α : Type*}} [PseudoMetricSpace α] (a b c d e : α) :\n"
        f"    dist a e ≤ dist a b + dist b c + dist c d + dist d e := by\n"
        f"  calc\n"
        f"    dist a e ≤ dist a d + dist d e := dist_triangle a d e\n"
        f"    _ ≤ (dist a c + dist c d) + dist d e := by linarith [dist_triangle a c d]\n"
        f"    _ ≤ ((dist a b + dist b c) + dist c d) + dist d e := by linarith [dist_triangle a b c]\n"
        f"    _ = dist a b + dist b c + dist c d + dist d e := by ring\n"
    )


def _b_group_conjugation(thm: str, idx: int, rng: random.Random) -> str:
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} {{G : Type*}} [Group G] (g a b c : G) :\n"
        f"    (g * a * g⁻¹) * (g * b * g⁻¹) * (g * c * g⁻¹) = g * (a * b * c) * g⁻¹ ∧\n"
        f"    (g * a * g⁻¹)⁻¹ = g * a⁻¹ * g⁻¹ := by\n"
        f"  constructor\n"
        f"  · group\n"
        f"  · group\n"
    )


def _b_aesop_set_preimage(thm: str, idx: int, rng: random.Random) -> str:
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} {{α β : Type*}} (f : α → β) (s t u : Set β) :\n"
        f"    f ⁻¹' ((s ∩ t) ∪ (s ∩ u)) = (f ⁻¹' s ∩ f ⁻¹' t) ∪ (f ⁻¹' s ∩ f ⁻¹' u) := by\n"
        f"  ext x\n"
        f"  aesop\n"
    )


def _b_am_gm_sqrt(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 6)
    return (
        f"import Mathlib\n\n"
        f"open Real\n\n"
        f"theorem {thm} (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :\n"
        f"    {k} * Real.sqrt (x * y) ≤ {k} * ((x + y) / 2) := by\n"
        f"  have hsqrt_nonneg : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _\n"
        f"  have hsq : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx hy)\n"
        f"  have hdiff : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)\n"
        f"  have hsq_le : Real.sqrt (x * y) ^ 2 ≤ ((x + y) / 2) ^ 2 := by nlinarith\n"
        f"  have hle : Real.sqrt (x * y) ≤ (x + y) / 2 := by\n"
        f"    nlinarith [sq_nonneg (Real.sqrt (x * y) - (x + y) / 2)]\n"
        f"  linarith\n"
    )


def _b_linear_map_ker(thm: str, idx: int, rng: random.Random) -> str:
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} {{R M N : Type*}} [CommRing R] [AddCommGroup M] [Module R M]\n"
        f"    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)\n"
        f"    (a b c : R) (x y z : M)\n"
        f"    (hx : x ∈ LinearMap.ker f) (hy : y ∈ LinearMap.ker f) (hz : z ∈ LinearMap.ker f) :\n"
        f"    a • x + b • y - c • z ∈ LinearMap.ker f := by\n"
        f"  rw [LinearMap.mem_ker] at hx hy hz ⊢\n"
        f"  simp [map_sub, map_add, map_smul, hx, hy, hz]\n"
    )


def _b_filter_tendsto(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 9)
    return (
        f"import Mathlib\n\n"
        f"open Filter\n"
        f"open scoped Topology\n\n"
        f"theorem {thm} {{α : Type*}} {{l : Filter α}} {{f g : α → ℝ}} {{a b : ℝ}}\n"
        f"    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :\n"
        f"    Tendsto (fun x => {k} * f x + f x * g x) l (𝓝 ({k} * a + a * b)) := by\n"
        f"  exact (hf.const_mul ({k} : ℝ)).add (hf.mul hg)\n"
    )


# ---------------------------------------------------------------------------
# Tier C: Mixed Headers & Adversarial / Edge Cases
# ---------------------------------------------------------------------------

def _c_import_nat(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(2, 20)
    return (
        f"import Mathlib.Data.Nat.Basic\n\n"
        f"theorem {thm} (n : ℕ) : n + {k} = {k} + n := by\n"
        f"  exact Nat.add_comm n {k}\n"
    )


def _c_import_tactic_ring(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(2, 15)
    return (
        f"import Mathlib.Tactic.Ring\n\n"
        f"theorem {thm} (a b : ℤ) : (a + {k} * b) ^ 2 = a ^ 2 + {2 * k} * a * b + {k * k} * b ^ 2 := by\n"
        f"  ring\n"
    )


def _c_import_real_basic(thm: str, idx: int, rng: random.Random) -> str:
    return (
        f"import Mathlib.Data.Real.Basic\n\n"
        f"theorem {thm} (x y : ℝ) : x + y = y + x := by\n"
        f"  exact add_comm x y\n"
    )


def _c_import_finset_basic(thm: str, idx: int, rng: random.Random) -> str:
    return (
        f"import Mathlib.Data.Finset.Basic\n\n"
        f"theorem {thm} {{α : Type*}} [DecidableEq α] (s t : Finset α) :\n"
        f"    s ∩ t = t ∩ s := by\n"
        f"  exact Finset.inter_comm s t\n"
    )


def _c_import_topology_basic(thm: str, idx: int, rng: random.Random) -> str:
    return (
        f"import Mathlib.Topology.Basic\n\n"
        f"theorem {thm} {{X : Type*}} [TopologicalSpace X] (s t : Set X)\n"
        f"    (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∩ t) := by\n"
        f"  exact hs.inter ht\n"
    )


def _c_header_comments_options(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(2, 11)
    return (
        f"import Mathlib\n\n"
        f"/-!\n"
        f"Module docstring after import (Dataset style).\n"
        f"Nonce: {thm}\n"
        f"-/\n"
        f"set_option autoImplicit false\n"
        f"open Real\n"
        f"open scoped Topology\n\n"
        f"namespace BenchHeaderNS\n"
        f"theorem {thm} (x : ℝ) : (x + {k}) ^ 2 = x ^ 2 + {2 * k} * x + {k * k} := by\n"
        f"  ring\n"
        f"end BenchHeaderNS\n"
    )


def _c_pure_init(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 20)
    return (
        f"theorem {thm} (n : Nat) : n + {k} = {k} + n := by\n"
        f"  omega\n"
    )


def _c_invalid_type_error(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 9)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (n : ℕ) : n = n + {k} := rfl\n"
    )


def _c_invalid_tactic_fail(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(2, 9)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (x y : ℝ) : (x + {k} * y) ^ 2 = x ^ 2 + {k * k} * y ^ 2 := by\n"
        f"  ring\n"
    )


def _c_sorry_proof(thm: str, idx: int, rng: random.Random) -> str:
    k = rng.randint(1, 15)
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (n : ℕ) : n + {k} = {k} + n := by\n"
        f"  sorry\n"
    )


def _c_syntax_error(thm: str, idx: int, rng: random.Random) -> str:
    return (
        f"import Mathlib\n\n"
        f"theorem {thm} (x : ℝ) : x = x := by\n"
        f"  === intentional_syntax_error_token\n"
    )


def _c_controlled_timeout(thm: str, idx: int, rng: random.Random) -> str:
    # Guaranteed infinite loop in Lean interpreter via `partial def` + `#eval`,
    # which triggers the server's wall-clock timeout & process-kill path deterministically.
    return (
        f"import Mathlib\n\n"
        f"partial def {thm}_spin (n : Nat) : Nat := {thm}_spin (n + 1)\n"
        f"#eval {thm}_spin {idx}\n"
    )


TIER_A_TEMPLATES: List[ProofTemplate] = [
    ProofTemplate("a_ring_poly", "tier_a_fast", "ring", OUTCOME_VALID, _a_ring_poly),
    ProofTemplate("a_ring_real", "tier_a_fast", "ring", OUTCOME_VALID, _a_ring_real),
    ProofTemplate("a_omega_nat", "tier_a_fast", "omega", OUTCOME_VALID, _a_omega_nat),
    ProofTemplate("a_omega_int", "tier_a_fast", "omega", OUTCOME_VALID, _a_omega_int),
    ProofTemplate("a_linarith_real", "tier_a_fast", "linarith", OUTCOME_VALID, _a_linarith_real),
    ProofTemplate("a_norm_num_rat", "tier_a_fast", "norm_num", OUTCOME_VALID, _a_norm_num_rat),
    ProofTemplate("a_positivity", "tier_a_fast", "positivity", OUTCOME_VALID, _a_positivity),
    ProofTemplate("a_abel", "tier_a_fast", "abel", OUTCOME_VALID, _a_abel),
    ProofTemplate("a_simp_list", "tier_a_fast", "simp", OUTCOME_VALID, _a_simp_list),
    ProofTemplate("a_simp_set", "tier_a_fast", "simp", OUTCOME_VALID, _a_simp_set),
    ProofTemplate("a_gcongr", "tier_a_fast", "gcongr", OUTCOME_VALID, _a_gcongr),
    ProofTemplate("a_complex_ring", "tier_a_fast", "ring", OUTCOME_VALID, _a_complex_ring),
    ProofTemplate("a_decide_gcd", "tier_a_fast", "decide", OUTCOME_VALID, _a_decide_gcd),
    ProofTemplate("a_func_inj", "tier_a_fast", "core", OUTCOME_VALID, _a_func_inj),
    ProofTemplate("a_finset_card", "tier_a_fast", "simp", OUTCOME_VALID, _a_finset_card),
    ProofTemplate("a_sq_ineq", "tier_a_fast", "nlinarith", OUTCOME_VALID, _a_sq_ineq),
]

TIER_B_TEMPLATES: List[ProofTemplate] = [
    ProofTemplate("b_cauchy_schwarz_3", "tier_b_heavy", "analysis", OUTCOME_VALID, _b_cauchy_schwarz_3, timeout_s=45.0),
    ProofTemplate("b_field_simp_harmonic", "tier_b_heavy", "algebra", OUTCOME_VALID, _b_field_simp_harmonic, timeout_s=45.0),
    ProofTemplate("b_topology_continuous", "tier_b_heavy", "topology", OUTCOME_VALID, _b_topology_continuous, timeout_s=45.0),
    ProofTemplate("b_number_theory_div6", "tier_b_heavy", "number_theory", OUTCOME_VALID, _b_number_theory_div6, timeout_s=45.0),
    ProofTemplate("b_polynomial_root", "tier_b_heavy", "algebra", OUTCOME_VALID, _b_polynomial_root, timeout_s=45.0),
    ProofTemplate("b_finset_sum_induction", "tier_b_heavy", "combinatorics", OUTCOME_VALID, _b_finset_sum_induction, timeout_s=45.0),
    ProofTemplate("b_metric_quad_triangle", "tier_b_heavy", "topology", OUTCOME_VALID, _b_metric_quad_triangle, timeout_s=45.0),
    ProofTemplate("b_group_conjugation", "tier_b_heavy", "algebra", OUTCOME_VALID, _b_group_conjugation, timeout_s=45.0),
    ProofTemplate("b_aesop_set_preimage", "tier_b_heavy", "aesop", OUTCOME_VALID, _b_aesop_set_preimage, timeout_s=45.0),
    ProofTemplate("b_am_gm_sqrt", "tier_b_heavy", "analysis", OUTCOME_VALID, _b_am_gm_sqrt, timeout_s=45.0),
    ProofTemplate("b_linear_map_ker", "tier_b_heavy", "linear_algebra", OUTCOME_VALID, _b_linear_map_ker, timeout_s=45.0),
    ProofTemplate("b_filter_tendsto", "tier_b_heavy", "analysis", OUTCOME_VALID, _b_filter_tendsto, timeout_s=45.0),
]

TIER_C_MIXED_TEMPLATES: List[ProofTemplate] = [
    ProofTemplate("c_import_nat", "tier_c_mixed", "mixed_header", OUTCOME_VALID, _c_import_nat, timeout_s=45.0),
    ProofTemplate("c_import_tactic_ring", "tier_c_mixed", "mixed_header", OUTCOME_VALID, _c_import_tactic_ring, timeout_s=45.0),
    ProofTemplate("c_import_real_basic", "tier_c_mixed", "mixed_header", OUTCOME_VALID, _c_import_real_basic, timeout_s=45.0),
    ProofTemplate("c_import_finset_basic", "tier_c_mixed", "mixed_header", OUTCOME_VALID, _c_import_finset_basic, timeout_s=45.0),
    ProofTemplate("c_import_topology_basic", "tier_c_mixed", "mixed_header", OUTCOME_VALID, _c_import_topology_basic, timeout_s=45.0),
    ProofTemplate("c_header_comments_options", "tier_c_mixed", "mixed_header", OUTCOME_VALID, _c_header_comments_options, timeout_s=45.0),
    ProofTemplate("c_pure_init", "tier_c_mixed", "mixed_header", OUTCOME_VALID, _c_pure_init, timeout_s=30.0),
    ProofTemplate("c_invalid_type_error", "tier_c_mixed", "invalid", OUTCOME_INVALID, _c_invalid_type_error, timeout_s=30.0),
    ProofTemplate("c_invalid_tactic_fail", "tier_c_mixed", "invalid", OUTCOME_INVALID, _c_invalid_tactic_fail, timeout_s=30.0),
    ProofTemplate("c_sorry_proof", "tier_c_mixed", "sorry", OUTCOME_SORRY, _c_sorry_proof, timeout_s=30.0),
    ProofTemplate("c_syntax_error", "tier_c_mixed", "syntax_error", OUTCOME_INVALID, _c_syntax_error, timeout_s=30.0),
]

TIMEOUT_TEMPLATE = ProofTemplate(
    "c_controlled_timeout", "tier_c_mixed", "timeout", OUTCOME_TIMEOUT, _c_controlled_timeout, timeout_s=6.0
)

ALL_TEMPLATES: Dict[str, List[ProofTemplate]] = {
    "tier_a_fast": TIER_A_TEMPLATES,
    "tier_b_heavy": TIER_B_TEMPLATES,
    "tier_c_mixed": TIER_C_MIXED_TEMPLATES,
}


def generate_unique_snippets(
    templates: Sequence[ProofTemplate],
    count: int,
    run_nonce: str,
    seed: int,
    tier_override: str | None = None,
    id_prefix: str = "req",
) -> List[ProofSnippet]:
    """
    Generate `count` fresh, unique ProofSnippets from `templates`.

    Uses a deterministic RNG seeded by `seed` for template selection & numeric
    parameters so every optimization step sees the exact same proof workload,
    while embedding `run_nonce` + `idx` into every theorem name so response caches
    cannot hit.
    """
    rng = random.Random(seed)
    order: List[ProofTemplate] = []
    # Balanced round-robin cycles shuffled deterministically per cycle
    while len(order) < count:
        cycle = list(templates)
        rng.shuffle(cycle)
        order.extend(cycle)
    order = order[:count]

    snippets: List[ProofSnippet] = []
    for idx, tmpl in enumerate(order):
        thm_name = f"bench_{id_prefix}_{run_nonce}_{idx}"
        code = tmpl.render(thm_name, idx, rng)
        snippets.append(
            ProofSnippet(
                snippet_id=f"{id_prefix}_{run_nonce}_{idx}",
                code=code,
                expected_outcome=tmpl.expected_outcome,
                tier=tier_override or tmpl.tier,
                template_name=tmpl.name,
                timeout_s=tmpl.timeout_s,
            )
        )
    return snippets


def generate_timeout_snippet(run_nonce: str, idx: int = 0, timeout_s: float = 6.0) -> ProofSnippet:
    rng = random.Random(1000 + idx)
    thm_name = f"bench_timeout_{run_nonce}_{idx}"
    return ProofSnippet(
        snippet_id=f"timeout_{run_nonce}_{idx}",
        code=TIMEOUT_TEMPLATE.render(thm_name, idx, rng),
        expected_outcome=OUTCOME_TIMEOUT,
        tier="tier_c_timeout",
        template_name=TIMEOUT_TEMPLATE.name,
        timeout_s=timeout_s,
    )


def generate_cached_pool(
    unique_count: int,
    total_requests: int,
    run_nonce: str,
    seed: int = 999,
) -> List[ProofSnippet]:
    """
    Generate a SEPARATE repeated-proof corpus specifically for measuring
    cached / singleflight-deduplicated throughput (NEVER mixed with uncached!).

    Uses a fixed pool of `unique_count` Tier A + Tier B proofs repeated to reach
    `total_requests`, keeping identical Lean source text across repetitions so a
    content-addressed cache can genuinely hit.
    """
    combined = TIER_A_TEMPLATES[:6] + TIER_B_TEMPLATES[:4]
    rng = random.Random(seed)
    pool_codes: List[Tuple_Pool] = []
    for i in range(unique_count):
        tmpl = combined[i % len(combined)]
        thm_name = f"bench_cached_pool_{run_nonce}_{i}"
        code = tmpl.render(thm_name, i, rng)
        pool_codes.append((tmpl, code))

    snippets: List[ProofSnippet] = []
    for req_i in range(total_requests):
        tmpl, code = pool_codes[req_i % len(pool_codes)]
        snippets.append(
            ProofSnippet(
                snippet_id=f"cached_{run_nonce}_{req_i}",
                code=code,
                expected_outcome=tmpl.expected_outcome,
                tier="tier_cached",
                template_name=tmpl.name,
                timeout_s=tmpl.timeout_s,
            )
        )
    return snippets


Tuple_Pool = tuple[ProofTemplate, str]


def generate_validation_corpus(run_nonce: str) -> List[ProofSnippet]:
    """One deterministic instance of every single template (excluding timeout) for corpus validation."""
    rng = random.Random(7)
    out: List[ProofSnippet] = []
    for idx, tmpl in enumerate(TIER_A_TEMPLATES + TIER_B_TEMPLATES + TIER_C_MIXED_TEMPLATES):
        thm_name = f"bench_validate_{run_nonce}_{idx}"
        out.append(
            ProofSnippet(
                snippet_id=f"val_{tmpl.name}",
                code=tmpl.render(thm_name, idx, rng),
                expected_outcome=tmpl.expected_outcome,
                tier=tmpl.tier,
                template_name=tmpl.name,
                timeout_s=tmpl.timeout_s,
            )
        )
    return out
