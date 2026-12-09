#!/usr/bin/env python3
"""Real Mathlib 4 benchmark workload corpus across 4 tiers + separate cached suite."""

from __future__ import annotations

import random
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Sequence, Tuple

from api_adapter import OUTCOME_INVALID, OUTCOME_SORRY, OUTCOME_TIMEOUT, OUTCOME_VALID, ProofSnippet


@dataclass(frozen=True)
class ProofTemplate:
    name: str
    tier: str
    sub_bucket: str
    expected_outcome: str
    render: Callable[[str, int, random.Random], str]
    timeout_s: float = 30.0


def _tmpl(
    body: str,
    params: Callable[[int, random.Random], Dict[str, Any]] | None = None,
    mathlib: bool = True,
) -> Callable[[str, int, random.Random], str]:
    prefix = "import Mathlib\n\n" if mathlib else ""

    def _render(thm: str, idx: int, rng: random.Random) -> str:
        kw = params(idx, rng) if params else {}
        return prefix + body.format(thm=thm, idx=idx, **kw)

    return _render


def _k(lo: int, hi: int) -> Callable[[int, random.Random], Dict[str, Any]]:
    def _gen(_idx: int, rng: random.Random) -> Dict[str, Any]:
        k = rng.randint(lo, hi)
        return {"k": k, "k2": k * k, "k2m": 2 * k, "k4": 4 * k * k, "km1": k - 1, "kp1": k + 1, "kp2": k + 2}

    return _gen


def _ab(lo: int, hi: int) -> Callable[[int, random.Random], Dict[str, Any]]:
    def _gen(_idx: int, rng: random.Random) -> Dict[str, Any]:
        a, b = rng.randint(lo, hi), rng.randint(lo, hi)
        return {"a": a, "b": b, "a2": 2 * a * a, "b2": 2 * b * b, "ab": a + b}

    return _gen


def _rat(_idx: int, rng: random.Random) -> Dict[str, Any]:
    a, b, c, d = rng.randint(1, 20), rng.randint(2, 17), rng.randint(1, 20), rng.randint(2, 17)
    return {"a": a, "b": b, "c": c, "d": d, "num": a * d + b * c, "den": b * d}


def _gcd(_idx: int, rng: random.Random) -> Dict[str, Any]:
    p = rng.choice([7, 11, 13, 17, 19, 23])
    m = rng.randint(2, 6)
    return {"p": p, "pm": p * m, "pm1": p * (m + 1)}


def _nat_range(_idx: int, rng: random.Random) -> Dict[str, Any]:
    n = rng.randint(5, 30)
    return {"n": n, "np1": n + 1, "n2p1": 2 * n + 1}


def _omega_nat(_idx: int, rng: random.Random) -> Dict[str, Any]:
    return {"k": rng.randint(3, 25), "m": rng.randint(2, 9)}


def _abc(_idx: int, rng: random.Random) -> Dict[str, Any]:
    return {"a": rng.randint(1, 10), "b": rng.randint(1, 10), "c": rng.randint(1, 10)}


def _build(
    tier: str,
    specs: Sequence[Tuple[str, str, str, float, bool, Callable[[int, random.Random], Dict[str, Any]] | None, str]],
) -> List[ProofTemplate]:
    return [
        ProofTemplate(name, tier, bucket, outcome, _tmpl(body, pfn, mathlib=ml), timeout_s=to)
        for name, bucket, outcome, to, ml, pfn, body in specs
    ]


TIER_A_TEMPLATES: List[ProofTemplate] = _build(
    "tier_a_fast",
    [
        ("a_ring_poly", "ring", OUTCOME_VALID, 30.0, True, _k(2, 19),
         "theorem {thm} (x y : ℤ) :\n    (x + {k} * y) ^ 3 - (x - {k} * y) ^ 3 =\n    2 * {k} * y * (3 * x ^ 2 + {k2} * y ^ 2) := by\n  ring\n"),
        ("a_ring_real", "ring", OUTCOME_VALID, 30.0, True, _ab(2, 11),
         "theorem {thm} (x y : ℝ) :\n    ({a} * x + {b} * y) ^ 2 + ({a} * x - {b} * y) ^ 2 =\n    {a2} * x ^ 2 + {b2} * y ^ 2 := by\n  ring\n"),
        ("a_omega_nat", "omega", OUTCOME_VALID, 30.0, True, _omega_nat,
         "theorem {thm} (a b c : ℕ) (h1 : a + b ≤ {k} * c) (h2 : {m} ≤ b) :\n    a + {m} ≤ {k} * c := by\n  omega\n"),
        ("a_omega_int", "omega", OUTCOME_VALID, 30.0, True, _k(2, 15),
         "theorem {thm} (x y z : ℤ) (h1 : 2 * x + y ≤ z + {k}) (h2 : z ≤ x + y) :\n    x ≤ {k} := by\n  omega\n"),
        ("a_linarith_real", "linarith", OUTCOME_VALID, 30.0, True, _ab(2, 12),
         "theorem {thm} (x y z : ℝ)\n    (h1 : 2 * x + y ≤ {a}) (h2 : x - y ≤ {b}) (h3 : 0 ≤ z) :\n    3 * x - z ≤ {ab} := by\n  linarith\n"),
        ("a_norm_num_rat", "norm_num", OUTCOME_VALID, 30.0, True, _rat,
         "theorem {thm} : ({a} : ℚ) / {b} + ({c} : ℚ) / {d} = ({num} : ℚ) / {den} := by\n  norm_num\n"),
        ("a_positivity", "positivity", OUTCOME_VALID, 30.0, True, _k(1, 30),
         "theorem {thm} (x y : ℝ) :\n    (0 : ℝ) < (x ^ 2 + {k}) * (y ^ 2 + 1) := by\n  positivity\n"),
        ("a_abel", "abel", OUTCOME_VALID, 30.0, True, _k(2, 12),
         "theorem {thm} (a b c : ℤ) :\n    ({k} • a + b) - (c + a) + (c - b) = {km1} • a := by\n  abel\n"),
        ("a_simp_list", "simp", OUTCOME_VALID, 30.0, True, _k(1, 9),
         "theorem {thm} {{α : Type*}} (xs ys : List α) :\n    ((xs ++ ys).reverse.reverse).length + {k} = xs.length + ys.length + {k} := by\n  simp\n"),
        ("a_simp_set", "simp", OUTCOME_VALID, 30.0, True, None,
         "theorem {thm} {{α : Type*}} (s t u : Set α) :\n    (s ∩ t) ∩ u = (u ∩ s) ∩ t := by\n  ext x; simp [and_assoc, and_left_comm, and_comm]\n"),
        ("a_gcongr", "gcongr", OUTCOME_VALID, 30.0, True, _k(1, 20),
         "theorem {thm} (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)\n    (hc : 0 ≤ c) (hcd : c ≤ d) :\n    a * c + {k} ≤ b * d + {k} := by\n  gcongr\n  linarith\n"),
        ("a_complex_ring", "ring", OUTCOME_VALID, 30.0, True, _k(2, 9),
         "theorem {thm} (z w : ℂ) :\n    (z + {k} * w) * (z - {k} * w) = z ^ 2 - {k2} * w ^ 2 := by\n  ring\n"),
        ("a_decide_gcd", "decide", OUTCOME_VALID, 30.0, True, _gcd,
         "theorem {thm} : Nat.gcd ({pm}) ({pm1}) = {p} := by\n  decide\n"),
        ("a_func_inj", "core", OUTCOME_VALID, 30.0, True, None,
         "theorem {thm} {{α β γ : Type*}} (f : α → β) (g : β → γ)\n    (hf : Function.Injective f) (hg : Function.Injective g) :\n    Function.Injective (g ∘ f) := by\n  intro a b h\n  exact hf (hg h)\n"),
        ("a_finset_card", "simp", OUTCOME_VALID, 30.0, True, _nat_range,
         "theorem {thm} : (Finset.range {n}).card + (Finset.range {np1}).card = {n2p1} := by\n  simp\n"),
        ("a_sq_ineq", "nlinarith", OUTCOME_VALID, 30.0, True, _k(1, 10),
         "theorem {thm} (x y : ℝ) : {k4} * x * y ≤ ({k} * x + {k} * y) ^ 2 := by\n  nlinarith [sq_nonneg ({k} * x - {k} * y)]\n"),
    ],
)

TIER_B_TEMPLATES: List[ProofTemplate] = _build(
    "tier_b_heavy",
    [
        ("b_cauchy_schwarz_3", "analysis", OUTCOME_VALID, 45.0, True, _k(1, 7),
         "open Real\n\ntheorem {thm} (a b c x y z : ℝ) :\n    ({k} * (a * x + b * y + c * z)) ^ 2 ≤\n    ({k2}) * (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by\n  have h1 : 0 ≤ (a * y - b * x) ^ 2 := sq_nonneg _\n  have h2 : 0 ≤ (b * z - c * y) ^ 2 := sq_nonneg _\n  have h3 : 0 ≤ (c * x - a * z) ^ 2 := sq_nonneg _\n  nlinarith\n"),
        ("b_field_simp_harmonic", "algebra", OUTCOME_VALID, 45.0, True, _k(1, 9),
         "theorem {thm} (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :\n    ({k} : ℝ) / x + ({k} : ℝ) / y - ({k} : ℝ) * (x + y) / (x * y) = 0 ∧\n    ({k} : ℝ) / (x * (x + y)) + ({k} : ℝ) / (y * (x + y)) = ({k} : ℝ) / (x * y) := by\n  constructor\n  · field_simp\n    ring\n  · field_simp\n    ring\n"),
        ("b_topology_continuous", "topology", OUTCOME_VALID, 45.0, True, _abc,
         "open Filter Set TopologicalSpace\nopen scoped Topology\n\ntheorem {thm} :\n    Continuous (fun x : ℝ => (x ^ 3 + {a} * x ^ 2 + {b} * x + {c}) / (x ^ 2 + {c})) := by\n  have hnum : Continuous (fun x : ℝ => x ^ 3 + {a} * x ^ 2 + {b} * x + {c}) := by\n    exact (((continuous_pow 3).add (continuous_const.mul (continuous_pow 2))).add\n      (continuous_const.mul continuous_id)).add continuous_const\n  have hden : Continuous (fun x : ℝ => x ^ 2 + ({c} : ℝ)) := by\n    exact (continuous_pow 2).add continuous_const\n  exact hnum.div hden (fun x => by positivity)\n"),
        ("b_number_theory_div6", "number_theory", OUTCOME_VALID, 45.0, True, _k(0, 12),
         "theorem {thm} (n : ℤ) :\n    (6 : ℤ) ∣ (n + {k}) * (n + {kp1}) * (n + {kp2}) := by\n  have h2 : (2 : ℤ) ∣ (n + {k}) * (n + {kp1}) * (n + {kp2}) := by\n    rcases Int.even_or_odd (n + {k}) with ⟨m, hm⟩ | ⟨m, hm⟩\n    · refine ⟨m * (n + {kp1}) * (n + {kp2}), ?_⟩\n      rw [hm]; ring\n    · refine ⟨(n + {k}) * (m + 1) * (n + {kp2}), ?_⟩\n      have h1 : n + {kp1} = 2 * (m + 1) := by omega\n      rw [h1]; ring\n  have h3 : (3 : ℤ) ∣ (n + {k}) * (n + {kp1}) * (n + {kp2}) := by\n    have hmod : (n + {k}) % 3 = 0 ∨ (n + {k}) % 3 = 1 ∨ (n + {k}) % 3 = 2 := by omega\n    rcases hmod with h0 | h1 | h2\n    · refine ⟨((n + {k}) / 3) * (n + {kp1}) * (n + {kp2}), ?_⟩\n      have : n + {k} = 3 * ((n + {k}) / 3) := by omega\n      conv_lhs => rw [this]\n      ring\n    · refine ⟨(n + {k}) * (n + {kp1}) * ((n + {kp2}) / 3), ?_⟩\n      have : n + {kp2} = 3 * ((n + {kp2}) / 3) := by omega\n      conv_lhs => rw [this]\n      ring\n    · refine ⟨(n + {k}) * ((n + {kp1}) / 3) * (n + {kp2}), ?_⟩\n      have : n + {kp1} = 3 * ((n + {kp1}) / 3) := by omega\n      conv_lhs => rw [this]\n      ring\n  obtain ⟨a, ha⟩ := h2\n  obtain ⟨b, hb⟩ := h3\n  refine ⟨a - b, ?_⟩\n  linarith\n"),
        ("b_polynomial_root", "algebra", OUTCOME_VALID, 45.0, True, _k(1, 9),
         "open Polynomial\n\ntheorem {thm} (a : ℝ) (p : ℝ[X]) :\n    (p * (X ^ 2 - C (a ^ 2)) + C ({k} : ℝ) * (X - C a)).eval a = 0 := by\n  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,\n    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]\n"),
        ("b_finset_sum_induction", "combinatorics", OUTCOME_VALID, 45.0, True, _k(1, 8),
         "theorem {thm} (n : ℕ) :\n    2 * Finset.sum (Finset.range (n + 1)) (fun i => {k} * i) = {k} * n * (n + 1) := by\n  induction n with\n  | zero => simp\n  | succ m ih =>\n    rw [Finset.sum_range_succ]\n    linarith\n"),
        ("b_metric_quad_triangle", "topology", OUTCOME_VALID, 45.0, True, None,
         "theorem {thm} {{α : Type*}} [PseudoMetricSpace α] (a b c d e : α) :\n    dist a e ≤ dist a b + dist b c + dist c d + dist d e := by\n  calc\n    dist a e ≤ dist a d + dist d e := dist_triangle a d e\n    _ ≤ (dist a c + dist c d) + dist d e := by linarith [dist_triangle a c d]\n    _ ≤ ((dist a b + dist b c) + dist c d) + dist d e := by linarith [dist_triangle a b c]\n    _ = dist a b + dist b c + dist c d + dist d e := by ring\n"),
        ("b_group_conjugation", "algebra", OUTCOME_VALID, 45.0, True, None,
         "theorem {thm} {{G : Type*}} [Group G] (g a b c : G) :\n    (g * a * g⁻¹) * (g * b * g⁻¹) * (g * c * g⁻¹) = g * (a * b * c) * g⁻¹ ∧\n    (g * a * g⁻¹)⁻¹ = g * a⁻¹ * g⁻¹ := by\n  constructor\n  · group\n  · group\n"),
        ("b_aesop_set_preimage", "aesop", OUTCOME_VALID, 45.0, True, None,
         "theorem {thm} {{α β : Type*}} (f : α → β) (s t u : Set β) :\n    f ⁻¹' ((s ∩ t) ∪ (s ∩ u)) = (f ⁻¹' s ∩ f ⁻¹' t) ∪ (f ⁻¹' s ∩ f ⁻¹' u) := by\n  ext x\n  aesop\n"),
        ("b_am_gm_sqrt", "analysis", OUTCOME_VALID, 45.0, True, _k(1, 6),
         "open Real\n\ntheorem {thm} (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :\n    {k} * Real.sqrt (x * y) ≤ {k} * ((x + y) / 2) := by\n  have hsqrt_nonneg : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _\n  have hsq : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx hy)\n  have hdiff : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)\n  have hsq_le : Real.sqrt (x * y) ^ 2 ≤ ((x + y) / 2) ^ 2 := by nlinarith\n  have hle : Real.sqrt (x * y) ≤ (x + y) / 2 := by\n    nlinarith [sq_nonneg (Real.sqrt (x * y) - (x + y) / 2)]\n  linarith\n"),
        ("b_linear_map_ker", "linear_algebra", OUTCOME_VALID, 45.0, True, None,
         "theorem {thm} {{R M N : Type*}} [CommRing R] [AddCommGroup M] [Module R M]\n    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)\n    (a b c : R) (x y z : M)\n    (hx : x ∈ LinearMap.ker f) (hy : y ∈ LinearMap.ker f) (hz : z ∈ LinearMap.ker f) :\n    a • x + b • y - c • z ∈ LinearMap.ker f := by\n  rw [LinearMap.mem_ker] at hx hy hz ⊢\n  simp [map_sub, map_add, map_smul, hx, hy, hz]\n"),
        ("b_filter_tendsto", "analysis", OUTCOME_VALID, 45.0, True, _k(1, 9),
         "open Filter\nopen scoped Topology\n\ntheorem {thm} {{α : Type*}} {{l : Filter α}} {{f g : α → ℝ}} {{a b : ℝ}}\n    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :\n    Tendsto (fun x => {k} * f x + f x * g x) l (𝓝 ({k} * a + a * b)) := by\n  exact (hf.const_mul ({k} : ℝ)).add (hf.mul hg)\n"),
    ],
)

TIER_C_MIXED_TEMPLATES: List[ProofTemplate] = _build(
    "tier_c_mixed",
    [
        ("c_import_nat", "mixed_header", OUTCOME_VALID, 45.0, False, _k(2, 20),
         "import Mathlib.Data.Nat.Basic\n\ntheorem {thm} (n : ℕ) : n + {k} = {k} + n := by\n  exact Nat.add_comm n {k}\n"),
        ("c_import_tactic_ring", "mixed_header", OUTCOME_VALID, 45.0, False, _k(2, 15),
         "import Mathlib.Tactic.Ring\n\ntheorem {thm} (a b : ℤ) : (a + {k} * b) ^ 2 = a ^ 2 + {k2m} * a * b + {k2} * b ^ 2 := by\n  ring\n"),
        ("c_import_real_basic", "mixed_header", OUTCOME_VALID, 45.0, False, None,
         "import Mathlib.Data.Real.Basic\n\ntheorem {thm} (x y : ℝ) : x + y = y + x := by\n  exact add_comm x y\n"),
        ("c_import_finset_basic", "mixed_header", OUTCOME_VALID, 45.0, False, None,
         "import Mathlib.Data.Finset.Basic\n\ntheorem {thm} {{α : Type*}} [DecidableEq α] (s t : Finset α) :\n    s ∩ t = t ∩ s := by\n  exact Finset.inter_comm s t\n"),
        ("c_import_topology_basic", "mixed_header", OUTCOME_VALID, 45.0, False, None,
         "import Mathlib.Topology.Basic\n\ntheorem {thm} {{X : Type*}} [TopologicalSpace X] (s t : Set X)\n    (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∩ t) := by\n  exact hs.inter ht\n"),
        ("c_header_comments_options", "mixed_header", OUTCOME_VALID, 45.0, True, _k(2, 11),
         "/-!\nModule docstring after import (Dataset style).\nNonce: {thm}\n-/\nset_option autoImplicit false\nopen Real\nopen scoped Topology\n\nnamespace BenchHeaderNS\ntheorem {thm} (x : ℝ) : (x + {k}) ^ 2 = x ^ 2 + {k2m} * x + {k2} := by\n  ring\nend BenchHeaderNS\n"),
        ("c_pure_init", "mixed_header", OUTCOME_VALID, 30.0, False, _k(1, 20),
         "theorem {thm} (n : Nat) : n + {k} = {k} + n := by\n  omega\n"),
        ("c_invalid_type_error", "invalid", OUTCOME_INVALID, 30.0, True, _k(1, 9),
         "theorem {thm} (n : ℕ) : n = n + {k} := rfl\n"),
        ("c_invalid_tactic_fail", "invalid", OUTCOME_INVALID, 30.0, True, _k(2, 9),
         "theorem {thm} (x y : ℝ) : (x + {k} * y) ^ 2 = x ^ 2 + {k2} * y ^ 2 := by\n  ring\n"),
        ("c_sorry_proof", "sorry", OUTCOME_SORRY, 30.0, True, _k(1, 15),
         "theorem {thm} (n : ℕ) : n + {k} = {k} + n := by\n  sorry\n"),
        ("c_syntax_error", "syntax_error", OUTCOME_INVALID, 30.0, True, None,
         "theorem {thm} (x : ℝ) : x = x := by\n  === intentional_syntax_error_token\n"),
    ],
)

TIMEOUT_TEMPLATE = ProofTemplate(
    "c_controlled_timeout",
    "tier_c_mixed",
    "timeout",
    OUTCOME_TIMEOUT,
    _tmpl("partial def {thm}_spin (n : Nat) : Nat := {thm}_spin (n + 1)\n#eval {thm}_spin {idx}\n"),
    timeout_s=6.0,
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
    """Generate `count` deterministic-difficulty, nonce-unique ProofSnippets."""
    rng = random.Random(seed)
    order: List[ProofTemplate] = []
    while len(order) < count:
        cycle = list(templates)
        rng.shuffle(cycle)
        order.extend(cycle)
    return [
        ProofSnippet(
            snippet_id=f"{id_prefix}_{run_nonce}_{idx}",
            code=tmpl.render(f"bench_{id_prefix}_{run_nonce}_{idx}", idx, rng),
            expected_outcome=tmpl.expected_outcome,
            tier=tier_override or tmpl.tier,
            template_name=tmpl.name,
            timeout_s=tmpl.timeout_s,
        )
        for idx, tmpl in enumerate(order[:count])
    ]


def generate_timeout_snippet(run_nonce: str, idx: int = 0, timeout_s: float = 6.0) -> ProofSnippet:
    rng = random.Random(1000 + idx)
    return ProofSnippet(
        snippet_id=f"timeout_{run_nonce}_{idx}",
        code=TIMEOUT_TEMPLATE.render(f"bench_timeout_{run_nonce}_{idx}", idx, rng),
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
    """Generate a separate repeated-proof corpus for cached/deduped throughput."""
    combined = TIER_A_TEMPLATES[:6] + TIER_B_TEMPLATES[:4]
    rng = random.Random(seed)
    pool = [
        (combined[i % len(combined)], combined[i % len(combined)].render(f"bench_cached_pool_{run_nonce}_{i}", i, rng))
        for i in range(unique_count)
    ]
    return [
        ProofSnippet(
            snippet_id=f"cached_{run_nonce}_{req_i}",
            code=code,
            expected_outcome=tmpl.expected_outcome,
            tier="tier_cached",
            template_name=tmpl.name,
            timeout_s=tmpl.timeout_s,
        )
        for req_i, (tmpl, code) in ((i, pool[i % len(pool)]) for i in range(total_requests))
    ]


def generate_validation_corpus(run_nonce: str) -> List[ProofSnippet]:
    """One deterministic instance of every non-timeout template for corpus validation."""
    rng = random.Random(7)
    return [
        ProofSnippet(
            snippet_id=f"val_{tmpl.name}",
            code=tmpl.render(f"bench_validate_{run_nonce}_{idx}", idx, rng),
            expected_outcome=tmpl.expected_outcome,
            tier=tmpl.tier,
            template_name=tmpl.name,
            timeout_s=tmpl.timeout_s,
        )
        for idx, tmpl in enumerate(TIER_A_TEMPLATES + TIER_B_TEMPLATES + TIER_C_MIXED_TEMPLATES)
    ]
