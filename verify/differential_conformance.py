#!/usr/bin/env python3
"""
Cold `lake env lean --json` Differential Conformance Gate.

Compares the live Lean verification server (`POST /api/check` & `POST /verify`,
both uncached `X-Bypass-Cache: 1` AND L1-cached) head-to-head against fresh, isolated
cold `lake env lean --json <tempfile.lean>` oracle subprocesses across 72 diverse cases:
  - Valid Mathlib proofs (`ring`, `omega`, `linarith`, `norm_num`, `decide`, `Finset.sum`,
    `Real.sq_sqrt`, `positivity`, `abel`, multi-command `def -> lemma -> theorem`)
  - Invalid Mathlib proofs (type errors, tactic failures, unsolved goals, syntax errors,
    unknown identifiers, non-terminating recursion, `unsafe` in safe `theorem`)
  - `sorry` / `admit` / hidden-helper-`sorry` / `linter.all=false` + `sorry` / 2-sorry `af2`
  - Augmented headers (`import Mathlib\\nimport Aesop` + `maxHeartbeats 400000` + `open ...`)
  - Reverse import order (`import Aesop\\nimport Mathlib`)
  - Narrow `import Mathlib.*` submodules (valid, root-decl `def Irrational`, unimported `ring`,
    bogus `Mathlib.Bogus`, `Mathlib + Bogus` co-import, multi-submodule)
  - Core headers (`import Init`, `import Std`, empty header valid/collision/invalid)
  - Header parser & lexer traps (`--` comments, nested `/- ... -/`, `/-!` docstrings,
    same-line command after multiline comment, mid-file `import`, literal tab `import\\tInit`,
    guillemet `import «Missing Mod»`, `set_option autoImplicit true/false`, `namespace`/`section`)
  - 8 authentic graduate mathematics formalizations from `FrontierAF` (`Bogachev`,
    `BogachevGaussian`, `ConwayFunctionalAnalysis`, `EngelkingGeneralTopology`,
    `FollandHarmonic`, `GrafakosFourier`, `HaymanMeromorphic`, `KallenbergProbability`)
    + 2 mutated invalid `FrontierAF` statements.

Reports:
  1. Uncached Server vs Cold `lake env lean` 3-way verdict agreement % (target: 100.0%)
  2. Cached Server vs Cold `lake env lean` 3-way verdict agreement % (target: 100.0%)
  3. Diagnostic severity & primary diagnostic line-number agreement %
  4. End-to-end wall-clock speedup vs parallel cold `lake env lean` subprocesses.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import time
import uuid
from typing import Any, Callable, Optional

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from verify_suite import (
    KiminaClientAdapter,
    NormalizedResult,
    SORRY_WARNING_PATTERNS,
    Verdict,
)


@dataclass(frozen=True)
class ConformanceCase:
    case_id: str
    category: str
    code: str


@dataclass
class OracleOutcome:
    case_id: str
    verdict: Verdict
    returncode: int
    wall_ms: float
    error_lines: list[int] = field(default_factory=list)
    warning_lines: list[int] = field(default_factory=list)
    first_diag_line: Optional[int] = None
    first_diag_severity: Optional[str] = None
    sample_message: str = ""


# 8 authentic graduate formalizations from `FrontierAF/data/frontier_af_dataset.json`
FRONTIER_AF_SAMPLES: tuple[tuple[str, str], ...] = (
    (
        "frontieraf_bogachev_lusin",
        "import Mathlib\nopen Filter MeasureTheory Set\n"
        "open scoped BoundedContinuousFunction ENNReal Topology\n"
        "namespace Dataset\nnamespace Bogachev\nopen MeasureTheory\n\n"
        "def HasLusinPropertyN {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]\n"
        "    (F : X → Y) (μ : Measure X) (ν : Measure Y) : Prop :=\n"
        "  ∀ A : Set X, NullMeasurableSet A μ → μ A = 0 → ν (F '' A) = 0\n\n"
        "theorem hasLusinPropertyN_iff_maps_nullMeasurableSet\n"
        "    {n : ℕ} {F : (Fin n → ℝ) → (Fin n) → ℝ} (hF : NullMeasurable F volume) :\n"
        "    HasLusinPropertyN F volume volume ↔\n"
        "      ∀ A : Set (Fin n → ℝ),\n"
        "        NullMeasurableSet A volume → NullMeasurableSet (F '' A) volume := by\n"
        "  sorry\nend Bogachev\nend Dataset\n",
    ),
    (
        "frontieraf_bogachev_gaussian_rotation",
        "import Mathlib\nopen MeasureTheory ProbabilityTheory\nopen scoped ENNReal\n"
        "namespace Dataset\nnamespace BogachevGaussian\n\n"
        "theorem bogachev_gaussian_1_9_2_rotation_characterization {n : ℕ}\n"
        "    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] :\n"
        "    (IsGaussian μ ∧ ∫ x, x ∂μ = 0) ↔\n"
        "      ∀ φ : ℝ, (μ.prod μ).map\n"
        "          (fun p ↦ (Real.sin φ • p.1 + Real.cos φ • p.2,\n"
        "            Real.cos φ • p.1 - Real.sin φ • p.2)) = μ.prod μ := by\n"
        "  sorry\nend BogachevGaussian\nend Dataset\n",
    ),
    (
        "frontieraf_conway_eberlein_smulian",
        "import Mathlib\nopen Filter MeasureTheory Set\nopen scoped Topology\n"
        "namespace Dataset\nnamespace ConwayFunctionalAnalysis\nuniverse u\nopen Filter\n\n"
        "theorem conway_V_13_1_eberlein_smulian\n"
        "    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]\n"
        "    (A : Set E) :\n"
        "    let subsequences := ∀ u : ℕ → E, (∀ n, u n ∈ A) →\n"
        "      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : E,\n"
        "        Tendsto (fun n ↦ toWeakSpace ℂ E (u (φ n))) atTop (𝓝 (toWeakSpace ℂ E x))\n"
        "    let clusterPoints := ∀ u : ℕ → E, (∀ n, u n ∈ A) →\n"
        "      ∃ x : E, MapClusterPt (toWeakSpace ℂ E x) atTop (fun n ↦ toWeakSpace ℂ E (u n))\n"
        "    List.TFAE [subsequences, clusterPoints,\n"
        "      IsCompact (closure (toWeakSpace ℂ E '' A))] := by\n"
        "  sorry\nend ConwayFunctionalAnalysis\nend Dataset\n",
    ),
    (
        "frontieraf_engelking_normal_product",
        "import Mathlib\nopen Set TopologicalSpace Topology\n"
        "namespace Dataset\nnamespace EngelkingGeneralTopology\nuniverse u v w\n\n"
        "def IsOpenCover {X : Type u} [TopologicalSpace X] {ι : Type v}\n"
        "    (U : ι → Set X) : Prop :=\n"
        "  (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = univ\n\n"
        "def Refines {X : Type u} {ι : Type v} {κ : Type w} (V : κ → Set X)\n"
        "    (U : ι → Set X) : Prop :=\n"
        "  ∀ j, ∃ i, V j ⊆ U i\n\n"
        "def IsCountablyParacompact (X : Type u) [TopologicalSpace X] : Prop :=\n"
        "  T2Space X ∧\n"
        "    ∀ (ι : Type u) (_ : Countable ι) (U : ι → Set X), IsOpenCover U →\n"
        "      ∃ (κ : Type u) (V : κ → Set X), IsOpenCover V ∧ Refines V U ∧ LocallyFinite V\n\n"
        "theorem engelking_5_2_8_normal_product_interval\n"
        "    {X : Type u} [TopologicalSpace X] [T1Space X] :\n"
        "    (NormalSpace X ∧ IsCountablyParacompact X) ↔\n"
        "      NormalSpace (X × Set.Icc (0 : ℝ) 1) := by\n"
        "  sorry\nend EngelkingGeneralTopology\nend Dataset\n",
    ),
    (
        "frontieraf_folland_wiener_inverse",
        "import Mathlib\nopen MeasureTheory\nopen scoped ENNReal\n"
        "namespace Dataset\nnamespace FollandHarmonic\n\n"
        "theorem folland_1_18_wiener_inverse_of_absolutely_convergent_series (a : ℤ → ℂ)\n"
        "    (ha : Summable a)\n"
        "    (hne : ∀ θ : ℝ, ∑' n : ℤ, a n * Complex.exp (n * θ * Complex.I) ≠ 0) :\n"
        "    ∃ b : ℤ → ℂ, Summable b ∧ ∀ θ : ℝ,\n"
        "      (∑' n : ℤ, b n * Complex.exp (n * θ * Complex.I)) *\n"
        "        (∑' n : ℤ, a n * Complex.exp (n * θ * Complex.I)) = 1 := by\n"
        "  sorry\nend FollandHarmonic\nend Dataset\n",
    ),
    (
        "frontieraf_grafakos_schwartz_fourier",
        "import Mathlib\nopen Filter MeasureTheory Metric\n"
        "open scoped ENNReal FourierTransform SchwartzMap Topology\n"
        "namespace Dataset\nnamespace GrafakosFourier\n\n"
        "theorem grafakos_2_2_14_fourier_identities_on_schwartz\n"
        "    {n : ℕ} (f g h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :\n"
        "    ((∫ x, f x * 𝓕 g x) = ∫ x, 𝓕 f x * g x) ∧\n"
        "      𝓕⁻ (𝓕 f) = f ∧ 𝓕 (𝓕⁻ f) = f := by\n"
        "  sorry\nend GrafakosFourier\nend Dataset\n",
    ),
    (
        "frontieraf_hayman_picard",
        "import Mathlib\nopen Filter Set ValueDistribution\n"
        "namespace Dataset\nnamespace HaymanMeromorphic\n\n"
        "theorem hayman_2_0_picard_theorem (f : ℂ → ℂ) (hf : Meromorphic f)\n"
        "    (hnf : ∀ z, MeromorphicNFAt f z)\n"
        "    (htr : ¬ ∃ p q : Polynomial ℂ, q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → f z = p.eval z / q.eval z) :\n"
        "    ∃ a b : ℂ, {c : ℂ | ¬ {z : ℂ | f z = c}.Infinite} ⊆ {a, b} := by\n"
        "  sorry\nend HaymanMeromorphic\nend Dataset\n",
    ),
    (
        "frontieraf_kallenberg_cond_dist",
        "import Mathlib\nopen Filter MeasureTheory ProbabilityTheory Set\n"
        "open scoped ENNReal NNReal\n"
        "namespace Dataset\nnamespace KallenbergProbability\n\n"
        "theorem kallenberg_8_5_conditional_distributions\n"
        "    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]\n"
        "    [MeasurableSpace T] [StandardBorelSpace T] (μ : Measure Ω)\n"
        "    [IsProbabilityMeasure μ] (ξ : Ω → S) (η : Ω → T)\n"
        "    (hξ : Measurable ξ) (hη : Measurable η) :\n"
        "    ∃ κ : Kernel S T, IsMarkovKernel κ ∧\n"
        "      μ.map (fun ω ↦ (ξ ω, η ω)) = μ.map ξ ⊗ₘ κ := by\n"
        "  sorry\nend KallenbergProbability\nend Dataset\n",
    ),
)


def build_conformance_corpus(nonce: str) -> list[ConformanceCase]:
    cases: list[ConformanceCase] = []

    # 1. Valid `import Mathlib` proofs (14 cases)
    for k in range(1, 5):
        cases.append(
            ConformanceCase(
                f"mathlib_valid_ring_{k}",
                "mathlib_valid",
                "import Mathlib\n\n"
                f"theorem dc_ring_{k}_{nonce} (x y : ℝ) :\n"
                f"    (x + {k} * y) ^ 3 = x^3 + {3*k}*x^2*y + {3*k*k}*x*y^2 + {k**3}*y^3 := by\n"
                "  ring\n",
            )
        )
    for k in range(1, 4):
        cases.append(
            ConformanceCase(
                f"mathlib_valid_omega_{k}",
                "mathlib_valid",
                "import Mathlib\n\n"
                f"theorem dc_omega_{k}_{nonce} (a b : ℤ) (h1 : a + b ≤ {10 + k}) (h2 : b ≥ 4) :\n"
                f"    a ≤ {6 + k} := by\n"
                "  omega\n",
            )
        )
    for k in range(1, 4):
        cases.append(
            ConformanceCase(
                f"mathlib_valid_linarith_{k}",
                "mathlib_valid",
                "import Mathlib\n\n"
                f"theorem dc_lin_{k}_{nonce} (x y : ℚ) (h1 : 2*x + y < {5 + k}) (h2 : y ≥ 3) :\n"
                f"    2*x < {2 + k} := by\n"
                "  linarith\n",
            )
        )
    cases.extend(
        [
            ConformanceCase(
                "mathlib_valid_norm_num_rat",
                "mathlib_valid",
                f"import Mathlib\n\ntheorem dc_nn_{nonce} : ((5 : ℚ) / 12 + 7 / 18 = 29 / 36) := by norm_num\n",
            ),
            ConformanceCase(
                "mathlib_valid_prime_decide",
                "mathlib_valid",
                f"import Mathlib\n\ntheorem dc_pr_{nonce} : Nat.Prime 101 := by decide\n",
            ),
            ConformanceCase(
                "mathlib_valid_finset_gauss",
                "mathlib_valid",
                "import Mathlib\n\n"
                f"theorem dc_gauss_{nonce} (n : ℕ) :\n"
                "    ((Finset.range (n + 1)).sum (fun i => i)) * 2 = n * (n + 1) := by\n"
                "  induction n with\n"
                "  | zero => simp\n"
                "  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring\n",
            ),
            ConformanceCase(
                "mathlib_valid_multicommand_chain",
                "mathlib_valid",
                "import Mathlib\n\n"
                f"def dc_sq_{nonce} (z : ℤ) : ℤ := z * z\n"
                f"lemma dc_sq_nn_{nonce} (z : ℤ) : 0 ≤ dc_sq_{nonce} z := mul_self_nonneg z\n"
                f"theorem dc_sq_add_{nonce} (a b : ℤ) : 0 ≤ dc_sq_{nonce} a + dc_sq_{nonce} b :=\n"
                f"  add_nonneg (dc_sq_nn_{nonce} a) (dc_sq_nn_{nonce} b)\n",
            ),
        ]
    )

    # 2. Invalid Mathlib proofs (12 cases)
    for k in range(1, 4):
        cases.append(
            ConformanceCase(
                f"mathlib_invalid_poly_{k}",
                "mathlib_invalid",
                "import Mathlib\n\n"
                f"theorem dc_bad_poly_{k}_{nonce} (x y : ℝ) :\n"
                f"    (x + {k} * y) ^ 2 = x ^ 2 + {k * k} * y ^ 2 := by\n"
                "  ring\n",
            )
        )
    cases.extend(
        [
            ConformanceCase(
                "mathlib_invalid_rfl",
                "mathlib_invalid",
                f"import Mathlib\n\ntheorem dc_bad_rfl_{nonce} : (2 : Nat) + 2 = 5 := rfl\n",
            ),
            ConformanceCase(
                "mathlib_invalid_omega",
                "mathlib_invalid",
                f"import Mathlib\n\ntheorem dc_bad_om_{nonce} (n : Nat) : n + 2 ≤ n := by omega\n",
            ),
            ConformanceCase(
                "mathlib_invalid_linarith",
                "mathlib_invalid",
                f"import Mathlib\n\ntheorem dc_bad_lin_{nonce} (x : ℚ) (h : x > 0) : x < -1 := by linarith\n",
            ),
            ConformanceCase(
                "mathlib_invalid_unsolved_goal",
                "mathlib_invalid",
                f"import Mathlib\n\ntheorem dc_unsolved_{nonce} (P Q : Prop) (hp : P) : P ∧ Q := by\n"
                "  constructor\n  exact hp\n",
            ),
            ConformanceCase(
                "mathlib_invalid_syntax",
                "mathlib_invalid",
                f"import Mathlib\n\ntheorem dc_syn_{nonce} : 1 = 1 := by exact (((\n",
            ),
            ConformanceCase(
                "mathlib_invalid_unknown_ident",
                "mathlib_invalid",
                f"import Mathlib\n\ntheorem dc_unk_{nonce} : UnknownIdentXYZ_{nonce} = 1 := rfl\n",
            ),
            ConformanceCase(
                "mathlib_invalid_nonterminating_def",
                "mathlib_invalid",
                f"import Mathlib\n\ndef dc_inf_{nonce} (n : Nat) : Nat := dc_inf_{nonce} (n + 1)\n",
            ),
            ConformanceCase(
                "mathlib_invalid_unsafe_in_theorem",
                "mathlib_invalid",
                f"import Mathlib\n\nunsafe def dc_u_{nonce} : False := dc_u_{nonce}\n"
                f"theorem dc_ut_{nonce} : False := dc_u_{nonce}\n",
            ),
            ConformanceCase(
                "mathlib_invalid_prime_91",
                "mathlib_invalid",
                f"import Mathlib\n\ntheorem dc_notprime_{nonce} : Nat.Prime 91 := by decide\n",
            ),
        ]
    )

    # 3. `sorry` / `admit` / hidden-`sorry` (8 cases)
    cases.extend(
        [
            ConformanceCase(
                "sorry_direct_term",
                "sorry_traps",
                f"import Mathlib\n\ntheorem dc_s1_{nonce} : False := sorry\n",
            ),
            ConformanceCase(
                "sorry_by_tactic",
                "sorry_traps",
                f"import Mathlib\n\ntheorem dc_s2_{nonce} (x : ℝ) : x = x + 1 := by sorry\n",
            ),
            ConformanceCase(
                "admit_by_tactic",
                "sorry_traps",
                f"import Mathlib\n\ntheorem dc_s3_{nonce} (n : Nat) : n = n + 1 := by admit\n",
            ),
            ConformanceCase(
                "sorry_hidden_in_helper_lemma",
                "sorry_traps",
                f"import Mathlib\n\nlemma dc_hs_{nonce} : False := by sorry\n"
                f"theorem dc_hm_{nonce} : (1 : ℝ) = 2 := False.elim dc_hs_{nonce}\n",
            ),
            ConformanceCase(
                "sorry_hidden_in_def_subtype",
                "sorry_traps",
                f"import Mathlib\n\nnoncomputable def dc_w_{nonce} : {{n : Nat // n < 0}} := sorry\n"
                f"theorem dc_wt_{nonce} : ∃ n : Nat, n < 0 := ⟨(dc_w_{nonce}).1, (dc_w_{nonce}).2⟩\n",
            ),
            ConformanceCase(
                "sorry_with_linter_all_false",
                "sorry_traps",
                f"import Mathlib\nset_option linter.all false\n\ntheorem dc_snl_{nonce} : 1 = 2 := by sorry\n",
            ),
            ConformanceCase(
                "sorry_af2_one_sorry_implication",
                "sorry_traps",
                f"import Mathlib\n\ntheorem dc_ref1_{nonce} (n : Nat) : n + n = 2 * n := by sorry\n"
                f"theorem dc_imp1_{nonce} : ∀ n : Nat, n + n = 2 * n := fun n => dc_ref1_{nonce} n\n",
            ),
            ConformanceCase(
                "sorry_af2_two_sorry_implication",
                "sorry_traps",
                f"import Mathlib\n\ntheorem dc_ref2_{nonce} (n : Nat) : n + n = 2 * n := by sorry\n"
                f"theorem dc_imp2_{nonce} : ∀ n : Nat, n + n = 3 * n := by sorry\n",
            ),
        ]
    )

    # 4. Augmented `import Mathlib\nimport Aesop` & reverse `import Aesop\nimport Mathlib` (8 cases)
    for k in range(1, 4):
        cases.append(
            ConformanceCase(
                f"augmented_mathlib_aesop_valid_{k}",
                "augmented_headers",
                "import Mathlib\nimport Aesop\n\n"
                "set_option maxHeartbeats 400000\n"
                "open BigOperators Real Nat Topology Rat\n\n"
                f"theorem dc_aug_v_{k}_{nonce} (x y : ℝ) (h : x = y) : x ^ {k + 1} + 1 = y ^ {k + 1} + 1 := by\n"
                "  aesop\n",
            )
        )
    cases.extend(
        [
            ConformanceCase(
                "augmented_mathlib_aesop_invalid",
                "augmented_headers",
                "import Mathlib\nimport Aesop\n\n"
                "set_option maxHeartbeats 400000\n"
                f"theorem dc_aug_inv_{nonce} (x : ℝ) : x + 1 = x := by linarith\n",
            ),
            ConformanceCase(
                "augmented_mathlib_aesop_sorry",
                "augmented_headers",
                "import Mathlib\nimport Aesop\n\n"
                f"theorem dc_aug_sor_{nonce} (x : ℝ) : x + 1 = x := by sorry\n",
            ),
            ConformanceCase(
                "augmented_mathlib_std_batteries_valid",
                "augmented_headers",
                "import Mathlib\nimport Std\nimport Aesop\n\n"
                f"theorem dc_aug_std_{nonce} (a b : ℤ) : (a - b) * (a + b) = a^2 - b^2 := by ring\n",
            ),
            ConformanceCase(
                "reverse_aesop_then_mathlib_valid",
                "augmented_headers",
                "import Aesop\nimport Mathlib\n\n"
                f"theorem dc_rev_am_{nonce} (a b : ℤ) : a + b = b + a := by omega\n",
            ),
            ConformanceCase(
                "reverse_aesop_then_mathlib_invalid",
                "augmented_headers",
                "import Aesop\nimport Mathlib\n\n"
                f"theorem dc_rev_aminv_{nonce} : (1 : Nat) = 3 := rfl\n",
            ),
        ]
    )

    # 5. Narrow `import Mathlib.*`, `Init`, `Std`, Empty Header & Superset Canaries (10 cases)
    cases.extend(
        [
            ConformanceCase(
                "narrow_nat_basic_valid",
                "narrow_and_core",
                f"import Mathlib.Data.Nat.Basic\n\ntheorem dc_nb_{nonce} (a b : Nat) : a * b = b * a := Nat.mul_comm a b\n",
            ),
            ConformanceCase(
                "narrow_nat_basic_root_def_irrational",
                "narrow_and_core",
                "import Mathlib.Data.Nat.Basic\n\ndef Irrational (n : Nat) : Prop := n > 0\n"
                f"theorem dc_nirr_{nonce} : Irrational 5 := by unfold Irrational; decide\n",
            ),
            ConformanceCase(
                "narrow_nat_basic_unimported_ring_invalid",
                "narrow_and_core",
                f"import Mathlib.Data.Nat.Basic\n\ntheorem dc_nring_{nonce} (x y : Int) : (x+y)^2 = x^2 + 2*x*y + y^2 := by ring\n",
            ),
            ConformanceCase(
                "narrow_real_and_ring_valid",
                "narrow_and_core",
                "import Mathlib.Data.Real.Basic\nimport Mathlib.Tactic.Ring\n\n"
                f"theorem dc_rr_{nonce} (x y : ℝ) : (x + y)^2 - x^2 = 2*x*y + y^2 := by ring\n",
            ),
            ConformanceCase(
                "bogus_mathlib_submodule_invalid",
                "narrow_and_core",
                f"import Mathlib.Data.Nat.NonExistentOracleMod_{nonce}\ntheorem dc_bog1_{nonce} : True := trivial\n",
            ),
            ConformanceCase(
                "mathlib_plus_bogus_coimport_invalid",
                "narrow_and_core",
                f"import Mathlib\nimport Mathlib.NonExistentCoMod_{nonce}\ntheorem dc_bog2_{nonce} : True := trivial\n",
            ),
            ConformanceCase(
                "core_import_init_valid",
                "narrow_and_core",
                f"import Init\n\ntheorem dc_init_{nonce} : [1, 2, 3].length = 3 := rfl\n",
            ),
            ConformanceCase(
                "core_import_std_valid",
                "narrow_and_core",
                f"import Std\n\ntheorem dc_std_{nonce} (n m : Nat) : n + m = m + n := Nat.add_comm n m\n",
            ),
            ConformanceCase(
                "empty_header_root_def_finset_valid",
                "narrow_and_core",
                f"def Finset (α : Type) := List α\ntheorem dc_empv_{nonce} : ([] : Finset Nat) = [] := rfl\n",
            ),
            ConformanceCase(
                "empty_header_invalid_type",
                "narrow_and_core",
                f"theorem dc_empi_{nonce} : (1 : Nat) + 1 = 3 := rfl\n",
            ),
        ]
    )

    # 6. Header Comments, Lexer Edge Cases & Options (10 cases)
    cases.extend(
        [
            ConformanceCase(
                "hdr_leading_line_comment_with_fake_import",
                "header_edge",
                "-- leading comment\n-- import FakeModule\nimport Mathlib -- inline\n\n"
                f"theorem dc_hlc_{nonce} : (6 : ℤ) * 7 = 42 := by norm_num\n",
            ),
            ConformanceCase(
                "hdr_nested_block_comment_before_import",
                "header_edge",
                "/- outer /- inner\nimport FakeNestedModule\n-/ still outer -/\nimport Mathlib\n\n"
                f"theorem dc_hbc_{nonce} (x : ℝ) : x + 0 = x := by ring\n",
            ),
            ConformanceCase(
                "hdr_module_doc_after_import",
                "header_edge",
                "import Mathlib\n/-!\n# Doc\nimport FakeInDoc\n-/\n"
                f"theorem dc_hdoc_{nonce} : Nat.Prime 17 := by decide\n",
            ),
            ConformanceCase(
                "hdr_same_line_command_after_multiline_comment",
                "header_edge",
                "import Init /- line 1\n"
                f"line 2 -/ theorem dc_hsl_{nonce} : 2 + 3 = 5 := rfl\n",
            ),
            ConformanceCase(
                "hdr_midfile_import_after_def_invalid",
                "header_edge",
                f"def dc_pre_{nonce} : Nat := 1\nimport Mathlib\ntheorem dc_hmid_{nonce} : True := trivial\n",
            ),
            ConformanceCase(
                "hdr_tab_after_import_invalid",
                "header_edge",
                f"import\tInit\ntheorem dc_htab_{nonce} : 1 = 1 := rfl\n",
            ),
            ConformanceCase(
                "hdr_guillemet_missing_module_invalid",
                "header_edge",
                f"import «Missing Escaped Mod {nonce}»\ntheorem dc_hgui_{nonce} : True := trivial\n",
            ),
            ConformanceCase(
                "opt_autoImplicit_false_unbound_invalid",
                "header_edge",
                f"import Mathlib\nset_option autoImplicit false\n\ntheorem dc_aoff_{nonce} : unbound_v = unbound_v := rfl\n",
            ),
            ConformanceCase(
                "opt_autoImplicit_true_unbound_valid",
                "header_edge",
                f"import Mathlib\nset_option autoImplicit true\n\ntheorem dc_aon_{nonce} : unbound_v = unbound_v := rfl\n",
            ),
            ConformanceCase(
                "opt_universe_open_namespace_section_valid",
                "header_edge",
                "import Mathlib\nuniverse u\nopen Nat\nnamespace DCOuter\nsection DCInner\n"
                "variable {α : Type u}\n"
                f"theorem dc_ns_{nonce} (l : List α) : l.length + 0 = l.length := by simp\n"
                "end DCInner\nend DCOuter\n",
            ),
        ]
    )

    # 7. Authentic `FrontierAF` Graduate Formalizations (8 `sorry` statements + 2 broken mutations = 10 cases)
    for fid, fcode in FRONTIER_AF_SAMPLES:
        cases.append(ConformanceCase(fid, "frontier_af", fcode))

    cases.extend(
        [
            ConformanceCase(
                "frontieraf_mutated_invalid_type",
                "frontier_af",
                "import Mathlib\nopen Filter MeasureTheory Set\n\n"
                f"theorem dc_faf_bad1_{nonce} (μ : Measure ℝ) : μ (Set.univ : Set ℕ) = 0 := by\n  sorry\n",
            ),
            ConformanceCase(
                "frontieraf_mutated_unknown_typeclass",
                "frontier_af",
                "import Mathlib\nopen TopologicalSpace\n\n"
                f"theorem dc_faf_bad2_{nonce} (X : Type*) [NonExistentSpaceClassXYZ X] : True := by\n  sorry\n",
            ),
        ]
    )

    return cases  # 14 + 12 + 8 + 8 + 10 + 10 + 10 = 72 cases!


# ---------------------------------------------------------------------------
# Cold `lake env lean --json` Oracle Runner
# ---------------------------------------------------------------------------

def run_cold_lake_env_lean_one(
    case: ConformanceCase,
    project_dir: Path,
    lake_bin: str,
    tmp_dir: Path,
    timeout_s: float = 90.0,
) -> OracleOutcome:
    lean_file = tmp_dir / f"{case.case_id}_{uuid.uuid4().hex[:6]}.lean"
    lean_file.write_text(case.code, encoding="utf-8")
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [lake_bin, "env", "lean", "--json", str(lean_file)],
            cwd=str(project_dir),
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        wall_ms = (time.perf_counter() - t0) * 1000.0
    except subprocess.TimeoutExpired:
        wall_ms = (time.perf_counter() - t0) * 1000.0
        return OracleOutcome(
            case_id=case.case_id,
            verdict=Verdict.TIMEOUT,
            returncode=-1,
            wall_ms=wall_ms,
            sample_message=f"Cold `lake env lean` timed out after {timeout_s}s",
        )
    finally:
        try:
            lean_file.unlink(missing_ok=True)
        except Exception:
            pass

    error_lines: list[int] = []
    warning_lines: list[int] = []
    has_error = False
    has_sorry_warn = False
    first_line: Optional[int] = None
    first_sev: Optional[str] = None
    sample_msg = ""

    for raw_ln in proc.stdout.splitlines():
        s = raw_ln.strip()
        if not s.startswith("{"):
            continue
        try:
            obj = json.loads(s)
        except json.JSONDecodeError:
            continue
        sev = str(obj.get("severity", "")).lower()
        data = str(obj.get("data", ""))
        pos_ln = (obj.get("pos") or {}).get("line")
        ln_int = int(pos_ln) if isinstance(pos_ln, int) else None
        if first_sev is None and sev in ("error", "warning"):
            first_sev = sev
            first_line = ln_int
            sample_msg = data[:180]
        if sev == "error":
            has_error = True
            if ln_int is not None:
                error_lines.append(ln_int)
            if first_sev != "error":
                first_sev = "error"
                first_line = ln_int
                sample_msg = data[:180]
        elif sev == "warning":
            if ln_int is not None:
                warning_lines.append(ln_int)
            low_d = data.lower()
            if any(p in low_d for p in SORRY_WARNING_PATTERNS) or "sorry" in low_d:
                has_sorry_warn = True

    if proc.returncode != 0 and not has_error:
        has_error = True
        combined_err = (proc.stderr or proc.stdout or "").strip()
        sample_msg = sample_msg or combined_err[:180]
        m = re.search(r":(\d+):\d+:\s*error", combined_err)
        if m and first_line is None:
            first_line = int(m.group(1))
            first_sev = "error"

    if has_error:
        verdict = Verdict.INVALID
    elif has_sorry_warn:
        verdict = Verdict.SORRY
    else:
        verdict = Verdict.VALID

    return OracleOutcome(
        case_id=case.case_id,
        verdict=verdict,
        returncode=proc.returncode,
        wall_ms=wall_ms,
        error_lines=error_lines,
        warning_lines=warning_lines,
        first_diag_line=first_line,
        first_diag_severity=first_sev,
        sample_message=sample_msg,
    )


def extract_server_first_diag(res: NormalizedResult) -> tuple[Optional[str], Optional[int]]:
    resp = res.raw_item.get("response")
    if isinstance(resp, dict):
        msgs = resp.get("messages")
        if isinstance(msgs, list):
            for target_sev in ("error", "warning"):
                for m in msgs:
                    if isinstance(m, dict) and str(m.get("severity", "")).lower() == target_sev:
                        ln = (m.get("pos") or {}).get("line")
                        return target_sev, (int(ln) if isinstance(ln, int) else None)
        sorries = resp.get("sorries")
        if isinstance(sorries, list) and sorries:
            ln = (sorries[0].get("pos") or {}).get("line")
            return "warning", (int(ln) if isinstance(ln, int) else None)
    return None, None


# ---------------------------------------------------------------------------
# Differential Conformance Runner
# ---------------------------------------------------------------------------

def run_differential_conformance(
    base_url: str,
    project_dir: Path,
    lake_bin: str = "lake",
    server_concurrency: int = 24,
    oracle_concurrency: int = 24,
    seed: int = 20261209,
    oracle_fn: Optional[Callable[[ConformanceCase], OracleOutcome]] = None,
    transport_hook: Optional[
        Callable[[str, str, Optional[bytes], dict[str, str]], tuple[int, bytes]]
    ] = None,
    quiet: bool = False,
) -> dict[str, Any]:
    nonce = uuid.uuid4().hex[:8]
    corpus = build_conformance_corpus(nonce)
    rng = random.Random(seed)

    client = KiminaClientAdapter(
        base_url=base_url,
        schema_mode="auto",
        bypass_cache=False,
        transport_hook=transport_hook,
    )
    client.resolve_spec()

    if not quiet:
        print(
            f"[conformance] Running {len(corpus)}-case differential conformance "
            f"(server={base_url} @ c={server_concurrency} vs cold `lake env lean` @ c={oracle_concurrency})..."
        )

    # Pass 1: Live Server Uncached (`X-Bypass-Cache: 1`), shuffled concurrently
    order_uncached = list(range(len(corpus)))
    rng.shuffle(order_uncached)
    srv_uncached: dict[str, NormalizedResult] = {}
    srv_lock = concurrent.futures.ThreadPoolExecutor(max_workers=max(1, server_concurrency))
    t_srv_u0 = time.perf_counter()
    with srv_lock as pool:
        fut_map = {
            pool.submit(
                client.check_single,
                corpus[idx].code,
                60,
                f"dc_u_{corpus[idx].case_id}",
                True,
            ): corpus[idx].case_id
            for idx in order_uncached
        }
        for fut, cid in fut_map.items():
            srv_uncached[cid] = fut.result()
    srv_uncached_wall_s = time.perf_counter() - t_srv_u0

    # Pass 2: Live Server with S6 L1 Cache Enabled (`bypass_cache=False`) — prime + shuffled hit wave
    order_cached = list(range(len(corpus)))
    rng.shuffle(order_cached)
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, server_concurrency)) as pool:
        list(
            pool.map(
                lambda idx: client.check_single(
                    corpus[idx].code, 60, f"dc_prime_{corpus[idx].case_id}", False
                ),
                order_cached,
            )
        )

    rng.shuffle(order_cached)
    srv_cached: dict[str, NormalizedResult] = {}
    t_srv_c0 = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, server_concurrency)) as pool:
        fut_map_c = {
            pool.submit(
                client.check_single,
                corpus[idx].code,
                60,
                f"dc_c_{corpus[idx].case_id}",
                False,
            ): corpus[idx].case_id
            for idx in order_cached
        }
        for fut, cid in fut_map_c.items():
            srv_cached[cid] = fut.result()
    srv_cached_wall_s = time.perf_counter() - t_srv_c0

    # Pass 3: Cold `lake env lean --json` Oracle (runs AFTER server waves so zero CPU interference!)
    oracle_results: dict[str, OracleOutcome] = {}
    t_ora0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="lean_oracle_") as tmp_s:
        tmp_dir = Path(tmp_s)

        def _call_oracle(c: ConformanceCase) -> OracleOutcome:
            if oracle_fn is not None:
                return oracle_fn(c)
            return run_cold_lake_env_lean_one(c, project_dir, lake_bin, tmp_dir)

        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, oracle_concurrency)) as pool:
            futs = {pool.submit(_call_oracle, c): c.case_id for c in corpus}
            for fut, cid in futs.items():
                oracle_results[cid] = fut.result()
    oracle_wall_s = time.perf_counter() - t_ora0
    oracle_cpu_sum_s = sum(o.wall_ms for o in oracle_results.values()) / 1000.0

    # Compare every single case head-to-head
    uncached_matches = 0
    cached_matches = 0
    severity_matches = 0
    line_comparable = 0
    line_exact_matches = 0
    discrepancies: list[dict[str, Any]] = []
    per_case_rows: list[dict[str, Any]] = []

    for c in corpus:
        ora = oracle_results[c.case_id]
        su = srv_uncached[c.case_id]
        sc = srv_cached[c.case_id]

        u_ok = su.verdict == ora.verdict
        c_ok = sc.verdict == ora.verdict
        if u_ok:
            uncached_matches += 1
        if c_ok:
            cached_matches += 1

        su_sev, su_line = extract_server_first_diag(su)
        sev_ok = (su_sev == ora.first_diag_severity) or (
            ora.verdict == Verdict.VALID and su.verdict == Verdict.VALID
        )
        if sev_ok:
            severity_matches += 1

        line_ok: Optional[bool] = None
        if ora.first_diag_line is not None and su_line is not None:
            line_comparable += 1
            line_ok = (su_line == ora.first_diag_line)
            if line_ok:
                line_exact_matches += 1

        if not (u_ok and c_ok):
            discrepancies.append(
                {
                    "case_id": c.case_id,
                    "category": c.category,
                    "oracle_verdict": ora.verdict.value,
                    "server_uncached_verdict": su.verdict.value,
                    "server_cached_verdict": sc.verdict.value,
                    "oracle_msg": ora.sample_message,
                    "server_summary": su.diagnostic_summary(),
                }
            )

        per_case_rows.append(
            {
                "case_id": c.case_id,
                "category": c.category,
                "oracle_verdict": ora.verdict.value,
                "server_uncached_verdict": su.verdict.value,
                "server_cached_verdict": sc.verdict.value,
                "verdict_match": (u_ok and c_ok),
                "oracle_diag_line": ora.first_diag_line,
                "server_diag_line": su_line,
                "line_match": line_ok,
                "oracle_wall_ms": round(ora.wall_ms, 2),
                "server_uncached_ms": round(su.wall_ms, 2),
                "server_cached_ms": round(sc.wall_ms, 2),
            }
        )

    n = len(corpus)
    uncached_pct = round(100.0 * uncached_matches / n, 2)
    cached_pct = round(100.0 * cached_matches / n, 2)
    sev_pct = round(100.0 * severity_matches / n, 2)
    line_pct = round(100.0 * line_exact_matches / max(1, line_comparable), 2)
    overall_passed = (uncached_matches == n) and (cached_matches == n)

    if not quiet:
        print("-" * 88)
        print(
            f"[conformance] Uncached Verdict Agreement : {uncached_matches}/{n} ({uncached_pct:.2f}%)\n"
            f"[conformance] Cached   Verdict Agreement : {cached_matches}/{n} ({cached_pct:.2f}%)\n"
            f"[conformance] Severity Agreement         : {severity_matches}/{n} ({sev_pct:.2f}%)\n"
            f"[conformance] Diagnostic Line Agreement  : {line_exact_matches}/{line_comparable} ({line_pct:.2f}%)\n"
            f"[conformance] Wall Time ({n} cases)      : "
            f"Cold `lake env lean`={oracle_wall_s:.2f}s (cum={oracle_cpu_sum_s:.1f}s) | "
            f"Server Uncached={srv_uncached_wall_s:.2f}s ({oracle_wall_s / max(srv_uncached_wall_s, 1e-6):.1f}x faster) | "
            f"Server Cached={srv_cached_wall_s:.3f}s ({oracle_wall_s / max(srv_cached_wall_s, 1e-6):.0f}x faster)"
        )
        if discrepancies:
            print("[conformance] DISCREPANCIES:")
            for d in discrepancies[:10]:
                print(f"  - {d}")
        print("-" * 88)

    return {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "overall_passed": overall_passed,
        "total_cases": n,
        "uncached_verdict_matches": uncached_matches,
        "uncached_verdict_agreement_pct": uncached_pct,
        "cached_verdict_matches": cached_matches,
        "cached_verdict_agreement_pct": cached_pct,
        "severity_matches": severity_matches,
        "severity_agreement_pct": sev_pct,
        "diagnostic_line_comparable": line_comparable,
        "diagnostic_line_exact_matches": line_exact_matches,
        "diagnostic_line_agreement_pct": line_pct,
        "cold_oracle_wall_s": round(oracle_wall_s, 3),
        "cold_oracle_cumulative_s": round(oracle_cpu_sum_s, 2),
        "server_uncached_wall_s": round(srv_uncached_wall_s, 3),
        "server_cached_wall_s": round(srv_cached_wall_s, 4),
        "wall_speedup_uncached_vs_parallel_cold": round(oracle_wall_s / max(srv_uncached_wall_s, 1e-6), 2),
        "wall_speedup_cached_vs_parallel_cold": round(oracle_wall_s / max(srv_cached_wall_s, 1e-6), 1),
        "discrepancies": discrepancies,
        "cases": per_case_rows,
    }


def run_self_tests() -> int:
    from verify_suite import MockFaultConfig, _MockLeanEngine

    print("[conformance-self-test] Validating 72-case differential conformance runner...")
    engine = _MockLeanEngine(MockFaultConfig())

    def _hook(
        method: str,
        path: str,
        body_bytes: Optional[bytes],
        headers: dict[str, str],
    ) -> tuple[int, bytes]:
        if method == "GET" and path == "/openapi.json":
            return 200, json.dumps({"paths": {"/api/check": {}}}).encode("utf-8")
        if method == "POST" and path == "/api/check":
            body = json.loads((body_bytes or b"{}").decode("utf-8"))
            results = []
            for it in body.get("snippets", []):
                ev = engine.evaluate(it["code"], 30)
                results.append({"id": it["id"], **ev})
            return 200, json.dumps({"results": results}).encode("utf-8")
        return 404, b"{}"

    def _mock_oracle(case: ConformanceCase) -> OracleOutcome:
        ev = engine.evaluate(case.code, 30)
        resp = ev.get("response") or {}
        msgs = resp.get("messages") or []
        has_err = any(m.get("severity") == "error" for m in msgs)
        has_sor = bool(resp.get("sorries")) or any(
            "sorry" in str(m.get("data", "")).lower() for m in msgs if m.get("severity") == "warning"
        )
        v = Verdict.INVALID if has_err else (Verdict.SORRY if has_sor else Verdict.VALID)
        sev = "error" if has_err else ("warning" if has_sor else None)
        ln = ((resp.get("sorries") or [{}])[0].get("pos") or {}).get("line") if has_sor else None
        return OracleOutcome(
            case_id=case.case_id,
            verdict=v,
            returncode=1 if has_err else 0,
            wall_ms=10.0,
            first_diag_line=ln,
            first_diag_severity=sev,
        )

    rep = run_differential_conformance(
        base_url="http://mock.local:8000",
        project_dir=Path("."),
        server_concurrency=8,
        oracle_concurrency=8,
        oracle_fn=_mock_oracle,
        transport_hook=_hook,
        quiet=True,
    )
    assert rep["total_cases"] == 72, f"Expected 72 cases, got {rep['total_cases']}"
    assert rep["overall_passed"], f"Self-test failed: {rep['discrepancies']}"
    print(
        f"  [PASS] 72/72 uncached & 72/72 cached cases matched mock oracle "
        f"({rep['uncached_verdict_agreement_pct']}% / {rep['cached_verdict_agreement_pct']}%)."
    )
    return 0


def main(argv: Optional[list[str]] = None) -> int:
    p = argparse.ArgumentParser(description="Cold `lake env lean` Differential Conformance Gate")
    p.add_argument("--base-url", default=os.environ.get("KIMINA_URL", "http://127.0.0.1:8000"))
    p.add_argument(
        "--project-dir",
        type=Path,
        default=Path("/home/paws/kimina-lean-server/mathlib4"),
        help="Mathlib Lean project directory for `lake env lean` (default: /home/paws/kimina-lean-server/mathlib4)",
    )
    p.add_argument(
        "--lake-bin",
        default="/home/paws/.elan/bin/lake",
        help="Path to `lake` executable (falls back to PATH `lake` if not found)",
    )
    p.add_argument("--server-concurrency", type=int, default=24)
    p.add_argument("--oracle-concurrency", type=int, default=24)
    p.add_argument("--output", type=Path, default=None)
    p.add_argument("--self-test", action="store_true")
    args = p.parse_args(argv)

    if args.self_test:
        return run_self_tests()

    lake_bin = args.lake_bin if Path(args.lake_bin).exists() else "lake"
    report = run_differential_conformance(
        base_url=args.base_url,
        project_dir=args.project_dir,
        lake_bin=lake_bin,
        server_concurrency=args.server_concurrency,
        oracle_concurrency=args.oracle_concurrency,
    )
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"[conformance] Saved report to {args.output}")
    return 0 if report["overall_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
