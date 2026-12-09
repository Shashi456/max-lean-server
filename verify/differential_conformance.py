#!/usr/bin/env python3
"""
Cold `lake env lean --json` Differential Conformance Gate (72 cases, stdlib only).
Compares uncached (`X-Bypass-Cache: 1`) and L1-cached server verdicts & diagnostic lines
against fresh parallel cold `lake env lean --json` subprocesses.
"""

from __future__ import annotations

import argparse
import concurrent.futures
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

from verify_suite import KiminaClientAdapter, NormalizedResult, SORRY_WARNING_PATTERNS, Verdict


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


FRONTIER_AF_SAMPLES: tuple[tuple[str, str], ...] = (
    ("frontieraf_bogachev_lusin",
     "import Mathlib\nopen Filter MeasureTheory Set\nopen scoped BoundedContinuousFunction ENNReal Topology\n"
     "namespace Dataset\nnamespace Bogachev\nopen MeasureTheory\n\n"
     "def HasLusinPropertyN {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]\n"
     "    (F : X → Y) (μ : Measure X) (ν : Measure Y) : Prop :=\n"
     "  ∀ A : Set X, NullMeasurableSet A μ → μ A = 0 → ν (F '' A) = 0\n\n"
     "theorem hasLusinPropertyN_iff_maps_nullMeasurableSet\n"
     "    {n : ℕ} {F : (Fin n → ℝ) → (Fin n) → ℝ} (hF : NullMeasurable F volume) :\n"
     "    HasLusinPropertyN F volume volume ↔\n      ∀ A : Set (Fin n → ℝ),\n"
     "        NullMeasurableSet A volume → NullMeasurableSet (F '' A) volume := by\n"
     "  sorry\nend Bogachev\nend Dataset\n"),
    ("frontieraf_bogachev_gaussian_rotation",
     "import Mathlib\nopen MeasureTheory ProbabilityTheory\nopen scoped ENNReal\n"
     "namespace Dataset\nnamespace BogachevGaussian\n\n"
     "theorem bogachev_gaussian_1_9_2_rotation_characterization {n : ℕ}\n"
     "    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] :\n"
     "    (IsGaussian μ ∧ ∫ x, x ∂μ = 0) ↔\n      ∀ φ : ℝ, (μ.prod μ).map\n"
     "          (fun p ↦ (Real.sin φ • p.1 + Real.cos φ • p.2,\n"
     "            Real.cos φ • p.1 - Real.sin φ • p.2)) = μ.prod μ := by\n"
     "  sorry\nend BogachevGaussian\nend Dataset\n"),
    ("frontieraf_conway_eberlein_smulian",
     "import Mathlib\nopen Filter MeasureTheory Set\nopen scoped Topology\n"
     "namespace Dataset\nnamespace ConwayFunctionalAnalysis\nuniverse u\nopen Filter\n\n"
     "theorem conway_V_13_1_eberlein_smulian\n"
     "    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]\n    (A : Set E) :\n"
     "    let subsequences := ∀ u : ℕ → E, (∀ n, u n ∈ A) →\n"
     "      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : E,\n"
     "        Tendsto (fun n ↦ toWeakSpace ℂ E (u (φ n))) atTop (𝓝 (toWeakSpace ℂ E x))\n"
     "    let clusterPoints := ∀ u : ℕ → E, (∀ n, u n ∈ A) →\n"
     "      ∃ x : E, MapClusterPt (toWeakSpace ℂ E x) atTop (fun n ↦ toWeakSpace ℂ E (u n))\n"
     "    List.TFAE [subsequences, clusterPoints,\n      IsCompact (closure (toWeakSpace ℂ E '' A))] := by\n"
     "  sorry\nend ConwayFunctionalAnalysis\nend Dataset\n"),
    ("frontieraf_engelking_normal_product",
     "import Mathlib\nopen Set TopologicalSpace Topology\n"
     "namespace Dataset\nnamespace EngelkingGeneralTopology\nuniverse u v w\n\n"
     "def IsOpenCover {X : Type u} [TopologicalSpace X] {ι : Type v}\n    (U : ι → Set X) : Prop :=\n"
     "  (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = univ\n\n"
     "def Refines {X : Type u} {ι : Type v} {κ : Type w} (V : κ → Set X)\n    (U : ι → Set X) : Prop :=\n"
     "  ∀ j, ∃ i, V j ⊆ U i\n\n"
     "def IsCountablyParacompact (X : Type u) [TopologicalSpace X] : Prop :=\n  T2Space X ∧\n"
     "    ∀ (ι : Type u) (_ : Countable ι) (U : ι → Set X), IsOpenCover U →\n"
     "      ∃ (κ : Type u) (V : κ → Set X), IsOpenCover V ∧ Refines V U ∧ LocallyFinite V\n\n"
     "theorem engelking_5_2_8_normal_product_interval\n    {X : Type u} [TopologicalSpace X] [T1Space X] :\n"
     "    (NormalSpace X ∧ IsCountablyParacompact X) ↔\n      NormalSpace (X × Set.Icc (0 : ℝ) 1) := by\n"
     "  sorry\nend EngelkingGeneralTopology\nend Dataset\n"),
    ("frontieraf_folland_wiener_inverse",
     "import Mathlib\nopen MeasureTheory\nopen scoped ENNReal\nnamespace Dataset\nnamespace FollandHarmonic\n\n"
     "theorem folland_1_18_wiener_inverse_of_absolutely_convergent_series (a : ℤ → ℂ)\n    (ha : Summable a)\n"
     "    (hne : ∀ θ : ℝ, ∑' n : ℤ, a n * Complex.exp (n * θ * Complex.I) ≠ 0) :\n"
     "    ∃ b : ℤ → ℂ, Summable b ∧ ∀ θ : ℝ,\n"
     "      (∑' n : ℤ, b n * Complex.exp (n * θ * Complex.I)) *\n"
     "        (∑' n : ℤ, a n * Complex.exp (n * θ * Complex.I)) = 1 := by\n"
     "  sorry\nend FollandHarmonic\nend Dataset\n"),
    ("frontieraf_grafakos_schwartz_fourier",
     "import Mathlib\nopen Filter MeasureTheory Metric\nopen scoped ENNReal FourierTransform SchwartzMap Topology\n"
     "namespace Dataset\nnamespace GrafakosFourier\n\n"
     "theorem grafakos_2_2_14_fourier_identities_on_schwartz\n    {n : ℕ} (f g h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :\n"
     "    ((∫ x, f x * 𝓕 g x) = ∫ x, 𝓕 f x * g x) ∧\n      𝓕⁻ (𝓕 f) = f ∧ 𝓕 (𝓕⁻ f) = f := by\n"
     "  sorry\nend GrafakosFourier\nend Dataset\n"),
    ("frontieraf_hayman_picard",
     "import Mathlib\nopen Filter Set ValueDistribution\nnamespace Dataset\nnamespace HaymanMeromorphic\n\n"
     "theorem hayman_2_0_picard_theorem (f : ℂ → ℂ) (hf : Meromorphic f)\n    (hnf : ∀ z, MeromorphicNFAt f z)\n"
     "    (htr : ¬ ∃ p q : Polynomial ℂ, q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → f z = p.eval z / q.eval z) :\n"
     "    ∃ a b : ℂ, {c : ℂ | ¬ {z : ℂ | f z = c}.Infinite} ⊆ {a, b} := by\n"
     "  sorry\nend HaymanMeromorphic\nend Dataset\n"),
    ("frontieraf_kallenberg_cond_dist",
     "import Mathlib\nopen Filter MeasureTheory ProbabilityTheory Set\nopen scoped ENNReal NNReal\n"
     "namespace Dataset\nnamespace KallenbergProbability\n\n"
     "theorem kallenberg_8_5_conditional_distributions\n    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]\n"
     "    [MeasurableSpace T] [StandardBorelSpace T] (μ : Measure Ω)\n"
     "    [IsProbabilityMeasure μ] (ξ : Ω → S) (η : Ω → T)\n    (hξ : Measurable ξ) (hη : Measurable η) :\n"
     "    ∃ κ : Kernel S T, IsMarkovKernel κ ∧\n      μ.map (fun ω ↦ (ξ ω, η ω)) = μ.map ξ ⊗ₘ κ := by\n"
     "  sorry\nend KallenbergProbability\nend Dataset\n"),
)

_STATIC_CORPUS_GROUPS: tuple[tuple[str, tuple[tuple[str, str], ...]], ...] = (
    ("mathlib_valid", (
        ("mathlib_valid_norm_num_rat",
            "import Mathlib\n\ntheorem dc_nn_{nonce} : ((5 : ℚ) / 12 + 7 / 18 = 29 / 36) := by norm_num\n"),
        ("mathlib_valid_prime_decide", "import Mathlib\n\ntheorem dc_pr_{nonce} : Nat.Prime 101 := by decide\n"),
        ("mathlib_valid_finset_gauss",
         "import Mathlib\n\ntheorem dc_gauss_{nonce} (n : ℕ) :\n"
         "    ((Finset.range (n + 1)).sum (fun i => i)) * 2 = n * (n + 1) := by\n"
         "  induction n with\n  | zero => simp\n  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring\n"),
        ("mathlib_valid_multicommand_chain",
         "import Mathlib\n\ndef dc_sq_{nonce} (z : ℤ) : ℤ := z * z\n"
         "lemma dc_sq_nn_{nonce} (z : ℤ) : 0 ≤ dc_sq_{nonce} z := mul_self_nonneg z\n"
         "theorem dc_sq_add_{nonce} (a b : ℤ) : 0 ≤ dc_sq_{nonce} a + dc_sq_{nonce} b :=\n"
         "  add_nonneg (dc_sq_nn_{nonce} a) (dc_sq_nn_{nonce} b)\n"),
    )),
    ("mathlib_invalid", (
        ("mathlib_invalid_rfl", "import Mathlib\n\ntheorem dc_bad_rfl_{nonce} : (2 : Nat) + 2 = 5 := rfl\n"),
        ("mathlib_invalid_omega", "import Mathlib\n\ntheorem dc_bad_om_{nonce} (n : Nat) : n + 2 ≤ n := by omega\n"),
        ("mathlib_invalid_linarith", "import Mathlib\n\ntheorem dc_bad_lin_{nonce} (x : ℚ) (h : x > 0) : x < -1 := by linarith\n"),
        ("mathlib_invalid_unsolved_goal",
            "import Mathlib\n\ntheorem dc_unsolved_{nonce} (P Q : Prop) (hp : P) : P ∧ Q := by\n  constructor\n  exact hp\n"),
        ("mathlib_invalid_syntax", "import Mathlib\n\ntheorem dc_syn_{nonce} : 1 = 1 := by exact (((\n"),
        ("mathlib_invalid_unknown_ident", "import Mathlib\n\ntheorem dc_unk_{nonce} : UnknownIdentXYZ_{nonce} = 1 := rfl\n"),
        ("mathlib_invalid_nonterminating_def", "import Mathlib\n\ndef dc_inf_{nonce} (n : Nat) : Nat := dc_inf_{nonce} (n + 1)\n"),
        ("mathlib_invalid_unsafe_in_theorem",
            "import Mathlib\n\nunsafe def dc_u_{nonce} : False := dc_u_{nonce}\ntheorem dc_ut_{nonce} : False := dc_u_{nonce}\n"),
        ("mathlib_invalid_prime_91", "import Mathlib\n\ntheorem dc_notprime_{nonce} : Nat.Prime 91 := by decide\n"),
    )),
    ("sorry_traps", (
        ("sorry_direct_term", "import Mathlib\n\ntheorem dc_s1_{nonce} : False := sorry\n"),
        ("sorry_by_tactic", "import Mathlib\n\ntheorem dc_s2_{nonce} (x : ℝ) : x = x + 1 := by sorry\n"),
        ("admit_by_tactic", "import Mathlib\n\ntheorem dc_s3_{nonce} (n : Nat) : n = n + 1 := by admit\n"),
        ("sorry_hidden_in_helper_lemma",
            "import Mathlib\n\nlemma dc_hs_{nonce} : False := by sorry\ntheorem dc_hm_{nonce} : (1 : ℝ) = 2 := False.elim dc_hs_{nonce}\n"),
        ("sorry_hidden_in_def_subtype",
            "import Mathlib\n\nnoncomputable def dc_w_{nonce} : {n : Nat // n < 0} := sorry\ntheorem dc_wt_{nonce} : ∃ n : Nat, n < 0 := ⟨(dc_w_{nonce}).1, (dc_w_{nonce}).2⟩\n"),
        ("sorry_with_linter_all_false",
            "import Mathlib\nset_option linter.all false\n\ntheorem dc_snl_{nonce} : 1 = 2 := by sorry\n"),
        ("sorry_af2_one_sorry_implication",
            "import Mathlib\n\ntheorem dc_ref1_{nonce} (n : Nat) : n + n = 2 * n := by sorry\ntheorem dc_imp1_{nonce} : ∀ n : Nat, n + n = 2 * n := fun n => dc_ref1_{nonce} n\n"),
        ("sorry_af2_two_sorry_implication",
            "import Mathlib\n\ntheorem dc_ref2_{nonce} (n : Nat) : n + n = 2 * n := by sorry\ntheorem dc_imp2_{nonce} : ∀ n : Nat, n + n = 3 * n := by sorry\n"),
    )),
    ("augmented_headers", (
        ("augmented_mathlib_aesop_invalid",
            "import Mathlib\nimport Aesop\n\nset_option maxHeartbeats 400000\ntheorem dc_aug_inv_{nonce} (x : ℝ) : x + 1 = x := by linarith\n"),
        ("augmented_mathlib_aesop_sorry",
            "import Mathlib\nimport Aesop\n\ntheorem dc_aug_sor_{nonce} (x : ℝ) : x + 1 = x := by sorry\n"),
        ("augmented_mathlib_std_batteries_valid",
            "import Mathlib\nimport Std\nimport Aesop\n\ntheorem dc_aug_std_{nonce} (a b : ℤ) : (a - b) * (a + b) = a^2 - b^2 := by ring\n"),
        ("reverse_aesop_then_mathlib_valid",
            "import Aesop\nimport Mathlib\n\ntheorem dc_rev_am_{nonce} (a b : ℤ) : a + b = b + a := by omega\n"),
        ("reverse_aesop_then_mathlib_invalid",
            "import Aesop\nimport Mathlib\n\ntheorem dc_rev_aminv_{nonce} : (1 : Nat) = 3 := rfl\n"),
    )),
    ("narrow_and_core", (
        ("narrow_nat_basic_valid",
            "import Mathlib.Data.Nat.Basic\n\ntheorem dc_nb_{nonce} (a b : Nat) : a * b = b * a := Nat.mul_comm a b\n"),
        ("narrow_nat_basic_root_def_irrational",
            "import Mathlib.Data.Nat.Basic\n\ndef Irrational (n : Nat) : Prop := n > 0\ntheorem dc_nirr_{nonce} : Irrational 5 := by unfold Irrational; decide\n"),
        ("narrow_nat_basic_unimported_ring_invalid",
            "import Mathlib.Data.Nat.Basic\n\ntheorem dc_nring_{nonce} (x y : Int) : (x+y)^2 = x^2 + 2*x*y + y^2 := by ring\n"),
        ("narrow_real_and_ring_valid",
            "import Mathlib.Data.Real.Basic\nimport Mathlib.Tactic.Ring\n\ntheorem dc_rr_{nonce} (x y : ℝ) : (x + y)^2 - x^2 = 2*x*y + y^2 := by ring\n"),
        ("bogus_mathlib_submodule_invalid",
            "import Mathlib.Data.Nat.NonExistentOracleMod_{nonce}\ntheorem dc_bog1_{nonce} : True := trivial\n"),
        ("mathlib_plus_bogus_coimport_invalid",
            "import Mathlib\nimport Mathlib.NonExistentCoMod_{nonce}\ntheorem dc_bog2_{nonce} : True := trivial\n"),
        ("core_import_init_valid", "import Init\n\ntheorem dc_init_{nonce} : [1, 2, 3].length = 3 := rfl\n"),
        ("core_import_std_valid", "import Std\n\ntheorem dc_std_{nonce} (n m : Nat) : n + m = m + n := Nat.add_comm n m\n"),
        ("empty_header_root_def_finset_valid",
            "def Finset (α : Type) := List α\ntheorem dc_empv_{nonce} : ([] : Finset Nat) = [] := rfl\n"),
        ("empty_header_invalid_type", "theorem dc_empi_{nonce} : (1 : Nat) + 1 = 3 := rfl\n"),
    )),
    ("header_edge", (
        ("hdr_leading_line_comment_with_fake_import",
            "-- leading comment\n-- import FakeModule\nimport Mathlib -- inline\n\ntheorem dc_hlc_{nonce} : (6 : ℤ) * 7 = 42 := by norm_num\n"),
        ("hdr_nested_block_comment_before_import",
            "/- outer /- inner\nimport FakeNestedModule\n-/ still outer -/\nimport Mathlib\n\ntheorem dc_hbc_{nonce} (x : ℝ) : x + 0 = x := by ring\n"),
        ("hdr_module_doc_after_import",
            "import Mathlib\n/-!\n# Doc\nimport FakeInDoc\n-/\ntheorem dc_hdoc_{nonce} : Nat.Prime 17 := by decide\n"),
        ("hdr_same_line_command_after_multiline_comment",
            "import Init /- line 1\nline 2 -/ theorem dc_hsl_{nonce} : 2 + 3 = 5 := rfl\n"),
        ("hdr_midfile_import_after_def_invalid",
            "def dc_pre_{nonce} : Nat := 1\nimport Mathlib\ntheorem dc_hmid_{nonce} : True := trivial\n"),
        ("hdr_tab_after_import_invalid", "import\tInit\ntheorem dc_htab_{nonce} : 1 = 1 := rfl\n"),
        ("hdr_guillemet_missing_module_invalid", "import «Missing Escaped Mod {nonce}»\ntheorem dc_hgui_{nonce} : True := trivial\n"),
        ("opt_autoImplicit_false_unbound_invalid",
            "import Mathlib\nset_option autoImplicit false\n\ntheorem dc_aoff_{nonce} : unbound_v = unbound_v := rfl\n"),
        ("opt_autoImplicit_true_unbound_valid",
            "import Mathlib\nset_option autoImplicit true\n\ntheorem dc_aon_{nonce} : unbound_v = unbound_v := rfl\n"),
        ("opt_universe_open_namespace_section_valid",
         "import Mathlib\nuniverse u\nopen Nat\nnamespace DCOuter\nsection DCInner\nvariable {α : Type u}\n"
         "theorem dc_ns_{nonce} (l : List α) : l.length + 0 = l.length := by simp\nend DCInner\nend DCOuter\n"),
    )),
)


def build_conformance_corpus(nonce: str) -> list[ConformanceCase]:
    groups = {cat: [ConformanceCase(cid, cat, tmpl.replace("{nonce}", nonce)) for cid, tmpl in specs] for cat,
        specs in _STATIC_CORPUS_GROUPS}
    cases: list[ConformanceCase] = []
    for k in range(1, 5):
        cases.append(ConformanceCase(f"mathlib_valid_ring_{k}", "mathlib_valid", f"import Mathlib\n\ntheorem dc_ring_{k}_{nonce} (x y : ℝ) :\n    (x + {k} * y) ^ 3 = x^3 + {3*k}*x^2*y + {3*k*k}*x*y^2 + {k**3}*y^3 := by\n  ring\n"))
    for k in range(1, 4):
        cases.append(ConformanceCase(f"mathlib_valid_omega_{k}", "mathlib_valid", f"import Mathlib\n\ntheorem dc_omega_{k}_{nonce} (a b : ℤ) (h1 : a + b ≤ {10 + k}) (h2 : b ≥ 4) :\n    a ≤ {6 + k} := by\n  omega\n"))
    for k in range(1, 4):
        cases.append(ConformanceCase(f"mathlib_valid_linarith_{k}", "mathlib_valid", f"import Mathlib\n\ntheorem dc_lin_{k}_{nonce} (x y : ℚ) (h1 : 2*x + y < {5 + k}) (h2 : y ≥ 3) :\n    2*x < {2 + k} := by\n  linarith\n"))
    cases.extend(groups["mathlib_valid"])

    for k in range(1, 4):
        cases.append(ConformanceCase(f"mathlib_invalid_poly_{k}", "mathlib_invalid", f"import Mathlib\n\ntheorem dc_bad_poly_{k}_{nonce} (x y : ℝ) :\n    (x + {k} * y) ^ 2 = x ^ 2 + {k * k} * y ^ 2 := by\n  ring\n"))
    cases.extend(groups["mathlib_invalid"])
    cases.extend(groups["sorry_traps"])

    aug_hdr = "import Mathlib\nimport Aesop\n\nset_option maxHeartbeats 400000\nopen BigOperators Real Nat Topology Rat\n\n"
    for k in range(1, 4):
        cases.append(ConformanceCase(f"augmented_mathlib_aesop_valid_{k}", "augmented_headers", f"{aug_hdr}theorem dc_aug_v_{k}_{nonce} (x y : ℝ) (h : x = y) : x ^ {k + 1} + 1 = y ^ {k + 1} + 1 := by\n  aesop\n"))
    cases.extend(groups["augmented_headers"])
    cases.extend(groups["narrow_and_core"])
    cases.extend(groups["header_edge"])

    for fid, fcode in FRONTIER_AF_SAMPLES:
        cases.append(ConformanceCase(fid, "frontier_af", fcode))
    cases.append(ConformanceCase("frontieraf_mutated_invalid_type", "frontier_af", f"import Mathlib\nopen Filter MeasureTheory Set\n\ntheorem dc_faf_bad1_{nonce} (μ : Measure ℝ) : μ (Set.univ : Set ℕ) = 0 := by\n  sorry\n"))
    cases.append(ConformanceCase("frontieraf_mutated_unknown_typeclass", "frontier_af", f"import Mathlib\nopen TopologicalSpace\n\ntheorem dc_faf_bad2_{nonce} (X : Type*) [NonExistentSpaceClassXYZ X] : True := by\n  sorry\n"))
    return cases


def run_cold_lake_env_lean_one(
    case: ConformanceCase, project_dir: Path, lake_bin: str, tmp_dir: Path, timeout_s: float = 90.0,
) -> OracleOutcome:
    lean_file = tmp_dir / f"{case.case_id}_{uuid.uuid4().hex[:6]}.lean"
    lean_file.write_text(case.code, encoding="utf-8")
    t0 = time.perf_counter()
    try:
        proc = subprocess.run([lake_bin, "env", "lean", "--json", str(lean_file)], cwd=str(project_dir), capture_output=True,
            text=True, timeout=timeout_s, check=False)
        wall_ms = (time.perf_counter() - t0) * 1000.0
    except subprocess.TimeoutExpired:
        return OracleOutcome(case.case_id, Verdict.TIMEOUT, -1, (time.perf_counter() - t0) * 1000.0,
            sample_message=f"Cold `lake env lean` timed out after {timeout_s}s")
    finally:
        lean_file.unlink(missing_ok=True)

    error_lines: list[int] = []
    warning_lines: list[int] = []
    has_error = has_sorry = False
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
        sev, data = str(obj.get("severity", "")).lower(), str(obj.get("data", ""))
        pos_ln = (obj.get("pos") or {}).get("line")
        ln_int = int(pos_ln) if isinstance(pos_ln, int) else None
        if first_sev is None and sev in ("error", "warning"):
            first_sev, first_line, sample_msg = sev, ln_int, data[:180]
        if sev == "error":
            has_error = True
            if ln_int is not None:
                error_lines.append(ln_int)
            if first_sev != "error":
                first_sev, first_line, sample_msg = "error", ln_int, data[:180]
        elif sev == "warning":
            if ln_int is not None:
                warning_lines.append(ln_int)
            low_d = data.lower()
            if any(p in low_d for p in SORRY_WARNING_PATTERNS) or "sorry" in low_d:
                has_sorry = True

    if proc.returncode != 0 and not has_error:
        has_error = True
        combined = (proc.stderr or proc.stdout or "").strip()
        sample_msg = sample_msg or combined[:180]
        m = re.search(r":(\d+):\d+:\s*error", combined)
        if m and first_line is None:
            first_line, first_sev = int(m.group(1)), "error"

    verdict = Verdict.INVALID if has_error else (Verdict.SORRY if has_sorry else Verdict.VALID)
    return OracleOutcome(case.case_id, verdict, proc.returncode, wall_ms, error_lines, warning_lines, first_line, first_sev,
        sample_msg)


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


def run_differential_conformance(
    base_url: str, project_dir: Path, lake_bin: str = "lake", server_concurrency: int = 24,
    oracle_concurrency: int = 24, seed: int = 20261209,
    oracle_fn: Optional[Callable[[ConformanceCase], OracleOutcome]] = None,
    transport_hook: Optional[Callable[[str, str, Optional[bytes], dict[str, str]], tuple[int, bytes]]] = None,
    quiet: bool = False,
) -> dict[str, Any]:
    corpus = build_conformance_corpus(uuid.uuid4().hex[:8])
    rng = random.Random(seed)
    client = KiminaClientAdapter(base_url=base_url, schema_mode="auto", bypass_cache=False, transport_hook=transport_hook)
    client.resolve_spec()
    if not quiet:
        print(f"[conformance] Running {len(corpus)}-case differential conformance (server={base_url} @ c={server_concurrency} vs cold `lake env lean` @ c={oracle_concurrency})...")

    def _run_server_wave(order: list[int], tag: str, bypass: bool) -> tuple[dict[str, NormalizedResult], float]:
        out: dict[str, NormalizedResult] = {}
        t0 = time.perf_counter()
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, server_concurrency)) as pool:
            futs = {pool.submit(client.check_single, corpus[i].code, 60, f"{tag}_{corpus[i].case_id}", bypass): corpus[i].case_id for i in order}
            for fut, cid in futs.items():
                out[cid] = fut.result()
        return out, time.perf_counter() - t0

    order_u = list(range(len(corpus)))
    rng.shuffle(order_u)
    srv_uncached, srv_u_s = _run_server_wave(order_u, "dc_u", True)

    order_c = list(range(len(corpus)))
    rng.shuffle(order_c)
    _run_server_wave(order_c, "dc_prime", False)
    rng.shuffle(order_c)
    srv_cached, srv_c_s = _run_server_wave(order_c, "dc_c", False)

    oracle_results: dict[str, OracleOutcome] = {}
    t_ora0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="lean_oracle_") as tmp_s:
        tmp_dir = Path(tmp_s)
        call_ora = oracle_fn or (lambda c: run_cold_lake_env_lean_one(c, project_dir, lake_bin, tmp_dir))
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, oracle_concurrency)) as pool:
            futs = {pool.submit(call_ora, c): c.case_id for c in corpus}
            for fut, cid in futs.items():
                oracle_results[cid] = fut.result()
    ora_wall_s = time.perf_counter() - t_ora0
    ora_cpu_s = sum(o.wall_ms for o in oracle_results.values()) / 1000.0

    u_matches = c_matches = sev_matches = ln_comp = ln_matches = 0
    discrepancies: list[dict[str, Any]] = []
    rows: list[dict[str, Any]] = []

    for c in corpus:
        ora, su, sc = oracle_results[c.case_id], srv_uncached[c.case_id], srv_cached[c.case_id]
        u_ok, c_ok = (su.verdict == ora.verdict), (sc.verdict == ora.verdict)
        u_matches += int(u_ok)
        c_matches += int(c_ok)
        su_sev, su_ln = extract_server_first_diag(su)
        if su_sev == ora.first_diag_severity or (ora.verdict == Verdict.VALID and su.verdict == Verdict.VALID):
            sev_matches += 1
        ln_ok: Optional[bool] = None
        if ora.first_diag_line is not None and su_ln is not None:
            ln_comp += 1
            ln_ok = su_ln == ora.first_diag_line
            ln_matches += int(ln_ok)
        if not (u_ok and c_ok):
            discrepancies.append({
                "case_id": c.case_id, "category": c.category, "oracle_verdict": ora.verdict.value,
                "server_uncached_verdict": su.verdict.value, "server_cached_verdict": sc.verdict.value,
                "oracle_msg": ora.sample_message, "server_summary": su.diagnostic_summary(),
            })
        rows.append({
            "case_id": c.case_id, "category": c.category, "oracle_verdict": ora.verdict.value,
            "server_uncached_verdict": su.verdict.value, "server_cached_verdict": sc.verdict.value,
            "verdict_match": u_ok and c_ok, "oracle_diag_line": ora.first_diag_line, "server_diag_line": su_ln,
            "line_match": ln_ok, "oracle_wall_ms": round(ora.wall_ms, 2),
            "server_uncached_ms": round(su.wall_ms, 2), "server_cached_ms": round(sc.wall_ms, 2),
        })

    n = len(corpus)
    u_pct, c_pct = round(100.0 * u_matches / n, 2), round(100.0 * c_matches / n, 2)
    sev_pct, ln_pct = round(100.0 * sev_matches / n, 2), round(100.0 * ln_matches / max(1, ln_comp), 2)
    passed = u_matches == n and c_matches == n

    if not quiet:
        print("-" * 88)
        print(
            f"[conformance] Uncached Verdict Agreement : {u_matches}/{n} ({u_pct:.2f}%)\n"
            f"[conformance] Cached   Verdict Agreement : {c_matches}/{n} ({c_pct:.2f}%)\n"
            f"[conformance] Severity Agreement         : {sev_matches}/{n} ({sev_pct:.2f}%)\n"
            f"[conformance] Diagnostic Line Agreement  : {ln_matches}/{ln_comp} ({ln_pct:.2f}%)\n"
            f"[conformance] Wall Time ({n} cases)      : Cold `lake env lean`={ora_wall_s:.2f}s (cum={ora_cpu_s:.1f}s) | "
            f"Server Uncached={srv_u_s:.2f}s ({ora_wall_s / max(srv_u_s, 1e-6):.1f}x faster) | "
            f"Server Cached={srv_c_s:.3f}s ({ora_wall_s / max(srv_c_s, 1e-6):.0f}x faster)"
        )
        for d in discrepancies[:10]:
            print(f"  - {d}")
        print("-" * 88)

    return {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "overall_passed": passed, "total_cases": n,
        "uncached_verdict_matches": u_matches, "uncached_verdict_agreement_pct": u_pct,
        "cached_verdict_matches": c_matches, "cached_verdict_agreement_pct": c_pct,
        "severity_matches": sev_matches, "severity_agreement_pct": sev_pct,
        "diagnostic_line_comparable": ln_comp, "diagnostic_line_exact_matches": ln_matches, "diagnostic_line_agreement_pct": ln_pct,
        "cold_oracle_wall_s": round(ora_wall_s, 3), "cold_oracle_cumulative_s": round(ora_cpu_s, 2),
        "server_uncached_wall_s": round(srv_u_s, 3), "server_cached_wall_s": round(srv_c_s, 4),
        "wall_speedup_uncached_vs_parallel_cold": round(ora_wall_s / max(srv_u_s, 1e-6), 2),
        "wall_speedup_cached_vs_parallel_cold": round(ora_wall_s / max(srv_c_s, 1e-6), 1),
        "discrepancies": discrepancies, "cases": rows,
    }


def run_self_tests() -> int:
    from verify_suite import MockFaultConfig, _MockLeanEngine

    print("[conformance-self-test] Validating 72-case differential conformance runner...")
    engine = _MockLeanEngine(MockFaultConfig())

    def _hook(method: str, path: str, body_bytes: Optional[bytes], headers: dict[str, str]) -> tuple[int, bytes]:
        if method == "GET" and path == "/openapi.json":
            return 200, json.dumps({"paths": {"/api/check": {}}}).encode("utf-8")
        if method == "POST" and path == "/api/check":
            body = json.loads((body_bytes or b"{}").decode("utf-8"))
            return 200, json.dumps({"results": [{"id": it["id"], **engine.evaluate(it["code"], 30)} for it in body.get("snippets", [])]}).encode("utf-8")
        return 404, b"{}"

    def _mock_oracle(case: ConformanceCase) -> OracleOutcome:
        resp = engine.evaluate(case.code, 30).get("response") or {}
        msgs = resp.get("messages") or []
        has_err = any(m.get("severity") == "error" for m in msgs)
        has_sor = bool(resp.get("sorries")) or any("sorry" in str(m.get("data", "")).lower() for m in msgs if m.get("severity") == "warning")
        v = Verdict.INVALID if has_err else (Verdict.SORRY if has_sor else Verdict.VALID)
        sev = "error" if has_err else ("warning" if has_sor else None)
        ln = ((resp.get("sorries") or [{}])[0].get("pos") or {}).get("line") if has_sor else None
        return OracleOutcome(case.case_id, v, 1 if has_err else 0, 10.0, first_diag_line=ln, first_diag_severity=sev)

    rep = run_differential_conformance("http://mock.local:8000", Path("."), 8, 8, oracle_fn=_mock_oracle, transport_hook=_hook,
        quiet=True)
    assert rep["total_cases"] == 72 and rep["overall_passed"], f"Self-test failed: {rep['discrepancies']}"
    print(f"  [PASS] 72/72 uncached & 72/72 cached cases matched mock oracle ({rep['uncached_verdict_agreement_pct']}% / {rep['cached_verdict_agreement_pct']}%).")
    return 0


def main(argv: Optional[list[str]] = None) -> int:
    p = argparse.ArgumentParser(description="Cold `lake env lean` Differential Conformance Gate")
    p.add_argument("--base-url", default=os.environ.get("KIMINA_URL", "http://127.0.0.1:8000"))
    p.add_argument("--project-dir", type=Path, default=Path("/home/paws/kimina-lean-server/mathlib4"))
    p.add_argument("--lake-bin", default="/home/paws/.elan/bin/lake")
    p.add_argument("--server-concurrency", type=int, default=24)
    p.add_argument("--oracle-concurrency", type=int, default=24)
    p.add_argument("--output", type=Path, default=None)
    p.add_argument("--self-test", action="store_true")
    args = p.parse_args(argv)
    if args.self_test:
        return run_self_tests()

    lake_bin = args.lake_bin if Path(args.lake_bin).exists() else "lake"
    report = run_differential_conformance(args.base_url, args.project_dir, lake_bin, args.server_concurrency,
        args.oracle_concurrency)
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"[conformance] Saved report to {args.output}")
    return 0 if report["overall_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
