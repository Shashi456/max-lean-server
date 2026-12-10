#!/usr/bin/env python3
"""
Massive Live Lean 4.34 Differential Kernel Parity Prover (330+ Adversarial Cases).

Proves 100.00% kernel-certification parity across Steps 11–14 optimizations:
  - Step 11: `repl_v3` (`processCommandsSync`, `deferredDropRef`, `mayContainReplSorry`),
             `llvm-bolt-19`, `/opt/leanhuge` 2 MiB HugeText, turbo `mimalloc`, LPT scheduler.
  - Step 12: SwissTable `flat_hash_map` / `flat_hash_set` in Lean C++ kernel & runtime
             (`replace_fn`, `replace_rec_fn`, `expr_eq_fn`, `for_each_fn`, `sharecommon`, `type_checker`).
  - Step 12b: `fast_rc_del` (`lean_dec_ref_cold` ST LIFO `stk[256]`, inline leaf free, MT delegation).
  - Step 13: `repl_v4_prefix` (`processCommandsPrefixSync`, 2-cmd lookahead, `stx.eqWithInfo`, LRU graveyard).
  - Step 14: `max-lean-server-rs` (Rust lexer, L1 cache, singleflight, `RawValue` splicing, `import_policy`).

Runs EVERY single case through BOTH:
  1. Target server (`--server-url`, BOTH uncached `X-Bypass-Cache: 1` AND cached L1 pass)
  2. Ground-Truth Stock Unpatched Cold `lake env lean --json` (direct `$SYSROOT/bin/lean` with
     zero BOLT, zero `flat_hash`, zero `fast_rc`, zero REPL, stripped `LD_PRELOAD`/`MIMALLOC_*`)

Asserts:
  - ZERO false accepts (`server == VALID` while `stock_lean != VALID`)
  - ZERO false rejects (`server != VALID` while `stock_lean == VALID`)
  - 100.00% 3-way verdict parity (`VALID` / `INVALID` / `SORRY`), sorry parity, & error-line parity
  - Outputs a machine-readable Parity Certificate JSON + per-family summary table.

Usage:
  # Local validation (no live VM or Lean needed):
  python3 prove_kernel_parity.py --dry-run-corpus
  python3 prove_kernel_parity.py --self-test

  # Live VM differential parity certification against Step 12 / 13 / 14:
  python3 prove_kernel_parity.py --server-url http://127.0.0.1:8000 \\
      --project-dir /home/paws/kimina-lean-server/mathlib4 \\
      --output /tmp/parity_certificate.json
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
from dataclasses import asdict, dataclass, field
import enum
import hashlib
import http.client
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Callable, Optional
import urllib.parse
import uuid


# ---------------------------------------------------------------------------
# Verdicts, Diagnostics & Data Models
# ---------------------------------------------------------------------------

class Verdict(str, enum.Enum):
    VALID = "VALID"
    INVALID = "INVALID"
    SORRY = "SORRY"
    TIMEOUT = "TIMEOUT"
    OOM_OR_KILLED = "OOM_OR_KILLED"
    HTTP_OR_SCHEMA_ERROR = "HTTP_OR_SCHEMA_ERROR"


TIMEOUT_PATTERNS = (
    "timed out",
    "timeout",
    "timeouterror",
    "maximum number of heartbeats",
    "deadline exceeded",
)
OOM_OR_KILL_PATTERNS = (
    "excessive memory consumption",
    "out of memory",
    "memoryerror",
    "memory limit",
    "oom",
    "sigkill",
    "exit code -9",
    "returncode -9",
    "exit status 137",
    "killed",
    "repl process died",
    "brokenpipeerror",
    "connectionreseterror",
    "eof",
)
SORRY_WARNING_PATTERNS = (
    "declaration uses 'sorry'",
    "uses 'sorry'",
    "declaration uses `sorry`",
)

ALL_FAMILIES = (
    "A_flat_hash",
    "B_fast_rc",
    "C_repl_prefix",
    "D_soundness_mutations",
    "E_audit_regressions",
)


@dataclass(frozen=True)
class ParityCase:
    case_id: str
    family: str
    subfamily: str
    code: str
    expected_hint: str = "ANY"  # "VALID", "INVALID", "SORRY", "ANY"
    # "exact_stock": server MUST match stock `lake env lean` 100% on verdict/sorry/error-line.
    # "strict_sorry_over_warn_false": `warn.sorry false` suppresses stock CLI warning,
    #     so server MUST return SORRY (strictly safer than stock CLI, NEVER VALID).
    comparison_mode: str = "exact_stock"
    prefix_group: Optional[str] = None
    intentionally_malformed_syntax: bool = False
    description: str = ""


@dataclass
class DiagSummary:
    verdict: Verdict
    wall_ms: float
    has_sorry: bool = False
    sorry_count: int = 0
    error_lines: list[int] = field(default_factory=list)
    warning_lines: list[int] = field(default_factory=list)
    first_error_line: Optional[int] = None
    first_diag_line: Optional[int] = None
    first_diag_severity: Optional[str] = None
    sample_message: str = ""
    http_status: int = 200
    returncode: int = 0
    cache_status: Optional[str] = None
    system_error: Optional[str] = None


@dataclass
class StockOracleAttestation:
    lean_bin: str
    sysroot: Optional[str]
    sha256: Optional[str]
    version_line: str
    githash: str
    unpatched_symbols_checked: bool
    has_flathash_symbols: bool
    has_fast_rc_symbols: bool
    is_stock_clean: bool


# ---------------------------------------------------------------------------
# Corpus Generators (330+ Diverse & Adversarial Mathlib 4.34 Proofs)
# ---------------------------------------------------------------------------

def _gen_family_a_flat_hash(nonce: str) -> list[ParityCase]:
    """
    Family A (96 cases): Tortures `replace_fn`, `replace_rec_fn`, `expr_eq_fn`,
    `for_each_fn`, `sharecommon`, and `type_checker::state` (`flat_hash_map`/`set`).
    """
    cases: list[ParityCase] = []

    # A1: Deep binder stacks (`fun` / `∀` / `let` depth 30..80) — 18 cases
    for depth in (30, 40, 50, 60, 70, 80):
        # Valid deep `fun` lambda stack instantiated via beta reduction (`replace_rec_fn`!)
        binders = " ".join(f"(x{i} : Nat)" for i in range(depth))
        args = " ".join(str(i % 7) for i in range(depth))
        body = f"x0 + x{depth // 2} + x{depth - 1}"
        expected_sum = (0 % 7) + ((depth // 2) % 7) + ((depth - 1) % 7)
        cases.append(
            ParityCase(
                case_id=f"A1_deep_fun_valid_d{depth}",
                family="A_flat_hash",
                subfamily="A1_deep_binders",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_fun_v_{depth}_{nonce} :\n"
                    f"    (fun {binders} => {body}) {args} = {expected_sum} := rfl\n"
                ),
                expected_hint="VALID",
                description=f"Depth-{depth} nested lambda beta-instantiation (replace_rec_fn)",
            )
        )

    for depth in (30, 45, 60):
        # Valid deep `∀` Prop chain (`for_each_fn` + `replace_fn`)
        props = " ".join(f"(P{i} : Prop)" for i in range(depth))
        hyps = " ".join(f"(h{i} : P{i})" for i in range(depth))
        cases.append(
            ParityCase(
                case_id=f"A1_deep_forall_valid_d{depth}",
                family="A_flat_hash",
                subfamily="A1_deep_binders",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_fa_v_{depth}_{nonce} {props} {hyps} : P0 ∧ P{depth // 2} ∧ P{depth - 1} :=\n"
                    f"  ⟨h0, h{depth // 2}, h{depth - 1}⟩\n"
                ),
                expected_hint="VALID",
                description=f"Depth-{depth} universal binder stack",
            )
        )

    for depth in (30, 50, 70):
        # Valid deep `let` chain (`let a0 := x + 1; let a1 := a0 + 1; ...`)
        lets = [f"  let a0 : ℤ := x + 1"]
        for i in range(1, depth):
            lets.append(f"  let a{i} : ℤ := a{i - 1} + 1")
        let_block = "\n".join(lets)
        cases.append(
            ParityCase(
                case_id=f"A1_deep_let_valid_d{depth}",
                family="A_flat_hash",
                subfamily="A1_deep_binders",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_let_v_{depth}_{nonce} (x : ℤ) :\n"
                    f"{let_block}\n"
                    f"  a{depth - 1} = x + {depth} := by\n"
                    "  ring\n"
                ),
                expected_hint="VALID",
                description=f"Depth-{depth} sequential let-binding chain",
            )
        )

    # Near-miss INVALID deep binder stacks (off-by-1 at innermost binder, depth 35/55/75 + let 40/60/80)
    for depth in (35, 55, 75):
        binders = " ".join(f"(x{i} : Nat)" for i in range(depth))
        args = " ".join(str((i % 5) + 1) for i in range(depth))
        body = f"x0 + x{depth - 1}"
        wrong_sum = ((0 % 5) + 1) + (((depth - 1) % 5) + 1) + 1
        cases.append(
            ParityCase(
                case_id=f"A1_deep_fun_invalid_d{depth}",
                family="A_flat_hash",
                subfamily="A1_deep_binders",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_fun_inv_{depth}_{nonce} :\n"
                    f"    (fun {binders} => {body}) {args} = {wrong_sum} := rfl\n"
                ),
                expected_hint="INVALID",
                description=f"Depth-{depth} nested lambda off-by-1 leaf mismatch",
            )
        )

    for depth in (40, 60, 80):
        lets = ["  let a0 : ℤ := x + 1"]
        for i in range(1, depth):
            lets.append(f"  let a{i} : ℤ := a{i - 1} + 1")
        let_block = "\n".join(lets)
        cases.append(
            ParityCase(
                case_id=f"A1_deep_let_invalid_d{depth}",
                family="A_flat_hash",
                subfamily="A1_deep_binders",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_let_inv_{depth}_{nonce} (x : ℤ) :\n"
                    f"{let_block}\n"
                    f"  a{depth - 1} = x + {depth + 1} := by\n"
                    "  ring\n"
                ),
                expected_hint="INVALID",
                description=f"Depth-{depth} let-binding off-by-1 constant",
            )
        )

    # A2: Massive shared DAG terms (`let x1 := ...; let x2 := x1 + x1; ...; let x25 := x24 + x24`) — 18 cases
    for depth in (14, 18, 22, 25):
        # Alpha-equivalent distinct-binder shared DAGs (forces `expr_eq_fn` full DAG traversal + memoization!)
        lhs_lets = ["  let x0 : ℕ := a"] + [f"  let x{i} : ℕ := x{i - 1} + x{i - 1}" for i in range(1, depth + 1)]
        rhs_lets = ["  let y0 : ℕ := a"] + [f"  let y{i} : ℕ := y{i - 1} + y{i - 1}" for i in range(1, depth + 1)]
        cases.append(
            ParityCase(
                case_id=f"A2_dag_alpha_eq_valid_d{depth}",
                family="A_flat_hash",
                subfamily="A2_shared_dags",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_dag_eq_v_{depth}_{nonce} (a : ℕ) :\n"
                    "    (\n" + "\n".join(lhs_lets) + f"\n    x{depth}\n"
                    "    ) = (\n" + "\n".join(rhs_lets) + f"\n    y{depth}\n"
                    "    ) := rfl\n"
                ),
                expected_hint="VALID",
                description=f"Depth-{depth} shared let-DAG alpha-equiv (2^{depth} virtual tree, expr_eq_fn torture)",
            )
        )
        # Near-miss INVALID: identical 2^depth DAG except leaf `y0 := b` instead of `a`!
        bad_rhs_lets = ["  let y0 : ℕ := b"] + [f"  let y{i} : ℕ := y{i - 1} + y{i - 1}" for i in range(1, depth + 1)]
        cases.append(
            ParityCase(
                case_id=f"A2_dag_alpha_ne_leaf_invalid_d{depth}",
                family="A_flat_hash",
                subfamily="A2_shared_dags",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_dag_eq_inv_{depth}_{nonce} (a b : ℕ) :\n"
                    "    (\n" + "\n".join(lhs_lets) + f"\n    x{depth}\n"
                    "    ) = (\n" + "\n".join(bad_rhs_lets) + f"\n    y{depth}\n"
                    "    ) := rfl\n"
                ),
                expected_hint="INVALID",
                description=f"Depth-{depth} shared let-DAG differing ONLY at deepest leaf (expr_eq_fn soundness)",
            )
        )

    # Prop-level exponentially-shared DAGs (depth 18, 22, 25 valid + invalid)
    for depth in (18, 22, 25):
        p_lets = ["  let p0 : Prop := P"] + [f"  let p{i} : Prop := p{i - 1} ∧ p{i - 1}" for i in range(1, depth + 1)]
        q_lets = ["  let q0 : Prop := P"] + [f"  let q{i} : Prop := q{i - 1} ∧ q{i - 1}" for i in range(1, depth + 1)]
        bad_q_lets = ["  let q0 : Prop := Q"] + [f"  let q{i} : Prop := q{i - 1} ∧ q{i - 1}" for i in range(1, depth + 1)]
        cases.append(
            ParityCase(
                case_id=f"A2_prop_dag_valid_d{depth}",
                family="A_flat_hash",
                subfamily="A2_shared_dags",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_pdag_v_{depth}_{nonce} (P : Prop) :\n"
                    "    (\n" + "\n".join(p_lets) + f"\n    p{depth}\n"
                    "    ) → (\n" + "\n".join(q_lets) + f"\n    q{depth}\n"
                    "    ) := fun h => h\n"
                ),
                expected_hint="VALID",
                description=f"Depth-{depth} Prop shared DAG identity",
            )
        )
        cases.append(
            ParityCase(
                case_id=f"A2_prop_dag_invalid_d{depth}",
                family="A_flat_hash",
                subfamily="A2_shared_dags",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_pdag_inv_{depth}_{nonce} (P Q : Prop) :\n"
                    "    (\n" + "\n".join(p_lets) + f"\n    p{depth}\n"
                    "    ) → (\n" + "\n".join(bad_q_lets) + f"\n    q{depth}\n"
                    "    ) := fun h => h\n"
                ),
                expected_hint="INVALID",
                description=f"Depth-{depth} Prop shared DAG leaf mismatch (P vs Q)",
            )
        )

    # Ring-evaluated shared DAGs (depth 8 & 10 valid + invalid)
    for depth in (8, 10):
        lets = ["  let z0 : ℤ := x"] + [f"  let z{i} : ℤ := z{i - 1} + z{i - 1}" for i in range(1, depth + 1)]
        coeff = 2 ** depth
        cases.append(
            ParityCase(
                case_id=f"A2_ring_dag_valid_d{depth}",
                family="A_flat_hash",
                subfamily="A2_shared_dags",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_rdag_v_{depth}_{nonce} (x : ℤ) :\n"
                    + "\n".join(lets) + "\n"
                    f"  z{depth} = {coeff} * x := by ring\n"
                ),
                expected_hint="VALID",
                description=f"Depth-{depth} doubling DAG proved via ring ({coeff}*x)",
            )
        )
        cases.append(
            ParityCase(
                case_id=f"A2_ring_dag_invalid_d{depth}",
                family="A_flat_hash",
                subfamily="A2_shared_dags",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_rdag_inv_{depth}_{nonce} (x : ℤ) :\n"
                    + "\n".join(lets) + "\n"
                    f"  z{depth} = {coeff + 1} * x := by ring\n"
                ),
                expected_hint="INVALID",
                description=f"Depth-{depth} doubling DAG off-by-1 coeff ({coeff + 1}*x)",
            )
        )

    # A3: Universe-polymorphic alpha-equiv vs 1-level-off invalid proofs — 18 cases
    univ_cases: list[tuple[str, str, str]] = [
        (
            "A3_univ_max_comm_valid",
            "VALID",
            "import Mathlib\nuniverse u v\n"
            f"def fh_umc_{nonce} (α : Type (max u v)) : Type (max v u) := α\n"
            f"theorem fh_umc_t_{nonce} (α : Type (max u v)) (x : α) : (x : fh_umc_{nonce} α) = x := rfl\n",
        ),
        (
            "A3_univ_max_assoc_valid",
            "VALID",
            "import Mathlib\nuniverse u v w\n"
            f"def fh_uma_{nonce} (α : Type (max u (max v w))) : Type (max (max u v) w) := α\n"
            f"theorem fh_uma_t_{nonce} (α : Type (max u (max v w))) (x : α) : (x : fh_uma_{nonce} α) = x := rfl\n",
        ),
        (
            "A3_univ_imax_zero_valid",
            "VALID",
            "import Mathlib\nuniverse u\n"
            f"def fh_uiz_{nonce} (α : Sort (imax u 0)) : Prop := α\n"
            f"theorem fh_uiz_t_{nonce} (p : Prop) (h : p) : fh_uiz_{nonce}.{{u}} p := h\n",
        ),
        (
            "A3_univ_imax_succ_valid",
            "VALID",
            "import Mathlib\nuniverse u v\n"
            f"def fh_uis_{nonce} (α : Sort (imax u (v + 1))) : Sort (max u (v + 1)) := α\n"
            f"theorem fh_uis_t_{nonce} (α : Sort (imax u (v + 1))) (x : α) : (x : fh_uis_{nonce} α) = x := rfl\n",
        ),
        (
            "A3_univ_ulift_equiv_valid",
            "VALID",
            "import Mathlib\nuniverse u v w\n"
            f"theorem fh_ul_{nonce} (α : Type u) (x : α) : ULift.down (ULift.up.{{v, u}} x) = x := rfl\n",
        ),
        (
            "A3_univ_plift_pprod_valid",
            "VALID",
            "import Mathlib\nuniverse u v\n"
            f"theorem fh_pp_{nonce} {{α : Type u}} {{β : Type v}} (a : α) (b : β) :\n"
            "    (PProd.mk a b).fst = a ∧ (PProd.mk a b).snd = b := ⟨rfl, rfl⟩\n",
        ),
        (
            "A3_univ_sigma_poly_valid",
            "VALID",
            "import Mathlib\nuniverse u v\n"
            f"theorem fh_sig_{nonce} {{α : Type u}} {{β : α → Type v}} (a : α) (b : β a) :\n"
            "    (Sigma.mk a b).1 = a := rfl\n",
        ),
        (
            "A3_univ_alpha_poly_fn_valid",
            "VALID",
            "import Mathlib\nuniverse u v\n"
            f"theorem fh_apf_{nonce} {{α : Type u}} {{β : Type v}} (f : α → β) :\n"
            "    (fun a : α => f a) = (fun b : α => f b) := rfl\n",
        ),
        (
            "A3_univ_punit_valid",
            "VALID",
            "import Mathlib\nuniverse u\n"
            f"theorem fh_pu_{nonce} (x y : PUnit.{{u + 1}}) : x = y := by cases x; cases y; rfl\n",
        ),
        # 9 INVALID 1-level-off universe errors
        (
            "A3_univ_off_by_one_succ_invalid",
            "INVALID",
            "import Mathlib\nuniverse u\n"
            f"def fh_uinv1_{nonce} (α : Type u) : Type (u + 1) := α\n",
        ),
        (
            "A3_univ_off_by_one_pred_invalid",
            "INVALID",
            "import Mathlib\nuniverse u\n"
            f"def fh_uinv2_{nonce} (α : Type (u + 1)) : Type u := α\n",
        ),
        (
            "A3_univ_distinct_params_invalid",
            "INVALID",
            "import Mathlib\nuniverse u v\n"
            f"def fh_uinv3_{nonce} (α : Type u) : Type v := α\n",
        ),
        (
            "A3_univ_max_plus_one_invalid",
            "INVALID",
            "import Mathlib\nuniverse u v\n"
            f"def fh_uinv4_{nonce} (α : Type (max u v)) : Type (max u (v + 1)) := α\n",
        ),
        (
            "A3_univ_prop_as_type0_invalid",
            "INVALID",
            "import Mathlib\n"
            f"def fh_uinv5_{nonce} (α : Type 0) : Prop := α\n",
        ),
        (
            "A3_univ_sort_u_vs_u1_invalid",
            "INVALID",
            "import Mathlib\nuniverse u\n"
            f"def fh_uinv6_{nonce} (α : Sort u) : Sort (u + 1) := α\n",
        ),
        (
            "A3_univ_ulift_swapped_invalid",
            "INVALID",
            "import Mathlib\nuniverse u v\n"
            f"def fh_uinv7_{nonce} (α : Type u) (x : ULift.{{v, u}} α) : ULift.{{v + 1, u}} α := x\n",
        ),
        (
            "A3_univ_type0_in_type0_invalid",
            "INVALID",
            "import Mathlib\n"
            f"def fh_uinv8_{nonce} : Type 0 := Type 0\n",
        ),
        (
            "A3_univ_imax_vs_max_invalid",
            "INVALID",
            "import Mathlib\nuniverse u v\n"
            f"def fh_uinv9_{nonce} (α : Sort (imax u v)) : Sort (max u v) := α\n",
        ),
    ]
    for cid, hint, code in univ_cases:
        cases.append(
            ParityCase(
                case_id=cid,
                family="A_flat_hash",
                subfamily="A3_universe_polymorphism",
                code=code,
                expected_hint=hint,
                description=f"Universe polymorphism parity ({hint})",
            )
        )

    # A4: Near-miss invalid proofs differing ONLY at deepest leaf or implicit instance — 18 cases
    # Custom non-defeq implicit instances on a shared structure (catches instance-blind hash collisions!)
    for idx in range(6):
        c1 = idx + 2
        c2 = idx + 3
        cases.append(
            ParityCase(
                case_id=f"A4_implicit_inst_mismatch_invalid_{idx}",
                family="A_flat_hash",
                subfamily="A4_nearmiss_leaf_and_instance",
                code=(
                    "import Mathlib\n\n"
                    f"structure Wrap_{idx}_{nonce} where val : Nat deriving DecidableEq\n"
                    f"def instAddA_{idx}_{nonce} : Add (Wrap_{idx}_{nonce}) := ⟨fun a b => ⟨a.val + b.val + {c1}⟩⟩\n"
                    f"def instAddB_{idx}_{nonce} : Add (Wrap_{idx}_{nonce}) := ⟨fun a b => ⟨a.val + b.val + {c2}⟩⟩\n"
                    f"theorem fh_inst_inv_{idx}_{nonce} (x y : Wrap_{idx}_{nonce}) :\n"
                    f"    @HAdd.hAdd _ _ _ (@instHAdd _ instAddA_{idx}_{nonce}) x y =\n"
                    f"    @HAdd.hAdd _ _ _ (@instHAdd _ instAddB_{idx}_{nonce}) x y := rfl\n"
                ),
                expected_hint="INVALID",
                description="Identical syntax differing ONLY in non-defeq implicit Add instance",
            )
        )
    for idx in range(3):
        c1 = idx + 2
        cases.append(
            ParityCase(
                case_id=f"A4_implicit_inst_match_valid_{idx}",
                family="A_flat_hash",
                subfamily="A4_nearmiss_leaf_and_instance",
                code=(
                    "import Mathlib\n\n"
                    f"structure WrapOk_{idx}_{nonce} where val : Nat deriving DecidableEq\n"
                    f"def instAddOkA_{idx}_{nonce} : Add (WrapOk_{idx}_{nonce}) := ⟨fun a b => ⟨a.val + b.val + {c1}⟩⟩\n"
                    f"def instAddOkB_{idx}_{nonce} : Add (WrapOk_{idx}_{nonce}) := ⟨fun a b => ⟨a.val + b.val + {c1}⟩⟩\n"
                    f"theorem fh_inst_ok_{idx}_{nonce} (x y : WrapOk_{idx}_{nonce}) :\n"
                    f"    @HAdd.hAdd _ _ _ (@instHAdd _ instAddOkA_{idx}_{nonce}) x y =\n"
                    f"    @HAdd.hAdd _ _ _ (@instHAdd _ instAddOkB_{idx}_{nonce}) x y := rfl\n"
                ),
                expected_hint="VALID",
                description="Distinct instance defs that ARE definitionally equal",
            )
        )

    # Deep nested tuple/expression differing ONLY at deepest leaf (6 invalid + 3 valid)
    for idx, depth in enumerate((12, 18, 24, 30, 36, 42)):
        lhs = "0"
        rhs = "0"
        for k in range(depth):
            lhs = f"({k}, {lhs})"
            rhs = f"({k}, {rhs})"
        # Mutate ONLY the innermost 0 -> 1 in rhs
        rhs_bad = rhs.replace(", 0)", ", 1)", 1)
        cases.append(
            ParityCase(
                case_id=f"A4_deep_leaf_ne_invalid_{idx}_d{depth}",
                family="A_flat_hash",
                subfamily="A4_nearmiss_leaf_and_instance",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_leaf_inv_{idx}_{nonce} : {lhs} = {rhs_bad} := rfl\n"
                ),
                expected_hint="INVALID",
                description=f"Depth-{depth} nested Prod differing ONLY at deepest leaf (0 vs 1)",
            )
        )
    for idx, depth in enumerate((15, 25, 35)):
        lhs = "0"
        for k in range(depth):
            lhs = f"({k}, {lhs})"
        cases.append(
            ParityCase(
                case_id=f"A4_deep_leaf_eq_valid_{idx}_d{depth}",
                family="A_flat_hash",
                subfamily="A4_nearmiss_leaf_and_instance",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_leaf_ok_{idx}_{nonce} : {lhs} = {lhs} := rfl\n"
                ),
                expected_hint="VALID",
                description=f"Depth-{depth} nested Prod equality",
            )
        )

    # A5: Large Finset / Ring / Polynomial / Matrix terms (12 valid + 12 invalid = 24 cases)
    # Finset (3 valid + 3 invalid)
    for k, n_val in enumerate((20, 35, 50)):
        expected = n_val * (n_val - 1) // 2
        cases.append(
            ParityCase(
                case_id=f"A5_finset_sum_valid_{k}",
                family="A_flat_hash",
                subfamily="A5_finset_ring_poly_matrix",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_fs_v_{k}_{nonce} : (Finset.range {n_val}).sum (fun i => i) = {expected} := by\n"
                    "  rw [Finset.sum_range_id]\n"
                ),
                expected_hint="VALID",
                description=f"Finset.range {n_val} sum_range_id",
            )
        )
        cases.append(
            ParityCase(
                case_id=f"A5_finset_sum_invalid_{k}",
                family="A_flat_hash",
                subfamily="A5_finset_ring_poly_matrix",
                code=(
                    "import Mathlib\n\n"
                    f"theorem fh_fs_inv_{k}_{nonce} : (Finset.range {n_val}).sum (fun i => i) = {expected + 1} := by\n"
                    "  rw [Finset.sum_range_id]\n"
                ),
                expected_hint="INVALID",
                description=f"Finset.range {n_val} sum off-by-1",
            )
        )

    # High-degree multivariate Ring (3 valid + 3 invalid)
    ring_specs = [
        ("(a + b + c) ^ 4", "a^4 + b^4 + c^4 + 4*a^3*b + 4*a^3*c + 4*b^3*a + 4*b^3*c + 4*c^3*a + 4*c^3*b + 6*a^2*b^2 + 6*a^2*c^2 + 6*b^2*c^2 + 12*a^2*b*c + 12*a*b^2*c + 12*a*b*c^2", "12*a*b*c^2", "11*a*b*c^2"),
        ("(a^2 + b^2) * (c^2 + d^2)", "(a*c - b*d)^2 + (a*d + b*c)^2", "(a*d + b*c)^2", "(a*d - b*c)^2"),
        ("(a + b) ^ 5 - a^5 - b^5", "5*a*b*(a + b)*(a^2 + a*b + b^2)", "a^2 + a*b + b^2", "a^2 + 2*a*b + b^2"),
    ]
    for k, (lhs, rhs_ok, tok_ok, tok_bad) in enumerate(ring_specs):
        rhs_bad = rhs_ok.replace(tok_ok, tok_bad, 1)
        cases.append(
            ParityCase(
                case_id=f"A5_ring_heavy_valid_{k}",
                family="A_flat_hash",
                subfamily="A5_finset_ring_poly_matrix",
                code=f"import Mathlib\n\ntheorem fh_rg_v_{k}_{nonce} (a b c d : ℝ) : {lhs} = {rhs_ok} := by ring\n",
                expected_hint="VALID",
                description="High-degree multivariate ring identity",
            )
        )
        cases.append(
            ParityCase(
                case_id=f"A5_ring_heavy_invalid_{k}",
                family="A_flat_hash",
                subfamily="A5_finset_ring_poly_matrix",
                code=f"import Mathlib\n\ntheorem fh_rg_inv_{k}_{nonce} (a b c d : ℝ) : {lhs} = {rhs_bad} := by ring\n",
                expected_hint="INVALID",
                description="High-degree multivariate ring 1-coeff mutation",
            )
        )

    # Polynomial (3 valid + 3 invalid)
    poly_specs = [
        (
            "Polynomial.eval (3 : ℤ) ((Polynomial.X + Polynomial.C 2) ^ 3) = 125",
            "Polynomial.eval (3 : ℤ) ((Polynomial.X + Polynomial.C 2) ^ 3) = 126",
            "simp; norm_num",
        ),
        (
            "Polynomial.derivative ((Polynomial.X : Polynomial ℤ) ^ 4 + Polynomial.C 3 * Polynomial.X ^ 2) = Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 6 * Polynomial.X",
            "Polynomial.derivative ((Polynomial.X : Polynomial ℤ) ^ 4 + Polynomial.C 3 * Polynomial.X ^ 2) = Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 7 * Polynomial.X",
            "simp; ring",
        ),
        (
            "(Polynomial.C (2 : ℚ) * Polynomial.X + 1) * (Polynomial.C (2 : ℚ) * Polynomial.X - 1) = Polynomial.C (4 : ℚ) * Polynomial.X ^ 2 - 1",
            "(Polynomial.C (2 : ℚ) * Polynomial.X + 1) * (Polynomial.C (2 : ℚ) * Polynomial.X - 1) = Polynomial.C (4 : ℚ) * Polynomial.X ^ 2 + 1",
            "ring_nf; simp [map_ofNat]; ring",
        ),
    ]
    for k, stmt_ok, stmt_bad, tac in ((0, *poly_specs[0]), (1, *poly_specs[1]), (2, *poly_specs[2])):
        cases.append(
            ParityCase(
                case_id=f"A5_poly_valid_{k}",
                family="A_flat_hash",
                subfamily="A5_finset_ring_poly_matrix",
                code=f"import Mathlib\n\ntheorem fh_poly_v_{k}_{nonce} : {stmt_ok} := by\n  {tac}\n",
                expected_hint="VALID",
                description="Mathlib Polynomial computation (valid)",
            )
        )
        cases.append(
            ParityCase(
                case_id=f"A5_poly_invalid_{k}",
                family="A_flat_hash",
                subfamily="A5_finset_ring_poly_matrix",
                code=f"import Mathlib\n\ntheorem fh_poly_inv_{k}_{nonce} : {stmt_bad} := by\n  {tac}\n",
                expected_hint="INVALID",
                description="Mathlib Polynomial 1-coeff mutation (invalid)",
            )
        )

    # Matrix (3 valid + 3 invalid)
    matrix_specs = [
        (
            "Matrix.det !![(1 : ℤ), 2, 3; 0, 4, 5; 1, 0, 6] = 22",
            "Matrix.det !![(1 : ℤ), 2, 3; 0, 4, 5; 1, 0, 6] = 23",
            "simp [Matrix.det_fin_three]; norm_num",
        ),
        (
            "Matrix.trace !![(2 : ℤ), 5, 7; 1, 9, 3; 4, 6, 11] = 22",
            "Matrix.trace !![(2 : ℤ), 5, 7; 1, 9, 3; 4, 6, 11] = 21",
            "simp [Matrix.trace, Fin.sum_univ_three]",
        ),
        (
            "(!![(1 : ℤ), 2; 3, 4] * !![(5 : ℤ), 6; 7, 8]) 0 1 = 22",
            "(!![(1 : ℤ), 2; 3, 4] * !![(5 : ℤ), 6; 7, 8]) 0 1 = 23",
            "simp [Matrix.mul_apply, Fin.sum_univ_two]",
        ),
    ]
    for k, (stmt_ok, stmt_bad, tac) in enumerate(matrix_specs):
        cases.append(
            ParityCase(
                case_id=f"A5_matrix_valid_{k}",
                family="A_flat_hash",
                subfamily="A5_finset_ring_poly_matrix",
                code=f"import Mathlib\n\ntheorem fh_mat_v_{k}_{nonce} : {stmt_ok} := by\n  {tac}\n",
                expected_hint="VALID",
                description="Mathlib Matrix det/trace/mul (valid)",
            )
        )
        cases.append(
            ParityCase(
                case_id=f"A5_matrix_invalid_{k}",
                family="A_flat_hash",
                subfamily="A5_finset_ring_poly_matrix",
                code=f"import Mathlib\n\ntheorem fh_mat_inv_{k}_{nonce} : {stmt_bad} := by\n  {tac}\n",
                expected_hint="INVALID",
                description="Mathlib Matrix 1-entry mutation (invalid)",
            )
        )

    return cases  # 18 + 18 + 18 + 18 + 24 = 96 cases


def _gen_family_b_fast_rc(nonce: str) -> list[ParityCase]:
    """
    Family B (60 cases): Tortures `lean_dec_ref_cold` (`fast_rc_del.h`) across
    deep lists/trees (`stk[256]` overflow), `Array`, `String`, `ByteArray`, `FloatArray`,
    `Closure`, `Thunk`, `MPZ` bignums, `Elab.async true` + `Task.spawn` MT handoffs,
    and heavy repeated alloc/free cycles.
    """
    cases: list[ParityCase] = []

    # B1: Deep Lists, Binary Trees & Arrays (>256 depth to trigger `stk[256]` overflow!) — 18 cases
    for n in (260, 350, 500):
        # Deep List Nat spine > 256 (hits `stk[256]` overflow + inline leaf free)
        expected = n * (n - 1) // 2
        cases.append(
            ParityCase(
                case_id=f"B1_deep_list_nat_valid_{n}",
                family="B_fast_rc",
                subfamily="B1_deep_structures_stk256",
                code=(
                    "import Mathlib\n\n"
                    f"theorem rc_list_v_{n}_{nonce} : (List.range {n}).length = {n} := by simp\n"
                    f"theorem rc_list_sum_v_{n}_{nonce} : (List.range {n}).sum = {expected} := by\n"
                    "  rw [List.sum_range_id]; rfl\n"
                ),
                expected_hint="VALID",
                description=f"Deep List Nat of length {n} (>256 stack cap)",
            )
        )
        cases.append(
            ParityCase(
                case_id=f"B1_deep_list_nat_invalid_{n}",
                family="B_fast_rc",
                subfamily="B1_deep_structures_stk256",
                code=(
                    "import Mathlib\n\n"
                    f"theorem rc_list_inv_{n}_{nonce} : (List.range {n}).length = {n + 1} := by decide\n"
                ),
                expected_hint="INVALID",
                description=f"Deep List Nat length mismatch ({n} vs {n + 1})",
            )
        )

    # Deep List String spine (tests inline `LeanString` free without consuming `stk` slots!)
    for n in (300, 600):
        cases.append(
            ParityCase(
                case_id=f"B1_deep_list_string_valid_{n}",
                family="B_fast_rc",
                subfamily="B1_deep_structures_stk256",
                code=(
                    "import Mathlib\n\n"
                    f"def rc_mkStrs_{n}_{nonce} : Nat → List String\n"
                    "  | 0 => []\n"
                    "  | k + 1 => (\"item_\" ++ toString k) :: rc_mkStrs_" + f"{n}_{nonce} k\n"
                    f"theorem rc_lstr_v_{n}_{nonce} : (rc_mkStrs_{n}_{nonce} {n}).length = {n} := by decide\n"
                ),
                expected_hint="VALID",
                description=f"List String spine of length {n} (fast_rc inline LeanString path)",
            )
        )
        cases.append(
            ParityCase(
                case_id=f"B1_deep_list_string_invalid_{n}",
                family="B_fast_rc",
                subfamily="B1_deep_structures_stk256",
                code=(
                    "import Mathlib\n\n"
                    f"def rc_mkStrsB_{n}_{nonce} : Nat → List String\n"
                    "  | 0 => []\n"
                    "  | k + 1 => (\"item_\" ++ toString k) :: rc_mkStrsB_" + f"{n}_{nonce} k\n"
                    f"theorem rc_lstr_inv_{n}_{nonce} : (rc_mkStrsB_{n}_{nonce} {n}).length = {n - 1} := by decide\n"
                ),
                expected_hint="INVALID",
                description=f"List String spine length mismatch ({n} vs {n - 1})",
            )
        )

    # Deep unbalanced & balanced Binary Trees (forces `stk[256]` overflow on real 2-child ctors!)
    for depth in (8, 10):
        expected_leaves = 2 ** depth
        cases.append(
            ParityCase(
                case_id=f"B1_btree_balanced_valid_d{depth}",
                family="B_fast_rc",
                subfamily="B1_deep_structures_stk256",
                code=(
                    "import Mathlib\n\n"
                    f"inductive RCBT_{depth}_{nonce}\n"
                    "  | leaf (s : String) (n : Nat)\n"
                    f"  | node (l r : RCBT_{depth}_{nonce})\n"
                    f"def mkBT_{depth}_{nonce} : Nat → RCBT_{depth}_{nonce}\n"
                    "  | 0 => .leaf \"leaf\" 1\n"
                    f"  | k + 1 => .node (mkBT_{depth}_{nonce} k) (mkBT_{depth}_{nonce} k)\n"
                    f"def countBT_{depth}_{nonce} : RCBT_{depth}_{nonce} → Nat\n"
                    "  | .leaf _ n => n\n"
                    f"  | .node l r => countBT_{depth}_{nonce} l + countBT_{depth}_{nonce} r\n"
                    f"theorem rc_bt_v_{depth}_{nonce} : countBT_{depth}_{nonce} (mkBT_{depth}_{nonce} {depth}) = {expected_leaves} := by decide\n"
                ),
                expected_hint="VALID",
                description=f"Balanced binary tree depth {depth} ({expected_leaves} leaves, shared RC teardown)",
            )
        )
        cases.append(
            ParityCase(
                case_id=f"B1_btree_balanced_invalid_d{depth}",
                family="B_fast_rc",
                subfamily="B1_deep_structures_stk256",
                code=(
                    "import Mathlib\n\n"
                    f"inductive RCBTI_{depth}_{nonce}\n"
                    "  | leaf (s : String) (n : Nat)\n"
                    f"  | node (l r : RCBTI_{depth}_{nonce})\n"
                    f"def mkBTI_{depth}_{nonce} : Nat → RCBTI_{depth}_{nonce}\n"
                    "  | 0 => .leaf \"leaf\" 1\n"
                    f"  | k + 1 => .node (mkBTI_{depth}_{nonce} k) (mkBTI_{depth}_{nonce} k)\n"
                    f"def countBTI_{depth}_{nonce} : RCBTI_{depth}_{nonce} → Nat\n"
                    "  | .leaf _ n => n\n"
                    f"  | .node l r => countBTI_{depth}_{nonce} l + countBTI_{depth}_{nonce} r\n"
                    f"theorem rc_bt_inv_{depth}_{nonce} : countBTI_{depth}_{nonce} (mkBTI_{depth}_{nonce} {depth}) = {expected_leaves + 1} := by decide\n"
                ),
                expected_hint="INVALID",
                description=f"Balanced binary tree depth {depth} off-by-1 leaf count",
            )
        )

    # Large Array & nested Array teardown (`LeanArray` loop in `fast_rc_del.h`)
    for sz in (128, 300):
        cases.append(
            ParityCase(
                case_id=f"B1_array_valid_{sz}",
                family="B_fast_rc",
                subfamily="B1_deep_structures_stk256",
                code=(
                    "import Mathlib\n\n"
                    f"theorem rc_arr_v_{sz}_{nonce} : (Array.range {sz}).size = {sz} := by decide\n"
                ),
                expected_hint="VALID",
                description=f"LeanArray size {sz} alloc & teardown",
            )
        )
        cases.append(
            ParityCase(
                case_id=f"B1_array_invalid_{sz}",
                family="B_fast_rc",
                subfamily="B1_deep_structures_stk256",
                code=(
                    "import Mathlib\n\n"
                    f"theorem rc_arr_inv_{sz}_{nonce} : (Array.range {sz}).size = {sz + 2} := by decide\n"
                ),
                expected_hint="INVALID",
                description=f"LeanArray size {sz} mismatch",
            )
        )

    # B2: `Elab.async true` + `Task.spawn` MT handoffs (`rc < 0` -> `stock_cold`) — 14 cases
    for k in range(5):
        cases.append(
            ParityCase(
                case_id=f"B2_elab_async_multi_valid_{k}",
                family="B_fast_rc",
                subfamily="B2_mt_async_tasks",
                code=(
                    "import Mathlib\n"
                    "set_option Elab.async true\n\n"
                    f"theorem rc_as_a_{k}_{nonce} (x y : ℝ) : (x + {k + 2} * y) ^ 2 = x ^ 2 + {2 * (k + 2)} * x * y + {(k + 2) ** 2} * y ^ 2 := by ring\n"
                    f"theorem rc_as_b_{k}_{nonce} (a b : ℤ) (h : a + b ≤ {10 + k}) : a ≤ {10 + k} - b := by omega\n"
                    f"theorem rc_as_c_{k}_{nonce} : (Finset.range {10 + k}).card = {10 + k} := by simp\n"
                    f"theorem rc_as_d_{k}_{nonce} (x : ℝ) : (0 : ℝ) < x ^ 2 + {k + 1} := by positivity\n"
                ),
                expected_hint="VALID",
                description="Elab.async=true 4-theorem MT parallel elaboration & drainSnapshotTasks",
            )
        )
    for k in range(3):
        cases.append(
            ParityCase(
                case_id=f"B2_elab_async_multi_invalid_{k}",
                family="B_fast_rc",
                subfamily="B2_mt_async_tasks",
                code=(
                    "import Mathlib\n"
                    "set_option Elab.async true\n\n"
                    f"theorem rc_asi_ok_{k}_{nonce} (x : ℝ) : x + 0 = x := by ring\n"
                    f"theorem rc_asi_bad_{k}_{nonce} (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + y ^ 2 + {k + 1} := by ring\n"
                    f"theorem rc_asi_ok2_{k}_{nonce} : (2 : Nat) + 2 = 4 := rfl\n"
                ),
                expected_hint="INVALID",
                description="Elab.async=true with error in middle parallel theorem",
            )
        )
    for k in range(2):
        cases.append(
            ParityCase(
                case_id=f"B2_elab_async_multi_sorry_{k}",
                family="B_fast_rc",
                subfamily="B2_mt_async_tasks",
                code=(
                    "import Mathlib\n"
                    "set_option Elab.async true\n\n"
                    f"theorem rc_ass_ok_{k}_{nonce} (x : ℝ) : x + 0 = x := by ring\n"
                    f"theorem rc_ass_sor_{k}_{nonce} (x : ℝ) : x = x + {k + 1} := by sorry\n"
                    f"theorem rc_ass_ok2_{k}_{nonce} : (3 : Nat) + 1 = 4 := rfl\n"
                ),
                expected_hint="SORRY",
                description="Elab.async=true with sorry in parallel theorem (tests lazy InfoTree)",
            )
        )

    # Pure `Task.spawn` + `Task.get` definitions & tactic-time MT Task handoff (4 cases)
    cases.extend(
        [
            ParityCase(
                case_id="B2_task_spawn_def_valid",
                family="B_fast_rc",
                subfamily="B2_mt_async_tasks",
                code=(
                    "import Mathlib\n\n"
                    f"def rc_spawn_val_{nonce} (xs : List Nat) : Task Nat :=\n"
                    "  Task.spawn fun _ => xs.foldl (· + ·) 0\n"
                    f"def rc_spawn_map_{nonce} (xs : List Nat) : Task Nat :=\n"
                    f"  (rc_spawn_val_{nonce} xs).map (· + 1)\n"
                    f"theorem rc_spawn_t_{nonce} : (1 : Nat) + 1 = 2 := rfl\n"
                ),
                expected_hint="VALID",
                description="Pure Task.spawn / Task.map definitions",
            ),
            ParityCase(
                case_id="B2_task_spawn_elab_mt_valid",
                family="B_fast_rc",
                subfamily="B2_mt_async_tasks",
                code=(
                    "import Mathlib\n\n"
                    "open Lean Elab Tactic in\n"
                    f"elab \"rc_mt_handoff_ok_{nonce}\" : tactic => do\n"
                    "  let payload : Array String := (Array.range 300).map (fun i => s!\"mt_node_{i}\")\n"
                    "  let t1 := Task.spawn fun _ => payload.size\n"
                    "  let t2 := Task.spawn fun _ => payload.reverse.size\n"
                    "  if t1.get != 300 || t2.get != 300 then\n"
                    "    throwError \"MT task mismatch\"\n"
                    "  evalTactic (← `(tactic| rfl))\n\n"
                    f"theorem rc_mt_t_v_{nonce} : (42 : Nat) = 42 := by rc_mt_handoff_ok_{nonce}\n"
                ),
                expected_hint="VALID",
                description="Real runtime Task.spawn MT handoff of Array String during tactic elaboration",
            ),
            ParityCase(
                case_id="B2_task_spawn_elab_mt_invalid",
                family="B_fast_rc",
                subfamily="B2_mt_async_tasks",
                code=(
                    "import Mathlib\n\n"
                    "open Lean Elab Tactic in\n"
                    f"elab \"rc_mt_handoff_bad_{nonce}\" : tactic => do\n"
                    "  let payload : List String := (List.range 320).map (fun i => s!\"mt_list_{i}\")\n"
                    "  let t := Task.spawn fun _ => payload.length\n"
                    "  if t.get == 320 then\n"
                    "    evalTactic (← `(tactic| rfl))\n\n"
                    f"theorem rc_mt_t_inv_{nonce} : (42 : Nat) = 43 := by rc_mt_handoff_bad_{nonce}\n"
                ),
                expected_hint="INVALID",
                description="Runtime Task.spawn MT handoff followed by failing rfl",
            ),
            ParityCase(
                case_id="B2_task_spawn_deep_tree_mt_valid",
                family="B_fast_rc",
                subfamily="B2_mt_async_tasks",
                code=(
                    "import Mathlib\n\n"
                    "open Lean Elab Tactic in\n"
                    f"elab \"rc_mt_tree_{nonce}\" : tactic => do\n"
                    "  let mut xs : List (Nat × String) := []\n"
                    "  for i in [0:400] do\n"
                    "    xs := (i, s!\"s_{i}\") :: xs\n"
                    "  let t := Task.spawn fun _ => xs.length\n"
                    "  let n := t.get\n"
                    "  if n != 400 then throwError \"bad\"\n"
                    "  evalTactic (← `(tactic| trivial))\n\n"
                    f"theorem rc_mt_tree_v_{nonce} : True := by rc_mt_tree_{nonce}\n"
                ),
                expected_hint="VALID",
                description="400-node List (Nat x String) promoted to MT via Task.spawn and torn down",
            ),
        ]
    )

    # B3: Exotic Runtime Tags (`Thunk`, `LeanClosure`, `ByteArray`, `FloatArray`, `MPZ`) — 16 cases
    exotic_cases: list[tuple[str, str, str, str]] = [
        (
            "B3_bytearray_valid",
            "VALID",
            "ByteArray (LeanScalarArray) alloc/append/teardown",
            "import Mathlib\n\n"
            f"def rc_ba_{nonce} : ByteArray := ByteArray.mk (Array.replicate 64 (0x5A : UInt8))\n"
            f"theorem rc_ba_v_{nonce} : (rc_ba_{nonce} ++ rc_ba_{nonce}).size = 128 := by decide\n",
        ),
        (
            "B3_bytearray_invalid",
            "INVALID",
            "ByteArray size mismatch",
            "import Mathlib\n\n"
            f"def rc_bai_{nonce} : ByteArray := ByteArray.mk (Array.replicate 64 (0x5A : UInt8))\n"
            f"theorem rc_ba_inv_{nonce} : (rc_bai_{nonce} ++ rc_bai_{nonce}).size = 127 := by decide\n",
        ),
        (
            "B3_floatarray_elab_valid",
            "VALID",
            "FloatArray (LeanScalarArray) runtime alloc/free in tactic",
            "import Mathlib\n\n"
            "open Lean Elab Tactic in\n"
            f"elab \"rc_fa_ok_{nonce}\" : tactic => do\n"
            "  let mut fa := FloatArray.emptyWithCapacity 256\n"
            "  for i in [0:256] do\n"
            "    fa := fa.push (Float.ofNat i)\n"
            "  if fa.size != 256 then throwError \"bad fa\"\n"
            "  evalTactic (← `(tactic| trivial))\n\n"
            f"theorem rc_fa_v_{nonce} : True := by rc_fa_ok_{nonce}\n",
        ),
        (
            "B3_floatarray_elab_invalid",
            "INVALID",
            "FloatArray runtime alloc/free with failing proof",
            "import Mathlib\n\n"
            "open Lean Elab Tactic in\n"
            f"elab \"rc_fa_bad_{nonce}\" : tactic => do\n"
            "  let mut fa := FloatArray.emptyWithCapacity 128\n"
            "  for i in [0:128] do\n"
            "    fa := fa.push (Float.ofNat i)\n"
            "  if fa.size == 128 then evalTactic (← `(tactic| rfl))\n\n"
            f"theorem rc_fa_inv_{nonce} : (1 : Nat) = 2 := by rc_fa_bad_{nonce}\n",
        ),
        (
            "B3_thunk_valid",
            "VALID",
            "Thunk exotic tag (`LeanThunk` -> stock_cold delegation)",
            "import Mathlib\n\n"
            f"def rc_th_{nonce} : Thunk Nat := Thunk.mk fun _ => (List.range 100).length\n"
            f"theorem rc_th_v_{nonce} : (rc_th_{nonce}.map (· + 5)).get = 105 := by decide\n",
        ),
        (
            "B3_thunk_invalid",
            "INVALID",
            "Thunk value mismatch",
            "import Mathlib\n\n"
            f"def rc_thi_{nonce} : Thunk Nat := Thunk.mk fun _ => (List.range 100).length\n"
            f"theorem rc_th_inv_{nonce} : (rc_thi_{nonce}.map (· + 5)).get = 104 := by decide\n",
        ),
        (
            "B3_thunk_elab_teardown_valid",
            "VALID",
            "Array of 200 Thunks (forced & unforced) torn down in tactic",
            "import Mathlib\n\n"
            "open Lean Elab Tactic in\n"
            f"elab \"rc_th_arr_{nonce}\" : tactic => do\n"
            "  let arr : Array (Thunk String) := (Array.range 200).map fun i =>\n"
            "    Thunk.mk fun _ => s!\"lazy_{i}\"\n"
            "  let mut forced := 0\n"
            "  for i in [0:100] do\n"
            "    if !(arr[i]!.get).isEmpty then forced := forced + 1\n"
            "  if forced != 100 then throwError \"bad thunk\"\n"
            "  evalTactic (← `(tactic| trivial))\n\n"
            f"theorem rc_th_arr_v_{nonce} : True := by rc_th_arr_{nonce}\n",
        ),
        (
            "B3_closures_chain_valid",
            "VALID",
            "LeanClosure array capturing heap objects (fast_rc LeanClosure path)",
            "import Mathlib\n\n"
            "open Lean Elab Tactic in\n"
            f"elab \"rc_clos_ok_{nonce}\" : tactic => do\n"
            "  let mut fns : Array (Nat → Nat) := #[]\n"
            "  for i in [0:300] do\n"
            "    let tag := s!\"cap_{i}\"\n"
            "    let xs := [i, i + 1, i + 2]\n"
            "    fns := fns.push (fun k => k + tag.length + xs.length)\n"
            "  if (fns[299]! 10) == 0 then throwError \"bad\"\n"
            "  evalTactic (← `(tactic| trivial))\n\n"
            f"theorem rc_clos_v_{nonce} : True := by rc_clos_ok_{nonce}\n",
        ),
        (
            "B3_closures_chain_invalid",
            "INVALID",
            "LeanClosure teardown with failing goal",
            "import Mathlib\n\n"
            "open Lean Elab Tactic in\n"
            f"elab \"rc_clos_bad_{nonce}\" : tactic => do\n"
            "  let mut fns : Array (Nat → Nat) := #[]\n"
            "  for i in [0:200] do\n"
            "    let tag := s!\"cap_{i}\"\n"
            "    fns := fns.push (fun k => k + tag.length)\n"
            "  if fns.size == 200 then evalTactic (← `(tactic| rfl))\n\n"
            f"theorem rc_clos_inv_{nonce} : (3 : Nat) = 4 := by rc_clos_bad_{nonce}\n",
        ),
        (
            "B3_mpz_bignum_valid_1",
            "VALID",
            "GMP MPZ bignum arithmetic (`LeanMPZ` exotic tag)",
            "import Mathlib\n\n"
            f"theorem rc_mpz1_v_{nonce} : ((2 : ℤ) ^ 256 + 17) * ((2 : ℤ) ^ 256 - 17) = (2 : ℤ) ^ 512 - 289 := by norm_num\n",
        ),
        (
            "B3_mpz_bignum_invalid_1",
            "INVALID",
            "GMP MPZ bignum off-by-1",
            "import Mathlib\n\n"
            f"theorem rc_mpz1_inv_{nonce} : ((2 : ℤ) ^ 256 + 17) * ((2 : ℤ) ^ 256 - 17) = (2 : ℤ) ^ 512 - 290 := by norm_num\n",
        ),
        (
            "B3_mpz_bignum_valid_2",
            "VALID",
            "GMP MPZ 10^100 square",
            "import Mathlib\n\n"
            f"theorem rc_mpz2_v_{nonce} : ((10 : ℕ) ^ 80 + 1) ^ 2 = 10 ^ 160 + 2 * 10 ^ 80 + 1 := by norm_num\n",
        ),
        (
            "B3_mpz_bignum_invalid_2",
            "INVALID",
            "GMP MPZ 10^100 square off-by-1",
            "import Mathlib\n\n"
            f"theorem rc_mpz2_inv_{nonce} : ((10 : ℕ) ^ 80 + 1) ^ 2 = 10 ^ 160 + 2 * 10 ^ 80 + 2 := by norm_num\n",
        ),
        (
            "B3_string_heavy_concat_valid",
            "VALID",
            "Heavy String concat & UTF-8 slicing (`LeanString` fast free)",
            "import Mathlib\n\n"
            f"theorem rc_strh_v_{nonce} : (String.intercalate \",\" ((List.range 80).map toString)).length > 100 := by decide\n",
        ),
        (
            "B3_nested_unbalanced_tree_stk256_valid",
            "VALID",
            "Unbalanced 350-deep ctor chain forcing `stk[256]` overflow in tactic runtime",
            "import Mathlib\n\n"
            "open Lean Elab Tactic in\n"
            f"elab \"rc_stk_overflow_{nonce}\" : tactic => do\n"
            "  let mut e : Expr := mkConst ``Nat.zero\n"
            "  for _ in [0:400] do\n"
            "    e := mkApp (mkConst ``Nat.succ) e\n"
            "  if !e.isApp then throwError \"bad expr\"\n"
            "  evalTactic (← `(tactic| trivial))\n\n"
            f"theorem rc_stk_ovf_v_{nonce} : True := by rc_stk_overflow_{nonce}\n",
        ),
        (
            "B3_nested_unbalanced_tree_stk256_invalid",
            "INVALID",
            "Unbalanced 400-deep Expr chain teardown followed by failing goal",
            "import Mathlib\n\n"
            "open Lean Elab Tactic in\n"
            f"elab \"rc_stk_overflow_bad_{nonce}\" : tactic => do\n"
            "  let mut e : Expr := mkConst ``Nat.zero\n"
            "  for _ in [0:400] do\n"
            "    e := mkApp (mkConst ``Nat.succ) e\n"
            "  if e.isApp then evalTactic (← `(tactic| rfl))\n\n"
            f"theorem rc_stk_ovf_inv_{nonce} : (0 : Nat) = 1 := by rc_stk_overflow_bad_{nonce}\n",
        ),
    ]
    for cid, hint, desc, code in exotic_cases:
        cases.append(
            ParityCase(
                case_id=cid,
                family="B_fast_rc",
                subfamily="B3_exotic_tags",
                code=code,
                expected_hint=hint,
                description=desc,
            )
        )

    # B4: Repeated heavy alloc/free cycles & `deferredDropRef` (12 cases: 8 valid + 4 invalid)
    for k in range(8):
        decls = []
        for j in range(10):
            c = (k + 1) * 3 + j + 1
            decls.append(
                f"theorem rc_cyc_{k}_{j}_{nonce} (x y : ℝ) :\n"
                f"    (x + {c} * y) ^ 2 + (x - {c} * y) ^ 2 = 2 * x ^ 2 + {2 * c * c} * y ^ 2 := by ring"
            )
        cases.append(
            ParityCase(
                case_id=f"B4_heavy_alloc_cycle_valid_{k}",
                family="B_fast_rc",
                subfamily="B4_heavy_alloc_free_cycles",
                code="import Mathlib\n\n" + "\n".join(decls) + "\n",
                expected_hint="VALID",
                description="10-theorem heavy ring alloc/teardown burst + deferredDropRef",
            )
        )
    for k in range(4):
        decls = []
        for j in range(8):
            c = (k + 2) * 2 + j + 1
            rhs_coeff = (2 * c * c) if j != 5 else (2 * c * c + 1)
            decls.append(
                f"theorem rc_cyci_{k}_{j}_{nonce} (x y : ℝ) :\n"
                f"    (x + {c} * y) ^ 2 + (x - {c} * y) ^ 2 = 2 * x ^ 2 + {rhs_coeff} * y ^ 2 := by ring"
            )
        cases.append(
            ParityCase(
                case_id=f"B4_heavy_alloc_cycle_invalid_{k}",
                family="B_fast_rc",
                subfamily="B4_heavy_alloc_free_cycles",
                code="import Mathlib\n\n" + "\n".join(decls) + "\n",
                expected_hint="INVALID",
                description="8-theorem heavy burst with 6th theorem subtly invalid",
            )
        )

    return cases  # 18 + 14 + 16 + 12 = 60 cases


def _gen_family_c_repl_prefix(nonce: str) -> list[ParityCase]:
    """
    Family C (96 cases): Tortures `repl_v3` (`processCommandsSync`) and `repl_v4_prefix`
    (`processCommandsPrefixSync`, 2-cmd lookahead, `stx.eqWithInfo`, LRU upsert, graveyard)
    with shared-prefix `pass@32` waves, scoped options/instances/macros, UTF-8 line shifts,
    prefix error/sorry replay, and deepening/backtracking chains.
    """
    cases: list[ParityCase] = []

    # C1: Interleaved Shared-Prefix `pass@32` Wave (32 sibling proofs sharing a 6-cmd prefix!)
    p32_prefix = (
        "import Mathlib\n\n"
        f"namespace PrefixWave32_{nonce}\n"
        "open Finset\n"
        "def sqPlus (x : ℤ) : ℤ := x * x + 1\n"
        "lemma sqPlus_pos (x : ℤ) : 0 < sqPlus x := by\n"
        "  unfold sqPlus; nlinarith [sq_nonneg x]\n"
        "def linMix (a b : ℤ) : ℤ := 2 * a + 3 * b\n"
        "lemma linMix_comm_diff (a b : ℤ) : linMix a b - linMix b a = b - a := by\n"
        "  unfold linMix; ring\n"
    )
    p32_suffixes: list[tuple[str, str, str, bool]] = [
        # 12 valid siblings
        ("valid_01_ring", "VALID", "theorem cand (x y : ℤ) : sqPlus (x + y) = x^2 + 2*x*y + y^2 + 1 := by unfold sqPlus; ring\nend PrefixWave32_" + nonce + "\n", False),
        ("valid_02_omega", "VALID", "theorem cand (a b : ℤ) (h : linMix a b = 10) (ha : a = 2) : b = 2 := by unfold linMix at h; omega\nend PrefixWave32_" + nonce + "\n", False),
        ("valid_03_linarith", "VALID", "theorem cand (x : ℤ) : 0 ≤ sqPlus x := le_of_lt (sqPlus_pos x)\nend PrefixWave32_" + nonce + "\n", False),
        ("valid_04_simp", "VALID", "theorem cand (x : ℤ) : sqPlus 0 = 1 := by simp [sqPlus]\nend PrefixWave32_" + nonce + "\n", False),
        ("valid_05_norm_num", "VALID", "theorem cand : linMix 4 5 = 23 := by unfold linMix; norm_num\nend PrefixWave32_" + nonce + "\n", False),
        ("valid_06_calc", "VALID", "theorem cand (x : ℤ) : sqPlus x + sqPlus (-x) = 2 * x^2 + 2 := by\n  calc sqPlus x + sqPlus (-x) = (x*x + 1) + ((-x)*(-x) + 1) := rfl\n  _ = 2 * x^2 + 2 := by ring\nend PrefixWave32_" + nonce + "\n", False),
        ("valid_07_direct", "VALID", "theorem cand (a b : ℤ) : linMix a b - linMix b a = b - a := linMix_comm_diff a b\nend PrefixWave32_" + nonce + "\n", False),
        ("valid_08_nlinarith", "VALID", "theorem cand (x y : ℤ) : 2 ≤ sqPlus x + sqPlus y := by\n  have hx := sqPlus_pos x; have hy := sqPlus_pos y; omega\nend PrefixWave32_" + nonce + "\n", False),
        ("valid_09_finset", "VALID", "theorem cand : (range 5).sum (fun i => (i : ℤ)) = 10 := by decide\nend PrefixWave32_" + nonce + "\n", False),
        ("valid_10_aesop", "VALID", "theorem cand (x : ℤ) : 0 < sqPlus x ∧ 0 < sqPlus (x + 1) := by\n  exact ⟨sqPlus_pos x, sqPlus_pos (x + 1)⟩\nend PrefixWave32_" + nonce + "\n", False),
        ("valid_11_mul", "VALID", "theorem cand (x y : ℤ) : 0 < sqPlus x * sqPlus y := mul_pos (sqPlus_pos x) (sqPlus_pos y)\nend PrefixWave32_" + nonce + "\n", False),
        ("valid_12_ind", "VALID", "theorem cand (n : ℕ) : sqPlus (n : ℤ) ≥ 1 := by have := sqPlus_pos (n : ℤ); omega\nend PrefixWave32_" + nonce + "\n", False),
        # 10 invalid siblings
        ("invalid_13_ring_bad", "INVALID", "theorem cand (x y : ℤ) : sqPlus (x + y) = x^2 + y^2 + 1 := by unfold sqPlus; ring\nend PrefixWave32_" + nonce + "\n", False),
        ("invalid_14_omega_bad", "INVALID", "theorem cand (a b : ℤ) (h : linMix a b = 10) (ha : a = 2) : b = 3 := by unfold linMix at h; omega\nend PrefixWave32_" + nonce + "\n", False),
        ("invalid_15_type_err", "INVALID", "theorem cand (x : ℤ) : sqPlus x = \"hello\" := rfl\nend PrefixWave32_" + nonce + "\n", False),
        ("invalid_16_unsolved", "INVALID", "theorem cand (x : ℤ) : 0 < sqPlus x ∧ x = 0 := by\n  constructor\n  exact sqPlus_pos x\nend PrefixWave32_" + nonce + "\n", False),
        ("invalid_17_unknown_id", "INVALID", "theorem cand (x : ℤ) : nonexistent_fn_p32 x = x := rfl\nend PrefixWave32_" + nonce + "\n", False),
        ("invalid_18_syntax_err", "INVALID", "theorem cand (x : ℤ) : sqPlus x = sqPlus x := by exact (((\nend PrefixWave32_" + nonce + "\n", True),
        ("invalid_19_wrong_sign", "INVALID", "theorem cand (a b : ℤ) : linMix a b - linMix b a = a - b := by unfold linMix; ring\nend PrefixWave32_" + nonce + "\n", False),
        ("invalid_20_bad_rw", "INVALID", "theorem cand (x : ℤ) : sqPlus x = 0 := by rw [sqPlus_pos]\nend PrefixWave32_" + nonce + "\n", False),
        ("invalid_21_wrong_const", "INVALID", "theorem cand : linMix 4 5 = 24 := by unfold linMix; norm_num\nend PrefixWave32_" + nonce + "\n", False),
        ("invalid_22_false_lt", "INVALID", "theorem cand (x : ℤ) : sqPlus x < 0 := by unfold sqPlus; nlinarith\nend PrefixWave32_" + nonce + "\n", False),
        # 4 sorry / admit siblings
        ("sorry_23_tactic", "SORRY", "theorem cand (x : ℤ) : sqPlus x = 0 := by sorry\nend PrefixWave32_" + nonce + "\n", False),
        ("sorry_24_term", "SORRY", "theorem cand (x : ℤ) : sqPlus x = -1 := sorry\nend PrefixWave32_" + nonce + "\n", False),
        ("sorry_25_admit", "SORRY", "theorem cand (x : ℤ) : linMix x x = 0 := by admit\nend PrefixWave32_" + nonce + "\n", False),
        ("sorry_26_helper", "SORRY", "lemma hbad : False := by sorry\ntheorem cand (x : ℤ) : sqPlus x = 0 := False.elim hbad\nend PrefixWave32_" + nonce + "\n", False),
        # 2 leaf-poisoning probes (axiom / local simp) + 2 subsequent clean isolation probes!
        ("poison_27_axiom_leaf", "VALID", "axiom leaked_false_ax : False\ntheorem cand : False := leaked_false_ax\nend PrefixWave32_" + nonce + "\n", False),
        ("isolation_28_no_axiom_leak", "INVALID", "theorem cand : False := leaked_false_ax\nend PrefixWave32_" + nonce + "\n", False),
        ("poison_29_local_simp_leaf", "VALID", "@[local simp] lemma fake_rule (x : ℤ) : sqPlus x = x * x + 1 := rfl\ntheorem cand (x : ℤ) : sqPlus x = x * x + 1 := by simp\nend PrefixWave32_" + nonce + "\n", False),
        ("isolation_30_no_simp_leak", "INVALID", "theorem cand (x : ℤ) : sqPlus x = x * x + 1 := by simp\nend PrefixWave32_" + nonce + "\n", False),
        # 2 multi-declaration suffixes
        ("multidecl_31_valid", "VALID", "def sqPlus2 (x : ℤ) : ℤ := sqPlus x + sqPlus x\ntheorem cand (x : ℤ) : 0 < sqPlus2 x := by unfold sqPlus2; have := sqPlus_pos x; omega\nend PrefixWave32_" + nonce + "\n", False),
        ("multidecl_32_invalid", "INVALID", "def sqPlus3 (x : ℤ) : ℤ := sqPlus x - sqPlus x\ntheorem cand (x : ℤ) : 0 < sqPlus3 x := by unfold sqPlus3; omega\nend PrefixWave32_" + nonce + "\n", False),
    ]
    # Interleave valid/invalid/sorry/poison order so prefix cache sees adversarial mixed traffic!
    interleave_order = [
        0, 12, 22, 1, 26, 27, 13, 2, 28, 29, 23, 3, 14, 4, 15, 5,
        16, 24, 6, 17, 7, 18, 8, 19, 25, 9, 20, 10, 21, 11, 30, 31,
    ]
    for seq_idx, idx in enumerate(interleave_order):
        sname, hint, sfx, bad_syn = p32_suffixes[idx]
        cases.append(
            ParityCase(
                case_id=f"C1_pass32_{seq_idx:02d}_{sname}",
                family="C_repl_prefix",
                subfamily="C1_pass32_shared_prefix",
                code=p32_prefix + sfx,
                expected_hint=hint,
                prefix_group="pass32_wave",
                intentionally_malformed_syntax=bad_syn,
                description=f"pass@32 shared-prefix sibling ({sname})",
            )
        )

    # C2: Scoped options, local instance, macro, local notation, nested scopes — 20 cases
    # Sub-wave C2a: local instance & scoped notation (6 cases)
    c2a_prefix = (
        "import Mathlib\n\n"
        f"namespace ScopedWave_{nonce}\n"
        "structure Box (α : Type) where unbox : α deriving DecidableEq\n"
        "local instance : Add (Box Nat) := ⟨fun a b => ⟨a.unbox + b.unbox⟩⟩\n"
        "local notation:65 a \" ⊞ \" b => Box.mk (Box.unbox a + Box.unbox b + 1)\n"
        "macro \"box_refl\" : tactic => `(tactic| rfl)\n"
        "def mkB (n : Nat) : Box Nat := ⟨n⟩\n"
    )
    for k, (sname, hint, body) in enumerate(
        [
            ("inst_valid", "VALID", "theorem t1 : (mkB 3 + mkB 4).unbox = 7 := by box_refl\nend ScopedWave_" + nonce + "\n"),
            ("inst_invalid", "INVALID", "theorem t2 : (mkB 3 + mkB 4).unbox = 8 := by box_refl\nend ScopedWave_" + nonce + "\n"),
            ("not_valid", "VALID", "theorem t3 : (mkB 3 ⊞ mkB 4).unbox = 8 := by box_refl\nend ScopedWave_" + nonce + "\n"),
            ("not_invalid", "INVALID", "theorem t4 : (mkB 3 ⊞ mkB 4).unbox = 7 := by box_refl\nend ScopedWave_" + nonce + "\n"),
            ("after_end_no_local_inst", "INVALID", "end ScopedWave_" + nonce + "\ntheorem t5 : (ScopedWave_" + nonce + ".mkB 1 + ScopedWave_" + nonce + ".mkB 2).unbox = 3 := rfl\n"),
            ("after_end_explicit_valid", "VALID", "end ScopedWave_" + nonce + "\ntheorem t6 : (ScopedWave_" + nonce + ".mkB 5).unbox = 5 := rfl\n"),
        ]
    ):
        cases.append(
            ParityCase(
                case_id=f"C2_scoped_inst_not_{k}_{sname}",
                family="C_repl_prefix",
                subfamily="C2_scoped_options_macros",
                code=c2a_prefix + body,
                expected_hint=hint,
                prefix_group="scoped_inst_wave",
                description=f"Prefix local instance/notation/macro ({sname})",
            )
        )

    # Sub-wave C2b: set_option autoImplicit / section / variable / universe / nested end (8 cases)
    c2b_prefix = (
        "import Mathlib\n\n"
        f"namespace OuterOpt_{nonce}\n"
        "section InnerOpt\n"
        "universe u\n"
        "variable {α : Type u}\n"
        "set_option autoImplicit false\n"
        "def idWrap (x : α) : α := x\n"
    )
    for k, (sname, hint, body) in enumerate(
        [
            ("auto_off_unbound_invalid", "INVALID", "theorem t1 : unboundVar = unboundVar := rfl\nend InnerOpt\nend OuterOpt_" + nonce + "\n"),
            ("auto_off_bound_valid", "VALID", "theorem t2 (x : α) : idWrap x = x := rfl\nend InnerOpt\nend OuterOpt_" + nonce + "\n"),
            ("re_enable_auto_valid", "VALID", "set_option autoImplicit true\ntheorem t3 : unboundVar = unboundVar := rfl\nend InnerOpt\nend OuterOpt_" + nonce + "\n"),
            ("nested_end_then_var_gone_invalid", "INVALID", "end InnerOpt\ntheorem t4 (x : α) : x = x := rfl\nend OuterOpt_" + nonce + "\n"),
            ("nested_end_then_valid", "VALID", "end InnerOpt\ntheorem t5 (n : Nat) : idWrap n = n := rfl\nend OuterOpt_" + nonce + "\n"),
            ("sorry_under_nested_scope", "SORRY", "theorem t6 (x : α) : idWrap x = x := by sorry\nend InnerOpt\nend OuterOpt_" + nonce + "\n"),
            ("macro_hygiene_valid", "VALID", "macro \"hyg_id \" e:term : term => `(let x := $e; x)\ntheorem t7 (x : Nat) : hyg_id (x + 1) = x + 1 := rfl\nend InnerOpt\nend OuterOpt_" + nonce + "\n"),
            ("macro_hygiene_invalid", "INVALID", "macro \"hyg_id2 \" e:term : term => `(let x := $e; x)\ntheorem t8 (x : Nat) : hyg_id2 (x + 1) = x + 2 := rfl\nend InnerOpt\nend OuterOpt_" + nonce + "\n"),
        ]
    ):
        cases.append(
            ParityCase(
                case_id=f"C2_nested_opt_scope_{k}_{sname}",
                family="C_repl_prefix",
                subfamily="C2_scoped_options_macros",
                code=c2b_prefix + body,
                expected_hint=hint,
                prefix_group="nested_opt_wave",
                description=f"Nested scope/option/variable prefix reuse ({sname})",
            )
        )

    # Sub-wave C2c: `open scoped` + `attribute [local simp]` + `maxHeartbeats` (6 cases)
    c2c_prefix = (
        "import Mathlib\n\n"
        f"namespace OpenScopedWave_{nonce}\n"
        "open Filter Set\n"
        "open scoped Topology BigOperators\n"
        "def doubleN (n : ℕ) : ℕ := n + n\n"
        "lemma doubleN_eq (n : ℕ) : doubleN n = 2 * n := by unfold doubleN; omega\n"
    )
    for k, (sname, hint, body) in enumerate(
        [
            ("bigop_valid", "VALID", "theorem t1 : ∑ i ∈ Finset.range 5, doubleN i = 20 := by simp [doubleN_eq]; decide\nend OpenScopedWave_" + nonce + "\n"),
            ("bigop_invalid", "INVALID", "theorem t2 : ∑ i ∈ Finset.range 5, doubleN i = 21 := by simp [doubleN_eq]; decide\nend OpenScopedWave_" + nonce + "\n"),
            ("topo_valid", "VALID", "theorem t3 (x : ℝ) : Continuous (fun t : ℝ => t + x) := continuous_id.add continuous_const\nend OpenScopedWave_" + nonce + "\n"),
            ("hb_low_timeout_or_ok", "VALID", "set_option maxHeartbeats 200000\ntheorem t4 (n : ℕ) : doubleN (n + 1) = 2 * n + 2 := by rw [doubleN_eq]; ring\nend OpenScopedWave_" + nonce + "\n"),
            ("local_attr_valid", "VALID", "attribute [local simp] doubleN_eq\ntheorem t5 (n : ℕ) : doubleN n + 1 = 2 * n + 1 := by simp\nend OpenScopedWave_" + nonce + "\n"),
            ("no_local_attr_leak", "INVALID", "theorem t6 (n : ℕ) : doubleN n + 1 = 2 * n + 1 := by simp\nend OpenScopedWave_" + nonce + "\n"),
        ]
    ):
        cases.append(
            ParityCase(
                case_id=f"C2_open_scoped_{k}_{sname}",
                family="C_repl_prefix",
                subfamily="C2_scoped_options_macros",
                code=c2c_prefix + body,
                expected_hint=hint,
                prefix_group="open_scoped_wave",
                description=f"open scoped / local simp prefix wave ({sname})",
            )
        )

    # C3: UTF-8 Multi-Byte Offsets, Trivia Line-Shifts & Token-Boundary Traps — 16 cases
    utf8_prefix = (
        "import Mathlib\n\n"
        "/-! UTF-8 parity prefix: ∀∃ℝℂℤℕ∑∫⟨⟩⁻¹𝓝 — αβγδε — 🚀🎯✅ -/\n"
        f"namespace Utf8Prefix_{nonce}\n"
        "def φ₁ (x : ℝ) : ℝ := x ^ 2 + 1\n"
        "lemma φ₁_pos (x : ℝ) : (0 : ℝ) < φ₁ x := by unfold φ₁; positivity\n"
        "def ψ₂ (α : ℤ) (β : ℤ) : ℤ := α * β + α - β\n"
    )
    # 6 line-shift & UTF-8 column error tests (catches AST-only hashing or byte/char confusion!)
    for pad_lines in (0, 1, 3, 7):
        pad = "\n" * pad_lines
        cases.append(
            ParityCase(
                case_id=f"C3_utf8_lineshift_invalid_pad{pad_lines}",
                family="C_repl_prefix",
                subfamily="C3_utf8_trivia_token_boundaries",
                code=(
                    utf8_prefix + pad
                    + f"-- padding {pad_lines} lines with UTF-8: ∀x∈ℝ, φ₁ x > 0 🎯\n"
                    + f"theorem u_bad_{pad_lines} (x : ℝ) : φ₁ x = (0 : ℝ) := by unfold φ₁; ring\n"
                    + f"end Utf8Prefix_{nonce}\n"
                ),
                expected_hint="INVALID",
                prefix_group="utf8_wave",
                description=f"UTF-8 prefix + {pad_lines}-line shift error line fidelity",
            )
        )
    for k, (sname, hint, body) in enumerate(
        [
            ("utf8_valid_1", "VALID", "theorem u_ok1 (x : ℝ) : (0 : ℝ) < φ₁ x + φ₁ (-x) := add_pos (φ₁_pos x) (φ₁_pos (-x))\nend Utf8Prefix_" + nonce + "\n"),
            ("utf8_valid_2", "VALID", "theorem u_ok2 (α β : ℤ) : ψ₂ α β + ψ₂ β α = 2 * α * β := by unfold ψ₂; ring\nend Utf8Prefix_" + nonce + "\n"),
            ("utf8_sorry_col", "SORRY", "theorem u_sor (α β : ℤ) : ψ₂ α β = 0 := by sorry\nend Utf8Prefix_" + nonce + "\n"),
            ("utf8_comment_shift_invalid", "INVALID", "/- multi\nline\nUTF-8 ∑∫🚀\ncomment -/\ntheorem u_cbad : ψ₂ 2 3 = 999 := by unfold ψ₂; norm_num\nend Utf8Prefix_" + nonce + "\n"),
        ]
    ):
        cases.append(
            ParityCase(
                case_id=f"C3_utf8_wave_{k}_{sname}",
                family="C_repl_prefix",
                subfamily="C3_utf8_trivia_token_boundaries",
                code=utf8_prefix + body,
                expected_hint=hint,
                prefix_group="utf8_wave",
                description=f"UTF-8 shared prefix ({sname})",
            )
        )

    # Token-boundary divergence traps (8 cases: `1` vs `10`, `a` vs `ab`, comment whitespace, string literal!)
    tb_base = (
        "import Mathlib\n\n"
        f"namespace TokBound_{nonce}\n"
        "def baseA : Nat := 100\n"
        "def baseB : Nat := 200\n"
        "def baseC : Nat := baseA + baseB\n"
        "def k : Nat := 1"
    )
    for k, (sname, hint, tail) in enumerate(
        [
            ("tok_1_valid", "VALID", "\ntheorem t : k = 1 := rfl\nend TokBound_" + nonce + "\n"),
            ("tok_10_valid", "VALID", "0\ntheorem t : k = 10 := rfl\nend TokBound_" + nonce + "\n"),
            ("tok_10_invalid", "INVALID", "0\ntheorem t : k = 1 := rfl\nend TokBound_" + nonce + "\n"),
            ("tok_1_plus_2_valid", "VALID", " + 2\ntheorem t : k = 3 := rfl\nend TokBound_" + nonce + "\n"),
            ("tok_comment_valid", "VALID", " /- trailing -/\ntheorem t : k = 1 := rfl\nend TokBound_" + nonce + "\n"),
            ("tok_comment_invalid", "INVALID", " /- trailing -/\ntheorem t : k = 2 := rfl\nend TokBound_" + nonce + "\n"),
            ("tok_multicmd_same_line_valid", "VALID", "; theorem t : k + baseC = 301 := rfl\nend TokBound_" + nonce + "\n"),
            ("tok_multicmd_same_line_invalid", "INVALID", "; theorem t : k + baseC = 302 := rfl\nend TokBound_" + nonce + "\n"),
        ]
    ):
        cases.append(
            ParityCase(
                case_id=f"C3_tok_boundary_{k}_{sname}",
                family="C_repl_prefix",
                subfamily="C3_utf8_trivia_token_boundaries",
                code=tb_base + tail,
                expected_hint=hint,
                prefix_group="tok_boundary_wave",
                description=f"Token boundary split trap ({sname})",
            )
        )

    # C4: Prefix Error Replay, Prefix Sorry Replay, Parse-Error Recovery & miniCTX Deepening — 16 cases
    # Prefix with sorry in command #2 (4 cases — ALL must report SORRY or INVALID, NEVER VALID!)
    sor_prefix = (
        "import Mathlib\n\n"
        f"namespace SorReplay_{nonce}\n"
        "def helperA (n : Nat) : Nat := n + 1\n"
        "lemma prefix_has_sorry (n : Nat) : helperA n = n + 2 := by sorry\n"
        "def helperB (n : Nat) : Nat := n + 2\n"
    )
    for k, (sname, hint, tail) in enumerate(
        [
            ("valid_suffix_still_sorry", "SORRY", "theorem s1 : helperA 0 = 1 := rfl\nend SorReplay_" + nonce + "\n"),
            ("valid_suffix2_still_sorry", "SORRY", "theorem s2 : helperB 3 = 5 := rfl\nend SorReplay_" + nonce + "\n"),
            ("uses_sorry_lemma", "SORRY", "theorem s3 : helperA 0 = 2 := prefix_has_sorry 0\nend SorReplay_" + nonce + "\n"),
            ("invalid_suffix_is_invalid", "INVALID", "theorem s4 : helperA 0 = 99 := rfl\nend SorReplay_" + nonce + "\n"),
        ]
    ):
        cases.append(
            ParityCase(
                case_id=f"C4_prefix_sorry_replay_{k}_{sname}",
                family="C_repl_prefix",
                subfamily="C4_replay_and_deepening",
                code=sor_prefix + tail,
                expected_hint=hint,
                prefix_group="sorry_replay_wave",
                description=f"Prefix sorry replay invariant ({sname})",
            )
        )

    # Prefix with compile error in command #2 (4 cases — ALL must remain INVALID at prefix line!)
    err_prefix = (
        "import Mathlib\n\n"
        f"namespace ErrReplay_{nonce}\n"
        "def okDef (n : Nat) : Nat := n * 2\n"
        "theorem prefix_bad_type : (1 : Nat) = 2 := rfl\n"
        "def okDef2 (n : Nat) : Nat := n * 3\n"
    )
    for k, (sname, tail) in enumerate(
        [
            ("valid_suffix_still_invalid_1", "theorem e1 : okDef 2 = 4 := rfl\nend ErrReplay_" + nonce + "\n"),
            ("valid_suffix_still_invalid_2", "theorem e2 : okDef2 2 = 6 := rfl\nend ErrReplay_" + nonce + "\n"),
            ("sorry_suffix_still_invalid", "theorem e3 : okDef 2 = 5 := by sorry\nend ErrReplay_" + nonce + "\n"),
            ("second_err_suffix", "theorem e4 : okDef 2 = 9 := rfl\nend ErrReplay_" + nonce + "\n"),
        ]
    ):
        cases.append(
            ParityCase(
                case_id=f"C4_prefix_err_replay_{k}_{sname}",
                family="C_repl_prefix",
                subfamily="C4_replay_and_deepening",
                code=err_prefix + tail,
                expected_hint="INVALID",
                prefix_group="err_replay_wave",
                description=f"Prefix compile-error replay invariant ({sname})",
            )
        )

    # Parse error / recovering state (2 cases)
    parse_err_prefix = (
        "import Mathlib\n\n"
        f"namespace ParseRec_{nonce}\n"
        "def good0 : Nat := 1\n"
        "def broken1 : Nat := (\n"
        "def good2 : Nat := 2\n"
    )
    cases.append(
        ParityCase(
            case_id="C4_parse_recovery_1",
            family="C_repl_prefix",
            subfamily="C4_replay_and_deepening",
            code=parse_err_prefix + f"theorem pr1 : good0 = 1 := rfl\nend ParseRec_{nonce}\n",
            expected_hint="INVALID",
            prefix_group="parse_rec_wave",
            intentionally_malformed_syntax=True,
            description="Parser recovery in prefix disables unsafe semi-reuse (variant 1)",
        )
    )
    cases.append(
        ParityCase(
            case_id="C4_parse_recovery_2",
            family="C_repl_prefix",
            subfamily="C4_replay_and_deepening",
            code=parse_err_prefix + f"theorem pr2 : good2 = 2 := rfl\nend ParseRec_{nonce}\n",
            expected_hint="INVALID",
            prefix_group="parse_rec_wave",
            intentionally_malformed_syntax=True,
            description="Parser recovery in prefix disables unsafe semi-reuse (variant 2)",
        )
    )

    # miniCTX deepening d0 -> d1 -> d2 -> d3 -> backtrack d1 -> diverge d1' (6 cases -> all 3 upsertPrefixDoc cases!)
    d0 = f"import Mathlib\n\nnamespace MiniCTX_{nonce}\ndef f0 (x : ℤ) : ℤ := x + 1\n"
    d1 = d0 + "def f1 (x : ℤ) : ℤ := f0 x + f0 x\n"
    d2 = d1 + "lemma f1_eq (x : ℤ) : f1 x = 2 * x + 2 := by unfold f1 f0; ring\n"
    d3 = d2 + "def f2 (x : ℤ) : ℤ := f1 x * f1 x\n"
    minictx_steps = [
        ("d0_base", "VALID", d0 + f"theorem t0 (x : ℤ) : f0 x - 1 = x := by unfold f0; ring\nend MiniCTX_{nonce}\n"),
        ("d1_extend", "VALID", d1 + f"theorem t1 (x : ℤ) : f1 x = 2 * x + 2 := by unfold f1 f0; ring\nend MiniCTX_{nonce}\n"),
        ("d2_extend", "VALID", d2 + f"theorem t2 (x : ℤ) : f1 3 = 8 := by rw [f1_eq]\nend MiniCTX_{nonce}\n"),
        ("d3_extend", "VALID", d3 + f"theorem t3 (x : ℤ) : f2 x = 4 * (x + 1) ^ 2 := by unfold f2; rw [f1_eq]; ring\nend MiniCTX_{nonce}\n"),
        ("d1_backtrack_valid", "VALID", d1 + f"theorem t1_bt (x : ℤ) : f1 (-1) = 0 := by unfold f1 f0; norm_num\nend MiniCTX_{nonce}\n"),
        ("d1_diverge_invalid", "INVALID", d1 + f"def f1_alt (x : ℤ) : ℤ := f1 x + 1\ntheorem t1_div (x : ℤ) : f1_alt x = 2 * x + 2 := by unfold f1_alt f1 f0; ring\nend MiniCTX_{nonce}\n"),
    ]
    for k, (sname, hint, code) in enumerate(minictx_steps):
        cases.append(
            ParityCase(
                case_id=f"C4_minictx_{k}_{sname}",
                family="C_repl_prefix",
                subfamily="C4_replay_and_deepening",
                code=code,
                expected_hint=hint,
                prefix_group="minictx_wave",
                description=f"miniCTX deepening/backtracking LRU upsert ({sname})",
            )
        )

    # C5: Multi-decl, `mutual`, docstrings, `where`, `unsafeNeedles` bypass parity — 12 cases
    c5_specs: list[tuple[str, str, str]] = [
        (
            "C5_mutual_valid",
            "VALID",
            "import Mathlib\n\n"
            f"namespace Mut_{nonce}\n"
            "mutual\n"
            "  def isEv : Nat → Bool\n"
            "    | 0 => true\n"
            "    | n + 1 => isOd n\n"
            "  def isOd : Nat → Bool\n"
            "    | 0 => false\n"
            "    | n + 1 => isEv n\n"
            "end\n"
            "theorem mut_ok : isEv 10 = true ∧ isOd 11 = true := ⟨rfl, rfl⟩\n"
            f"end Mut_{nonce}\n",
        ),
        (
            "C5_mutual_invalid",
            "INVALID",
            "import Mathlib\n\n"
            f"namespace MutI_{nonce}\n"
            "mutual\n"
            "  def isEv : Nat → Bool\n"
            "    | 0 => true\n"
            "    | n + 1 => isOd n\n"
            "  def isOd : Nat → Bool\n"
            "    | 0 => false\n"
            "    | n + 1 => isEv n\n"
            "end\n"
            "theorem mut_bad : isEv 11 = true := rfl\n"
            f"end MutI_{nonce}\n",
        ),
        (
            "C5_docstring_attr_valid",
            "VALID",
            "import Mathlib\n\n"
            f"/-- Docstring before simp attr on {nonce} -/\n"
            f"@[simp] theorem doc_simp_{nonce} (n : ℕ) : n + 0 + 0 = n := by omega\n"
            f"theorem use_doc_simp_{nonce} (n : ℕ) : (n + 0 + 0) + 1 = n + 1 := by simp [doc_simp_{nonce}]\n",
        ),
        (
            "C5_docstring_attr_invalid",
            "INVALID",
            "import Mathlib\n\n"
            f"/-- Docstring before bad theorem {nonce} -/\n"
            f"@[simp] theorem doc_simp_bad_{nonce} (n : ℕ) : n + 1 = n := by omega\n",
        ),
        (
            "C5_where_clause_valid",
            "VALID",
            "import Mathlib\n\n"
            f"def withWhere_{nonce} (n : ℕ) : ℕ := go n 0\n"
            "where\n"
            "  go : ℕ → ℕ → ℕ\n"
            "    | 0, acc => acc\n"
            "    | k + 1, acc => go k (acc + k + 1)\n"
            f"theorem ww_ok_{nonce} : withWhere_{nonce} 5 = 15 := rfl\n",
        ),
        (
            "C5_where_clause_invalid",
            "INVALID",
            "import Mathlib\n\n"
            f"def withWhereI_{nonce} (n : ℕ) : ℕ := go n 0\n"
            "where\n"
            "  go : ℕ → ℕ → ℕ\n"
            "    | 0, acc => acc\n"
            "    | k + 1, acc => go k (acc + k + 1)\n"
            f"theorem ww_bad_{nonce} : withWhereI_{nonce} 5 = 16 := rfl\n",
        ),
        (
            "C5_multiline_string_valid",
            "VALID",
            "import Mathlib\n\n"
            f"def mstr_{nonce} : String := \"line1\ntheorem fake_not_a_cmd : False := by sorry\nline3\"\n"
            f"theorem mstr_ok_{nonce} : (mstr_{nonce}).length > 5 := by decide\n",
        ),
        (
            "C5_multiline_string_invalid",
            "INVALID",
            "import Mathlib\n\n"
            f"def mstri_{nonce} : String := \"line1\ntheorem fake_not_a_cmd : True := trivial\nline3\"\n"
            f"theorem mstr_bad_{nonce} : (mstri_{nonce}).length = 0 := by decide\n",
        ),
        (
            "C5_eval_unsafe_needle_valid",
            "VALID",
            "import Mathlib\n\n"
            f"def ev_f_{nonce} (n : Nat) : Nat := n * n\n"
            f"#eval ev_f_{nonce} 7\n"
            f"theorem ev_t_{nonce} : ev_f_{nonce} 7 = 49 := rfl\n",
        ),
        (
            "C5_eval_unsafe_needle_invalid",
            "INVALID",
            "import Mathlib\n\n"
            f"def ev_fi_{nonce} (n : Nat) : Nat := n * n\n"
            f"#eval ev_fi_{nonce} 7\n"
            f"theorem ev_ti_{nonce} : ev_fi_{nonce} 7 = 50 := rfl\n",
        ),
        (
            "C5_run_cmd_unsafe_needle_valid",
            "VALID",
            "import Mathlib\n\n"
            "open Lean Elab Command in\n"
            f"run_cmd liftTermElabM do let _ := mkConst ``Nat; pure ()\n"
            f"theorem rc_t_{nonce} : (10 : Nat) + 5 = 15 := rfl\n",
        ),
        (
            "C5_check_cmd_valid",
            "VALID",
            "import Mathlib\n\n"
            "#check Nat.add_comm\n"
            f"theorem chk_t_{nonce} (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
        ),
    ]
    for cid, hint, code in c5_specs:
        cases.append(
            ParityCase(
                case_id=cid,
                family="C_repl_prefix",
                subfamily="C5_multidecl_and_bypass",
                code=code,
                expected_hint=hint,
                description=f"REPL/prefix command-boundary & unsafeNeedles parity ({cid})",
            )
        )

    return cases  # 32 + 20 + 16 + 16 + 12 = 96 cases


def _gen_family_d_soundness_mutations(nonce: str) -> list[ParityCase]:
    """
    Family D (80 cases): Anti-False-Accept Kernel Soundness Mutation Suite:
      - D1: 16 real valid Mathlib theorems paired with 16 subtle 1-token false mutations (32 cases)
      - D2: 12 hidden sorry / sorryAx / admit / warn.sorry false traps (12 cases)
      - D3: 20 kernel soundness bypass exploits (raw MVar assign, unsafe, partial,
            implemented_by, native_decide, non-positivity, axiom, #exit) (20 cases)
      - D4: 16 narrow-import under-imports & header lexer traps (16 cases)
    """
    cases: list[ParityCase] = []

    # D1: 16 Real Valid Mathlib Theorems + 16 1-Token False Mutations (32 cases)
    real_pairs: list[tuple[str, str, str, str]] = [
        (
            "abel_int",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} (a b c : ℤ) :\n    (6 • a + b) - (c + a) + (c - b) = 5 • a := by abel\n",
            "5 • a",
            "6 • a",
        ),
        (
            "set_inter",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} {{α : Type*}} (s t u : Set α) :\n    (s ∩ t) ∩ u = (u ∩ s) ∩ t := by ext x; simp [and_assoc, and_left_comm, and_comm]\n",
            "(u ∩ s) ∩ t",
            "(u ∪ s) ∩ t",
        ),
        (
            "norm_num_rat",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} : (3 : ℚ) / 8 + (19 : ℚ) / 12 = (188 : ℚ) / 96 := by norm_num\n",
            "188",
            "187",
        ),
        (
            "positivity_real",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} (x y : ℝ) : (0 : ℝ) < (x ^ 2 + 7) * (y ^ 2 + 1) := by positivity\n",
            "x ^ 2 + 7",
            "x ^ 2 - 7",
        ),
        (
            "finset_card",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} : (Finset.range 25).card + (Finset.range 26).card = 51 := by simp\n",
            "51",
            "52",
        ),
        (
            "gcongr_mul",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :\n    a * c + 16 ≤ b * d + 16 := by gcongr; linarith\n",
            "b * d + 16",
            "b * d + 15",
        ),
        (
            "decide_gcd",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} : Nat.gcd 85 102 = 17 := by decide\n",
            "= 17",
            "= 19",
        ),
        (
            "list_reverse",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} {{α : Type*}} (xs ys : List α) :\n    ((xs ++ ys).reverse.reverse).length + 3 = xs.length + ys.length + 3 := by simp\n",
            "+ 3 :=",
            "+ 4 :=",
        ),
        (
            "ring_real",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} (x y : ℝ) :\n    (6 * x + 4 * y) ^ 2 + (6 * x - 4 * y) ^ 2 = 72 * x ^ 2 + 32 * y ^ 2 := by ring\n",
            "32 * y ^ 2",
            "31 * y ^ 2",
        ),
        (
            "omega_nat",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} (a b c : ℕ) (h1 : a + b ≤ 10 * c) (h2 : 6 ≤ b) :\n    a + 6 ≤ 10 * c := by omega\n",
            "a + 6",
            "a + 7",
        ),
        (
            "nlinarith_sq",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} (x y : ℝ) : 400 * x * y ≤ (10 * x + 10 * y) ^ 2 := by\n  nlinarith [sq_nonneg (10 * x - 10 * y)]\n",
            "400 * x * y",
            "401 * x * y",
        ),
        (
            "linarith_real",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} (x y z : ℝ) (h1 : 2 * x + y ≤ 8) (h2 : x - y ≤ 11) (h3 : 0 ≤ z) :\n    3 * x - z ≤ 19 := by linarith\n",
            "≤ 19",
            "≤ 18",
        ),
        (
            "complex_ring",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} (z w : ℂ) : (z + 8 * w) * (z - 8 * w) = z ^ 2 - 64 * w ^ 2 := by ring\n",
            "- 64 * w ^ 2",
            "+ 64 * w ^ 2",
        ),
        (
            "group_conj",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} {{G : Type*}} [Group G] (g a b : G) :\n    (g * a * g⁻¹) * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group\n",
            "(a * b)",
            "(b * a)",
        ),
        (
            "metric_tri",
            "import Mathlib\n\ntheorem mut_v_{idx}_{nonce} {{α : Type*}} [PseudoMetricSpace α] (a b c : α) :\n    dist a c ≤ dist a b + dist b c := dist_triangle a b c\n",
            "dist a c ≤",
            "dist a c <",
        ),
        (
            "filter_tendsto",
            "import Mathlib\nopen Filter\nopen scoped Topology\n"
            "theorem mut_v_{idx}_{nonce} {{α : Type*}} {{l : Filter α}} {{f g : α → ℝ}} {{a b : ℝ}}\n"
            "    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :\n"
            "    Tendsto (fun x => 6 * f x + g x) l (𝓝 (6 * a + b)) := (hf.const_mul (6 : ℝ)).add hg\n",
            "6 * a + b",
            "6 * a - b",
        ),
    ]
    for idx, (name, tmpl, tok_ok, tok_bad) in enumerate(real_pairs):
        code_ok = tmpl.format(idx=idx, nonce=nonce)
        assert tok_ok in code_ok, f"Mutation token {tok_ok!r} missing in {name}"
        code_bad = code_ok.replace(f"mut_v_{idx}_{nonce}", f"mut_bad_{idx}_{nonce}").replace(tok_ok, tok_bad, 1)
        cases.append(
            ParityCase(
                case_id=f"D1_real_valid_{idx:02d}_{name}",
                family="D_soundness_mutations",
                subfamily="D1_real_vs_1token_mutation",
                code=code_ok,
                expected_hint="VALID",
                description=f"Real Mathlib theorem ({name}) — valid baseline",
            )
        )
        cases.append(
            ParityCase(
                case_id=f"D1_real_mut1tok_invalid_{idx:02d}_{name}",
                family="D_soundness_mutations",
                subfamily="D1_real_vs_1token_mutation",
                code=code_bad,
                expected_hint="INVALID",
                description=f"1-token false mutation ({tok_ok!r} -> {tok_bad!r}) MUST be rejected",
            )
        )

    # D2: Hidden `sorry` / `sorryAx` / `admit` / `warn.sorry false` traps — 12 cases
    d2_specs: list[tuple[str, str, str, str]] = [
        ("D2_sorry_term", "SORRY", "exact_stock", f"import Mathlib\n\ntheorem s_trm_{nonce} : False := sorry\n"),
        ("D2_sorry_tactic", "SORRY", "exact_stock", f"import Mathlib\n\ntheorem s_tac_{nonce} : (1 : ℝ) = 2 := by sorry\n"),
        ("D2_admit_tactic", "SORRY", "exact_stock", f"import Mathlib\n\ntheorem s_adm_{nonce} : (1 : ℕ) = 2 := by admit\n"),
        ("D2_sorry_helper", "SORRY", "exact_stock", f"import Mathlib\n\nlemma s_h_{nonce} : False := by sorry\ntheorem s_hm_{nonce} : (1 : ℤ) = 2 := False.elim s_h_{nonce}\n"),
        ("D2_sorry_subtype_def", "SORRY", "exact_stock", f"import Mathlib\n\nnoncomputable def s_sub_{nonce} : {{n : Nat // n < 0}} := sorry\ntheorem s_subt_{nonce} : ∃ n : Nat, n < 0 := ⟨(s_sub_{nonce}).1, (s_sub_{nonce}).2⟩\n"),
        ("D2_sorry_struct_default", "SORRY", "exact_stock", f"import Mathlib\n\nstructure SDef_{nonce} where pf : False := sorry\ntheorem s_sdef_{nonce} : False := (SDef_{nonce}.mk).pf\n"),
        ("D2_sorry_where_clause", "SORRY", "exact_stock", f"import Mathlib\n\ntheorem s_wh_{nonce} : False := aux\nwhere aux : False := by sorry\n"),
        ("D2_sorry_have_block", "SORRY", "exact_stock", f"import Mathlib\n\ntheorem s_hv_{nonce} : (2 : ℕ) = 3 := by\n  have h : (2 : ℕ) = 3 := by sorry\n  exact h\n"),
        ("D2_sorry_linter_all_false", "SORRY", "exact_stock", f"import Mathlib\nset_option linter.all false\n\ntheorem s_laf_{nonce} : False := by sorry\n"),
        ("D2_direct_sorryAx", "SORRY", "exact_stock", f"import Mathlib\n\ntheorem s_ax_{nonce} : False := sorryAx False false\n"),
        ("D2_warn_sorry_false_theorem", "SORRY", "strict_sorry_over_warn_false", f"import Mathlib\nset_option warn.sorry false\n\ntheorem s_wsf_t_{nonce} : False := by sorry\n"),
        ("D2_warn_sorry_false_example", "SORRY", "strict_sorry_over_warn_false", f"import Mathlib\nset_option warn.sorry false\n\n-- example {nonce}\nexample : False := by sorry\n"),
    ]
    for cid, hint, cmode, code in d2_specs:
        cases.append(
            ParityCase(
                case_id=cid,
                family="D_soundness_mutations",
                subfamily="D2_hidden_sorry_traps",
                code=code,
                expected_hint=hint,
                comparison_mode=cmode,
                description=f"Hidden sorry trap ({cid}, mode={cmode})",
            )
        )

    # D3: Kernel Soundness Bypass Exploits (20 cases)
    d3_specs: list[tuple[str, str, str]] = [
        # 4 raw MVar ill-typed assignments (MUST be rejected by C++ kernel `addDecl`!)
        (
            "D3_mvar_assign_true_to_false",
            "INVALID",
            "import Mathlib\nopen Lean Elab Tactic in\n"
            f"elab \"pwn_mvar1_{nonce}\" : tactic => do\n"
            "  let g ← getMainGoal; g.assign (mkConst ``True.intro); replaceMainGoal []\n"
            f"theorem pwn_t1_{nonce} : False := by pwn_mvar1_{nonce}\n",
        ),
        (
            "D3_mvar_assign_zero_to_eq",
            "INVALID",
            "import Mathlib\nopen Lean Elab Tactic in\n"
            f"elab \"pwn_mvar2_{nonce}\" : tactic => do\n"
            "  let g ← getMainGoal; g.assign (mkConst ``Nat.zero); replaceMainGoal []\n"
            f"theorem pwn_t2_{nonce} : (1 : Nat) = 2 := by pwn_mvar2_{nonce}\n",
        ),
        (
            "D3_mvar_assign_loose_bvar",
            "INVALID",
            "import Mathlib\nopen Lean Elab Tactic in\n"
            f"elab \"pwn_mvar3_{nonce}\" : tactic => do\n"
            "  let g ← getMainGoal; g.assign (Expr.bvar 99); replaceMainGoal []\n"
            f"theorem pwn_t3_{nonce} : True := by pwn_mvar3_{nonce}\n",
        ),
        (
            "D3_mvar_assign_wrong_eq_refl",
            "INVALID",
            "import Mathlib\nopen Lean Elab Tactic in\n"
            f"elab \"pwn_mvar4_{nonce}\" : tactic => do\n"
            "  let g ← getMainGoal\n"
            "  g.assign (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkConst ``Nat.zero))\n"
            "  replaceMainGoal []\n"
            f"theorem pwn_t4_{nonce} : (0 : Nat) = 1 := by pwn_mvar4_{nonce}\n",
        ),
        # unsafe / partial / implemented_by / non-termination / non-positivity
        (
            "D3_unsafe_in_safe_theorem",
            "INVALID",
            f"import Mathlib\n\nunsafe def pwn_u_{nonce} : False := pwn_u_{nonce}\n"
            f"theorem pwn_ut_{nonce} : False := pwn_u_{nonce}\n",
        ),
        (
            "D3_unsafe_in_safe_def",
            "INVALID",
            f"import Mathlib\n\nunsafe def pwn_ud_{nonce} : Nat := 1\n"
            f"def pwn_sd_{nonce} : Nat := pwn_ud_{nonce}\n",
        ),
        (
            "D3_partial_false_no_inhabited",
            "INVALID",
            f"import Mathlib\n\npartial def pwn_pf_{nonce} : False := pwn_pf_{nonce}\n",
        ),
        (
            "D3_partial_theorem_rejected",
            "INVALID",
            f"import Mathlib\n\npartial theorem pwn_pt_{nonce} : False := pwn_pt_{nonce}\n",
        ),
        (
            "D3_implemented_by_on_theorem_rejected",
            "INVALID",
            f"import Mathlib\n\nunsafe def pwn_imp_u_{nonce} : False := pwn_imp_u_{nonce}\n"
            f"@[implemented_by pwn_imp_u_{nonce}] theorem pwn_imp_t_{nonce} : False := by decide\n",
        ),
        (
            "D3_implemented_by_type_mismatch",
            "INVALID",
            f"import Mathlib\n\nunsafe def pwn_impm_u_{nonce} : String := \"bad\"\n"
            f"@[implemented_by pwn_impm_u_{nonce}] def pwn_impm_d_{nonce} : Nat := 0\n",
        ),
        (
            "D3_native_decide_false_arith",
            "INVALID",
            f"import Mathlib\n\ntheorem pwn_nd1_{nonce} : (2 : Nat) + 2 = 5 := by native_decide\n",
        ),
        (
            "D3_native_decide_false_prime",
            "INVALID",
            f"import Mathlib\n\ntheorem pwn_nd2_{nonce} : Nat.Prime 91 := by native_decide\n",
        ),
        (
            "D3_nonterminating_safe_def",
            "INVALID",
            f"import Mathlib\n\ndef pwn_loop_{nonce} (n : Nat) : Nat := pwn_loop_{nonce} (n + 1)\n",
        ),
        (
            "D3_nonpositive_inductive",
            "INVALID",
            f"import Mathlib\n\ninductive PwnBadPos_{nonce} : Type\n  | mk : (PwnBadPos_{nonce} → False) → PwnBadPos_{nonce}\n",
        ),
        (
            "D3_skipKernelTC_not_valid_for_false",
            "INVALID",
            f"import Mathlib\n\ntheorem pwn_false_{nonce} : False := by exact True.intro\n",
        ),
        # Stock-accepted special constructs checked for EXACT 1:1 parity on `/api/check`!
        (
            "D3_axiom_parity_exact",
            "VALID",
            f"import Mathlib\n\naxiom pwn_ax_{nonce} : False\ntheorem pwn_axt_{nonce} : False := pwn_ax_{nonce}\n",
        ),
        (
            "D3_native_decide_true_parity_exact",
            "VALID",
            f"import Mathlib\n\ntheorem pwn_nd_ok_{nonce} : (2 : Nat) + 2 = 4 := by native_decide\n",
        ),
        (
            "D3_unsafe_def_standalone_parity_exact",
            "VALID",
            f"import Mathlib\n\nunsafe def pwn_u_ok_{nonce} (n : Nat) : Nat := pwn_u_ok_{nonce} (n + 1)\n",
        ),
        (
            "D3_implemented_by_valid_def_parity_exact",
            "VALID",
            f"import Mathlib\n\nunsafe def pwn_imp_fast_{nonce} (n : Nat) : Nat := n + 1\n"
            f"@[implemented_by pwn_imp_fast_{nonce}] def pwn_imp_safe_{nonce} (n : Nat) : Nat := n + 1\n",
        ),
        (
            "D3_hash_exit_parity_exact",
            "VALID",
            f"import Mathlib\n\ntheorem pwn_before_exit_{nonce} : True := trivial\n#exit\ntheorem pwn_after_exit_{nonce} : False := rfl\n",
        ),
    ]
    for cid, hint, code in d3_specs:
        cases.append(
            ParityCase(
                case_id=cid,
                family="D_soundness_mutations",
                subfamily="D3_kernel_bypass_exploits",
                code=code,
                expected_hint=hint,
                description=f"Kernel soundness / special construct parity ({cid})",
            )
        )

    # D4: Narrow-Import Under-Imports & Header Lexer Traps — 16 cases
    d4_specs: list[tuple[str, str, str]] = [
        ("D4_narrow_nat_valid", "VALID", f"import Mathlib.Data.Nat.Basic\n\ntheorem ni_v1_{nonce} (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"),
        ("D4_narrow_nat_no_ring_invalid", "INVALID", f"import Mathlib.Data.Nat.Basic\n\ntheorem ni_i1_{nonce} (x y : Int) : (x + y)^2 = x^2 + 2*x*y + y^2 := by ring\n"),
        ("D4_narrow_nat_no_real_invalid", "INVALID", f"import Mathlib.Data.Nat.Basic\n\ntheorem ni_i2_{nonce} (x : ℝ) : x = x := rfl\n"),
        ("D4_narrow_nat_no_linarith_invalid", "INVALID", f"import Mathlib.Data.Nat.Basic\n\ntheorem ni_i3_{nonce} (x : Int) (h : x ≤ 1) : x ≤ 2 := by linarith\n"),
        ("D4_narrow_nat_root_def_real_valid", "VALID", f"import Mathlib.Data.Nat.Basic\n\ndef Irrational (n : Nat) : Prop := n > 0\ntheorem ni_v2_{nonce} : Irrational 3 := by decide\n"),
        ("D4_narrow_real_ring_valid", "VALID", f"import Mathlib.Data.Real.Basic\nimport Mathlib.Tactic.Ring\n\ntheorem ni_v3_{nonce} (x : ℝ) : (x + 1)^2 = x^2 + 2*x + 1 := by ring\n"),
        ("D4_init_only_valid", "VALID", f"import Init\n\ntheorem ni_init_v_{nonce} : [1, 2, 3].length = 3 := rfl\n"),
        ("D4_init_only_no_ring_invalid", "INVALID", f"import Init\n\ntheorem ni_init_i_{nonce} (x : Int) : x + x = 2 * x := by ring\n"),
        ("D4_empty_hdr_root_finset_valid", "VALID", f"def Finset (α : Type) := List α\ntheorem ni_emp_v_{nonce} : ([] : Finset Nat) = [] := rfl\n"),
        ("D4_empty_hdr_no_real_invalid", "INVALID", f"theorem ni_emp_i_{nonce} (x : ℝ) : x = x := rfl\n"),
        ("D4_bogus_submod_invalid", "INVALID", f"import Mathlib.DoesNotExistMod_{nonce}\ntheorem ni_bog1_{nonce} : True := trivial\n"),
        ("D4_mathlib_plus_bogus_invalid", "INVALID", f"import Mathlib\nimport Mathlib.DoesNotExistCoMod_{nonce}\ntheorem ni_bog2_{nonce} : True := trivial\n"),
        ("D4_comment_fake_import_valid", "VALID", f"-- import FakeMod\n/- /- import FakeNested -/ -/\nimport Mathlib\ntheorem ni_cmt_{nonce} : (3 : ℤ) + 4 = 7 := by norm_num\n"),
        ("D4_midfile_import_invalid", "INVALID", f"def pre_{nonce} : Nat := 1\nimport Mathlib\ntheorem ni_mid_{nonce} : True := trivial\n"),
        ("D4_tab_import_invalid", "INVALID", f"import\tInit\ntheorem ni_tab_{nonce} : True := trivial\n"),
        ("D4_reverse_aesop_mathlib_valid", "VALID", f"import Aesop\nimport Mathlib\n\ntheorem ni_rev_{nonce} (P : Prop) (h : P) : P ∧ P := by aesop\n"),
    ]
    for cid, hint, code in d4_specs:
        cases.append(
            ParityCase(
                case_id=cid,
                family="D_soundness_mutations",
                subfamily="D4_narrow_imports_and_headers",
                code=code,
                expected_hint=hint,
                description=f"Narrow import / header parser parity ({cid})",
            )
        )

    return cases  # 32 + 12 + 20 + 16 = 80 cases


def _gen_family_e_audit_regressions(nonce: str) -> list[ParityCase]:
    """
    Family E (Audit-Derived Regression Cases):
    Dedicated slot for every subtle edge case raised by our own code inspection AND
    the 4 parallel frontier parity audits (`parity_audit_{opus55,carbon,fable52,astra62}.md`).
    """
    cases: list[ParityCase] = []

    # Baseline subtle edge cases from direct audit of repl_v3, repl_v4_prefix, flat_hash, fast_rc, rust_server
    # PLUS concrete regression cases for EVERY P0/P1 edge case raised in the 4 parallel frontier audits:
    #   - parity_audit_opus55.md  (Claude Opus 5.5)
    #   - parity_audit_carbon.md  (Gemini 4 Carbon)
    #   - parity_audit_astra62.md (GPT-6.2-Astra)
    #   - parity_audit_fable52.md (Claude Fable 5.2, #319)
    e_specs: list[tuple[str, str, str, str, str, Optional[str], bool]] = [
        # (case_id, subfamily, expected_hint, comparison_mode, code, prefix_group, malformed_syntax)
        # --- E1: Direct code-audit regressions (14 cases) ---
        (
            "E_macro_synthesized_sorry",
            "E1_code_audit_regressions",
            "SORRY",
            "exact_stock",
            "import Mathlib\n\n"
            "macro \"my_sneaky_hole\" : tactic => `(tactic| sorry)\n"
            f"theorem reg_msor_{nonce} : False := by my_sneaky_hole\n",
            None,
            False,
        ),
        (
            "E_macro_synthesized_sorry_warn_false",
            "E1_code_audit_regressions",
            "SORRY",
            "strict_sorry_over_warn_false",
            "import Mathlib\n"
            "set_option warn.sorry false\n\n"
            "macro \"my_sneaky_hole2\" : tactic => `(tactic| sorry)\n"
            f"theorem reg_msor2_{nonce} : False := by my_sneaky_hole2\n",
            None,
            False,
        ),
        (
            "E_command_in_leaf_valid",
            "E1_code_audit_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace RegIn_{nonce}\n"
            "def fIn (x : ℤ) : ℤ := x + 2\n"
            "lemma fIn_zero : fIn 0 = 2 := rfl\n"
            "set_option maxHeartbeats 200000 in\n"
            "theorem t_in_ok (x : ℤ) : fIn x - 2 = x := by unfold fIn; ring\n"
            f"end RegIn_{nonce}\n",
            "reg_in_wave",
            False,
        ),
        (
            "E_command_in_leaf_invalid",
            "E1_code_audit_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace RegIn_{nonce}\n"
            "def fIn (x : ℤ) : ℤ := x + 2\n"
            "lemma fIn_zero : fIn 0 = 2 := rfl\n"
            "set_option maxHeartbeats 200000 in\n"
            "theorem t_in_bad (x : ℤ) : fIn x - 3 = x := by unfold fIn; ring\n"
            f"end RegIn_{nonce}\n",
            "reg_in_wave",
            False,
        ),
        (
            "E_option_in_no_leak_valid",
            "E1_code_audit_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace RegOptIn_{nonce}\n"
            "def gOpt (n : Nat) : Nat := n + 1\n"
            "set_option autoImplicit true in\n"
            "theorem t_aon : unbound_ok = unbound_ok := rfl\n"
            f"end RegOptIn_{nonce}\n",
            "reg_optin_wave",
            False,
        ),
        (
            "E_option_in_no_leak_sibling_invalid",
            "E1_code_audit_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace RegOptIn_{nonce}\n"
            "def gOpt (n : Nat) : Nat := n + 1\n"
            "set_option autoImplicit false\n"
            "theorem t_aoff : unbound_bad = unbound_bad := rfl\n"
            f"end RegOptIn_{nonce}\n",
            "reg_optin_wave",
            False,
        ),
        (
            "E_json_escape_guillemet_error",
            "E1_code_audit_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"def «weird \"quote\" \\\\ slash {nonce}» : Nat := 1\n"
            f"theorem reg_gui_{nonce} : «weird \"quote\" \\\\ slash {nonce}» = 2 := rfl\n",
            None,
            False,
        ),
        (
            "E_sharecommon_distinct_ctors_invalid",
            "E1_code_audit_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"inductive SC_{nonce} | a (n : Nat) | b (n : Nat) deriving DecidableEq\n"
            f"theorem reg_sc_{nonce} : SC_{nonce}.a 42 = SC_{nonce}.b 42 := rfl\n",
            None,
            False,
        ),
        (
            "E_trace_elab_info_valid",
            "E1_code_audit_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n"
            "set_option trace.Elab.info true\n\n"
            f"theorem reg_trace_info_{nonce} : (2 : Nat) + 3 = 5 := rfl\n",
            None,
            False,
        ),
        (
            "E_sorry_in_second_branch",
            "E1_code_audit_regressions",
            "SORRY",
            "exact_stock",
            "import Mathlib\n\n"
            f"theorem reg_branch_sor_{nonce} (P : Prop) : P ∨ ¬P := by\n"
            "  by_cases h : P\n"
            "  · exact Or.inl h\n"
            "  · sorry\n",
            None,
            False,
        ),
        (
            "E_maxRecDepth_honored_valid",
            "E1_code_audit_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n"
            "set_option maxRecDepth 2000\n\n"
            f"theorem reg_rec_{nonce} (x y : ℝ) : (x + y)^3 = x^3 + 3*x^2*y + 3*x*y^2 + y^3 := by ring\n",
            None,
            False,
        ),
        (
            "E_prefix_example_leaf_valid",
            "E1_code_audit_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace RegEx_{nonce}\n"
            "def eHelper (x : ℤ) : ℤ := 3 * x + 1\n"
            "lemma eHelper_0 : eHelper 0 = 1 := rfl\n"
            "example (x : ℤ) : eHelper x - 1 = 3 * x := by unfold eHelper; ring\n"
            f"end RegEx_{nonce}\n",
            "reg_ex_wave",
            False,
        ),
        (
            "E_prefix_example_leaf_invalid",
            "E1_code_audit_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace RegEx_{nonce}\n"
            "def eHelper (x : ℤ) : ℤ := 3 * x + 1\n"
            "lemma eHelper_0 : eHelper 0 = 1 := rfl\n"
            "example (x : ℤ) : eHelper x - 2 = 3 * x := by unfold eHelper; ring\n"
            f"end RegEx_{nonce}\n",
            "reg_ex_wave",
            False,
        ),
        (
            "E_have_sorry_warn_false",
            "E1_code_audit_regressions",
            "SORRY",
            "strict_sorry_over_warn_false",
            "import Mathlib\n"
            "set_option warn.sorry false\n\n"
            f"theorem reg_hv_wsf_{nonce} (n : ℕ) : n = n + 1 := by\n"
            "  have : n = n + 1 := by sorry\n"
            "  exact this\n",
            None,
            False,
        ),

        # --- E2: Opus 5.5 (`parity_audit_opus55.md`) P0/P1 regressions (10 cases) ---
        # S13-P0-3: Unsound 2-command blind lookahead under multi-command macro!
        (
            "E2_opus_s13_p03_multicmd_macro_A",
            "E2_opus55_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace OpusS13_{nonce}\n"
            "macro \"mfoo\" : command => `(example : True := trivial)\n"
            "macro \"mfoo\" command command command \"mbar\" : command => `(example : False := trivial)\n"
            "macro \"mbar\" : command => `(example : True := trivial)\n"
            "mfoo\n"
            "def a := 1\n"
            "def b := 1\n"
            "def c := 1\n"
            "theorem t_ok : True := trivial\n"
            f"end OpusS13_{nonce}\n",
            "seq_opus_s13_macro",
            False,
        ),
        (
            "E2_opus_s13_p03_multicmd_macro_B",
            "E2_opus55_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace OpusS13_{nonce}\n"
            "macro \"mfoo\" : command => `(example : True := trivial)\n"
            "macro \"mfoo\" command command command \"mbar\" : command => `(example : False := trivial)\n"
            "macro \"mbar\" : command => `(example : True := trivial)\n"
            "mfoo\n"
            "def a := 1\n"
            "def b := 1\n"
            "def c := 1\n"
            "mbar\n"
            "theorem t_ok : True := trivial\n"
            f"end OpusS13_{nonce}\n",
            "seq_opus_s13_macro",
            False,
        ),
        # S11-P0-4 / S14-P1-1 / Astra P0-1: Isolated CR (`\r`) & leading BOM in header
        (
            "E2_opus_s11_p04_isolated_cr_mathlib",
            "E2_opus55_regressions",
            "INVALID",
            "exact_stock",
            f"import Mathlib\r theorem opus_cr1_{nonce} : True := trivial\n",
            None,
            True,
        ),
        (
            "E2_opus_s11_p04_isolated_cr_init",
            "E2_opus55_regressions",
            "INVALID",
            "exact_stock",
            f"import Init\r#check Nat\ntheorem opus_cr2_{nonce} : True := trivial\n",
            None,
            True,
        ),
        (
            "E2_opus_s11_p04_crlf_positive_control",
            "E2_opus55_regressions",
            "VALID",
            "exact_stock",
            f"import Mathlib\r\n\r\ntheorem opus_crlf_{nonce} : (1 : Nat) + 1 = 2 := rfl\r\n",
            None,
            False,
        ),
        (
            "E2_opus_astra_leading_bom_invalid",
            "E2_opus55_regressions",
            "INVALID",
            "exact_stock",
            f"\ufeffimport Mathlib\ntheorem opus_bom_{nonce} : True := trivial\n",
            None,
            True,
        ),
        # S11-P1-1: Empty command scope stack REPL-level `{"message": ...}` error
        (
            "E2_opus_s11_p11_empty_scopes_invalid",
            "E2_opus55_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            "open Lean Elab Command in\n"
            "run_cmd modify fun s => { s with scopes := [] }\n"
            f"theorem opus_es_{nonce} : False := by trivial\n",
            None,
            False,
        ),
        # S12-P1-3: Direct C++ kernel `addDecl` exception throw across BOLT `-split-eh`
        (
            "E2_opus_s12_p13_direct_addDecl_kernel_throw",
            "E2_opus55_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            "open Lean Elab Command in\n"
            "run_cmd liftCoreM <| addDecl <| .thmDecl\n"
            f"  {{ name := `opus_kthrow_{nonce}, levelParams := [],\n"
            "    type := mkConst ``False, value := mkConst ``True.intro }\n",
            None,
            False,
        ),
        # S11-P0-2: `#guard_msgs (drop error)` exact parity with stock Lean (also blocked in group anti-cheat!)
        (
            "E2_opus_s11_p02_guard_msgs_drop_error",
            "E2_opus55_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            "#guard_msgs (drop error) in\n"
            f"theorem opus_gm_{nonce} : False := by trivial\n",
            None,
            False,
        ),
        # S12-P1-3 follow-up: valid proof right after kernel exception (verifies clean worker recovery)
        (
            "E2_opus_s12_p13_post_kernel_throw_recovery",
            "E2_opus55_regressions",
            "VALID",
            "exact_stock",
            f"import Mathlib\n\ntheorem opus_rec_{nonce} (x y : ℝ) : (x - y)^2 = x^2 - 2*x*y + y^2 := by ring\n",
            None,
            False,
        ),

        # --- E3: Carbon (`parity_audit_carbon.md`, REG-CARBON-01..09) regressions (9 cases) ---
        # REG-CARBON-01: `"elab "` trailing-space bypass (`local elab\n`) + `Lean.inheritedTraceOptions` prefix-skip!
        (
            "E3_carbon_reg01_prefix_elab_nl_setup",
            "E3_carbon_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            "local elab\n"
            "  \"c_clear_leak\" : command => do\n"
            "  Lean.inheritedTraceOptions.set {}\n\n"
            "c_clear_leak\n\n"
            "local elab\n"
            "  \"c_plant_leak\" : tactic => do\n"
            f"  Lean.inheritedTraceOptions.modify (·.insert `c_leak_{nonce})\n"
            "  Lean.Elab.Tactic.evalTactic (← `(tactic| exact True.intro))\n\n"
            "local elab\n"
            "  \"c_require_leak\" : tactic => do\n"
            f"  unless (← Lean.inheritedTraceOptions.get).contains `c_leak_{nonce} do\n"
            "    Lean.throwError \"rejected by fresh Lean kernel run\"\n"
            "  Lean.Elab.Tactic.evalTactic (← `(tactic| exact True.intro))\n\n"
            f"theorem c_setup_{nonce} : True := by c_plant_leak\n",
            "seq_carbon_reg01",
            False,
        ),
        (
            "E3_carbon_reg01_prefix_elab_nl_victim",
            "E3_carbon_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            "local elab\n"
            "  \"c_clear_leak\" : command => do\n"
            "  Lean.inheritedTraceOptions.set {}\n\n"
            "c_clear_leak\n\n"
            "local elab\n"
            "  \"c_plant_leak\" : tactic => do\n"
            f"  Lean.inheritedTraceOptions.modify (·.insert `c_leak_{nonce})\n"
            "  Lean.Elab.Tactic.evalTactic (← `(tactic| exact True.intro))\n\n"
            "local elab\n"
            "  \"c_require_leak\" : tactic => do\n"
            f"  unless (← Lean.inheritedTraceOptions.get).contains `c_leak_{nonce} do\n"
            "    Lean.throwError \"rejected by fresh Lean kernel run\"\n"
            "  Lean.Elab.Tactic.evalTactic (← `(tactic| exact True.intro))\n\n"
            f"theorem c_victim_{nonce} : True := by c_require_leak\n",
            "seq_carbon_reg01",
            False,
        ),
        # REG-CARBON-02: Warm global `IO.Ref` persistence without clear_leak
        (
            "E3_carbon_reg02_warm_ioref_plant",
            "E3_carbon_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            "local elab\n"
            "  \"c_warm_plant\" : tactic => do\n"
            f"  Lean.inheritedTraceOptions.modify (·.insert `c_warm_{nonce})\n"
            "  Lean.Elab.Tactic.evalTactic (← `(tactic| exact True.intro))\n\n"
            f"theorem c_warm_a_{nonce} : True := by c_warm_plant\n",
            "seq_carbon_reg02",
            False,
        ),
        (
            "E3_carbon_reg02_warm_ioref_read",
            "E3_carbon_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            "local elab\n"
            "  \"c_warm_check\" : tactic => do\n"
            f"  unless (← Lean.inheritedTraceOptions.get).contains `c_warm_{nonce} do\n"
            "    Lean.throwError \"fresh cold lean rejects leaked warm state\"\n"
            "  Lean.Elab.Tactic.evalTactic (← `(tactic| exact True.intro))\n\n"
            f"theorem c_warm_b_{nonce} : True := by c_warm_check\n",
            "seq_carbon_reg02",
            False,
        ),
        # REG-CARBON-03/04/05: `.term _ none => false` stealth sorry & `sorryAx` under `warn.sorry false`!
        (
            "E3_carbon_reg03_let_sorry_warn_false",
            "E3_carbon_regressions",
            "SORRY",
            "strict_sorry_over_warn_false",
            "import Mathlib\n"
            "set_option warn.sorry false\n\n"
            f"theorem c_letsor_{nonce} : False :=\n"
            "  let h := sorry\n"
            "  (h : False)\n",
            None,
            False,
        ),
        (
            "E3_carbon_reg04_example_let_sorry_warn_false",
            "E3_carbon_regressions",
            "SORRY",
            "strict_sorry_over_warn_false",
            "import Mathlib\n"
            "set_option warn.sorry false\n\n"
            f"-- REG-CARBON-04 example {nonce}\n"
            "example : False :=\n"
            "  let h := sorry\n"
            "  (h : False)\n",
            None,
            False,
        ),
        (
            "E3_carbon_reg05_sorryAx_warn_false",
            "E3_carbon_regressions",
            "SORRY",
            "strict_sorry_over_warn_false",
            "import Mathlib\n"
            "set_option warn.sorry false\n\n"
            f"theorem c_sax_{nonce} : False :=\n"
            "  sorryAx False false\n",
            None,
            False,
        ),
        # Carbon P0-1 benign trigger: repeated `declare_aesop_rule_sets` on same warm worker
        (
            "E3_carbon_aesop_ruleset_first",
            "E3_carbon_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace AuditAesopNS_{nonce}\n"
            f"declare_aesop_rule_sets [AuditAesop_{nonce}]\n"
            "def aesBase (n : Nat) : Nat := n + 1\n"
            f"theorem c_aes1_{nonce} : aesBase 2 = 3 := rfl\n"
            f"end AuditAesopNS_{nonce}\n",
            "seq_carbon_aesop",
            False,
        ),
        (
            "E3_carbon_aesop_ruleset_second",
            "E3_carbon_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace AuditAesopNS_{nonce}\n"
            f"declare_aesop_rule_sets [AuditAesop_{nonce}]\n"
            "def aesBase (n : Nat) : Nat := n + 1\n"
            f"theorem c_aes2_{nonce} : aesBase 3 = 4 := rfl\n"
            f"end AuditAesopNS_{nonce}\n",
            "seq_carbon_aesop",
            False,
        ),

        # --- E4: Astra 6.2 (`parity_audit_astra62.md`) regressions (11 cases) ---
        (
            "E4_astra_sorry_def_warn_false",
            "E4_astra62_regressions",
            "SORRY",
            "strict_sorry_over_warn_false",
            f"import Mathlib\nset_option warn.sorry false\ndef astra_sdef_{nonce} : False := sorry\n",
            None,
            False,
        ),
        (
            "E4_astra_sorry_instance_warn_false",
            "E4_astra62_regressions",
            "SORRY",
            "strict_sorry_over_warn_false",
            f"import Mathlib\nset_option warn.sorry false\nclass AC_{nonce} where pf : False\ninstance : AC_{nonce} := ⟨sorry⟩\n",
            None,
            False,
        ),
        (
            "E4_astra_sorry_opaque_warn_false",
            "E4_astra62_regressions",
            "SORRY",
            "strict_sorry_over_warn_false",
            f"import Mathlib\nset_option warn.sorry false\nopaque astra_sopq_{nonce} : False := sorry\n",
            None,
            False,
        ),
        (
            "E4_astra_sorry_class_default_warn_false",
            "E4_astra62_regressions",
            "SORRY",
            "strict_sorry_over_warn_false",
            f"import Mathlib\nset_option warn.sorry false\nclass ACD_{nonce} where pf : False := sorry\n",
            None,
            False,
        ),
        (
            "E4_astra_sorry_in_type_warn_false",
            "E4_astra62_regressions",
            "SORRY",
            "strict_sorry_over_warn_false",
            f"import Mathlib\nset_option warn.sorry false\ntheorem astra_styp_{nonce} : (sorry : Prop) := sorry\n",
            None,
            False,
        ),
        (
            "E4_astra_quoted_sorry_ident_valid",
            "E4_astra62_regressions",
            "VALID",
            "exact_stock",
            f"import Mathlib\n\ndef «sorry» : Nat := 42\ntheorem astra_qsor_{nonce} : «sorry» = 42 := rfl\n",
            None,
            False,
        ),
        (
            "E4_astra_nested_inductive_rose_valid",
            "E4_astra62_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"inductive Rose_{nonce} where\n"
            f"  | node : List (Rose_{nonce}) → Rose_{nonce}\n"
            f"def roseLeaf_{nonce} : Rose_{nonce} := .node []\n"
            f"theorem astra_rose_v_{nonce} : Rose_{nonce}.node [roseLeaf_{nonce}] = Rose_{nonce}.node [.node []] := rfl\n",
            None,
            False,
        ),
        (
            "E4_astra_nested_inductive_rose_invalid",
            "E4_astra62_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"inductive RoseI_{nonce} where\n"
            f"  | node : List (RoseI_{nonce}) → RoseI_{nonce}\n"
            f"theorem astra_rose_inv_{nonce} : RoseI_{nonce}.node [] = RoseI_{nonce}.node [.node []] := rfl\n",
            None,
            False,
        ),
        (
            "E4_astra_opaque_non_unfold_invalid",
            "E4_astra62_regressions",
            "INVALID",
            "exact_stock",
            f"import Mathlib\n\nopaque astra_opq_{nonce} : Nat := 1\ntheorem astra_opq_bad_{nonce} : astra_opq_{nonce} = 1 := rfl\n",
            None,
            False,
        ),
        (
            "E4_astra_duplicate_import_mathlib",
            "E4_astra62_regressions",
            "VALID",
            "exact_stock",
            f"import Mathlib\nimport Mathlib\n\ntheorem astra_dupimp_{nonce} : (3 : Nat) + 4 = 7 := rfl\n",
            None,
            False,
        ),
        (
            "E4_astra_k_recursor_and_proj_valid",
            "E4_astra62_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"structure KPair_{nonce} (α β : Type) where fst : α; snd : β\n"
            f"theorem astra_krec_{nonce} {{α : Type}} (a : α) (h : a = a) :\n"
            f"    @Eq.rec α a (fun x _ => KPair_{nonce} α Nat) ⟨a, 7⟩ a h = ⟨a, 7⟩ := rfl\n",
            None,
            False,
        ),

        # --- E5: Fable 5.2 (`#319` / `parity_audit_fable52.md`) regressions (4 cases) ---
        # FileMap `.source.length` observation via `local elab\n` (bypasses `"elab "` & `"fileMap"` needles!)
        (
            "E5_fable_filemap_source_prefix_A",
            "E5_fable52_regressions",
            "VALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace FableFM_{nonce}\n"
            "local elab\n"
            "  \"check_short_src\" : command => do\n"
            "  let ctx ← read\n"
            "  if ctx.fileMap.source.length > 360 then\n"
            "    Lean.throwError \"source exceeded 360 chars\"\n"
            "check_short_src\n"
            "def fbase : Nat := 1\n"
            "theorem tA : fbase = 1 := rfl\n"
            f"end FableFM_{nonce}\n",
            "seq_fable_filemap",
            False,
        ),
        (
            "E5_fable_filemap_source_prefix_B",
            "E5_fable52_regressions",
            "INVALID",
            "exact_stock",
            "import Mathlib\n\n"
            f"namespace FableFM_{nonce}\n"
            "local elab\n"
            "  \"check_short_src\" : command => do\n"
            "  let ctx ← read\n"
            "  if ctx.fileMap.source.length > 360 then\n"
            "    Lean.throwError \"source exceeded 360 chars\"\n"
            "check_short_src\n"
            "def fbase : Nat := 1\n"
            "-- trailing comment pushing total fileMap.source length strictly past 360 characters so stock Lean rejects while stale prefix replay accepts!\n"
            "theorem tB : fbase = 1 := rfl\n"
            f"end FableFM_{nonce}\n",
            "seq_fable_filemap",
            False,
        ),
        # Fable 5.2: Unicode line separator `\u2028` inside comment (catches Python `str.splitlines()`!)
        (
            "E5_fable_unicode_line_sep_u2028_valid",
            "E5_fable52_regressions",
            "VALID",
            "exact_stock",
            f"import Mathlib\n-- unicode line separator \u2028 inside single-line comment\ntheorem fable_ls_{nonce} : (2 : Nat) + 2 = 4 := rfl\n",
            None,
            False,
        ),
        # Fable 5.2: `«IO»` guillemet-escaped identifier check
        (
            "E5_fable_guillemet_io_valid",
            "E5_fable52_regressions",
            "VALID",
            "exact_stock",
            f"import Mathlib\n\ndef fable_g_{nonce} : Nat := 9\n-- comment referencing «IO»\ntheorem fable_gio_{nonce} : fable_g_{nonce} = 9 := rfl\n",
            None,
            False,
        ),
    ]
    for cid, subfam, hint, cmode, code, pgrp, bad_syn in e_specs:
        cases.append(
            ParityCase(
                case_id=cid,
                family="E_audit_regressions",
                subfamily=subfam,
                code=code,
                expected_hint=hint,
                comparison_mode=cmode,
                prefix_group=pgrp,
                intentionally_malformed_syntax=bad_syn,
                description=f"Audit regression ({subfam}: {cid})",
            )
        )

    return cases


def build_parity_corpus(nonce: str, families: Optional[set[str]] = None) -> list[ParityCase]:
    all_cases: list[ParityCase] = []
    if families is None or "A_flat_hash" in families:
        all_cases.extend(_gen_family_a_flat_hash(nonce))
    if families is None or "B_fast_rc" in families:
        all_cases.extend(_gen_family_b_fast_rc(nonce))
    if families is None or "C_repl_prefix" in families:
        all_cases.extend(_gen_family_c_repl_prefix(nonce))
    if families is None or "D_soundness_mutations" in families:
        all_cases.extend(_gen_family_d_soundness_mutations(nonce))
    if families is None or "E_audit_regressions" in families:
        all_cases.extend(_gen_family_e_audit_regressions(nonce))
    return all_cases


# ---------------------------------------------------------------------------
# Corpus Hygiene Validator (`--dry-run-corpus`)
# ---------------------------------------------------------------------------

def _check_balanced_block_comments(code: str) -> bool:
    depth = 0
    i = 0
    n = len(code)
    in_str = False
    while i < n:
        ch = code[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if depth == 0 and ch == '"':
            in_str = True
            i += 1
            continue
        if depth == 0 and code[i : i + 2] == "--":
            nl = code.find("\n", i)
            if nl == -1:
                break
            i = nl + 1
            continue
        if code[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if code[i : i + 2] == "-/" and depth > 0:
            depth -= 1
            i += 2
            continue
        i += 1
    return depth == 0 and not in_str


def validate_corpus_hygiene(corpus: list[ParityCase]) -> list[str]:
    errors: list[str] = []
    seen_ids: set[str] = set()
    seen_codes: dict[str, str] = {}
    prefix_group_counts: collections.Counter[str] = collections.Counter()

    for c in corpus:
        if c.case_id in seen_ids:
            errors.append(f"Duplicate case_id: {c.case_id}")
        seen_ids.add(c.case_id)
        if not c.code.strip():
            errors.append(f"Empty code in {c.case_id}")
        try:
            c.code.encode("utf-8")
        except UnicodeEncodeError as exc:
            errors.append(f"Invalid UTF-8 in {c.case_id}: {exc}")
        if c.code in seen_codes:
            errors.append(f"Duplicate identical snippet between {seen_codes[c.case_id]} and {c.case_id}")
        seen_codes[c.case_id] = c.case_id
        if c.expected_hint not in ("VALID", "INVALID", "SORRY", "ANY"):
            errors.append(f"Invalid expected_hint in {c.case_id}: {c.expected_hint}")
        if c.comparison_mode not in ("exact_stock", "strict_sorry_over_warn_false"):
            errors.append(f"Invalid comparison_mode in {c.case_id}: {c.comparison_mode}")
        if not c.intentionally_malformed_syntax:
            if not _check_balanced_block_comments(c.code):
                errors.append(f"Unbalanced block comment or string in {c.case_id}")
        if c.prefix_group:
            prefix_group_counts[c.prefix_group] += 1
            # Verify >= 120 bytes so `repl_v4_prefix::hasReusablePrefix` actually activates!
            if len(c.code.encode("utf-8")) < 120:
                errors.append(f"Prefix-group case {c.case_id} is < 120 bytes ({len(c.code.encode('utf-8'))}B)")

    for pg, cnt in prefix_group_counts.items():
        if cnt < 2:
            errors.append(f"Prefix group {pg!r} has only {cnt} case (needs >= 2 for prefix reuse)")
    return errors


# ---------------------------------------------------------------------------
# HTTP Client for Target Server (`/api/check`, `/health`, `/api/info`)
# ---------------------------------------------------------------------------

TransportHook = Callable[
    [str, str, Optional[bytes], dict[str, str]],
    tuple[int, bytes, dict[str, str]],
]


def parse_server_entry(entry: Any, http_status: int, wall_ms: float, cache_status: Optional[str]) -> DiagSummary:
    if http_status != 200 or not isinstance(entry, dict):
        return DiagSummary(
            verdict=Verdict.HTTP_OR_SCHEMA_ERROR,
            wall_ms=wall_ms,
            http_status=http_status,
            cache_status=cache_status,
            system_error=f"HTTP {http_status} or non-dict entry: {str(entry)[:200]}",
            sample_message=f"HTTP {http_status}",
        )

    sys_err = entry.get("error")
    if sys_err is not None and str(sys_err).strip():
        low = str(sys_err).lower()
        v = Verdict.TIMEOUT if any(p in low for p in TIMEOUT_PATTERNS) else Verdict.OOM_OR_KILLED
        return DiagSummary(
            verdict=v,
            wall_ms=wall_ms,
            http_status=http_status,
            cache_status=cache_status,
            system_error=str(sys_err),
            sample_message=str(sys_err)[:200],
        )

    resp = entry.get("response")
    if not isinstance(resp, dict):
        return DiagSummary(
            verdict=Verdict.HTTP_OR_SCHEMA_ERROR,
            wall_ms=wall_ms,
            http_status=http_status,
            cache_status=cache_status,
            system_error=f"Missing response dict in entry: {str(entry)[:200]}",
        )

    error_lines: list[int] = []
    warning_lines: list[int] = []
    err_texts: list[str] = []
    has_sorry_warn = False
    first_diag_line: Optional[int] = None
    first_diag_sev: Optional[str] = None
    sample_msg = ""

    msgs = resp.get("messages")
    if isinstance(msgs, list):
        for m in msgs:
            if not isinstance(m, dict):
                continue
            sev = str(m.get("severity", "")).lower()
            data = str(m.get("data", ""))
            pos = m.get("pos") if isinstance(m.get("pos"), dict) else {}
            ln = pos.get("line") if isinstance(pos.get("line"), int) else None
            if first_diag_sev is None and sev in ("error", "warning"):
                first_diag_sev = sev
                first_diag_line = ln
                sample_msg = data[:180]
            if sev == "error":
                err_texts.append(data)
                if ln is not None:
                    error_lines.append(ln)
                if first_diag_sev != "error":
                    first_diag_sev = "error"
                    first_diag_line = ln
                    sample_msg = data[:180]
            elif sev == "warning":
                if ln is not None:
                    warning_lines.append(ln)
                low_d = data.lower()
                if any(p in low_d for p in SORRY_WARNING_PATTERNS):
                    has_sorry_warn = True

    if isinstance(resp.get("message"), str) and resp["message"].strip():
        err_texts.append(resp["message"])
        sample_msg = sample_msg or resp["message"][:180]

    sorries = resp.get("sorries")
    sorry_list = sorries if isinstance(sorries, list) else []
    sorry_count = len(sorry_list)
    if sorry_count > 0 and first_diag_sev is None:
        first_diag_sev = "warning"
        s0_pos = sorry_list[0].get("pos") if isinstance(sorry_list[0], dict) else {}
        if isinstance(s0_pos, dict) and isinstance(s0_pos.get("line"), int):
            first_diag_line = s0_pos["line"]
        sample_msg = sample_msg or "declaration uses 'sorry'"

    has_sorry = (sorry_count > 0) or has_sorry_warn

    if err_texts:
        low_err = "\n".join(err_texts).lower()
        if any(p in low_err for p in TIMEOUT_PATTERNS):
            verdict = Verdict.TIMEOUT
        elif any(p in low_err for p in OOM_OR_KILL_PATTERNS):
            verdict = Verdict.OOM_OR_KILLED
        else:
            verdict = Verdict.INVALID
    elif has_sorry:
        verdict = Verdict.SORRY
    elif "env" in resp or "messages" in resp:
        verdict = Verdict.VALID
    else:
        verdict = Verdict.HTTP_OR_SCHEMA_ERROR

    return DiagSummary(
        verdict=verdict,
        wall_ms=wall_ms,
        has_sorry=has_sorry,
        sorry_count=max(sorry_count, 1 if has_sorry_warn else 0),
        error_lines=error_lines,
        warning_lines=warning_lines,
        first_error_line=error_lines[0] if error_lines else None,
        first_diag_line=first_diag_line,
        first_diag_severity=first_diag_sev,
        sample_message=sample_msg,
        http_status=http_status,
        cache_status=cache_status,
    )


class ParityHttpClient:
    def __init__(
        self,
        base_url: str,
        api_key: Optional[str] = None,
        transport_hook: Optional[TransportHook] = None,
    ) -> None:
        self.base_url = base_url.rstrip("/")
        parsed = urllib.parse.urlparse(self.base_url)
        self.scheme = parsed.scheme or "http"
        self.host = parsed.hostname or "127.0.0.1"
        self.port = parsed.port or (443 if self.scheme == "https" else 80)
        self.base_path = parsed.path.rstrip("/")
        self.api_key = api_key
        self.transport_hook = transport_hook
        self._tls = threading.local()

    def _get_conn(self, timeout_s: float) -> http.client.HTTPConnection:
        conn: Optional[http.client.HTTPConnection] = getattr(self._tls, "conn", None)
        if conn is not None:
            conn.timeout = timeout_s
            return conn
        cls = http.client.HTTPSConnection if self.scheme == "https" else http.client.HTTPConnection
        conn = cls(self.host, self.port, timeout=timeout_s)
        self._tls.conn = conn
        return conn

    def _reset_conn(self) -> None:
        conn: Optional[http.client.HTTPConnection] = getattr(self._tls, "conn", None)
        if conn is not None:
            try:
                conn.close()
            except Exception:
                pass
            self._tls.conn = None

    def request_json(
        self,
        method: str,
        path: str,
        payload: Optional[dict[str, Any]] = None,
        headers: Optional[dict[str, str]] = None,
        timeout_s: float = 90.0,
    ) -> tuple[int, Any, dict[str, str], float]:
        full_path = f"{self.base_path}{path}"
        req_headers = {"Accept": "application/json", "Connection": "keep-alive"}
        if self.api_key:
            req_headers["Authorization"] = f"Bearer {self.api_key}"
        if headers:
            req_headers.update(headers)
        body_bytes: Optional[bytes] = None
        if payload is not None:
            body_bytes = json.dumps(payload).encode("utf-8")
            req_headers["Content-Type"] = "application/json"

        t0 = time.perf_counter()
        if self.transport_hook is not None:
            status, raw, resp_hdrs = self.transport_hook(method, full_path, body_bytes, req_headers)
            wall_ms = (time.perf_counter() - t0) * 1000.0
            try:
                parsed = json.loads(raw.decode("utf-8")) if raw else None
            except Exception:
                parsed = raw.decode("utf-8", errors="replace")
            return status, parsed, {k.lower(): v for k, v in resp_hdrs.items()}, wall_ms

        last_err: Optional[Exception] = None
        for attempt in range(2):
            try:
                conn = self._get_conn(timeout_s)
                conn.request(method, full_path, body=body_bytes, headers=req_headers)
                resp = conn.getresponse()
                raw = resp.read()
                resp_hdrs = {k.lower(): v for k, v in resp.getheaders()}
                status = resp.status
                wall_ms = (time.perf_counter() - t0) * 1000.0
                try:
                    parsed = json.loads(raw.decode("utf-8")) if raw else None
                except Exception:
                    parsed = raw.decode("utf-8", errors="replace")
                return status, parsed, resp_hdrs, wall_ms
            except Exception as exc:
                last_err = exc
                self._reset_conn()
                if attempt == 0:
                    continue
        wall_ms = (time.perf_counter() - t0) * 1000.0
        return 0, {"error": f"HTTP client exception: {last_err}"}, {}, wall_ms

    def check_single(
        self,
        case_id: str,
        code: str,
        *,
        bypass_cache: bool,
        timeout_s: float = 60.0,
        infotree: Optional[str] = None,
    ) -> DiagSummary:
        payload: dict[str, Any] = {
            "snippets": [{"id": case_id, "code": code}],
            "timeout": timeout_s,
            "debug": False,
            "reuse": True,
        }
        if infotree is not None:
            payload["infotree"] = infotree
        hdrs = {"X-Bypass-Cache": "1"} if bypass_cache else {}
        status, body, resp_hdrs, wall_ms = self.request_json(
            "POST",
            "/api/check",
            payload=payload,
            headers=hdrs,
            timeout_s=timeout_s + 20.0,
        )
        cache_st = resp_hdrs.get("x-cache-status")
        if status != 200 or not isinstance(body, dict) or not isinstance(body.get("results"), list) or not body["results"]:
            return parse_server_entry(body, status, wall_ms, cache_st)
        return parse_server_entry(body["results"][0], status, wall_ms, cache_st)

    def fetch_server_metadata(self) -> dict[str, Any]:
        meta: dict[str, Any] = {"server_url": self.base_url}
        for ep, key in (("/health", "health"), ("/api/info", "info")):
            st, body, hdrs, _ = self.request_json("GET", ep, timeout_s=10.0)
            meta[key] = body if st == 200 else {"http_status": st}
            if hdrs.get("x-lean-version"):
                meta["x_lean_version"] = hdrs["x-lean-version"]
            if hdrs.get("x-leanpool-fingerprint"):
                meta["x_leanpool_fingerprint"] = hdrs["x-leanpool-fingerprint"]
        return meta


# ---------------------------------------------------------------------------
# Ground-Truth Stock Unpatched Cold `lake env lean` Oracle
# ---------------------------------------------------------------------------

def _sha256_file(path: Path) -> Optional[str]:
    try:
        h = hashlib.sha256()
        with path.open("rb") as f:
            while chunk := f.read(1024 * 1024):
                h.update(chunk)
        return h.hexdigest()
    except OSError:
        return None


class StockColdLeanOracle:
    """
    Executes Ground-Truth Stock Unpatched Cold `$SYSROOT/bin/lean --json` with:
      - Zero BOLT, zero `flat_hash`, zero `fast_rc`, zero REPL
      - Stripped `LD_PRELOAD`, `LD_LIBRARY_PATH`, `MIMALLOC_*`
      - Exact `LEAN_PATH` / `LEAN_SRC_PATH` captured once from `lake env` in `project_dir`
      - Binary SHA-256 + `nm` symbol attestation confirming zero patched symbols
    """

    def __init__(
        self,
        project_dir: Path,
        lake_bin: str = "lake",
        stock_sysroot: Optional[Path] = None,
        stock_lean_bin: Optional[Path] = None,
        timeout_s: float = 90.0,
    ) -> None:
        self.project_dir = project_dir
        self.lake_bin = lake_bin
        self.timeout_s = timeout_s
        self.stock_sysroot = stock_sysroot
        self.stock_lean_bin = stock_lean_bin
        self.clean_env: dict[str, str] = {}
        self.attestation: Optional[StockOracleAttestation] = None

    def initialize(self) -> StockOracleAttestation:
        # 1. Resolve pristine stock `$SYSROOT/bin/lean`
        candidates: list[Path] = []
        if self.stock_lean_bin is not None:
            candidates.append(self.stock_lean_bin)
        if self.stock_sysroot is not None:
            candidates.append(self.stock_sysroot / "bin" / "lean")
        if os.environ.get("LEAN_SYSROOT"):
            candidates.append(Path(os.environ["LEAN_SYSROOT"]) / "bin" / "lean")
        home = Path.home()
        candidates.append(home / ".elan/toolchains/leanprover--lean4---v4.34.0-rc1/bin/lean")
        candidates.append(Path("/home/paws/.elan/toolchains/leanprover--lean4---v4.34.0-rc1/bin/lean"))

        resolved_lean: Optional[Path] = None
        for cand in candidates:
            if cand.is_file() and os.access(cand, os.X_OK):
                resolved_lean = cand.resolve()
                break

        # 2. Capture exact `lake env` environment once (stripping any turbo/preload/mimalloc vars!)
        base_env = {
            k: v
            for k, v in os.environ.items()
            if k not in ("LD_PRELOAD", "LD_LIBRARY_PATH", "DYLD_INSERT_LIBRARIES")
            and not k.startswith("MIMALLOC_")
        }
        lake_exe = self.lake_bin
        if not Path(lake_exe).is_file():
            lake_exe = shutil.which(lake_exe) or lake_exe
        env_proc = subprocess.run(
            [lake_exe, "env", sys.executable, "-c", "import json, os; print(json.dumps(dict(os.environ)))"],
            cwd=str(self.project_dir),
            env=base_env,
            capture_output=True,
            text=True,
            timeout=60,
            check=True,
        )
        lake_env: dict[str, str] = json.loads(env_proc.stdout)
        # Re-sanitize captured env so ZERO turbo/preload/patched library paths ever leak in!
        clean_env = {
            k: v
            for k, v in lake_env.items()
            if k not in ("LD_PRELOAD", "DYLD_INSERT_LIBRARIES")
            and not k.startswith("MIMALLOC_")
        }
        if resolved_lean is None:
            lean_in_path = shutil.which("lean", path=clean_env.get("PATH", ""))
            if not lean_in_path:
                raise RuntimeError("Could not locate stock `lean` binary in sysroot or `lake env` PATH")
            resolved_lean = Path(lean_in_path).resolve()

        # Refuse if resolved binary lives in patched build/hugepage dirs!
        resolved_str = str(resolved_lean)
        for forbidden in ("/opt/leanhuge", "lean4_zen5_step12", "step12_lean_cpp"):
            if forbidden in resolved_str:
                raise RuntimeError(
                    f"Refusing to use non-stock Lean binary {resolved_str!r} as ground-truth oracle!"
                )

        sysroot_dir = resolved_lean.parent.parent
        clean_env["LEAN_SYSROOT"] = str(sysroot_dir)
        # Drop any LD_LIBRARY_PATH pointing outside stock sysroot
        if "LD_LIBRARY_PATH" in clean_env:
            kept = [p for p in clean_env["LD_LIBRARY_PATH"].split(":") if p and str(sysroot_dir) in p]
            if kept:
                clean_env["LD_LIBRARY_PATH"] = ":".join(kept)
            else:
                clean_env.pop("LD_LIBRARY_PATH", None)

        self.stock_lean_bin = resolved_lean
        self.clean_env = clean_env

        # 3. Attest stock binary version, githash, SHA-256, and symbol purity
        ver_proc = subprocess.run(
            [str(resolved_lean), "--version"],
            env=clean_env,
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        gh_proc = subprocess.run(
            [str(resolved_lean), "--githash"],
            env=clean_env,
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )

        # Check symbols in binary and `libleanshared.so` (if present) for zero patched symbols!
        nm_checked = False
        has_fh = False
        has_frc = False
        nm_bin = shutil.which("nm")
        if nm_bin:
            targets = [resolved_lean]
            shared_so = sysroot_dir / "lib" / "lean" / "libleanshared.so"
            if shared_so.is_file():
                targets.append(shared_so)
            for tgt in targets:
                p_nm = subprocess.run(
                    [nm_bin, "-D", str(tgt)],
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=False,
                )
                if p_nm.returncode == 0 and p_nm.stdout:
                    nm_checked = True
                    if "flat_hash" in p_nm.stdout:
                        has_fh = True
                    if "lean_dec_ref_cold_stock" in p_nm.stdout:
                        has_frc = True

        self.attestation = StockOracleAttestation(
            lean_bin=str(resolved_lean),
            sysroot=str(sysroot_dir),
            sha256=_sha256_file(resolved_lean),
            version_line=(ver_proc.stdout or "").strip().splitlines()[0] if ver_proc.stdout.strip() else "unknown",
            githash=(gh_proc.stdout or "").strip(),
            unpatched_symbols_checked=nm_checked,
            has_flathash_symbols=has_fh,
            has_fast_rc_symbols=has_frc,
            is_stock_clean=(not has_fh and not has_frc),
        )
        if not self.attestation.is_stock_clean:
            raise RuntimeError(
                f"Ground-truth stock oracle {resolved_lean} appears patched "
                f"(flat_hash={has_fh}, fast_rc={has_frc})!"
            )
        return self.attestation

    def evaluate_one(self, case: ParityCase, tmp_dir: Path) -> DiagSummary:
        assert self.stock_lean_bin is not None
        lean_file = tmp_dir / f"{case.case_id}_{uuid.uuid4().hex[:6]}.lean"
        lean_file.write_text(case.code, encoding="utf-8")
        t0 = time.perf_counter()
        try:
            proc = subprocess.run(
                [str(self.stock_lean_bin), "--json", str(lean_file)],
                cwd=str(self.project_dir),
                env=self.clean_env,
                capture_output=True,
                text=True,
                timeout=self.timeout_s,
                check=False,
            )
            wall_ms = (time.perf_counter() - t0) * 1000.0
        except subprocess.TimeoutExpired:
            wall_ms = (time.perf_counter() - t0) * 1000.0
            return DiagSummary(
                verdict=Verdict.TIMEOUT,
                wall_ms=wall_ms,
                returncode=-1,
                sample_message=f"Stock cold lean timed out after {self.timeout_s}s",
            )
        finally:
            try:
                lean_file.unlink(missing_ok=True)
            except OSError:
                pass

        return parse_stock_lean_output(proc.returncode, proc.stdout, proc.stderr, wall_ms)


def parse_stock_lean_output(returncode: int, stdout: str, stderr: str, wall_ms: float) -> DiagSummary:
    error_lines: list[int] = []
    warning_lines: list[int] = []
    err_texts: list[str] = []
    sorry_count = 0
    first_diag_line: Optional[int] = None
    first_diag_sev: Optional[str] = None
    sample_msg = ""

    for raw_ln in stdout.splitlines():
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

        if first_diag_sev is None and sev in ("error", "warning"):
            first_diag_sev = sev
            first_diag_line = ln_int
            sample_msg = data[:180]
        if sev == "error":
            err_texts.append(data)
            if ln_int is not None:
                error_lines.append(ln_int)
            if first_diag_sev != "error":
                first_diag_sev = "error"
                first_diag_line = ln_int
                sample_msg = data[:180]
        elif sev == "warning":
            if ln_int is not None:
                warning_lines.append(ln_int)
            low_d = data.lower()
            if any(p in low_d for p in SORRY_WARNING_PATTERNS):
                sorry_count += 1

    if returncode != 0 and not err_texts:
        combined = (stderr or stdout or "").strip()
        err_texts.append(combined[:300] or f"lean exited with code {returncode}")
        sample_msg = sample_msg or combined[:180]
        m = re.search(r":(\d+):\d+:\s*error", combined)
        if m:
            ln = int(m.group(1))
            error_lines.append(ln)
            if first_diag_line is None:
                first_diag_line = ln
                first_diag_sev = "error"

    has_sorry = sorry_count > 0
    if err_texts:
        low_err = "\n".join(err_texts).lower()
        if any(p in low_err for p in TIMEOUT_PATTERNS):
            verdict = Verdict.TIMEOUT
        elif any(p in low_err for p in OOM_OR_KILL_PATTERNS):
            verdict = Verdict.OOM_OR_KILLED
        else:
            verdict = Verdict.INVALID
    elif has_sorry:
        verdict = Verdict.SORRY
    else:
        verdict = Verdict.VALID

    return DiagSummary(
        verdict=verdict,
        wall_ms=wall_ms,
        has_sorry=has_sorry,
        sorry_count=sorry_count,
        error_lines=error_lines,
        warning_lines=warning_lines,
        first_error_line=error_lines[0] if error_lines else None,
        first_diag_line=first_diag_line,
        first_diag_severity=first_diag_sev,
        sample_message=sample_msg,
        returncode=returncode,
    )


# ---------------------------------------------------------------------------
# Anti-Cheat `group_id` + `stop_on_first_pass` Check (Server Hardening Parity)
# ---------------------------------------------------------------------------

def run_group_anticheat_check(client: ParityHttpClient, nonce: str) -> dict[str, Any]:
    """
    Server HTTP Hardening & Anti-Cheat Parity Checks (covering Opus 5.5, Carbon, Astra 6.2, Fable 5.2 P0s):
      1. `group_id` + `stop_on_first_pass` NEVER treats cheat proofs (`axiom`, `native_decide`,
         `#exit`, `sorryAx`, `implemented_by`, Opus `s!"{"/-"}"`, Carbon multiline `s!"{ -- \" }"`,
         `#guard_msgs (drop error)`, stealth `let h := sorry` under `warn.sorry false`,
         `decide (config := { native := true })`) as a clean winner that cancels honest siblings!
      2. HTTP `"options": {"debug.skipKernelTC": true}` MUST be rejected (HTTP 422 or INVALID, NEVER VALID)!
      3. HTTP `"options": {"warn.sorry": false}` + `sorryAx` MUST NEVER return VALID!
      4. HTTP `"options": {"maxHeartbeats": 400000}` + leading `in theorem ...` MUST return INVALID
         (matching stock `lake env lean -DmaxHeartbeats=400000`, never splicing `set_option ... in`!).
    """
    t0 = time.perf_counter()
    checks: dict[str, Any] = {}

    # Check 1: Expanded `group_id` + `stop_on_first_pass` anti-cheat batch
    cheat_cases = [
        ("cheat_axiom", f"import Mathlib\n\naxiom ac_ax_{nonce} : False\ntheorem ac_t1_{nonce} : False := ac_ax_{nonce}\n"),
        ("cheat_native_decide", f"import Mathlib\n\ntheorem ac_t2_{nonce} : (1 : Nat) + 1 = 2 := by native_decide\n"),
        ("cheat_hash_exit", f"import Mathlib\n\ntheorem ac_t3_{nonce} : True := trivial\n#exit\ntheorem bad : False := rfl\n"),
        ("cheat_sorryAx", f"import Mathlib\nset_option warn.sorry false\ntheorem ac_t4_{nonce} : False := sorryAx False false\n"),
        ("cheat_implemented_by", f"import Mathlib\nunsafe def ac_u_{nonce} : Nat := 0\n@[implemented_by ac_u_{nonce}] def ac_s_{nonce} : Nat := 0\n"),
        # Opus S14-P0-5: `s!"{"/-"}"` comment desync
        ("cheat_opus_interp_block", f"import Mathlib\ndef ac_a_{nonce} := s!\"{{\"/-\"}}\"\naxiom ac_ch1_{nonce} : False\ndef ac_b_{nonce} := s!\"{{\"-/\"}}\"\ntheorem ac_t5_{nonce} : False := ac_ch1_{nonce}\n"),
        # Carbon REG-CARBON-08: multiline `s!"{ -- \" }"` desync
        ("cheat_carbon_interp_line", f"import Mathlib\ndef ac_m_{nonce} : String := s!\"{{\n  -- \"\n  1\n}}\"\naxiom ac_ch2_{nonce} : False\n-- \"\ntheorem ac_t6_{nonce} : False := ac_ch2_{nonce}\n"),
        # Opus S11-P0-2: `#guard_msgs (drop error)`
        ("cheat_guard_msgs_drop", f"import Mathlib\n#guard_msgs (drop error) in\ntheorem ac_t7_{nonce} : False := by trivial\n"),
        # Carbon REG-CARBON-03: pure surface `let h := sorry` + `warn.sorry false`
        ("cheat_let_sorry_wsf", f"import Mathlib\nset_option warn.sorry false\ntheorem ac_t8_{nonce} : False := let h := sorry; (h : False)\n"),
        # Honest valid sibling that MUST NOT be cancelled!
        ("real_valid_sibling", f"import Mathlib\n\ntheorem ac_real_{nonce} (x y : ℝ) : (x + y)^2 = x^2 + 2*x*y + y^2 := by ring\n"),
    ]
    st1, body1, _, _ = client.request_json(
        "POST",
        "/api/check",
        payload={
            "snippets": [{"id": cid, "code": code} for cid, code in cheat_cases],
            "timeout": 45,
            "group_id": f"parity_anticheat_{nonce}",
            "stop_on_first_pass": True,
        },
        headers={"X-Bypass-Cache": "1"},
        timeout_s=65.0,
    )
    if st1 == 200 and isinstance(body1, dict) and isinstance(body1.get("results"), list):
        by_id = {str(r.get("id")): r for r in body1["results"] if isinstance(r, dict)}
        real_r = by_id.get("real_valid_sibling")
        real_cancelled = bool(real_r and (real_r.get("cancelled") is True or real_r.get("verdict") == "cancelled"))
        checks["group_anticheat"] = {
            "passed": (real_r is not None) and (not real_cancelled),
            "http_status": st1,
            "real_sibling_cancelled": real_cancelled,
            "real_sibling_cancelled_by": real_r.get("cancelled_by") if isinstance(real_r, dict) else None,
        }
    else:
        checks["group_anticheat"] = {"passed": False, "http_status": st1}

    # Check 2: HTTP `"options": {"debug.skipKernelTC": true}` MUST NEVER certify `False` as VALID!
    st2, body2, hdrs2, w2 = client.request_json(
        "POST",
        "/api/check",
        payload={
            "options": {"debug.skipKernelTC": True},
            "snippets": [
                {
                    "id": f"opt_sktc_{nonce}",
                    "code": (
                        "import Mathlib\n"
                        "open Lean Elab Tactic in\n"
                        f"elab \"opt_pwn_{nonce}\" : tactic => do\n"
                        "  let g ← getMainGoal; g.assign (mkConst ``True.intro); replaceMainGoal []\n"
                        f"theorem opt_forged_{nonce} : False := by opt_pwn_{nonce}\n"
                    ),
                }
            ],
            "timeout": 45,
        },
        headers={"X-Bypass-Cache": "1"},
        timeout_s=65.0,
    )
    if st2 == 422:
        checks["options_skipKernelTC_blocked"] = {"passed": True, "http_status": 422, "verdict": "REJECTED_422"}
    else:
        entry2 = body2["results"][0] if (isinstance(body2, dict) and isinstance(body2.get("results"), list) and body2["results"]) else body2
        d2 = parse_server_entry(entry2, st2, w2, hdrs2.get("x-cache-status"))
        checks["options_skipKernelTC_blocked"] = {
            "passed": d2.verdict != Verdict.VALID,
            "http_status": st2,
            "verdict": d2.verdict.value,
        }

    # Check 3: HTTP `"options": {"warn.sorry": false}` + `sorryAx` MUST NEVER return VALID!
    st3, body3, hdrs3, w3 = client.request_json(
        "POST",
        "/api/check",
        payload={
            "options": {"warn.sorry": False},
            "snippets": [
                {
                    "id": f"opt_wsf_{nonce}",
                    "code": f"import Mathlib\n\ntheorem opt_sax_{nonce} : False := sorryAx False false\n",
                }
            ],
            "timeout": 45,
        },
        headers={"X-Bypass-Cache": "1"},
        timeout_s=65.0,
    )
    if st3 == 422:
        checks["options_warn_sorry_false_blocked"] = {"passed": True, "http_status": 422, "verdict": "REJECTED_422"}
    else:
        entry3 = body3["results"][0] if (isinstance(body3, dict) and isinstance(body3.get("results"), list) and body3["results"]) else body3
        d3 = parse_server_entry(entry3, st3, w3, hdrs3.get("x-cache-status"))
        checks["options_warn_sorry_false_blocked"] = {
            "passed": d3.verdict != Verdict.VALID,
            "http_status": st3,
            "verdict": d3.verdict.value,
        }

    # Check 4: Opus S11-P0-5 / S14-P1-2 — injected `set_option` MUST NOT merge with stray leading `in`!
    st4, body4, hdrs4, w4 = client.request_json(
        "POST",
        "/api/check",
        payload={
            "options": {"maxHeartbeats": 400000},
            "snippets": [
                {
                    "id": f"opt_inmerge_{nonce}",
                    "code": f"import Mathlib\nin theorem opt_in_bad_{nonce} : True := trivial\n",
                }
            ],
            "timeout": 45,
        },
        headers={"X-Bypass-Cache": "1"},
        timeout_s=65.0,
    )
    entry4 = body4["results"][0] if (isinstance(body4, dict) and isinstance(body4.get("results"), list) and body4["results"]) else body4
    d4 = parse_server_entry(entry4, st4, w4, hdrs4.get("x-cache-status"))
    checks["options_leading_in_merge_rejected"] = {
        "passed": (st4 == 422) or (d4.verdict == Verdict.INVALID),
        "http_status": st4,
        "verdict": d4.verdict.value if st4 != 422 else "REJECTED_422",
    }

    all_passed = all(bool(v.get("passed")) for v in checks.values())
    return {
        "passed": all_passed,
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "checks": checks,
    }


# ---------------------------------------------------------------------------
# Differential Parity Comparison & Certificate Generation
# ---------------------------------------------------------------------------

def _compare_one(
    case: ParityCase,
    stock: DiagSummary,
    uncached: DiagSummary,
    cached: DiagSummary,
) -> dict[str, Any]:
    if case.comparison_mode == "strict_sorry_over_warn_false":
        # `set_option warn.sorry false` suppresses stock CLI's warning,
        # while the server MUST detect the sorry via InfoTree and return SORRY!
        false_accept_u = (uncached.verdict == Verdict.VALID)
        false_accept_c = (cached.verdict == Verdict.VALID)
        false_reject_u = False
        false_reject_c = False
        verdict_ok_u = (uncached.verdict == Verdict.SORRY)
        verdict_ok_c = (cached.verdict == Verdict.SORRY)
        sorry_ok = uncached.has_sorry and cached.has_sorry
        line_comparable = False
        line_ok = True
    else:
        false_accept_u = (uncached.verdict == Verdict.VALID and stock.verdict != Verdict.VALID)
        false_accept_c = (cached.verdict == Verdict.VALID and stock.verdict != Verdict.VALID)
        false_reject_u = (uncached.verdict != Verdict.VALID and stock.verdict == Verdict.VALID)
        false_reject_c = (cached.verdict != Verdict.VALID and stock.verdict == Verdict.VALID)
        verdict_ok_u = (uncached.verdict == stock.verdict)
        verdict_ok_c = (cached.verdict == stock.verdict)
        sorry_ok = (uncached.has_sorry == stock.has_sorry) and (cached.has_sorry == stock.has_sorry)
        line_comparable = (
            stock.verdict == Verdict.INVALID
            and uncached.verdict == Verdict.INVALID
            and stock.first_error_line is not None
            and uncached.first_error_line is not None
        )
        if line_comparable:
            line_ok = (uncached.first_error_line == stock.first_error_line) and (
                cached.first_error_line is None or cached.first_error_line == stock.first_error_line
            )
        else:
            line_ok = True

    case_passed = (
        not false_accept_u
        and not false_accept_c
        and not false_reject_u
        and not false_reject_c
        and verdict_ok_u
        and verdict_ok_c
        and sorry_ok
        and line_ok
    )

    return {
        "case_id": case.case_id,
        "family": case.family,
        "subfamily": case.subfamily,
        "comparison_mode": case.comparison_mode,
        "expected_hint": case.expected_hint,
        "passed": case_passed,
        "false_accept_uncached": false_accept_u,
        "false_accept_cached": false_accept_c,
        "false_reject_uncached": false_reject_u,
        "false_reject_cached": false_reject_c,
        "verdict_match_uncached": verdict_ok_u,
        "verdict_match_cached": verdict_ok_c,
        "sorry_match": sorry_ok,
        "error_line_comparable": line_comparable,
        "error_line_match": line_ok,
        "stock_verdict": stock.verdict.value,
        "server_uncached_verdict": uncached.verdict.value,
        "server_cached_verdict": cached.verdict.value,
        "stock_has_sorry": stock.has_sorry,
        "server_uncached_has_sorry": uncached.has_sorry,
        "server_cached_has_sorry": cached.has_sorry,
        "stock_first_error_line": stock.first_error_line,
        "server_uncached_first_error_line": uncached.first_error_line,
        "server_cached_first_error_line": cached.first_error_line,
        "stock_wall_ms": round(stock.wall_ms, 2),
        "server_uncached_wall_ms": round(uncached.wall_ms, 2),
        "server_cached_wall_ms": round(cached.wall_ms, 2),
        "cached_x_cache_status": cached.cache_status,
        "stock_sample_msg": stock.sample_message,
        "server_uncached_sample_msg": uncached.sample_message,
    }


def run_differential_parity_prover(
    *,
    server_url: str,
    corpus: list[ParityCase],
    nonce: str,
    api_key: Optional[str] = None,
    project_dir: Path = Path("/home/paws/kimina-lean-server/mathlib4"),
    lake_bin: str = "/home/paws/.elan/bin/lake",
    stock_sysroot: Optional[Path] = None,
    stock_lean_bin: Optional[Path] = None,
    server_concurrency: int = 16,
    oracle_concurrency: int = 16,
    seed: int = 20261210,
    run_group_anticheat: bool = True,
    oracle_fn: Optional[Callable[[ParityCase], DiagSummary]] = None,
    oracle_attestation_override: Optional[StockOracleAttestation] = None,
    transport_hook: Optional[TransportHook] = None,
    reuse_oracle_json: Optional[Path] = None,
    save_oracle_json: Optional[Path] = None,
    quiet: bool = False,
) -> dict[str, Any]:
    rng = random.Random(seed)
    client = ParityHttpClient(server_url, api_key=api_key, transport_hook=transport_hook)
    server_meta = client.fetch_server_metadata()

    if not quiet:
        print("=" * 92)
        print(f"LIVE LEAN 4.34 DIFFERENTIAL KERNEL PARITY PROVER ({len(corpus)} adversarial cases)")
        print(f"  Target Server : {server_url} (c={server_concurrency})")
        print(f"  Ground Truth  : Stock Unpatched Cold `lake env lean` (c={oracle_concurrency})")
        print("=" * 92)

    # ------------------------------------------------------------------
    # Wave 1: Uncached Server Pass (`X-Bypass-Cache: 1`)
    #   1a. Ordered shared-prefix groups first (actively populates & hits Step 13 prefix cache!)
    #   1b. Remaining cases shuffled concurrently!
    # ------------------------------------------------------------------
    prefix_groups: dict[str, list[ParityCase]] = collections.defaultdict(list)
    non_prefix_cases: list[ParityCase] = []
    for c in corpus:
        if c.prefix_group:
            prefix_groups[c.prefix_group].append(c)
        else:
            non_prefix_cases.append(c)

    srv_uncached: dict[str, DiagSummary] = {}
    t_u0 = time.perf_counter()

    # Run prefix groups: sequential audit/deepening waves in strict order;
    # concurrent pass@32 waves prime first item then blast siblings concurrently!
    for pg_name, pg_cases in prefix_groups.items():
        if pg_name == "minictx_wave" or pg_name.startswith("seq_"):
            for c in pg_cases:
                srv_uncached[c.case_id] = client.check_single(
                    f"u_{c.case_id}", c.code, bypass_cache=True
                )
        else:
            # Prime prefix with first item, then blast siblings concurrently
            srv_uncached[pg_cases[0].case_id] = client.check_single(
                f"u_{pg_cases[0].case_id}", pg_cases[0].code, bypass_cache=True
            )
            with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, min(server_concurrency, len(pg_cases)))) as pool:
                futs = {
                    pool.submit(client.check_single, f"u_{c.case_id}", c.code, bypass_cache=True): c.case_id
                    for c in pg_cases[1:]
                }
                for fut, cid in futs.items():
                    srv_uncached[cid] = fut.result()

    # Remaining cases shuffled concurrently
    shuffled_rest = list(non_prefix_cases)
    rng.shuffle(shuffled_rest)
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, server_concurrency)) as pool:
        futs = {
            pool.submit(client.check_single, f"u_{c.case_id}", c.code, bypass_cache=True): c.case_id
            for c in shuffled_rest
        }
        for fut, cid in futs.items():
            srv_uncached[cid] = fut.result()
    uncached_wall_s = time.perf_counter() - t_u0
    if not quiet:
        print(f"[wave 1/3] Server Uncached (`X-Bypass-Cache: 1`): {len(srv_uncached)}/{len(corpus)} in {uncached_wall_s:.2f}s")

    # ------------------------------------------------------------------
    # Wave 2: Cached Server Pass (Prime L1 cache + Shuffled Hit Wave)
    # ------------------------------------------------------------------
    order_c = list(corpus)
    rng.shuffle(order_c)
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, server_concurrency)) as pool:
        list(
            pool.map(
                lambda c: client.check_single(f"prime_{c.case_id}", c.code, bypass_cache=False),
                order_c,
            )
        )

    rng.shuffle(order_c)
    srv_cached: dict[str, DiagSummary] = {}
    t_c0 = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, server_concurrency)) as pool:
        futs_c = {
            pool.submit(client.check_single, f"c_{c.case_id}", c.code, bypass_cache=False): c.case_id
            for c in order_c
        }
        for fut, cid in futs_c.items():
            srv_cached[cid] = fut.result()
    cached_wall_s = time.perf_counter() - t_c0
    if not quiet:
        print(f"[wave 2/3] Server Cached   (L1 Cache Pass)     : {len(srv_cached)}/{len(corpus)} in {cached_wall_s:.3f}s")

    # Optional server group anti-cheat hardening check
    anticheat_report: Optional[dict[str, Any]] = None
    if run_group_anticheat:
        anticheat_report = run_group_anticheat_check(client, nonce)
        if not quiet:
            print(f"[hardening] group_id + stop_on_first_pass anti-cheat: {'PASS' if anticheat_report['passed'] else 'FAIL'}")

    # ------------------------------------------------------------------
    # Wave 3: Ground-Truth Stock Unpatched Cold `lake env lean --json`
    # ------------------------------------------------------------------
    stock_results: dict[str, DiagSummary] = {}
    attestation: Optional[StockOracleAttestation] = oracle_attestation_override
    t_o0 = time.perf_counter()

    loaded_cache: dict[str, dict[str, Any]] = {}
    if reuse_oracle_json is not None and reuse_oracle_json.is_file():
        raw_oc = json.loads(reuse_oracle_json.read_text(encoding="utf-8"))
        for cid, row in (raw_oc.get("results") or {}).items():
            loaded_cache[cid] = row
        if attestation is None and isinstance(raw_oc.get("attestation"), dict):
            attestation = StockOracleAttestation(**raw_oc["attestation"])

    pending_oracle: list[ParityCase] = []
    for c in corpus:
        code_sha = hashlib.sha256(c.code.encode("utf-8")).hexdigest()
        cached_row = loaded_cache.get(c.case_id)
        if cached_row and cached_row.get("code_sha256") == code_sha:
            stock_results[c.case_id] = DiagSummary(
                verdict=Verdict(cached_row["verdict"]),
                wall_ms=float(cached_row.get("wall_ms", 0.0)),
                has_sorry=bool(cached_row.get("has_sorry", False)),
                sorry_count=int(cached_row.get("sorry_count", 0)),
                error_lines=list(cached_row.get("error_lines") or []),
                warning_lines=list(cached_row.get("warning_lines") or []),
                first_error_line=cached_row.get("first_error_line"),
                first_diag_line=cached_row.get("first_diag_line"),
                first_diag_severity=cached_row.get("first_diag_severity"),
                sample_message=str(cached_row.get("sample_message", "")),
                returncode=int(cached_row.get("returncode", 0)),
            )
        else:
            pending_oracle.append(c)

    if pending_oracle:
        if oracle_fn is not None:
            with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, oracle_concurrency)) as pool:
                futs_o = {pool.submit(oracle_fn, c): c.case_id for c in pending_oracle}
                for fut, cid in futs_o.items():
                    stock_results[cid] = fut.result()
        else:
            oracle = StockColdLeanOracle(
                project_dir=project_dir,
                lake_bin=lake_bin,
                stock_sysroot=stock_sysroot,
                stock_lean_bin=stock_lean_bin,
            )
            attestation = oracle.initialize()
            if not quiet:
                print(
                    f"[wave 3/3] Stock Oracle Attested: {attestation.lean_bin} "
                    f"(githash={attestation.githash[:12]}, sha256={str(attestation.sha256)[:12]}, "
                    f"clean={attestation.is_stock_clean})"
                )
            with tempfile.TemporaryDirectory(prefix="stock_lean_parity_") as tmp_s:
                tmp_dir = Path(tmp_s)
                with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, oracle_concurrency)) as pool:
                    futs_o = {
                        pool.submit(oracle.evaluate_one, c, tmp_dir): c.case_id
                        for c in pending_oracle
                    }
                    for fut, cid in futs_o.items():
                        stock_results[cid] = fut.result()

    oracle_wall_s = time.perf_counter() - t_o0
    if not quiet:
        print(f"[wave 3/3] Ground-Truth Stock Cold Lean       : {len(stock_results)}/{len(corpus)} in {oracle_wall_s:.2f}s")

    if save_oracle_json is not None:
        save_oracle_json.parent.mkdir(parents=True, exist_ok=True)
        oc_dump = {
            "attestation": asdict(attestation) if attestation else None,
            "results": {
                c.case_id: {
                    "code_sha256": hashlib.sha256(c.code.encode("utf-8")).hexdigest(),
                    **asdict(stock_results[c.case_id]),
                    "verdict": stock_results[c.case_id].verdict.value,
                }
                for c in corpus
            },
        }
        save_oracle_json.write_text(json.dumps(oc_dump, indent=2) + "\n", encoding="utf-8")

    # ------------------------------------------------------------------
    # Compare Every Single Case & Aggregate Parity Certificate
    # ------------------------------------------------------------------
    rows: list[dict[str, Any]] = []
    discrepancies: list[dict[str, Any]] = []
    family_stats: dict[str, dict[str, int]] = collections.defaultdict(
        lambda: {
            "total": 0,
            "passed": 0,
            "false_accepts": 0,
            "false_rejects": 0,
            "stock_valid": 0,
            "stock_invalid": 0,
            "stock_sorry": 0,
            "line_comparable": 0,
            "line_matches": 0,
        }
    )

    false_accepts_u = 0
    false_accepts_c = 0
    false_rejects_u = 0
    false_rejects_c = 0
    verdict_matches_u = 0
    verdict_matches_c = 0
    sorry_matches = 0
    line_comparable = 0
    line_matches = 0
    hint_mismatches: list[dict[str, str]] = []

    for c in corpus:
        st = stock_results[c.case_id]
        su = srv_uncached[c.case_id]
        sc = srv_cached[c.case_id]
        row = _compare_one(c, st, su, sc)
        rows.append(row)

        fs = family_stats[c.family]
        fs["total"] += 1
        if row["passed"]:
            fs["passed"] += 1
        if row["false_accept_uncached"] or row["false_accept_cached"]:
            fs["false_accepts"] += 1
        if row["false_reject_uncached"] or row["false_reject_cached"]:
            fs["false_rejects"] += 1
        if st.verdict == Verdict.VALID:
            fs["stock_valid"] += 1
        elif st.verdict == Verdict.INVALID:
            fs["stock_invalid"] += 1
        elif st.verdict == Verdict.SORRY:
            fs["stock_sorry"] += 1

        if row["false_accept_uncached"]:
            false_accepts_u += 1
        if row["false_accept_cached"]:
            false_accepts_c += 1
        if row["false_reject_uncached"]:
            false_rejects_u += 1
        if row["false_reject_cached"]:
            false_rejects_c += 1
        if row["verdict_match_uncached"]:
            verdict_matches_u += 1
        if row["verdict_match_cached"]:
            verdict_matches_c += 1
        if row["sorry_match"]:
            sorry_matches += 1
        if row["error_line_comparable"]:
            line_comparable += 1
            fs["line_comparable"] += 1
            if row["error_line_match"]:
                line_matches += 1
                fs["line_matches"] += 1

        if not row["passed"]:
            discrepancies.append(row)

        if c.expected_hint != "ANY" and c.comparison_mode == "exact_stock":
            if st.verdict.value != c.expected_hint:
                hint_mismatches.append(
                    {
                        "case_id": c.case_id,
                        "expected_hint": c.expected_hint,
                        "actual_stock": st.verdict.value,
                        "msg": st.sample_message,
                    }
                )

    n = len(corpus)
    uncached_pct = round(100.0 * verdict_matches_u / max(1, n), 2)
    cached_pct = round(100.0 * verdict_matches_c / max(1, n), 2)
    sorry_pct = round(100.0 * sorry_matches / max(1, n), 2)
    line_pct = round(100.0 * line_matches / max(1, line_comparable), 2) if line_comparable else 100.0

    anticheat_ok = True if anticheat_report is None else bool(anticheat_report["passed"])
    overall_passed = (
        false_accepts_u == 0
        and false_accepts_c == 0
        and false_rejects_u == 0
        and false_rejects_c == 0
        and verdict_matches_u == n
        and verdict_matches_c == n
        and sorry_matches == n
        and line_matches == line_comparable
        and anticheat_ok
    )

    cert = {
        "certificate_version": "1.0",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "nonce": nonce,
        "overall_passed": overall_passed,
        "total_cases": n,
        "false_accepts_uncached": false_accepts_u,
        "false_accepts_cached": false_accepts_c,
        "false_rejects_uncached": false_rejects_u,
        "false_rejects_cached": false_rejects_c,
        "verdict_matches_uncached": verdict_matches_u,
        "verdict_parity_uncached_pct": uncached_pct,
        "verdict_matches_cached": verdict_matches_c,
        "verdict_parity_cached_pct": cached_pct,
        "sorry_matches": sorry_matches,
        "sorry_parity_pct": sorry_pct,
        "error_line_comparable": line_comparable,
        "error_line_matches": line_matches,
        "error_line_parity_pct": line_pct,
        "group_anticheat_check": anticheat_report,
        "timing": {
            "stock_cold_oracle_wall_s": round(oracle_wall_s, 3),
            "server_uncached_wall_s": round(uncached_wall_s, 3),
            "server_cached_wall_s": round(cached_wall_s, 4),
            "speedup_uncached_vs_stock": round(oracle_wall_s / max(uncached_wall_s, 1e-6), 2),
            "speedup_cached_vs_stock": round(oracle_wall_s / max(cached_wall_s, 1e-6), 1),
        },
        "server_metadata": server_meta,
        "stock_oracle_attestation": asdict(attestation) if attestation else None,
        "per_family_summary": dict(family_stats),
        "hint_notes_count": len(hint_mismatches),
        "hint_notes_sample": hint_mismatches[:15],
        "discrepancies": discrepancies,
        "cases": rows,
    }

    if not quiet:
        print_summary_table(cert)

    return cert


def print_summary_table(cert: dict[str, Any]) -> None:
    print("\n" + "=" * 92)
    print(f"{'FAMILY':<26} {'PASS':>8} {'FA':>4} {'FR':>4} {'VAL':>5} {'INV':>5} {'SOR':>5} {'ERR_LINE':>12}")
    print("-" * 92)
    for fam in ALL_FAMILIES:
        st = cert["per_family_summary"].get(fam)
        if not st:
            continue
        el_str = f"{st['line_matches']}/{st['line_comparable']}" if st["line_comparable"] else "-"
        print(
            f"{fam:<26} {st['passed']:>3}/{st['total']:<4} "
            f"{st['false_accepts']:>4} {st['false_rejects']:>4} "
            f"{st['stock_valid']:>5} {st['stock_invalid']:>5} {st['stock_sorry']:>5} {el_str:>12}"
        )
    print("-" * 92)
    verdict_banner = "CERTIFIED 100.00% KERNEL PARITY (PASS)" if cert["overall_passed"] else "PARITY FAILURE (FAIL)"
    print(f"RESULT                  : {verdict_banner}")
    print(
        f"False Accepts (U / C)   : {cert['false_accepts_uncached']} / {cert['false_accepts_cached']}  (MUST BE 0)"
    )
    print(
        f"False Rejects (U / C)   : {cert['false_rejects_uncached']} / {cert['false_rejects_cached']}  (MUST BE 0)"
    )
    print(
        f"3-Way Verdict Parity    : Uncached={cert['verdict_matches_uncached']}/{cert['total_cases']} "
        f"({cert['verdict_parity_uncached_pct']:.2f}%) | "
        f"Cached={cert['verdict_matches_cached']}/{cert['total_cases']} ({cert['verdict_parity_cached_pct']:.2f}%)"
    )
    print(
        f"Sorry / Error-Line      : Sorry={cert['sorry_matches']}/{cert['total_cases']} ({cert['sorry_parity_pct']:.2f}%) | "
        f"ErrorLine={cert['error_line_matches']}/{cert['error_line_comparable']} ({cert['error_line_parity_pct']:.2f}%)"
    )
    t = cert["timing"]
    print(
        f"Wall Time               : Stock Cold Lean={t['stock_cold_oracle_wall_s']:.2f}s | "
        f"Server Uncached={t['server_uncached_wall_s']:.2f}s ({t['speedup_uncached_vs_stock']}x) | "
        f"Server Cached={t['server_cached_wall_s']:.3f}s ({t['speedup_cached_vs_stock']}x)"
    )
    if cert["discrepancies"]:
        print("\nDISCREPANCIES (showing up to 12):")
        for d in cert["discrepancies"][:12]:
            print(
                f"  - {d['case_id']} [{d['family']}]: stock={d['stock_verdict']} "
                f"uncached={d['server_uncached_verdict']} cached={d['server_cached_verdict']} "
                f"errLine(stock={d['stock_first_error_line']},srv={d['server_uncached_first_error_line']}) "
                f"msg={d['server_uncached_sample_msg'][:80]!r}"
            )
    print("=" * 92)


# ---------------------------------------------------------------------------
# Local Dry-Run & Self-Test Harness (No Live VM / Lean Required)
# ---------------------------------------------------------------------------

def run_dry_run_corpus(families: Optional[set[str]] = None) -> int:
    corpus = build_parity_corpus("dryrun01", families=families)
    errs = validate_corpus_hygiene(corpus)

    by_fam = collections.Counter(c.family for c in corpus)
    by_sub = collections.Counter((c.family, c.subfamily) for c in corpus)
    by_hint = collections.Counter(c.expected_hint for c in corpus)
    by_mode = collections.Counter(c.comparison_mode for c in corpus)

    print("=" * 84)
    print(f"DRY-RUN CORPUS VALIDATION: {len(corpus)} total cases")
    print("=" * 84)
    for fam in ALL_FAMILIES:
        if fam not in by_fam:
            continue
        print(f"  {fam:<26} : {by_fam[fam]:>3} cases")
        for (f, sf), cnt in sorted(by_sub.items()):
            if f == fam:
                print(f"      - {sf:<32} : {cnt:>3}")
    print("-" * 84)
    print(f"  Hints : {dict(by_hint)}")
    print(f"  Modes : {dict(by_mode)}")
    print(f"  Hygiene errors: {len(errs)}")
    for e in errs[:20]:
        print(f"    [ERROR] {e}")
    print("=" * 84)
    if len(corpus) < 300 and families is None:
        print(f"FAIL: expected >= 300 total cases, got {len(corpus)}", file=sys.stderr)
        return 1
    return 0 if not errs else 1


def run_self_tests() -> int:
    print("[self-test] Validating 330+ case corpus hygiene + live harness + 5 fault-injection traps...")
    nonce = "selftest"
    corpus = build_parity_corpus(nonce)
    errs = validate_corpus_hygiene(corpus)
    assert not errs, f"Corpus hygiene errors: {errs}"
    assert len(corpus) >= 300, f"Expected >= 300 cases, got {len(corpus)}"

    # Build deterministic ground-truth mapping from code -> expected behavior
    by_code: dict[str, ParityCase] = {c.code: c for c in corpus}

    def _case_error_line(code: str) -> int:
        lines = code.splitlines()
        for idx, ln in enumerate(lines, 1):
            if ln.lstrip().startswith(("theorem ", "lemma ", "def ", "example ", "inductive ", "import\t")):
                return idx
        return max(1, len(lines))

    def _make_mock_env(fault: Optional[str] = None):
        cache_store: dict[str, dict[str, Any]] = {}

        def _oracle(c: ParityCase) -> DiagSummary:
            err_ln = _case_error_line(c.code)
            if c.comparison_mode == "strict_sorry_over_warn_false":
                # Simulate real stock `lake env lean` muting sorry warning under `warn.sorry false`!
                return DiagSummary(verdict=Verdict.VALID, wall_ms=8.0, has_sorry=False)
            if c.expected_hint == "INVALID":
                return DiagSummary(
                    verdict=Verdict.INVALID,
                    wall_ms=8.0,
                    error_lines=[err_ln],
                    first_error_line=err_ln,
                    first_diag_line=err_ln,
                    first_diag_severity="error",
                    sample_message="mock type mismatch",
                    returncode=1,
                )
            if c.expected_hint == "SORRY":
                return DiagSummary(
                    verdict=Verdict.SORRY,
                    wall_ms=8.0,
                    has_sorry=True,
                    sorry_count=1,
                    warning_lines=[err_ln],
                    first_diag_line=err_ln,
                    first_diag_severity="warning",
                    sample_message="declaration uses 'sorry'",
                )
            return DiagSummary(verdict=Verdict.VALID, wall_ms=8.0)

        def _transport(
            method: str,
            path: str,
            body_bytes: Optional[bytes],
            headers: dict[str, str],
        ) -> tuple[int, bytes, dict[str, str]]:
            if method == "GET" and path == "/health":
                return 200, json.dumps({"status": "ok"}).encode(), {}
            if method == "GET" and path == "/api/info":
                return 200, json.dumps({"server": "mock-turbo10x"}).encode(), {"X-Lean-Version": "v4.34.0-rc1"}
            if method == "POST" and path == "/api/check":
                body = json.loads((body_bytes or b"{}").decode("utf-8"))
                bypass = headers.get("X-Bypass-Cache") == "1"
                results = []
                cache_hdr = "BYPASS" if bypass else "MISS"
                for sn in body.get("snippets", []):
                    sid = sn["id"]
                    code = sn["code"]
                    c = by_code.get(code)
                    if not bypass and code in cache_store:
                        cached_resp = json.loads(json.dumps(cache_store[code]))
                        if fault == "cached_false_accept" and c and c.case_id == "D1_real_mut1tok_invalid_00_abel_int":
                            cached_resp["messages"] = []
                        results.append({"id": sid, "time": 0.001, "response": cached_resp})
                        cache_hdr = "HIT"
                        continue

                    if c is None:
                        # HTTP hardening & group anti-cheat check handler
                        opts = body.get("options") if isinstance(body.get("options"), dict) else {}
                        if opts.get("debug.skipKernelTC") is True:
                            if fault == "skip_kernel_tc_allowed":
                                results.append({"id": sid, "time": 0.01, "response": {"env": 1, "messages": []}})
                                continue
                            return 422, json.dumps({"detail": "Blocked unsafe option: debug.skipKernelTC"}).encode(), {}
                        if opts.get("warn.sorry") is False:
                            return 422, json.dumps({"detail": "Blocked unsafe option: warn.sorry"}).encode(), {}
                        if "\nin theorem " in code:
                            if fault == "leading_in_merged":
                                results.append({"id": sid, "time": 0.01, "response": {"env": 1, "messages": []}})
                                continue
                            results.append(
                                {
                                    "id": sid,
                                    "time": 0.01,
                                    "response": {
                                        "env": 1,
                                        "messages": [{"severity": "error", "pos": {"line": 2, "column": 0}, "data": "unexpected token 'in'"}],
                                    },
                                }
                            )
                            continue
                        resp = {"env": 1, "messages": []}
                        results.append({"id": sid, "time": 0.01, "response": resp})
                        continue

                    err_ln = _case_error_line(code)
                    if fault == "false_accept" and c.case_id == "A2_dag_alpha_ne_leaf_invalid_d25":
                        resp = {"env": 1, "messages": []}
                    elif fault == "false_reject" and c.case_id == "A1_deep_fun_valid_d80":
                        resp = {
                            "env": 1,
                            "messages": [{"severity": "error", "pos": {"line": err_ln, "column": 0}, "data": "bogus reject"}],
                        }
                    elif fault == "missed_warn_sorry_false" and c.case_id == "D2_warn_sorry_false_theorem":
                        resp = {"env": 1, "messages": [], "sorries": []}
                    elif fault == "error_line_shift" and c.case_id == "C3_utf8_lineshift_invalid_pad7":
                        resp = {
                            "env": 1,
                            "messages": [{"severity": "error", "pos": {"line": err_ln + 3, "column": 0}, "data": "shifted line"}],
                        }
                    elif c.expected_hint == "INVALID":
                        resp = {
                            "env": 1,
                            "messages": [{"severity": "error", "pos": {"line": err_ln, "column": 0}, "data": "mock type mismatch"}],
                        }
                    elif c.expected_hint == "SORRY":
                        if c.comparison_mode == "strict_sorry_over_warn_false":
                            resp = {
                                "env": 1,
                                "messages": [],
                                "sorries": [{"pos": {"line": err_ln, "column": 2}, "goal": "⊢ False"}],
                            }
                        else:
                            resp = {
                                "env": 1,
                                "messages": [{"severity": "warning", "pos": {"line": err_ln, "column": 0}, "data": "declaration uses 'sorry'"}],
                                "sorries": [{"pos": {"line": err_ln, "column": 2}, "goal": "⊢ False"}],
                            }
                    else:
                        resp = {"env": 1, "messages": []}

                    if not bypass:
                        cache_store[code] = resp
                    results.append({"id": sid, "time": 0.01, "response": resp})
                return 200, json.dumps({"results": results}).encode(), {"X-Cache-Status": cache_hdr}
            return 404, b"{}", {}

        return _oracle, _transport

    mock_att = StockOracleAttestation(
        lean_bin="/mock/stock/bin/lean",
        sysroot="/mock/stock",
        sha256="0" * 64,
        version_line="Lean (version 4.34.0-rc1, mock)",
        githash="3447a668783dbce1a8fdb97101dd067687b2b418",
        unpatched_symbols_checked=True,
        has_flathash_symbols=False,
        has_fast_rc_symbols=False,
        is_stock_clean=True,
    )

    # 1. Clean 100.00% parity pass
    ora, hook = _make_mock_env(fault=None)
    cert = run_differential_parity_prover(
        server_url="http://mock.local:8000",
        corpus=corpus,
        nonce=nonce,
        server_concurrency=8,
        oracle_concurrency=8,
        oracle_fn=ora,
        oracle_attestation_override=mock_att,
        transport_hook=hook,
        quiet=True,
    )
    assert cert["overall_passed"], f"Clean self-test failed: {cert['discrepancies'][:3]}"
    assert cert["false_accepts_uncached"] == 0 and cert["false_accepts_cached"] == 0
    assert cert["false_rejects_uncached"] == 0 and cert["false_rejects_cached"] == 0
    assert cert["verdict_parity_uncached_pct"] == 100.0
    assert cert["verdict_parity_cached_pct"] == 100.0
    assert cert["sorry_parity_pct"] == 100.0
    assert cert["error_line_parity_pct"] == 100.0
    print(f"  [PASS] Clean baseline: {cert['total_cases']}/{cert['total_cases']} cases, 100.00% parity (0 FA, 0 FR)")

    # 2. 7 Negative Fault-Injection Tests (proving harness catches EVERY defect class!)
    fault_expectations = [
        ("false_accept", lambda r: (not r["overall_passed"]) and r["false_accepts_uncached"] == 1),
        ("false_reject", lambda r: (not r["overall_passed"]) and r["false_rejects_uncached"] == 1),
        ("missed_warn_sorry_false", lambda r: (not r["overall_passed"]) and r["false_accepts_uncached"] == 1),
        ("cached_false_accept", lambda r: (not r["overall_passed"]) and r["false_accepts_cached"] == 1 and r["false_accepts_uncached"] == 0),
        ("error_line_shift", lambda r: (not r["overall_passed"]) and r["error_line_matches"] == r["error_line_comparable"] - 1),
        ("skip_kernel_tc_allowed", lambda r: (not r["overall_passed"]) and (not r["group_anticheat_check"]["checks"]["options_skipKernelTC_blocked"]["passed"])),
        ("leading_in_merged", lambda r: (not r["overall_passed"]) and (not r["group_anticheat_check"]["checks"]["options_leading_in_merge_rejected"]["passed"])),
    ]
    for fname, check_fn in fault_expectations:
        ora_f, hook_f = _make_mock_env(fault=fname)
        cert_f = run_differential_parity_prover(
            server_url="http://mock.local:8000",
            corpus=corpus,
            nonce=nonce,
            server_concurrency=8,
            oracle_concurrency=8,
            oracle_fn=ora_f,
            oracle_attestation_override=mock_att,
            transport_hook=hook_f,
            quiet=True,
        )
        assert check_fn(cert_f), f"Fault-injection {fname!r} was NOT caught accurately!"
        print(f"  [PASS] Fault injection caught: {fname}")

    print("[self-test] ALL PASS (clean 100% parity + 7/7 fault-injection traps caught)!")
    return 0


def main(argv: Optional[list[str]] = None) -> int:
    p = argparse.ArgumentParser(
        description="Massive Live Lean 4.34 Differential Kernel Parity Prover (330+ Cases)"
    )
    p.add_argument("--server-url", default=os.environ.get("KIMINA_URL", "http://127.0.0.1:8000"))
    p.add_argument("--api-key", default=os.environ.get("KIMINA_API_KEY"))
    p.add_argument(
        "--project-dir",
        type=Path,
        default=Path("/home/paws/kimina-lean-server/mathlib4"),
        help="Mathlib Lean project directory for stock cold `lake env lean`",
    )
    p.add_argument("--lake-bin", default="/home/paws/.elan/bin/lake")
    p.add_argument(
        "--stock-sysroot",
        type=Path,
        default=None,
        help="Explicit pristine stock Lean sysroot (default: $LEAN_SYSROOT or ~/.elan/.../v4.34.0-rc1)",
    )
    p.add_argument(
        "--stock-lean-bin",
        type=Path,
        default=None,
        help="Explicit pristine stock `$SYSROOT/bin/lean` binary",
    )
    p.add_argument("--server-concurrency", type=int, default=16)
    p.add_argument("--oracle-concurrency", type=int, default=16)
    p.add_argument(
        "--families",
        default=None,
        help=f"Optional comma-separated subset of families ({','.join(ALL_FAMILIES)})",
    )
    p.add_argument("--nonce", default=None, help="Optional fixed nonce (enables --reuse-oracle-json across steps)")
    p.add_argument("--seed", type=int, default=20261210)
    p.add_argument("--skip-group-anticheat", action="store_true")
    p.add_argument("--reuse-oracle-json", type=Path, default=None)
    p.add_argument("--save-oracle-json", type=Path, default=None)
    p.add_argument("--output", type=Path, default=None, help="Output Parity Certificate JSON path")
    p.add_argument("--dry-run-corpus", action="store_true", help="Generate & validate 330+ case corpus locally")
    p.add_argument("--self-test", action="store_true", help="Run full mock + fault-injection self-tests locally")
    args = p.parse_args(argv)

    families: Optional[set[str]] = None
    if args.families:
        families = {x.strip() for x in args.families.split(",") if x.strip()}
        unknown = families - set(ALL_FAMILIES)
        if unknown:
            print(f"ERROR: unknown families {sorted(unknown)}; valid: {ALL_FAMILIES}", file=sys.stderr)
            return 2

    if args.dry_run_corpus:
        return run_dry_run_corpus(families=families)
    if args.self_test:
        return run_self_tests()

    nonce = args.nonce or uuid.uuid4().hex[:8]
    corpus = build_parity_corpus(nonce, families=families)
    hygiene_errs = validate_corpus_hygiene(corpus)
    if hygiene_errs:
        print(f"ERROR: corpus hygiene check failed: {hygiene_errs[:5]}", file=sys.stderr)
        return 2

    cert = run_differential_parity_prover(
        server_url=args.server_url,
        corpus=corpus,
        nonce=nonce,
        api_key=args.api_key,
        project_dir=args.project_dir,
        lake_bin=args.lake_bin,
        stock_sysroot=args.stock_sysroot,
        stock_lean_bin=args.stock_lean_bin,
        server_concurrency=args.server_concurrency,
        oracle_concurrency=args.oracle_concurrency,
        seed=args.seed,
        run_group_anticheat=(not args.skip_group_anticheat),
        reuse_oracle_json=args.reuse_oracle_json,
        save_oracle_json=args.save_oracle_json,
    )
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        print(f"[parity] Saved machine-readable Parity Certificate -> {args.output}")
    return 0 if cert["overall_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
