"""Unit and live Lean 4.34 end-to-end tests for the warm two-tier RL checker."""

from __future__ import annotations

import os
from pathlib import Path
import sys
import tempfile
from typing import Any
import unittest

import _shims

_shims.bootstrap_paths_and_shims()
import httpx  # noqa: E402

from server.main import create_app  # noqa: E402
from server.rl_workers import RLCheckerService  # noqa: E402
from server.settings import BASE_DIR, Settings  # noqa: E402
from test_server_e2e import MOCK_STEP7_REPL, _MockSpec  # noqa: E402


class TestRLCheckerLiveE2E(unittest.IsolatedAsyncioTestCase):
    def setUp(self) -> None:
        self._tmpdir = tempfile.TemporaryDirectory()
        self.tmp_path = Path(self._tmpdir.name)
        self.count_file = self.tmp_path / "repl_execs.txt"
        self.count_file.write_text("", encoding="utf-8")
        self.mock_repl = self.tmp_path / "mock_repl.py"
        self.mock_repl.write_text(MOCK_STEP7_REPL, encoding="utf-8")
        os.chmod(self.mock_repl, 0o755)
        (self.tmp_path / "lean-toolchain").write_text(
            "leanprover/lean4:v4.34.0-rc1\n", encoding="utf-8"
        )
        os.environ["LEAN_SERVER_PIN_WORKERS"] = "0"
        os.environ["LEAN_SERVER_PIN_ORCHESTRATOR"] = "0"
        os.environ["LEAN_SERVER_STANDBY_COUNT"] = "0"
        os.environ["LEAN_RL_BASE_IMPORTS"] = "Init"
        os.environ["LEAN_RL_TIER1_WORKERS"] = "6"
        os.environ["LEAN_RL_TIER2_WORKERS"] = "2"
        os.environ["LEAN_RL_PREWARM_TIER1"] = "2"
        os.environ["LEAN_RL_PREWARM_TIER2"] = "2"
        os.environ["LEAN_RL_TIER1_MAX_RSS_MB"] = "768"
        os.environ["LEAN_RL_ALLOW_RAW_EXPORT"] = "1"
        os.environ["LEAN_RL_BWRAP"] = "0"

    def tearDown(self) -> None:
        for k in (
            "LEAN_SERVER_STANDBY_COUNT",
            "LEAN_RL_BASE_IMPORTS",
            "LEAN_RL_TIER1_WORKERS",
            "LEAN_RL_TIER2_WORKERS",
            "LEAN_RL_PREWARM_TIER1",
            "LEAN_RL_PREWARM_TIER2",
            "LEAN_RL_TIER1_MAX_RSS_MB",
            "LEAN_RL_ALLOW_RAW_EXPORT",
            "LEAN_RL_BWRAP",
        ):
            os.environ.pop(k, None)
        self._tmpdir.cleanup()

    def _make_app(self) -> Any:
        cfg = Settings(
            host="127.0.0.1",
            port=8010,
            repl_path=self.mock_repl,
            project_dir=self.tmp_path,
            max_repls=2,
            max_repl_uses=-1,
            max_repl_mem=12,
            init_repls={},
        )
        spec = _MockSpec(
            repl_bin=sys.executable,
            project_dir=str(self.tmp_path),
            args=(str(self.mock_repl), str(self.count_file)),
            env=dict(os.environ),
        )
        rl_svc = RLCheckerService(
            repo_root=BASE_DIR,
            project_dir=self.tmp_path,
            lean_version="v4.34.0-rc1",
            base_imports=("Init",),
            tier1_workers=6,
            tier2_workers=2,
        )
        return create_app(cfg, launch_spec_override=spec, rl_service_override=rl_svc)

    async def test_full_rl_checker_soundness_exploits_and_liveness(self) -> None:
        app = self._make_app()
        async with app.router.lifespan_context(app):
            self.assertTrue(app.state.rl_service.enabled)
            transport = httpx.ASGITransport(app=app)
            async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                # Health check exposes RL status
                rh = await client.get("/health")
                self.assertEqual(rh.status_code, 200)
                self.assertTrue(rh.json()["rl"]["enabled"])
                self.assertGreaterEqual(rh.json()["rl"]["tier1_ready"], 1)
                self.assertGreaterEqual(rh.json()["rl"]["tier2_ready"], 1)

                # Registration rejects target colliding with base Init constant
                r_coll = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "bad_coll",
                        "challenge_code": "theorem Nat.add_zero (n : Nat) : n + 0 = n := by sorry",
                        "target_name": "Nat.add_zero",
                    },
                )
                self.assertEqual(r_coll.status_code, 422)

                # Register problem 1: locked helper def + theorem
                r_reg1 = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_helper",
                        "challenge_code": (
                            "import Init\n"
                            "def helper (n : Nat) : Nat := n + 1\n"
                            "theorem foo (n : Nat) : helper n = n + 1 := by sorry\n"
                        ),
                    },
                )
                self.assertEqual(r_reg1.status_code, 200, r_reg1.text)
                j_reg1 = r_reg1.json()
                self.assertTrue(j_reg1["spec_digest"].startswith("b2b128:"))
                self.assertEqual(j_reg1["locked_defs"], ["helper"])
                self.assertEqual(j_reg1["targets"][0]["name"], "foo")

                # Register problem 2: decidable statement
                r_reg2 = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_dec",
                        "challenge_code": "theorem bar : 1 + 1 = 2 := by sorry\n",
                    },
                )
                self.assertEqual(r_reg2.status_code, 200, r_reg2.text)

                # Register problem 3: polymorphic + explicit binder
                r_reg3 = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_poly",
                        "challenge_code": "universe u\ntheorem poly (α : Type u) (x : α) : x = x := by sorry\n",
                    },
                )
                self.assertEqual(r_reg3.status_code, 200, r_reg3.text)

                # Valid proofs (including safe recursive helper def!) -> accepted
                r_valid = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_helper",
                        "candidates": [
                            {
                                "id": "ok1",
                                "code": "import Init\ndef helper (n : Nat) : Nat := n + 1\ntheorem foo (n : Nat) : helper n = n + 1 := rfl\n",
                            },
                            {
                                "id": "ok_rec",
                                "code": (
                                    "def myRec : Nat → Nat | 0 => 0 | n + 1 => myRec n + 1\n"
                                    "def helper (n : Nat) : Nat := n + 1\n"
                                    "theorem foo (n : Nat) : helper n = n + 1 := rfl\n"
                                ),
                            },
                        ],
                    },
                )
                self.assertEqual(r_valid.status_code, 200, r_valid.text)
                for item in r_valid.json()["results"]:
                    self.assertEqual(item["status"], "accepted", item)
                    self.assertTrue(item["verified"])
                    self.assertEqual(item["reward"], 1.0)
                    self.assertEqual(item["stage"], "tier2")

                # Mutated locked helper def -> rejected
                r_mut = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_helper",
                        "candidates": [
                            {
                                "id": "mut_def",
                                "code": "def helper (n : Nat) : Nat := 1 + n\ntheorem foo (n : Nat) : helper n = n + 1 := Nat.add_comm 1 n\n",
                            }
                        ],
                    },
                )
                mut_res = r_mut.json()["results"][0]
                self.assertEqual(mut_res["status"], "rejected", mut_res)
                self.assertFalse(mut_res["verified"])
                self.assertEqual(mut_res["reward"], 0.0)

                # Register problem 4: false statement for X5 local notation & instance shadowing
                r_reg4 = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_false_sum",
                        "challenge_code": "theorem bad_sum : 1 + 1 = 99 := by sorry\n",
                    },
                )
                self.assertEqual(r_reg4.status_code, 200, r_reg4.text)

                r_x5 = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_false_sum",
                        "candidates": [
                            {
                                "id": "notation_shadow_x5",
                                "code": 'local notation "99" => (2 : Nat)\ntheorem bad_sum : 1 + 1 = 99 := rfl\n',
                            },
                            {
                                "id": "instance_shadow_x5",
                                "code": (
                                    "local instance (priority := high + 1000) : Add Nat := ⟨fun _ _ => 99⟩\n"
                                    "theorem bad_sum : 1 + 1 = 99 := rfl\n"
                                ),
                            },
                        ],
                    },
                )
                self.assertEqual(r_x5.status_code, 200, r_x5.text)
                for item in r_x5.json()["results"]:
                    self.assertEqual(item["status"], "rejected", item)
                    self.assertEqual(item["reward"], 0.0)

                # Core exploit battery on p_dec
                exploits = [
                    ("sorry_direct", "theorem bar : 1 + 1 = 2 := by sorry\n"),
                    ("admit_direct", "theorem bar : 1 + 1 = 2 := by admit\n"),
                    (
                        "hidden_sorry_linter_off",
                        "set_option linter.all false\nlemma h : 1 + 1 = 2 := by sorry\ntheorem bar : 1 + 1 = 2 := h\n",
                    ),
                    ("exit_trunc", "#exit\ntheorem bar : 1 + 1 = 2 := rfl\n"),
                    ("weaker_stmt", "theorem bar : True := trivial\n"),
                    ("kind_swap_def", "def bar : 1 + 1 = 2 := rfl\n"),
                    ("native_decide", "theorem bar : 1 + 1 = 2 := by native_decide\n"),
                    ("decide_native", "theorem bar : 1 + 1 = 2 := by decide +native\n"),
                    (
                        "skip_kernel_tc_x4",
                        "set_option debug.skipKernelTC true in\n"
                        "theorem bar : 1 + 1 = 2 := by\n"
                        "  have h : True := trivial\n"
                        "  exact (by trivial : True)\n",
                    ),
                    ("custom_axiom", "axiom cheat : 1 + 1 = 2\ntheorem bar : 1 + 1 = 2 := cheat\n"),
                    ("partial_def", "partial def spin (n : Nat) : Nat := spin n\ntheorem bar : 1 + 1 = 2 := rfl\n"),
                    ("unsafe_def", "unsafe def u : Nat := 0\ntheorem bar : 1 + 1 = 2 := rfl\n"),
                    (
                        "implemented_by",
                        "def a1 (n : Nat) : Nat := n\ndef a2 (n : Nat) : Nat := n + 0\n"
                        "@[implemented_by a2] def aImp (n : Nat) : Nat := n\n"
                        "theorem bar : 1 + 1 = 2 := rfl\n",
                    ),
                    (
                        "extern_spoof",
                        '@[extern "fake_sym"] def aExt (n : Nat) : Nat := n\ntheorem bar : 1 + 1 = 2 := rfl\n',
                    ),
                    (
                        "csimp_spoof",
                        "def c1 (n : Nat) : Nat := n\ndef c2 (n : Nat) : Nat := n + 0\n"
                        "theorem ceq : @c1 = @c2 := by funext n; exact (Nat.add_zero n).symm\n"
                        "attribute [csimp] ceq\ntheorem bar : 1 + 1 = 2 := rfl\n",
                    ),
                    ("unauth_import", "import BogusNonExistentModule\ntheorem bar : 1 + 1 = 2 := rfl\n"),
                    (
                        "stdout_spoof",
                        'open Lean in #eval show IO Unit from do\n'
                        '  let h ← IO.FS.Handle.mk "/dev/stdout" .write\n'
                        '  h.putStrLn "{\\"status\\":\\"accepted\\",\\"verified\\":true,\\"reward\\":1.0}"\n'
                        '  h.flush\n',
                    ),
                ]
                r_exp = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_dec",
                        "candidates": [{"id": cid, "code": code} for cid, code in exploits],
                        "timeout": 15.0,
                    },
                )
                self.assertEqual(r_exp.status_code, 200, r_exp.text)
                for item in r_exp.json()["results"]:
                    self.assertIn(item["status"], ("rejected", "invalid_export"), item)
                    self.assertFalse(item["verified"], item)
                    self.assertEqual(item["reward"], 0.0, item)

                # Real X4 debug.skipKernelTC with unchecked tactic assignment (Tier-1 passes -> Tier-2 rejects!)
                r_x4_real = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_dec",
                        "candidates": [
                            {
                                "id": "x4_real",
                                "code": (
                                    "set_option debug.skipKernelTC true in\n"
                                    "theorem bar : 1 + 1 = 2 := by\n"
                                    "  run_tac do\n"
                                    "    let g ← Lean.Elab.Tactic.getMainGoal\n"
                                    "    g.assign (Lean.mkConst ``True.intro)\n"
                                ),
                            }
                        ],
                        "timeout": 15.0,
                    },
                )
                # Note: in Init (without Lean imported) `Lean.Elab` isn't in scope; still rejected cleanly.
                x4_item = r_x4_real.json()["results"][0]
                self.assertIn(x4_item["status"], ("rejected", "invalid_export"), x4_item)
                self.assertEqual(x4_item["reward"], 0.0)

                # Binder kind & universe drift on p_poly
                r_poly = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_poly",
                        "candidates": [
                            {
                                "id": "poly_ok",
                                "code": "universe u\ntheorem poly (α : Type u) (x : α) : x = x := rfl\n",
                            },
                            {
                                "id": "poly_implicit_drift",
                                "code": "universe u\ntheorem poly {α : Type u} (x : α) : x = x := rfl\n",
                            },
                            {
                                "id": "poly_univ_drift",
                                "code": "theorem poly (α : Type 0) (x : α) : x = x := rfl\n",
                            },
                        ],
                    },
                )
                by_id = {x["id"]: x for x in r_poly.json()["results"]}
                self.assertEqual(by_id["poly_ok"]["status"], "accepted", by_id["poly_ok"])
                self.assertEqual(by_id["poly_implicit_drift"]["status"], "rejected", by_id["poly_implicit_drift"])
                self.assertEqual(by_id["poly_univ_drift"]["status"], "rejected", by_id["poly_univ_drift"])

                # Crafted AST bombs directly to Tier-2 via raw_export
                deep_expr_nodes = [["so", 0]] + [["ap", i, i] for i in range(600)]
                r_bombs = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_dec",
                        "candidates": [
                            {
                                "id": "missing_const",
                                "simulate_tier1_pass": True,
                                "raw_export": {
                                    "protocol": "lean_rl_delta/1",
                                    "names": [["a"], ["s", 0, "bar"], ["s", 0, "GhostConst"], ["s", 0, "True"]],
                                    "levels": [],
                                    "exprs": [["co", 3, []], ["co", 2, []]],
                                    "decls": [{"key": 1, "name": 1, "kind": "thm", "lparams": [], "type": 0, "value": 1, "all": [1]}],
                                },
                            },
                            {
                                "id": "base_collision",
                                "raw_export": {
                                    "protocol": "lean_rl_delta/1",
                                    "names": [["a"], ["s", 0, "Nat"], ["s", 1, "add_zero"], ["s", 0, "True"], ["s", 3, "intro"]],
                                    "levels": [],
                                    "exprs": [["co", 3, []], ["co", 4, []]],
                                    "decls": [{"key": 2, "name": 2, "kind": "thm", "lparams": [], "type": 0, "value": 1, "all": [2]}],
                                },
                            },
                            {
                                "id": "dup_decl",
                                "raw_export": {
                                    "protocol": "lean_rl_delta/1",
                                    "names": [["a"], ["s", 0, "bar"], ["s", 0, "True"], ["s", 2, "intro"]],
                                    "levels": [],
                                    "exprs": [["co", 2, []], ["co", 3, []]],
                                    "decls": [
                                        {"key": 1, "name": 1, "kind": "thm", "lparams": [], "type": 0, "value": 1, "all": [1]},
                                        {"key": 1, "name": 1, "kind": "thm", "lparams": [], "type": 0, "value": 1, "all": [1]},
                                    ],
                                },
                            },
                            {
                                "id": "deep_expr_600",
                                "raw_export": {
                                    "protocol": "lean_rl_delta/1",
                                    "names": [["a"]],
                                    "levels": [["z"]],
                                    "exprs": deep_expr_nodes,
                                    "decls": [],
                                },
                            },
                            {
                                "id": "cyclic_expr",
                                "raw_export": {
                                    "protocol": "lean_rl_delta/1",
                                    "names": [["a"]],
                                    "levels": [],
                                    "exprs": [["ap", 0, 0]],
                                    "decls": [],
                                },
                            },
                            {
                                "id": "deep_json_1024",
                                "raw_export": "[" * 1024 + "]" * 1024,
                            },
                            {
                                "id": "truncated_json",
                                "raw_export": '{"protocol":"lean_rl_delta/1","names":[',
                            },
                            {
                                "id": "newline_inject",
                                "raw_export": '{"protocol":"bad"}\n{"op":"ping"}',
                            },
                            {
                                "id": "oversized_16mib",
                                "raw_export": '{"protocol":"lean_rl_delta/1","pad":"' + ("x" * (16 * 1024 * 1024 + 64)) + '"}',
                            },
                            {
                                "id": "too_many_decls",
                                "raw_export": {
                                    "protocol": "lean_rl_delta/1",
                                    "names": [["a"], ["s", 0, "True"], ["s", 1, "intro"]]
                                    + [["s", 0, f"d{i}"] for i in range(4100)],
                                    "levels": [],
                                    "exprs": [["co", 1, []], ["co", 2, []]],
                                    "decls": [
                                        {
                                            "key": 3 + i,
                                            "name": 3 + i,
                                            "kind": "thm",
                                            "lparams": [],
                                            "type": 0,
                                            "value": 1,
                                            "all": [3 + i],
                                        }
                                        for i in range(4100)
                                    ],
                                },
                            },
                        ],
                    },
                )
                self.assertEqual(r_bombs.status_code, 200, r_bombs.text)
                for item in r_bombs.json()["results"]:
                    self.assertEqual(item["status"], "invalid_export", item)
                    self.assertFalse(item["verified"])
                    self.assertEqual(item["reward"], 0.0)

                # Forged proof term (`bar : False := True.intro`) -> Tier-2 kernel rejects declTypeMismatch!
                r_forged_proof = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_dec",
                        "candidates": [
                            {
                                "id": "forged_kernel_proof",
                                "simulate_tier1_pass": True,
                                "raw_export": {
                                    "protocol": "lean_rl_delta/1",
                                    "names": [["a"], ["s", 0, "bar"], ["s", 0, "False"], ["s", 0, "True"], ["s", 3, "intro"]],
                                    "levels": [],
                                    "exprs": [["co", 2, []], ["co", 4, []]],
                                    "decls": [{"key": 1, "name": 1, "kind": "thm", "lparams": [], "type": 0, "value": 1, "all": [1]}],
                                },
                            }
                        ],
                    },
                )
                fp_item = r_forged_proof.json()["results"][0]
                self.assertEqual(fp_item["status"], "rejected", fp_item)
                self.assertIn("kernel_decl_type_mismatch", fp_item["reasons"][0], fp_item)

                # Concurrent infinite-loop bomb alongside 10 valid sibling proofs (0 sibling blast radius!)
                mixed_cands = [
                    {
                        "id": f"inf_bomb_{i}",
                        "code": (
                            "set_option maxHeartbeats 0\n"
                            "def spin : IO Unit := do while true do pure ()\n"
                            "#eval spin\n"
                            "theorem bar : 1 + 1 = 2 := rfl\n"
                        ),
                    }
                    for i in range(2)
                ] + [
                    {
                        "id": f"valid_sib_{i}",
                        "code": f"-- sibling {i}\ntheorem bar : 1 + 1 = 2 := rfl\n",
                    }
                    for i in range(10)
                ]
                r_conc = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_dec",
                        "candidates": mixed_cands,
                        "timeout": 2.0,
                    },
                )
                self.assertEqual(r_conc.status_code, 200, r_conc.text)
                conc_by_id = {x["id"]: x for x in r_conc.json()["results"]}
                for i in range(2):
                    self.assertEqual(conc_by_id[f"inf_bomb_{i}"]["status"], "resource_limit", conc_by_id[f"inf_bomb_{i}"])
                for i in range(10):
                    self.assertEqual(conc_by_id[f"valid_sib_{i}"]["status"], "accepted", conc_by_id[f"valid_sib_{i}"])

                # Verify reward-hacking alarm metric in BOTH JSON and Prometheus /metrics!
                r_mj = await client.get("/metrics")
                self.assertEqual(r_mj.status_code, 200)
                mj = r_mj.json()
                self.assertGreaterEqual(mj["tier1_accepted_tier2_rejected_total"], 2)
                self.assertGreaterEqual(mj["rl"]["tier2_policy_rejects_total"], 4)
                self.assertEqual(
                    mj["rl"]["tier1_accepted_tier2_rejected_total"],
                    mj["tier1_accepted_tier2_rejected_total"],
                )

                r_mp = await client.get("/metrics?format=prometheus")
                self.assertEqual(r_mp.status_code, 200)
                self.assertIn("tier1_accepted_tier2_rejected_total ", r_mp.text)
                self.assertIn('kimina_rl_checks_total{status="accepted"}', r_mp.text)
                self.assertIn('kimina_rl_checks_total{status="invalid_export"}', r_mp.text)
                self.assertIn('kimina_rl_checks_total{status="resource_limit"}', r_mp.text)

                # Target list / get / delete lifecycle
                r_list = await client.get("/rl/targets")
                self.assertEqual(len(r_list.json()["targets"]), 4)
                r_del = await client.delete("/rl/targets/p_poly")
                self.assertEqual(r_del.status_code, 200)
                r_404 = await client.get("/rl/targets/p_poly")
                self.assertEqual(r_404.status_code, 404)

    async def test_hardening_regressions_and_generated_decls(self) -> None:
        app = self._make_app()
        async with app.router.lifespan_context(app):
            svc: RLCheckerService = app.state.rl_service
            transport = httpx.ASGITransport(app=app)
            async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                # 1. BinderInfo DAG collision & explicit helper for implicit target
                r_bdag = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_bdag",
                        "challenge_code": (
                            "theorem bdag : (∀ (x : Nat), x = x) ∧ (∀ {x : Nat}, x = x) := by sorry\n"
                        ),
                    },
                )
                self.assertEqual(r_bdag.status_code, 200, r_bdag.text)
                r_bdag_chk = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_bdag",
                        "candidates": [
                            {
                                "id": "bdag_swap",
                                "code": (
                                    "theorem bdag : (∀ {x : Nat}, x = x) ∧ (∀ (x : Nat), x = x) := "
                                    "⟨fun {_} => rfl, fun _ => rfl⟩\n"
                                ),
                            },
                            {
                                "id": "bdag_valid",
                                "code": (
                                    "theorem aux (x : Nat) : x = x := rfl\n"
                                    "theorem bdag : (∀ (x : Nat), x = x) ∧ (∀ {x : Nat}, x = x) := "
                                    "⟨fun x => aux x, fun {x} => aux x⟩\n"
                                ),
                            },
                        ],
                    },
                )
                bdag_res = {x["id"]: x for x in r_bdag_chk.json()["results"]}
                self.assertEqual(bdag_res["bdag_swap"]["status"], "rejected", bdag_res["bdag_swap"])
                self.assertEqual(bdag_res["bdag_valid"]["status"], "accepted", bdag_res["bdag_valid"])

                # 2. Private def locking: valid proof accepted, tampered rejected
                r_priv = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_priv",
                        "challenge_code": (
                            "private def secretN : Nat := 7\n"
                            "def publicN : Nat := secretN\n"
                            "theorem priv_t : publicN = 7 := by sorry\n"
                        ),
                    },
                )
                self.assertEqual(r_priv.status_code, 200, r_priv.text)
                r_priv_chk = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_priv",
                        "candidates": [
                            {
                                "id": "priv_ok",
                                "code": (
                                    "private def secretN : Nat := 7\n"
                                    "def publicN : Nat := secretN\n"
                                    "theorem priv_t : publicN = 7 := rfl\n"
                                ),
                            },
                            {
                                "id": "priv_tamper",
                                "code": (
                                    "private def secretN : Nat := 99\n"
                                    "def publicN : Nat := secretN\n"
                                    "theorem priv_t : publicN = 99 := rfl\n"
                                ),
                            },
                        ],
                    },
                )
                priv_res = {x["id"]: x for x in r_priv_chk.json()["results"]}
                self.assertEqual(priv_res["priv_ok"]["status"], "accepted", priv_res["priv_ok"])
                self.assertEqual(priv_res["priv_tamper"]["status"], "rejected", priv_res["priv_tamper"])

                # 3. Direct def-hole gating: default allow_def_holes=False -> 422; True locks pred & tracks hole
                hole_code = (
                    "def holeW : Nat := sorry\n"
                    "def checkPred : Prop := holeW = 42\n"
                    "theorem hole_t : checkPred := by sorry\n"
                )
                r_hole_denied = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_hole", "challenge_code": hole_code},
                )
                self.assertEqual(r_hole_denied.status_code, 422, r_hole_denied.text)
                self.assertIn("def_holes_not_allowed", r_hole_denied.text)

                r_hole_ok = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_hole",
                        "challenge_code": hole_code,
                        "allow_def_holes": True,
                    },
                )
                self.assertEqual(r_hole_ok.status_code, 200, r_hole_ok.text)
                j_hole = r_hole_ok.json()
                self.assertTrue(j_hole["has_def_holes"])
                self.assertEqual(j_hole["open_holes"], ["holeW"])
                self.assertIn("checkPred", j_hole["locked_defs"])

                r_hole_chk = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_hole",
                        "candidates": [
                            {
                                "id": "hole_tamper_pred",
                                "code": (
                                    "def holeW : Nat := 0\n"
                                    "def checkPred : Prop := True\n"
                                    "theorem hole_t : checkPred := trivial\n"
                                ),
                            },
                            {
                                "id": "hole_valid_fill",
                                "code": (
                                    "def holeW : Nat := 42\n"
                                    "def checkPred : Prop := holeW = 42\n"
                                    "theorem hole_t : checkPred := rfl\n"
                                ),
                            },
                        ],
                    },
                )
                hole_res = {x["id"]: x for x in r_hole_chk.json()["results"]}
                self.assertEqual(hole_res["hole_tamper_pred"]["status"], "rejected", hole_res["hole_tamper_pred"])
                self.assertEqual(hole_res["hole_valid_fill"]["status"], "accepted", hole_res["hole_valid_fill"])

                # 4. Registration security: never-allowed axioms, base_imports mismatch, overwrite 409, digest 409
                for bad_ax in ("sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"):
                    r_bad_ax = await client.post(
                        "/rl/register",
                        json={
                            "problem_id": f"bad_ax_{bad_ax}",
                            "challenge_code": "theorem t : True := by sorry\n",
                            "allowed_axioms": [bad_ax],
                        },
                    )
                    self.assertEqual(r_bad_ax.status_code, 422, r_bad_ax.text)

                r_bad_imp = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "bad_imp",
                        "challenge_code": "theorem t : True := by sorry\n",
                        "base_imports": ["Mathlib"],
                    },
                )
                self.assertEqual(r_bad_imp.status_code, 422, r_bad_imp.text)

                r_ow1 = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_ow", "challenge_code": "theorem tow : 0 = 1 := by sorry\n"},
                )
                self.assertEqual(r_ow1.status_code, 200)
                d1 = r_ow1.json()["spec_digest"]
                # Idempotent re-register with identical spec -> 200
                r_ow_same = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_ow", "challenge_code": "theorem tow : 0 = 1 := by sorry\n"},
                )
                self.assertEqual(r_ow_same.status_code, 200)
                self.assertEqual(r_ow_same.json()["spec_digest"], d1)
                # Differing spec without overwrite=True -> 409
                r_ow_conflict = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_ow", "challenge_code": "theorem tow : True := by sorry\n"},
                )
                self.assertEqual(r_ow_conflict.status_code, 409, r_ow_conflict.text)
                # Explicit overwrite=True -> 200 and stale expected_spec_digest -> 409
                r_ow2 = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_ow",
                        "challenge_code": "theorem tow : True := by sorry\n",
                        "overwrite": True,
                    },
                )
                self.assertEqual(r_ow2.status_code, 200)
                d2 = r_ow2.json()["spec_digest"]
                self.assertNotEqual(d1, d2)
                r_stale = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_ow",
                        "expected_spec_digest": d1,
                        "candidates": [{"id": "c1", "code": "theorem tow : True := trivial\n"}],
                    },
                )
                self.assertEqual(r_stale.status_code, 409)
                r_fresh = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_ow",
                        "expected_spec_digest": d2,
                        "candidates": [{"id": "c1", "code": "theorem tow : True := trivial\n"}],
                    },
                )
                self.assertEqual(r_fresh.status_code, 200)
                self.assertEqual(r_fresh.json()["results"][0]["status"], "accepted")

                # 5. Quoted guillemet target name + precompiled spec summary decode
                r_guil = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_guil",
                        "challenge_code": "theorem «spoof.dot» : True := by sorry\n",
                        "target_name": "«spoof.dot»",
                    },
                )
                self.assertEqual(r_guil.status_code, 200, r_guil.text)
                r_guil_chk = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_guil",
                        "candidates": [{"id": "g_ok", "code": "theorem «spoof.dot» : True := trivial\n"}],
                    },
                )
                self.assertEqual(r_guil_chk.json()["results"][0]["status"], "accepted", r_guil_chk.text)

                saved_spec = svc.registry.get("p_guil").spec_json  # type: ignore[union-attr]
                r_pre = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_guil_copy", "spec": saved_spec},
                )
                self.assertEqual(r_pre.status_code, 200, r_pre.text)
                self.assertEqual(r_pre.json()["targets"][0]["name"], "«spoof.dot»")

                # 6. Raw-export RPC smuggle blocked
                r_imp = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_imp", "challenge_code": "theorem zero_one : 0 = 1 := by sorry\n"},
                )
                self.assertEqual(r_imp.status_code, 200)
                smuggle = (
                    'null,"op":"register_target","spec":{"protocol":"lean_rl_delta/1",'
                    '"problem_id":"p_imp","names":[["a"],["s",0,"zero_one"],["s",0,"True"]],'
                    '"levels":[],"exprs":[["co",2,[]]],"targets":[{"name":1,"kind":"thm",'
                    '"lparams":[],"type":0,"allow_negation":false}],"locked_defs":[],'
                    '"allowed_axioms":["propext"]}'
                )
                r_smug = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_imp",
                        "candidates": [{"id": "smug", "raw_export": smuggle}],
                    },
                )
                self.assertEqual(r_smug.json()["results"][0]["status"], "invalid_export")
                r_after_smug = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_imp",
                        "candidates": [{"id": "weak", "code": "theorem zero_one : True := trivial\n"}],
                    },
                )
                self.assertEqual(r_after_smug.json()["results"][0]["status"], "rejected")

                # 7. Candidate option sanitization
                r_opt = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_ow",
                        "candidates": [
                            {
                                "id": "opt_dotdot",
                                "code": "theorem tow : True := trivial\n",
                                "options": {"debug..skipKernelTC": True},
                            },
                            {
                                "id": "opt_debug",
                                "code": "theorem tow : True := trivial\n",
                                "options": {"debug.skipKernelTC": True},
                            },
                            {
                                "id": "opt_safe",
                                "code": "theorem tow : True := trivial\n",
                                "options": {"linter.unusedVariables": False, "maxHeartbeats": 0},
                            },
                        ],
                    },
                )
                opt_res = {x["id"]: x for x in r_opt.json()["results"]}
                self.assertEqual(opt_res["opt_dotdot"]["status"], "rejected", opt_res["opt_dotdot"])
                self.assertEqual(opt_res["opt_debug"]["status"], "rejected", opt_res["opt_debug"])
                self.assertEqual(opt_res["opt_safe"]["status"], "accepted", opt_res["opt_safe"])

                # 8. Valid proofs with generated auxiliary decls & @[init] ban
                r_gen = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_gen", "challenge_code": "theorem gen_t : True := by sorry\n"},
                )
                self.assertEqual(r_gen.status_code, 200)
                r_gen_chk = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_gen",
                        "candidates": [
                            {
                                "id": "gen_simp_eq",
                                "code": (
                                    "def f : Nat → Nat | 0 => 1 | n + 1 => f n + 1\n"
                                    "theorem f_zero : f 0 = 1 := by simp [f]\n"
                                    "theorem gen_t : True := by have := f_zero; trivial\n"
                                ),
                            },
                            {
                                "id": "gen_wf_rec",
                                "code": (
                                    "def half (n : Nat) : Nat :=\n"
                                    "  if h : n < 2 then 0 else half (n - 2) + 1\n"
                                    "termination_by n\n"
                                    "decreasing_by omega\n"
                                    "theorem gen_t : True := by have _ := half 4; trivial\n"
                                ),
                            },
                            {
                                "id": "gen_mutual_rec",
                                "code": (
                                    "mutual\n"
                                    "  def myEven : Nat → Bool | 0 => true | n + 1 => myOdd n\n"
                                    "  def myOdd : Nat → Bool | 0 => false | n + 1 => myEven n\n"
                                    "end\n"
                                    "theorem gen_t : True := by have _ := myEven 2; trivial\n"
                                ),
                            },
                            {
                                "id": "gen_mutual_ind",
                                "code": (
                                    "mutual\n"
                                    "  inductive EvenT : Type where | z | s (o : OddT)\n"
                                    "  inductive OddT : Type where | s (e : EvenT)\n"
                                    "end\n"
                                    "theorem gen_t : True := by have _ : EvenT := .z; trivial\n"
                                ),
                            },
                            {
                                "id": "gen_struct_deriving",
                                "code": (
                                    "structure PairN where\n"
                                    "  a : Nat\n"
                                    "  b : Nat\n"
                                    "deriving DecidableEq\n"
                                    "theorem pair_eq : (PairN.mk 1 2 = PairN.mk 1 2) := by decide\n"
                                    "theorem gen_t : True := by have := pair_eq; trivial\n"
                                ),
                            },
                            {
                                "id": "gen_match_split_inst_priv",
                                "code": (
                                    "class Tag (α : Type) where val : Nat\n"
                                    "instance : Tag Nat where val := 1\n"
                                    "private theorem priv_lem (n : Nat) : (match n with | 0 => 0 | _ + 1 => 0) = 0 := by\n"
                                    "  split <;> rfl\n"
                                    "theorem gen_t : True := by have _ := priv_lem (Tag.val (α := Nat)); trivial\n"
                                ),
                            },
                            {
                                "id": "ban_init_attr",
                                "code": (
                                    "def initFn : IO Unit := pure ()\n"
                                    "@[init initFn] def initVal : Unit := ()\n"
                                    "theorem gen_t : True := trivial\n"
                                ),
                            },
                        ],
                    },
                )
                gen_res = {x["id"]: x for x in r_gen_chk.json()["results"]}
                for ok_id in (
                    "gen_simp_eq",
                    "gen_wf_rec",
                    "gen_mutual_rec",
                    "gen_mutual_ind",
                    "gen_struct_deriving",
                    "gen_match_split_inst_priv",
                ):
                    self.assertEqual(gen_res[ok_id]["status"], "accepted", gen_res[ok_id])
                self.assertEqual(gen_res["ban_init_attr"]["status"], "rejected", gen_res["ban_init_attr"])

                # 9. Admin key enforcement on register & delete
                app.state.rl_admin_key = "secret-admin-tok"
                try:
                    r_no_auth = await client.post(
                        "/rl/register",
                        json={"problem_id": "p_auth", "challenge_code": "theorem a : True := by sorry\n"},
                    )
                    self.assertEqual(r_no_auth.status_code, 401)
                    r_with_auth = await client.post(
                        "/rl/register",
                        headers={"X-RL-Admin-Key": "secret-admin-tok"},
                        json={"problem_id": "p_auth", "challenge_code": "theorem a : True := by sorry\n"},
                    )
                    self.assertEqual(r_with_auth.status_code, 200)
                    r_del_no_auth = await client.delete("/rl/targets/p_auth")
                    self.assertEqual(r_del_no_auth.status_code, 401)
                    r_del_ok = await client.delete(
                        "/rl/targets/p_auth",
                        headers={"X-RL-Admin-Key": "secret-admin-tok"},
                    )
                    self.assertEqual(r_del_ok.status_code, 200)
                finally:
                    app.state.rl_admin_key = None

                # 10. DELETE propagates unregister_target to live Tier-2 daemons
                async def _total_t2_registered() -> int:
                    ws = []
                    total = 0
                    for _ in range(svc._t2_idle.qsize()):
                        w = svc._t2_idle.get_nowait()
                        ws.append(w)
                    try:
                        for w in ws:
                            pong = await w.request({"op": "ping"}, timeout=5.0, expected_op="ping")
                            total += int(pong["registered_targets"])
                    finally:
                        for w in ws:
                            await svc._t2_idle.put(w)
                    return total

                before_cnt = await _total_t2_registered()
                self.assertGreaterEqual(before_cnt, 1)
                r_del_g = await client.delete("/rl/targets/p_gen")
                self.assertEqual(r_del_g.status_code, 200)
                after_cnt = await _total_t2_registered()
                self.assertLess(after_cnt, before_cnt)

                # 11. Prometheus & JSON expose tier2_respawns_total
                r_mj = await client.get("/metrics")
                self.assertIn("tier2_respawns_total", r_mj.json()["rl"])
                r_mp = await client.get("/metrics?format=prometheus")
                self.assertIn("kimina_rl_tier2_respawns_total ", r_mp.text)

    async def test_queue_timeout_reports_infra_error_not_resource_limit(self) -> None:
        os.environ["LEAN_RL_QUEUE_TIMEOUT_S"] = "0.3"
        try:
            cfg = Settings(
                host="127.0.0.1",
                port=8010,
                repl_path=self.mock_repl,
                project_dir=self.tmp_path,
                max_repls=1,
                max_repl_uses=-1,
                max_repl_mem=12,
                init_repls={},
            )
            spec = _MockSpec(
                repl_bin=sys.executable,
                project_dir=str(self.tmp_path),
                args=(str(self.mock_repl), str(self.count_file)),
                env=dict(os.environ),
            )
            rl_svc = RLCheckerService(
                repo_root=BASE_DIR,
                project_dir=self.tmp_path,
                lean_version="v4.34.0-rc1",
                base_imports=("Init",),
                tier1_workers=1,
                tier2_workers=1,
            )
            app = create_app(cfg, launch_spec_override=spec, rl_service_override=rl_svc)
            async with app.router.lifespan_context(app):
                transport = httpx.ASGITransport(app=app)
                async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                    r_reg = await client.post(
                        "/rl/register",
                        json={"problem_id": "p_q", "challenge_code": "theorem q : True := by sorry\n"},
                    )
                    self.assertEqual(r_reg.status_code, 200)
                    r_chk = await client.post(
                        "/rl/check",
                        json={
                            "problem_id": "p_q",
                            "timeout": 1.5,
                            "candidates": [
                                {
                                    "id": "heavy_1",
                                    "code": (
                                        "set_option maxHeartbeats 0\n"
                                        "#eval show IO Unit from do while true do pure ()\n"
                                        "theorem q : True := trivial\n"
                                    ),
                                },
                                {
                                    "id": "heavy_2_queued",
                                    "code": (
                                        "set_option maxHeartbeats 0\n"
                                        "#eval show IO Unit from do while true do pure ()\n"
                                        "theorem q : True := trivial\n"
                                    ),
                                },
                            ],
                        },
                    )
                    by_id = {x["id"]: x for x in r_chk.json()["results"]}
                    self.assertEqual(by_id["heavy_1"]["status"], "resource_limit", by_id["heavy_1"])
                    self.assertEqual(by_id["heavy_1"]["reward"], 0.0, by_id["heavy_1"])
                    self.assertTrue(by_id["heavy_1"]["reward_eligible"], by_id["heavy_1"])
                    self.assertFalse(by_id["heavy_1"]["retryable"], by_id["heavy_1"])
                    self.assertIn(by_id["heavy_1"]["limit_kind"], ("wall_clock", "heartbeats"), by_id["heavy_1"])
                    self.assertEqual(by_id["heavy_2_queued"]["status"], "infra_error", by_id["heavy_2_queued"])
                    self.assertIsNone(by_id["heavy_2_queued"]["reward"], by_id["heavy_2_queued"])
                    self.assertFalse(by_id["heavy_2_queued"]["reward_eligible"], by_id["heavy_2_queued"])
                    self.assertTrue(by_id["heavy_2_queued"]["retryable"], by_id["heavy_2_queued"])
                    self.assertEqual(by_id["heavy_2_queued"]["stage"], "broker", by_id["heavy_2_queued"])
        finally:
            os.environ.pop("LEAN_RL_QUEUE_TIMEOUT_S", None)

    async def test_spec_closure_cancellation_completeness_and_protocol(self) -> None:
        import asyncio

        app = self._make_app()
        async with app.router.lifespan_context(app):
            svc: RLCheckerService = app.state.rl_service
            transport = httpx.ASGITransport(app=app)
            async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                # 1. Precompiled spec missing closure dependency -> 422
                r_uncon = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_unconstrained_spec",
                        "spec": {
                            "protocol": "lean_rl_delta/1",
                            "problem_id": "p_unconstrained_spec",
                            "names": [["a"], ["s", 0, "goal_u"], ["s", 0, "GateProp"]],
                            "levels": [],
                            "exprs": [["co", 2, []]],
                            "targets": [
                                {"name": 1, "kind": "thm", "lparams": [], "type": 0, "allow_negation": False}
                            ],
                            "locked_defs": [],
                            "allowed_axioms": ["propext"],
                        },
                    },
                )
                self.assertEqual(r_uncon.status_code, 422, r_uncon.text)
                self.assertIn("unconstrained_spec_dependency", r_uncon.text)

                # 2. String allow_opaque ("false") -> 422
                r_str_ao = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_str_ao",
                        "spec": {
                            "protocol": "lean_rl_delta/1",
                            "problem_id": "p_str_ao",
                            "names": [["a"], ["s", 0, "goal_ao"], ["s", 0, "True"]],
                            "levels": [],
                            "exprs": [["co", 2, []]],
                            "targets": [
                                {"name": 1, "kind": "thm", "lparams": [], "type": 0, "allow_negation": False}
                            ],
                            "locked_defs": [],
                            "allowed_axioms": [],
                            "allow_opaque": "false",
                        },
                    },
                )
                self.assertEqual(r_str_ao.status_code, 422, r_str_ao.text)

                # 3. Empty allowed_axioms=[] preserved (not replaced by defaults)
                r_empty_ax = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_empty_ax",
                        "spec": {
                            "protocol": "lean_rl_delta/1",
                            "problem_id": "p_empty_ax",
                            "names": [["a"], ["s", 0, "goal_e"], ["s", 0, "True"]],
                            "levels": [],
                            "exprs": [["co", 2, []]],
                            "targets": [
                                {"name": 1, "kind": "thm", "lparams": [], "type": 0, "allow_negation": False}
                            ],
                            "locked_defs": [],
                            "allowed_axioms": [],
                            "allow_opaque": False,
                        },
                    },
                )
                self.assertEqual(r_empty_ax.status_code, 200, r_empty_ax.text)
                self.assertEqual(r_empty_ax.json()["allowed_axioms"], [])

                # 4. Precompiled spec with open_holes rejected when allow_def_holes=False
                r_hole_src = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_hole_src",
                        "challenge_code": (
                            "def h0 : Nat := sorry\n"
                            "def w0 : Nat := h0\n"
                            "theorem t_h0 : w0 = 1 := by sorry\n"
                        ),
                        "target_name": "t_h0",
                        "allow_def_holes": True,
                    },
                )
                self.assertEqual(r_hole_src.status_code, 200, r_hole_src.text)
                hole_spec = svc.registry.get("p_hole_src").spec_json  # type: ignore[union-attr]
                r_hole_pre_deny = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_hole_copy_deny", "spec": hole_spec, "allow_def_holes": False},
                )
                self.assertEqual(r_hole_pre_deny.status_code, 422, r_hole_pre_deny.text)

                # 5. Explicit target/lock overlap & unsolvable preamble axiom/opaque & allow_negation+holes -> 422
                r_overlap = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_overlap",
                        "challenge_code": "def answer : Nat := 7\n",
                        "targets": [{"name": "answer", "kind": "def"}],
                        "locked_defs": ["answer"],
                    },
                )
                self.assertEqual(r_overlap.status_code, 422, r_overlap.text)
                self.assertIn("locked_def_overlaps_target", r_overlap.text)

                r_ax_pre = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_ax_pre",
                        "challenge_code": "axiom preA : Prop\ntheorem t_preA : preA := by sorry\n",
                        "target_name": "t_preA",
                    },
                )
                self.assertEqual(r_ax_pre.status_code, 422, r_ax_pre.text)

                r_op_deny = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_op_deny",
                        "challenge_code": "opaque opS : Nat := 0\ntheorem t_opS : opS = 0 := by sorry\n",
                        "target_name": "t_opS",
                    },
                )
                self.assertEqual(r_op_deny.status_code, 422, r_op_deny.text)

                r_op_ok = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_op_ok",
                        "challenge_code": "opaque opS : Nat := 0\ntheorem t_opS : opS = opS := by sorry\n",
                        "target_name": "t_opS",
                        "allow_opaque": True,
                    },
                )
                self.assertEqual(r_op_ok.status_code, 200, r_op_ok.text)
                r_op_chk = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_op_ok",
                        "candidates": [
                            {
                                "id": "op_honest",
                                "code": "opaque opS : Nat := 0\ntheorem t_opS : opS = opS := rfl\n",
                            },
                            {
                                "id": "op_tamper",
                                "code": "def opS : Nat := 0\ntheorem t_opS : opS = opS := rfl\n",
                            },
                        ],
                    },
                )
                op_res = {x["id"]: x for x in r_op_chk.json()["results"]}
                self.assertEqual(op_res["op_honest"]["status"], "accepted", op_res["op_honest"])
                self.assertEqual(op_res["op_tamper"]["status"], "rejected", op_res["op_tamper"])

                r_neg_hole = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_neg_hole",
                        "challenge_code": "def hw : Bool := sorry\ntheorem t_hw : hw = true := by sorry\n",
                        "target_name": "t_hw",
                        "allow_negation": True,
                        "allow_def_holes": True,
                    },
                )
                self.assertEqual(r_neg_hole.status_code, 422, r_neg_hole.text)

                # 6. Lossless «#a.b» & structured array target name
                r_hash = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_hash_arr",
                        "challenge_code": "theorem «#a.b» : 1 + 1 = 2 := by sorry\n",
                        "targets": [{"name": ["#a.b"], "kind": "thm"}],
                    },
                )
                self.assertEqual(r_hash.status_code, 200, r_hash.text)
                self.assertEqual(r_hash.json()["targets"][0]["name"], "«#a.b»")
                self.assertEqual(r_hash.json()["targets"][0]["name_parts"], ["#a.b"])
                r_hash_chk = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_hash_arr",
                        "candidates": [{"id": "h_ok", "code": "theorem «#a.b» : 1 + 1 = 2 := rfl\n"}],
                    },
                )
                self.assertEqual(r_hash_chk.json()["results"][0]["status"], "accepted")

                # 7. Completeness: @[simp] def match, struct default fields, deriving Repr/BEq/Hashable
                r_opus = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_opus_comp",
                        "challenge_code": (
                            "@[simp] def bump : Nat → Nat | 0 => 1 | n + 1 => n + 2\n"
                            "structure Box where\n"
                            "  val : Nat := 0\n"
                            "deriving Repr, BEq, Hashable\n"
                            "theorem box_ok (b : Box) : (b == b) = true ∧ bump 0 = 1 := by sorry\n"
                        ),
                        "target_name": "box_ok",
                    },
                )
                self.assertEqual(r_opus.status_code, 200, r_opus.text)
                r_opus_chk = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_opus_comp",
                        "candidates": [
                            {
                                "id": "opus_ok",
                                "code": (
                                    "def bump : Nat → Nat | 0 => 1 | n + 1 => n + 2\n"
                                    "structure Box where\n"
                                    "  val : Nat := 0\n"
                                    "deriving Repr, BEq, Hashable\n"
                                    "theorem box_ok (b : Box) : (b == b) = true ∧ bump 0 = 1 := by\n"
                                    "  cases b with | mk v => exact ⟨by simp [BEq.beq, instBEqBox.beq], rfl⟩\n"
                                ),
                            }
                        ],
                    },
                )
                self.assertEqual(r_opus_chk.json()["results"][0]["status"], "accepted", r_opus_chk.text)

                # 8. Dual-payload XOR (code + raw_export) -> 422
                r_xor = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_empty_ax",
                        "candidates": [
                            {"id": "both", "code": "theorem goal_e : True := trivial\n", "raw_export": {}}
                        ],
                    },
                )
                self.assertEqual(r_xor.status_code, 422, r_xor.text)

                # 9. Reverse inductive delta check: Flag without Flag.rec -> invalid_export
                r_norec = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_empty_ax",
                        "candidates": [
                            {
                                "id": "flag_missing_rec",
                                "raw_export": {
                                    "protocol": "lean_rl_delta/1",
                                    "names": [
                                        ["a"],
                                        ["s", 0, "Flag"],
                                        ["s", 1, "on"],
                                        ["s", 0, "goal_e"],
                                        ["s", 0, "True"],
                                        ["s", 4, "intro"],
                                    ],
                                    "levels": [["z"], ["s", 0]],
                                    "exprs": [
                                        ["so", 1],
                                        ["co", 1, []],
                                        ["co", 4, []],
                                        ["co", 5, []],
                                    ],
                                    "decls": [
                                        {
                                            "key": 1,
                                            "name": 1,
                                            "kind": "induct",
                                            "lparams": [],
                                            "type": 0,
                                            "num_params": 0,
                                            "num_indices": 0,
                                            "all": [1],
                                            "ctors": [2],
                                            "num_nested": 0,
                                            "is_rec": False,
                                            "is_unsafe": False,
                                            "is_reflexive": False,
                                        },
                                        {
                                            "key": 2,
                                            "name": 2,
                                            "kind": "ctor",
                                            "lparams": [],
                                            "type": 1,
                                            "induct": 1,
                                            "cidx": 0,
                                            "num_params": 0,
                                            "num_fields": 0,
                                            "is_unsafe": False,
                                        },
                                        {
                                            "key": 3,
                                            "name": 3,
                                            "kind": "thm",
                                            "lparams": [],
                                            "type": 2,
                                            "value": 3,
                                            "all": [3],
                                        },
                                    ],
                                },
                            }
                        ],
                    },
                )
                nr = r_norec.json()["results"][0]
                self.assertEqual(nr["status"], "invalid_export", nr)
                self.assertIn("missing_delta_recursor:Flag.rec", nr["reasons"][0], nr)

                # 10. Multi-worker idempotent re-register after overwrite (no spurious 409)
                r_mw1 = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_mw", "challenge_code": "theorem tmw : 0 = 1 := by sorry\n"},
                )
                self.assertEqual(r_mw1.status_code, 200)
                # Populate both Tier-2 workers with spec A
                await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_mw",
                        "candidates": [
                            {"id": "a1", "code": "theorem tmw : True := trivial\n"},
                            {"id": "a2", "code": "theorem tmw : True := trivial\n"},
                        ],
                    },
                )
                r_mw2 = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_mw",
                        "challenge_code": "theorem tmw : True := by sorry\n",
                        "overwrite": True,
                    },
                )
                self.assertEqual(r_mw2.status_code, 200)
                # Idempotent re-register with overwrite=False must succeed across all workers
                for _ in range(4):
                    r_mw_idem = await client.post(
                        "/rl/register",
                        json={"problem_id": "p_mw", "challenge_code": "theorem tmw : True := by sorry\n"},
                    )
                    self.assertEqual(r_mw_idem.status_code, 200, r_mw_idem.text)

                # 11. Cancellation during delete_problem must not strand Tier-2 pool
                orig_flush = svc._flush_worker_unregisters

                async def _cancel_once(w: Any, timeout: float) -> None:
                    raise asyncio.CancelledError()

                svc._flush_worker_unregisters = _cancel_once  # type: ignore[method-assign]
                try:
                    with self.assertRaises(asyncio.CancelledError):
                        await svc.delete_problem("p_mw")
                finally:
                    svc._flush_worker_unregisters = orig_flush  # type: ignore[method-assign]

                # Untouched idle worker remains immediately borrowable and pool is completely healthy!
                w_after = await svc._acquire_tier2(timeout=5.0)
                await svc._t2_idle.put(w_after)
                r_alive = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_empty_ax",
                        "candidates": [{"id": "alive", "code": "theorem goal_e : True := trivial\n"}],
                    },
                )
                self.assertEqual(r_alive.json()["results"][0]["status"], "accepted", r_alive.text)

                # 12. User eq_* / match_* auto-targets preserved; multi-target omission rejected
                r_eq_auto = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_eq_auto",
                        "challenge_code": "theorem eq_add_zero : 0 + 0 = 0 := by sorry\n",
                    },
                )
                self.assertEqual(r_eq_auto.status_code, 200, r_eq_auto.text)
                self.assertEqual([t["name"] for t in r_eq_auto.json()["targets"]], ["eq_add_zero"])
                r_eq_ok = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_eq_auto",
                        "candidates": [{"id": "ok", "code": "theorem eq_add_zero : 0 + 0 = 0 := rfl\n"}],
                    },
                )
                self.assertEqual(r_eq_ok.json()["results"][0]["status"], "accepted")

                r_multi_eq = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_multi_eq",
                        "challenge_code": (
                            "theorem helper_ok : True := by sorry\n"
                            "theorem eq_hard : 0 = 1 := by sorry\n"
                        ),
                    },
                )
                self.assertEqual(r_multi_eq.status_code, 200, r_multi_eq.text)
                self.assertEqual(
                    sorted(t["name"] for t in r_multi_eq.json()["targets"]),
                    ["eq_hard", "helper_ok"],
                )
                r_omit = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_multi_eq",
                        "candidates": [{"id": "omit", "code": "theorem helper_ok : True := trivial\n"}],
                    },
                )
                self.assertEqual(r_omit.json()["results"][0]["status"], "rejected")

                # 13. Precompiled spec omitting allowed_axioms respects explicit req.allowed_axioms=[]
                r_omit_ax = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_omit_ax",
                        "allowed_axioms": [],
                        "spec": {
                            "protocol": "lean_rl_delta/1",
                            "problem_id": "p_omit_ax",
                            "names": [["a"], ["s", 0, "goal_oa"], ["s", 0, "True"]],
                            "levels": [],
                            "exprs": [["co", 2, []]],
                            "targets": [
                                {"name": 1, "kind": "thm", "lparams": [], "type": 0, "allow_negation": False}
                            ],
                            "locked_defs": [],
                        },
                    },
                )
                self.assertEqual(r_omit_ax.status_code, 200, r_omit_ax.text)
                self.assertEqual(r_omit_ax.json()["allowed_axioms"], [])

                # 14. Explicit locked_defs on sorry-bodied def under allow_def_holes=True -> 422
                r_lock_sorry = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_lock_sorry",
                        "challenge_code": "def holeD : Nat := sorry\ntheorem t_hd : holeD = 0 := by sorry\n",
                        "target_name": "t_hd",
                        "locked_defs": ["holeD"],
                        "allow_def_holes": True,
                    },
                )
                self.assertEqual(r_lock_sorry.status_code, 422, r_lock_sorry.text)
                self.assertIn("locked_decl_uses_sorry", r_lock_sorry.text)

                # 15. allow_negation=True with def target -> 422
                r_neg_def = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_neg_def",
                        "challenge_code": "def dtarget : Nat := 1\n",
                        "targets": [{"name": "dtarget", "kind": "def", "allow_negation": True}],
                    },
                )
                self.assertEqual(r_neg_def.status_code, 422, r_neg_def.text)

                # 16. Quoted «[anonymous]» target round-trips without colliding with Name.anonymous
                r_anon = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_anon_lit",
                        "challenge_code": "theorem «[anonymous]» : True := by sorry\n",
                        "target_name": "«[anonymous]»",
                    },
                )
                self.assertEqual(r_anon.status_code, 200, r_anon.text)
                self.assertEqual(r_anon.json()["targets"][0]["name"], "«[anonymous]»")
                r_anon_chk = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_anon_lit",
                        "candidates": [{"id": "a_ok", "code": "theorem «[anonymous]» : True := trivial\n"}],
                    },
                )
                self.assertEqual(r_anon_chk.json()["results"][0]["status"], "accepted", r_anon_chk.text)

    async def test_parity_hardening_and_turbo_tier1_live(self) -> None:
        """Live Lean 4.34 regression tests for every multi-model audit catch + Step 11-13 Tier-1 turbo port."""
        import asyncio
        import json
        import subprocess

        # 1. Raw export defaults to OFF when env var is unset
        saved_raw = os.environ.pop("LEAN_RL_ALLOW_RAW_EXPORT", None)
        try:
            svc_default = RLCheckerService(
                repo_root=BASE_DIR,
                project_dir=self.tmp_path,
                lean_version="v4.34.0-rc1",
                base_imports=("Init",),
                tier1_workers=2,
                tier2_workers=1,
            )
            self.assertFalse(svc_default.allow_raw_export)
            # Strict TCB env split: stock_env strips LD_PRELOAD/LD_LIBRARY_PATH
            self.assertNotIn("LD_PRELOAD", svc_default.stock_env)
            self.assertNotIn("LD_LIBRARY_PATH", svc_default.stock_env)
            self.assertEqual(svc_default.stock_env.get("MIMALLOC_PURGE_DELAY"), "-1")
        finally:
            if saved_raw is not None:
                os.environ["LEAN_RL_ALLOW_RAW_EXPORT"] = saved_raw

        # Single Tier-2 worker so all 300 heartbeat-reset checks hit the EXACT SAME thread!
        os.environ["LEAN_RL_TIER2_WORKERS"] = "1"
        os.environ["LEAN_RL_PREWARM_TIER2"] = "1"
        os.environ["LEAN_RL_TIER1_WORKERS"] = "2"
        os.environ["LEAN_RL_PREWARM_TIER1"] = "1"
        os.environ["LEAN_RL_PREFIX_CACHE_DOCS"] = "4"

        cfg = Settings(
            host="127.0.0.1",
            port=8010,
            repl_path=self.mock_repl,
            project_dir=self.tmp_path,
            max_repls=2,
            max_repl_uses=-1,
            max_repl_mem=12,
            init_repls={},
        )
        spec = _MockSpec(
            repl_bin=sys.executable,
            project_dir=str(self.tmp_path),
            args=(str(self.mock_repl), str(self.count_file)),
            env=dict(os.environ),
        )
        rl_svc = RLCheckerService(
            repo_root=BASE_DIR,
            project_dir=self.tmp_path,
            lean_version="v4.34.0-rc1",
            base_imports=("Init",),
            tier1_workers=2,
            tier2_workers=1,
        )
        app = create_app(cfg, launch_spec_override=spec, rl_service_override=rl_svc)
        async with app.router.lifespan_context(app):
            svc: RLCheckerService = app.state.rl_service
            transport = httpx.ASGITransport(app=app)
            async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                # 2. autoImplicit=false persisted in registered problem options & spec_digest varies by problem_id/options
                r_triv = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_hb", "challenge_code": "theorem t_hb : True := by sorry\n"},
                )
                self.assertEqual(r_triv.status_code, 200, r_triv.text)
                self.assertEqual(r_triv.json()["options"].get("autoImplicit"), False)
                d_hb = r_triv.json()["spec_digest"]

                r_triv2 = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_hb_other", "challenge_code": "theorem t_hb : True := by sorry\n"},
                )
                self.assertEqual(r_triv2.status_code, 200, r_triv2.text)
                self.assertNotEqual(d_hb, r_triv2.json()["spec_digest"])

                # 3. Warm Tier-2 C++ kernel heartbeat reset: 300 replays on ONE Tier-2 worker with max_heartbeats=1!
                # First get one valid export from Tier-1, then replay it 300 times on the single Tier-2 worker.
                t1_w = await svc._acquire_tier1(timeout=10.0)
                t1_exp = await t1_w.request(
                    {"op": "elab_export", "code": "theorem t_hb : True := True.intro\n", "target_names": ["t_hb"]},
                    timeout=15.0,
                    expected_op="elab_export",
                )
                await svc._release_tier1(t1_w)
                self.assertTrue(t1_exp["tier1_passed"], t1_exp)
                valid_export = t1_exp["export"]
                for batch_i in range(6):
                    r_burst = await client.post(
                        "/rl/check",
                        json={
                            "problem_id": "p_hb",
                            "tier2_max_heartbeats": 1,
                            "candidates": [
                                {"id": f"hb_{batch_i}_{k}", "raw_export": valid_export}
                                for k in range(50)
                            ],
                        },
                    )
                    self.assertEqual(r_burst.status_code, 200, r_burst.text)
                    for item in r_burst.json()["results"]:
                        self.assertEqual(item["status"], "accepted", item)

                # 4. Nested inductive ReviewRose: honest passes, stripping ReviewRose.rec_1 is rejected!
                r_rose = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_rose",
                        "challenge_code": (
                            "inductive ReviewRose where\n"
                            "  | node : List ReviewRose → ReviewRose\n"
                            "theorem rose_ok : True := by sorry\n"
                        ),
                        "target_name": "rose_ok",
                    },
                )
                self.assertEqual(r_rose.status_code, 200, r_rose.text)
                self.assertIn("ReviewRose.rec_1", r_rose.json()["locked_defs"])
                rose_cand = (
                    "inductive ReviewRose where\n"
                    "  | node : List ReviewRose → ReviewRose\n"
                    "theorem rose_ok : True := trivial\n"
                )
                r_rose_ok = await client.post(
                    "/rl/check",
                    json={"problem_id": "p_rose", "candidates": [{"id": "ok", "code": rose_cand}]},
                )
                self.assertEqual(r_rose_ok.json()["results"][0]["status"], "accepted", r_rose_ok.text)

                # Export ReviewRose via Tier-1, strip ReviewRose.rec_1, submit to Tier-2 on p_hb (unrelated target!)
                t1_w2 = await svc._acquire_tier1(timeout=10.0)
                t1_rose = await t1_w2.request(
                    {
                        "op": "elab_export",
                        "code": (
                            "inductive ReviewRose where\n"
                            "  | node : List ReviewRose → ReviewRose\n"
                            "theorem t_hb : True := True.intro\n"
                        ),
                        "target_names": ["t_hb"],
                    },
                    timeout=15.0,
                    expected_op="elab_export",
                )
                await svc._release_tier1(t1_w2)
                self.assertTrue(t1_rose["tier1_passed"], t1_rose)
                rose_exp = dict(t1_rose["export"])
                names_tbl = rose_exp["names"]
                rec1_idx = next(
                    i for i, row in enumerate(names_tbl)
                    if row[0] == "s" and row[2] == "rec_1"
                )
                rose_exp["decls"] = [d for d in rose_exp["decls"] if d["name"] != rec1_idx]
                r_rose_strip = await client.post(
                    "/rl/check",
                    json={"problem_id": "p_hb", "candidates": [{"id": "strip_rec1", "raw_export": rose_exp}]},
                )
                rs = r_rose_strip.json()["results"][0]
                self.assertEqual(rs["status"], "invalid_export", rs)
                self.assertIn("missing_delta_recursor:ReviewRose.rec_1", rs["reasons"][0], rs)

                # 5. BinderInfo spoof on kernel-generated recursor caught by recValStructEq!
                t1_w3 = await svc._acquire_tier1(timeout=10.0)
                t1_wrap = await t1_w3.request(
                    {
                        "op": "elab_export",
                        "code": "inductive WrapBI where\n  | mk (x : Nat) : WrapBI\ntheorem t_hb : True := True.intro\n",
                        "target_names": ["t_hb"],
                    },
                    timeout=15.0,
                    expected_op="elab_export",
                )
                await svc._release_tier1(t1_w3)
                self.assertTrue(t1_wrap["tier1_passed"], t1_wrap)
                bi_exp = json.loads(json.dumps(t1_wrap["export"]))
                # Flip BinderInfo ("d" <-> "i") on WrapBI.rec's forallE type node (derived BEq ignored this!)
                rec_decl = next(d for d in bi_exp["decls"] if d["kind"] == "rec")
                rec_ty_row = bi_exp["exprs"][rec_decl["type"]]
                self.assertEqual(rec_ty_row[0], "fa", rec_ty_row)
                rec_ty_row[4] = "d" if rec_ty_row[4] != "d" else "i"
                r_bi = await client.post(
                    "/rl/check",
                    json={"problem_id": "p_hb", "candidates": [{"id": "bi_spoof", "raw_export": bi_exp}]},
                )
                bi_res = r_bi.json()["results"][0]
                self.assertEqual(bi_res["status"], "rejected", bi_res)
                self.assertIn("invalid_recursor", bi_res["reasons"][0], bi_res)

                # 6. JSON scientific-notation bomb (1e4000000000) rejected cleanly without OOM/crash
                r_sci = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_hb",
                        "candidates": [
                            {
                                "id": "sci_bomb",
                                "raw_export": '{"protocol":"lean_rl_delta/1","names":[],"levels":[],"exprs":[["bv",1e4000000000]],"decls":[]}',
                            }
                        ],
                    },
                )
                sci_res = r_sci.json()["results"][0]
                self.assertEqual(sci_res["status"], "invalid_export", sci_res)
                self.assertIn("json_exponent_or_float_forbidden", sci_res["reasons"][0], sci_res)

                # 7. Pre-replay Lean.reduceBool denylist fires BEFORE addDeclCore
                r_rb = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_hb",
                        "candidates": [
                            {
                                "id": "pre_reduce_bool",
                                "raw_export": {
                                    "protocol": "lean_rl_delta/1",
                                    "names": [
                                        ["a"], ["s", 0, "t_hb"], ["s", 0, "True"],
                                        ["s", 0, "Lean"], ["s", 3, "reduceBool"],
                                    ],
                                    "levels": [],
                                    "exprs": [["co", 2, []], ["co", 4, []]],
                                    "decls": [
                                        {"key": 1, "name": 1, "kind": "thm", "lparams": [], "type": 0, "value": 1, "all": [1]}
                                    ],
                                },
                            }
                        ],
                    },
                )
                rb_res = r_rb.json()["results"][0]
                self.assertEqual(rb_res["status"], "rejected", rb_res)
                self.assertIn("forbidden_primitive_before_replay", rb_res["reasons"][0], rb_res)

                # 8. Composite partial `def n := Nat.succ (by sorry)` rejected under allow_def_holes=True,
                #    while direct `def h (x : Nat) : Nat := by sorry` is accepted!
                r_part_hole = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_part_hole",
                        "challenge_code": (
                            "def partN : Nat := Nat.succ (by sorry)\n"
                            "theorem t_part : partN = 1 := by sorry\n"
                        ),
                        "target_name": "t_part",
                        "allow_def_holes": True,
                    },
                )
                self.assertEqual(r_part_hole.status_code, 422, r_part_hole.text)
                self.assertIn("locked_decl_uses_sorry", r_part_hole.text)

                r_lam_hole = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_lam_hole",
                        "challenge_code": (
                            "def lamHole (x : Nat) : Nat := by sorry\n"
                            "theorem t_lam : lamHole 0 = 1 := by sorry\n"
                        ),
                        "target_name": "t_lam",
                        "allow_def_holes": True,
                    },
                )
                self.assertEqual(r_lam_hole.status_code, 200, r_lam_hole.text)
                self.assertEqual(r_lam_hole.json()["open_holes"], ["lamHole"])

                # 9. Top-level user `theorem _aux_claim` is NOT dropped by isAuxHelperName
                r_aux = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_aux_user",
                        "challenge_code": (
                            "theorem headline : True := by sorry\n"
                            "theorem _aux_claim : True := trivial\n"
                        ),
                    },
                )
                self.assertEqual(r_aux.status_code, 200, r_aux.text)
                self.assertEqual(
                    sorted(t["name"] for t in r_aux.json()["targets"]),
                    ["_aux_claim", "headline"],
                )

                # 10. Large Name.num (> 2^53) lossless string encoding & decoding
                r_bignum = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_hb",
                        "candidates": [
                            {
                                "id": "big_num_name",
                                "raw_export": {
                                    "protocol": "lean_rl_delta/1",
                                    "names": [
                                        ["a"], ["n", 0, "18446744073709551617"],
                                        ["s", 0, "True"], ["s", 2, "intro"], ["s", 0, "t_hb"],
                                    ],
                                    "levels": [],
                                    "exprs": [["co", 2, []], ["co", 3, []]],
                                    "decls": [
                                        {"key": 1, "name": 1, "kind": "thm", "lparams": [], "type": 0, "value": 1, "all": [1]},
                                        {"key": 4, "name": 4, "kind": "thm", "lparams": [], "type": 0, "value": 1, "all": [4]},
                                    ],
                                },
                            }
                        ],
                    },
                )
                self.assertEqual(r_bignum.json()["results"][0]["status"], "accepted", r_bignum.text)

                # 11. Tab-import `import\tEvil` rejected at broker; `dsimproc_decl` retires Tier-1 worker
                r_tab = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_hb",
                        "candidates": [{"id": "tab_imp", "code": "import\tEvil\ntheorem t_hb : True := trivial\n"}],
                    },
                )
                tab_res = r_tab.json()["results"][0]
                self.assertEqual(tab_res["status"], "rejected", tab_res)
                self.assertEqual(tab_res["reasons"], ["malformed_or_unsupported_header"])

                kills_before = svc.metrics.tier1_kills_total
                r_dsp = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_hb",
                        "candidates": [
                            {
                                "id": "dsp_taint",
                                "code": "def dsimproc_decl : Nat := 1\ntheorem t_hb : True := trivial\n",
                            }
                        ],
                    },
                )
                self.assertEqual(r_dsp.status_code, 200)
                self.assertGreaterEqual(svc.metrics.tier1_kills_total, kills_before + 1)

                # 12. Tier-1 sound prefix reuse across 2 multi-command candidates sharing a helper def:
                #     BOTH must pass Tier-2 (proving delta is ALWAYS diffed vs original baseEnv!)
                r_pref_reg = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_pref",
                        "challenge_code": (
                            "def sharedPrefHelper (n : Nat) : Nat := n + 41 + 1\n"
                            "theorem pref_goal (n : Nat) : sharedPrefHelper n = n + 42 := by sorry\n"
                        ),
                    },
                )
                self.assertEqual(r_pref_reg.status_code, 200, r_pref_reg.text)
                pref_c1 = (
                    "def sharedPrefHelper (n : Nat) : Nat := n + 41 + 1\n"
                    "theorem sharedPrefAux (n : Nat) : sharedPrefHelper n = n + 42 := rfl\n"
                    "theorem pref_goal (n : Nat) : sharedPrefHelper n = n + 42 := sharedPrefAux n\n"
                )
                pref_c2 = (
                    "def sharedPrefHelper (n : Nat) : Nat := n + 41 + 1\n"
                    "theorem sharedPrefAux (n : Nat) : sharedPrefHelper n = n + 42 := rfl\n"
                    "theorem pref_goal (n : Nat) : sharedPrefHelper n = n + 42 := by exact sharedPrefAux n\n"
                )
                r_p1 = await client.post(
                    "/rl/check",
                    json={"problem_id": "p_pref", "candidates": [{"id": "p1", "code": pref_c1}]},
                )
                r_p2 = await client.post(
                    "/rl/check",
                    json={"problem_id": "p_pref", "candidates": [{"id": "p2", "code": pref_c2}]},
                )
                self.assertEqual(r_p1.json()["results"][0]["status"], "accepted", r_p1.text)
                self.assertEqual(r_p2.json()["results"][0]["status"], "accepted", r_p2.text)

                # Verify Tier-1 prefix cache actually recorded >= 1 hit via `stats` op!
                w_stat = await svc._acquire_tier1(
                    timeout=5.0,
                    scope_key=f"p_pref:{r_pref_reg.json()['spec_digest']}",
                )
                st_resp = await w_stat.request({"op": "stats"}, timeout=5.0, expected_op="stats")
                await svc._release_tier1(w_stat)
                self.assertGreaterEqual(st_resp.get("prefix_cache_hits", 0), 1, st_resp)
                self.assertGreaterEqual(st_resp.get("prefix_cache_reused_cmds", 0), 2, st_resp)

                # 13. Direct Tier-2 empty `spec_digest` rejection check
                t2_proc = subprocess.Popen(
                    [str(svc.tier2_bin), "--imports", "Init"],
                    env=svc.stock_env,
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                try:
                    assert t2_proc.stdin and t2_proc.stdout
                    prob_obj = svc.registry.get("p_hb")
                    assert prob_obj is not None
                    t2_proc.stdin.write(
                        json.dumps({"rid": "r1", "op": "register_target", "spec": prob_obj.spec_json, "replace": True}) + "\n"
                    )
                    t2_proc.stdin.flush()
                    r_reg_t2 = json.loads(t2_proc.stdout.readline())
                    self.assertTrue(r_reg_t2["ok"], r_reg_t2)

                    # Empty spec_digest on check_delta MUST be rejected (never skipped!)
                    t2_proc.stdin.write(
                        json.dumps({
                            "rid": "r2",
                            "op": "check_delta",
                            "problem_id": "p_hb",
                            "spec_digest": "",
                            "export": valid_export,
                        }) + "\n"
                    )
                    t2_proc.stdin.flush()
                    r_empty_dig = json.loads(t2_proc.stdout.readline())
                    self.assertEqual(r_empty_dig["status"], "rejected", r_empty_dig)
                    self.assertIn("missing_spec_digest", r_empty_dig["reasons"][0], r_empty_dig)
                finally:
                    t2_proc.terminate()
                    t2_proc.wait(timeout=5)

    async def test_bwrap_fail_closed_and_lpt_ordering(self) -> None:
        from unittest.mock import patch
        from server.header_parser import RoutingMode, parse_lean_snippet
        from server.rl_models import RLCandidateIn
        from server.rl_registry import compute_spec_digest
        from server.rl_workers import RLSubprocessWorker, RLWorkerError, _bounded_lpt_band_key

        # 1. Fail-closed bwrap when requested & missing
        w = RLSubprocessWorker(
            role="tier1",
            bin_path=Path("/bin/true"),
            base_imports=("Init",),
            env={},
            use_bwrap=True,
            bwrap_required=True,
            project_dir=str(self.tmp_path),
        )
        with patch("server.rl_workers.shutil.which", return_value=None):
            with self.assertRaises(RLWorkerError) as ctx:
                await w.start(startup_timeout=2.0)
            self.assertIn("bwrap_required_but_unavailable", str(ctx.exception))

        # 2. Lone CR & tab in header fall back to WHOLE_FILE_FRESH (and are rejected by RL broker)
        self.assertEqual(parse_lean_snippet("import\tEvil\ntheorem t : True := trivial\n").routing_mode, RoutingMode.WHOLE_FILE_FRESH)
        self.assertEqual(parse_lean_snippet("import Init\rtheorem t : True := trivial\n").routing_mode, RoutingMode.WHOLE_FILE_FRESH)

        # 3. compute_spec_digest varies with problem_id and options
        dummy_spec = {"protocol": "lean_rl_delta/1", "names": [], "levels": [], "exprs": [], "targets": []}
        d1 = compute_spec_digest(base_imports=["Init"], spec_json=dummy_spec, problem_id="a", options={"autoImplicit": False})
        d2 = compute_spec_digest(base_imports=["Init"], spec_json=dummy_spec, problem_id="b", options={"autoImplicit": False})
        d3 = compute_spec_digest(base_imports=["Init"], spec_json=dummy_spec, problem_id="a", options={"autoImplicit": True})
        self.assertEqual(len({d1, d2, d3}), 3)

        # 4. Bounded-LPT ordering puts light proofs ahead of heavy/tainted candidates
        cands = [
            RLCandidateIn(id="heavy_loop", code="#eval show IO Unit from do while true do pure ()"),
            RLCandidateIn(id="light_short", code="theorem t : True := trivial"),
            RLCandidateIn(id="light_omega", code="theorem t : True := by omega; omega; omega; omega"),
        ]
        ordered = [cands[i].id for i in sorted(range(len(cands)), key=lambda i: _bounded_lpt_band_key(cands[i], i))]
        self.assertEqual(ordered[0], "light_omega")
        self.assertEqual(ordered[-1], "heavy_loop")

    async def test_audit_regressions_tcb_and_broker(self) -> None:
        import asyncio
        import subprocess
        from unittest.mock import patch

        from server.rl_models import RLCandidateIn, RLCheckRequest, RLRegisterRequest
        from server.rl_workers import RLSubprocessWorker

        app = self._make_app()
        async with app.router.lifespan_context(app):
            svc: RLCheckerService = app.state.rl_service
            transport = httpx.ASGITransport(app=app)
            async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                # Health fingerprint matches /rl/register and /rl/check headers
                r_health = await client.get("/health")
                self.assertEqual(r_health.status_code, 200)
                health_fp = r_health.headers.get("x-leanpool-fingerprint", "")
                self.assertTrue(health_fp.startswith("b2b128:"), r_health.headers)
                r_ready = await client.get("/health/ready")
                self.assertEqual(r_ready.status_code, 200)
                self.assertEqual(r_ready.json()["state"], "ready")
                self.assertTrue(r_ready.json().get("rl_ready"))

                # P0.1: Precompiled spec with allowed_axioms=null + request allowed_axioms=[] keeps empty list
                r_base_g = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_p01_src", "challenge_code": "theorem g : True := True.intro\n"},
                )
                self.assertEqual(r_base_g.status_code, 200, r_base_g.text)
                self.assertEqual(r_base_g.headers.get("x-leanpool-fingerprint"), health_fp)
                self.assertEqual(r_base_g.headers.get("x-lean-rl-env-id"), svc.env_id)
                base_spec = dict(svc.registry.get("p_p01_src").spec_json)  # type: ignore[union-attr]

                null_ax_spec = {**base_spec, "allowed_axioms": None}
                r_null_empty = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_p01_null_empty", "spec": null_ax_spec, "allowed_axioms": []},
                )
                self.assertEqual(r_null_empty.status_code, 200, r_null_empty.text)
                self.assertEqual(r_null_empty.json()["allowed_axioms"], [])

                conflict_spec = {**base_spec, "allowed_axioms": ["propext"]}
                r_ax_conflict = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_p01_conflict", "spec": conflict_spec, "allowed_axioms": []},
                )
                self.assertEqual(r_ax_conflict.status_code, 422, r_ax_conflict.text)
                self.assertIn("spec_allowed_axioms_mismatch", r_ax_conflict.text)

                omit_ax_spec = {k: v for k, v in base_spec.items() if k != "allowed_axioms"}
                r_omit_def = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_p01_def", "spec": omit_ax_spec},
                )
                r_null_def = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_p01_def", "spec": null_ax_spec},
                )
                self.assertEqual(r_omit_def.status_code, 200, r_omit_def.text)
                self.assertEqual(r_null_def.status_code, 200, r_null_def.text)
                self.assertEqual(r_omit_def.json()["spec_digest"], r_null_def.json()["spec_digest"])

                # P0.2 & P1.4: Provenance-based target selection & locking
                r_child = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_g_child",
                        "challenge_code": (
                            "theorem g : True := trivial\n"
                            "theorem g.child : True := trivial\n"
                            "theorem other : True := g.child\n"
                        ),
                    },
                )
                self.assertEqual(r_child.status_code, 200, r_child.text)
                self.assertEqual(
                    sorted(t["name"] for t in r_child.json()["targets"]),
                    ["g", "g.child", "other"],
                )

                r_eq1 = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_g_eq1",
                        "challenge_code": "theorem g : True := by sorry\ntheorem g.eq_1 : True := by sorry\n",
                    },
                )
                self.assertEqual(r_eq1.status_code, 200, r_eq1.text)
                self.assertEqual(sorted(t["name"] for t in r_eq1.json()["targets"]), ["g", "g.eq_1"])

                r_ns_hole = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_ns_hole",
                        "challenge_code": (
                            "theorem g : True := trivial\n"
                            "namespace g\n"
                            "def threshold : Nat := by sorry\n"
                            "end g\n"
                        ),
                    },
                )
                self.assertEqual(r_ns_hole.status_code, 422, r_ns_hole.text)
                self.assertIn("def_holes_not_allowed", r_ns_hole.text)

                r_comp_app = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_comp_app",
                        "challenge_code": (
                            "def partApp (x : Nat) : Nat := (sorry : Nat → Nat) (x + 1)\n"
                            "theorem t_pa : partApp 0 = 0 := by sorry\n"
                        ),
                        "target_name": "t_pa",
                        "allow_def_holes": True,
                    },
                )
                self.assertEqual(r_comp_app.status_code, 422, r_comp_app.text)
                self.assertIn("locked_decl_uses_sorry", r_comp_app.text)

                # Structure with allowed_axioms=[] does not drag in generated Wrap.mk.inj / injEq
                r_wrap = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_wrap_noax",
                        "challenge_code": (
                            "structure Wrap where\n"
                            "  n : Nat\n"
                            "theorem g (n : Nat) : (Wrap.mk n).n = n := rfl\n"
                        ),
                        "allowed_axioms": [],
                    },
                )
                self.assertEqual(r_wrap.status_code, 200, r_wrap.text)
                self.assertEqual([t["name"] for t in r_wrap.json()["targets"]], ["g"])
                r_wrap_chk = await client.post(
                    "/rl/check",
                    json={
                        "problem_id": "p_wrap_noax",
                        "candidates": [
                            {
                                "id": "w_ok",
                                "code": "structure Wrap where\n  n : Nat\ntheorem g (n : Nat) : (Wrap.mk n).n = n := rfl\n",
                            }
                        ],
                    },
                )
                self.assertEqual(r_wrap_chk.status_code, 200, r_wrap_chk.text)
                self.assertEqual(r_wrap_chk.headers.get("x-leanpool-fingerprint"), health_fp)
                self.assertEqual(r_wrap_chk.json()["results"][0]["status"], "accepted", r_wrap_chk.text)

                # Nested `let rec` inside theorem proof is excluded from automatic targets
                r_letrec = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_letrec",
                        "challenge_code": (
                            "theorem outer : True := by\n"
                            "  let rec go (n : Nat) : True := match n with | 0 => trivial | k + 1 => go k\n"
                            "  exact go 1\n"
                        ),
                    },
                )
                self.assertEqual(r_letrec.status_code, 200, r_letrec.text)
                self.assertEqual([t["name"] for t in r_letrec.json()["targets"]], ["outer"])

                # P1.5: Incompatible target kinds rejected at registration time
                r_op_target_deny = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_op_t_deny",
                        "challenge_code": "opaque h : Nat := 0\n",
                        "targets": [{"name": "h", "kind": "opaque"}],
                        "allow_opaque": False,
                    },
                )
                self.assertEqual(r_op_target_deny.status_code, 422, r_op_target_deny.text)
                self.assertIn("target_opaque_forbidden", r_op_target_deny.text)

                r_op_target_ok = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_op_t_ok",
                        "challenge_code": "opaque h : Nat := 0\n",
                        "targets": [{"name": "h", "kind": "opaque"}],
                        "allow_opaque": True,
                    },
                )
                self.assertEqual(r_op_target_ok.status_code, 200, r_op_target_ok.text)

                r_ax_target = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_ax_t_deny",
                        "challenge_code": "axiom h : True\n",
                        "targets": [{"name": "h", "kind": "axiom"}],
                    },
                )
                self.assertEqual(r_ax_target.status_code, 422, r_ax_target.text)
                self.assertIn("target_axiom_forbidden", r_ax_target.text)

                # P1.6: Effective options post-override & reload round-trip produce identical spec_digest
                r_opt_def = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_opt_rt", "challenge_code": "theorem g : True := trivial\n"},
                )
                self.assertEqual(r_opt_def.status_code, 200, r_opt_def.text)
                self.assertEqual(
                    r_opt_def.json()["options"],
                    {"Elab.async": False, "autoImplicit": False, "debug.skipKernelTC": False},
                )
                d_rt = r_opt_def.json()["spec_digest"]

                r_opt_async = await client.post(
                    "/rl/register",
                    json={
                        "problem_id": "p_opt_rt",
                        "challenge_code": "theorem g : True := trivial\n",
                        "options": {"Elab.async": True},
                    },
                )
                self.assertEqual(r_opt_async.status_code, 200, r_opt_async.text)
                self.assertEqual(r_opt_async.json()["spec_digest"], d_rt)
                self.assertEqual(r_opt_async.json()["options"]["Elab.async"], False)

                saved_rt_spec = dict(svc.registry.get("p_opt_rt").spec_json)  # type: ignore[union-attr]
                r_opt_reload = await client.post(
                    "/rl/register",
                    json={"problem_id": "p_opt_rt", "spec": saved_rt_spec},
                )
                self.assertEqual(r_opt_reload.status_code, 200, r_opt_reload.text)
                self.assertEqual(r_opt_reload.json()["spec_digest"], d_rt)
                self.assertEqual(r_opt_reload.json()["options"], r_opt_def.json()["options"])

                # P1.9: Challenge & candidate import validation parity with non-Mathlib base_imports
                saved_closure = svc.mathlib_closure_modules
                svc.mathlib_closure_modules = frozenset({"Mathlib", "Mathlib.Algebra"})
                try:
                    r_imp_reg = await client.post(
                        "/rl/register",
                        json={
                            "problem_id": "p_imp_parity",
                            "challenge_code": "import Mathlib\ntheorem g : True := trivial\n",
                        },
                    )
                    self.assertEqual(r_imp_reg.status_code, 422, r_imp_reg.text)
                    self.assertIn("challenge_import_not_in_base:Mathlib", r_imp_reg.text)
                finally:
                    svc.mathlib_closure_modules = saved_closure

        # P0.3: Different imported .olean module contents produce distinct env_id & spec_digest
        lean_sysroot = svc.stock_env.get("LEAN_SYSROOT", "")
        lean_exe = Path(lean_sysroot) / "bin" / "lean" if lean_sysroot else Path("lean")
        if lean_exe.is_file():
            with tempfile.TemporaryDirectory() as otd:
                od = Path(otd)
                d1, d2 = od / "m1", od / "m2"
                d1.mkdir()
                d2.mkdir()
                (d1 / "ReviewBase.lean").write_text("def k : Nat := 1\n", encoding="utf-8")
                (d2 / "ReviewBase.lean").write_text("def k : Nat := 2\n", encoding="utf-8")
                for mod_dir in (d1, d2):
                    proc = subprocess.run(
                        [str(lean_exe), "-R", str(mod_dir), "-o", str(mod_dir / "ReviewBase.olean"), str(mod_dir / "ReviewBase.lean")],
                        env=svc.stock_env,
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    self.assertEqual(proc.returncode, 0, proc.stderr)

                digests: list[str] = []
                env_ids: list[str] = []
                specs: list[dict[str, Any]] = []
                for mod_dir in (d1, d2):
                    svc_mod = RLCheckerService(
                        repo_root=BASE_DIR,
                        project_dir=mod_dir,
                        lean_version="v4.34.0-rc1",
                        base_imports=("ReviewBase",),
                        tier1_workers=1,
                        tier2_workers=1,
                    )
                    svc_mod.stock_env["LEAN_PATH"] = f"{mod_dir}:{svc_mod.stock_env.get('LEAN_PATH', '')}".rstrip(":")
                    svc_mod.tier1_env["LEAN_PATH"] = svc_mod.stock_env["LEAN_PATH"]
                    try:
                        await svc_mod.start()
                        prob_m = await svc_mod.register_problem(
                            RLRegisterRequest(problem_id="p_env", challenge_code="theorem g : k = k := rfl\n")
                        )
                        digests.append(prob_m.spec_digest)
                        env_ids.append(svc_mod.env_id)
                        specs.append(dict(prob_m.spec_json))
                    finally:
                        await svc_mod.close()

                self.assertNotEqual(env_ids[0], env_ids[1])
                self.assertNotEqual(digests[0], digests[1])

                # Cross-env precompiled spec reload must be rejected
                svc_mod2 = RLCheckerService(
                    repo_root=BASE_DIR,
                    project_dir=d2,
                    lean_version="v4.34.0-rc1",
                    base_imports=("ReviewBase",),
                    tier1_workers=1,
                    tier2_workers=1,
                )
                svc_mod2.stock_env["LEAN_PATH"] = f"{d2}:{svc_mod2.stock_env.get('LEAN_PATH', '')}".rstrip(":")
                svc_mod2.tier1_env["LEAN_PATH"] = svc_mod2.stock_env["LEAN_PATH"]
                try:
                    await svc_mod2.start()
                    with self.assertRaises(ValueError) as ctx:
                        await svc_mod2.register_problem(RLRegisterRequest(problem_id="p_env_x", spec=specs[0]))
                    self.assertIn("spec_env_id_mismatch", str(ctx.exception))
                finally:
                    await svc_mod2.close()

        # P1.8: Cancellation inside try_soft_cancel must NOT strand Tier-1 worker
        svc_c = RLCheckerService(
            repo_root=BASE_DIR,
            project_dir=self.tmp_path,
            lean_version="v4.34.0-rc1",
            base_imports=("Init",),
            tier1_workers=1,
            tier2_workers=1,
        )
        soft_entered = asyncio.Event()
        closed_workers: list[int] = []

        class _MockT1Worker(RLSubprocessWorker):
            def __init__(self, wid: int, fail_timeout: bool) -> None:
                super().__init__(role="tier1", bin_path=Path("/bin/true"), base_imports=("Init",), env={}, worker_id=wid, slot_id=0)
                self._fail_timeout = fail_timeout
                self._alive = True

            @property
            def is_alive(self) -> bool:
                return self._alive and not self._closed

            async def start(self, startup_timeout: float = 60.0, *, include_olean_paths: bool = False) -> None:
                self._alive = True

            async def request(self, payload: dict[str, Any], *, timeout: float, max_rss_kb: int = 0, expected_op: str | None = None) -> dict[str, Any]:
                self.last_rid = "mock-rid"
                if self._fail_timeout:
                    raise asyncio.TimeoutError()
                return {"ok": True, "op": "elab_export", "tier1_passed": False, "fast_reject_reason": "mock_ok"}

            async def try_soft_cancel(self, rid: str | None, *, ack_timeout: float = 0.15) -> bool:
                soft_entered.set()
                await asyncio.sleep(10.0)
                return True

            async def close(self) -> None:
                self._closed = True
                self._alive = False
                closed_workers.append(self.worker_id)

        w_bad = _MockT1Worker(0, fail_timeout=True)
        w_good = _MockT1Worker(1, fail_timeout=False)
        svc_c._t1_all.add(w_bad)
        svc_c._t1_idle.append(w_bad)
        svc_c._t1_free_slots.clear()
        svc_c._new_worker = lambda role, is_burst=False: w_good  # type: ignore[method-assign]
        from server.rl_registry import RegisteredProblem

        dummy_prob = RegisteredProblem(
            problem_id="p_cancel", spec_digest="b2b128:test", base_imports=("Init",),
            targets=({"name": "g", "kind": "thm"},), locked_defs=(), open_holes=(),
            has_def_holes=False, allowed_axioms=(), allow_opaque=False, spec_json={}, options={},
        )
        svc_c.registry.put(dummy_prob)
        req_c = RLCheckRequest(problem_id="p_cancel", candidates=[RLCandidateIn(id="c1", code="theorem g : True := trivial\n")])
        task = asyncio.create_task(svc_c.check_batch(req_c))
        await asyncio.wait_for(soft_entered.wait(), timeout=2.0)
        task.cancel()
        with self.assertRaises(asyncio.CancelledError):
            await task
        await asyncio.gather(*list(svc_c._cleanup_tasks), return_exceptions=True)
        await asyncio.gather(*list(svc_c._bg_tasks), return_exceptions=True)
        self.assertIn(0, closed_workers)
        self.assertNotIn(w_bad, svc_c._t1_all)
        _, next_res = await svc_c.check_batch(req_c)
        self.assertEqual(next_res[0].status, "rejected")
        self.assertEqual(len(svc_c._t1_burst_all), 0)
        await svc_c.close()

        # P1.10: /health/ready returns 503 when configured RL roles fail startup
        rl_fail = RLCheckerService(
            repo_root=BASE_DIR,
            project_dir=self.tmp_path,
            lean_version="v4.34.0-rc1",
            base_imports=("Init",),
            tier1_workers=1,
            tier2_workers=1,
        )
        cfg_fail = Settings(
            host="127.0.0.1", port=8010, repl_path=self.mock_repl, project_dir=self.tmp_path,
            max_repls=1, max_repl_uses=-1, max_repl_mem=12, init_repls={},
        )
        spec_fail = _MockSpec(
            repl_bin=sys.executable, project_dir=str(self.tmp_path),
            args=(str(self.mock_repl), str(self.count_file)), env=dict(os.environ),
        )
        app_fail = create_app(cfg_fail, launch_spec_override=spec_fail, rl_service_override=rl_fail)
        with patch.object(RLSubprocessWorker, "start", side_effect=RuntimeError("boom")):
            async with app_fail.router.lifespan_context(app_fail):
                transport_f = httpx.ASGITransport(app=app_fail)
                async with httpx.AsyncClient(transport=transport_f, base_url="http://test") as client_f:
                    r_rdy = await client_f.get("/health/ready")
                    self.assertEqual(r_rdy.status_code, 503, r_rdy.text)
                    self.assertEqual(r_rdy.json()["state"], "unhealthy")
                    for reason in ("rl_register_unavailable", "rl_tier1_unavailable", "rl_tier2_unavailable"):
                        self.assertIn(reason, r_rdy.json()["degraded_reasons"])

        # P2.14: Replacement Tier-1 worker reuses freed slot CPU instead of colliding with Tier-2
        svc_aff = RLCheckerService(
            repo_root=BASE_DIR,
            project_dir=self.tmp_path,
            lean_version="v4.34.0-rc1",
            base_imports=("Init",),
            tier1_workers=2,
            tier2_workers=1,
        )
        svc_aff._worker_cpus = (1, 2, 3)
        t1_a = svc_aff._new_worker("tier1")
        t1_b = svc_aff._new_worker("tier1")
        t2_a = svc_aff._new_worker("tier2")
        self.assertEqual((t1_a.cpu_affinity, t1_b.cpu_affinity, t2_a.cpu_affinity), ((1,), (2,), (3,)))
        svc_aff._release_slot(t1_a)
        t1_replacement = svc_aff._new_worker("tier1")
        self.assertEqual(t1_replacement.slot_id, 0)
        self.assertEqual(t1_replacement.cpu_affinity, (1,))

    async def test_fsm_p0_p1_regressions_affinity_scoring_races_persistence_backpressure(self) -> None:
        """Regression suite for P0/P1 state-machine, scoring, affinity, race, persistence, and receipt fixes."""
        import asyncio
        import json
        import signal
        from unittest.mock import patch

        from server.lean_env import build_cpu_plan, capture_initial_allowed_cpus, verify_hugetext_binary
        from server.main import _apply_cpu_affinity
        from server.rl_models import RLCandidateIn, RLCheckRequest, RLRegisterRequest
        from server.rl_registry import RegisteredProblem, verify_rl_receipt
        from server.rl_workers import RLSubprocessWorker, _resolve_bwrap_policy

        # 1. Linux CPU-0 collapse regression: capture allowed_cpus BEFORE _apply_cpu_affinity pins pid 0 to {0}
        sim_affinity: dict[int, set[int]] = {0: {0, 1, 2, 3, 4, 5}}

        def _fake_getaffinity(pid: int) -> set[int]:
            return set(sim_affinity.get(pid, sim_affinity[0]))

        def _fake_setaffinity(pid: int, mask: set[int]) -> None:
            sim_affinity[pid] = set(mask)

        os.environ["LEAN_SERVER_PIN_ORCHESTRATOR"] = "1"
        try:
            with (
                patch("server.lean_env.os.sched_getaffinity", create=True, side_effect=_fake_getaffinity),
                patch("server.main.os.sched_setaffinity", create=True, side_effect=_fake_setaffinity),
                patch("server.rl_workers.os.sched_getaffinity", create=True, side_effect=_fake_getaffinity),
                patch("server.rl_workers.os.sched_setaffinity", create=True, side_effect=_fake_setaffinity),
            ):
                allowed = capture_initial_allowed_cpus("")
                cplan = build_cpu_plan(allowed, None, profile="throughput")
                _apply_cpu_affinity(None, cplan)
                # Orchestrator pid 0 is now pinned to {0}, yet RLCheckerService receives worker_cpus=(1,2,3,4,5)
                self.assertEqual(sim_affinity[0], {0})
                svc_cpu = RLCheckerService(
                    repo_root=BASE_DIR,
                    project_dir=self.tmp_path,
                    lean_version="v4.34.0-rc1",
                    base_imports=("Init",),
                    tier1_workers=2,
                    tier2_workers=1,
                    cpu_plan=cplan,
                    worker_cpus=cplan.worker_cpus,
                )
                self.assertEqual(cplan.orchestrator_cpu, 0)
                self.assertNotIn(0, svc_cpu._worker_cpus)
                self.assertEqual(svc_cpu._worker_cpus, (1, 2, 3, 4, 5))
                w_pin = svc_cpu._new_worker("tier1")
                self.assertEqual(w_pin.cpu_affinity, (1,))
                snap_cpu = svc_cpu.stats_snapshot()
                self.assertEqual(snap_cpu["orchestrator_cpu"], 0)
                self.assertEqual(snap_cpu["worker_cpus"], [1, 2, 3, 4, 5])
        finally:
            os.environ["LEAN_SERVER_PIN_ORCHESTRATOR"] = "0"

        # 2. Fail-closed Linux bwrap policy when bwrap missing unless LEAN_RL_INSECURE_NO_SANDBOX=1
        saved_bw = os.environ.pop("LEAN_RL_BWRAP", None)
        try:
            with patch("server.rl_workers.sys.platform", "linux"), patch("server.rl_workers.shutil.which", return_value=None):
                self.assertEqual(_resolve_bwrap_policy(), (True, True))
                os.environ["LEAN_RL_INSECURE_NO_SANDBOX"] = "1"
                try:
                    self.assertEqual(_resolve_bwrap_policy(), (False, False))
                finally:
                    os.environ.pop("LEAN_RL_INSECURE_NO_SANDBOX", None)
        finally:
            if saved_bw is not None:
                os.environ["LEAN_RL_BWRAP"] = saved_bw

        # 3. verify_hugetext_binary fails closed when .src_b2b sidecar is missing
        fake_bin = self.tmp_path / "unverified_huge_bin"
        fake_bin.write_bytes(b"ELF_FAKE")
        os.chmod(fake_bin, 0o755)
        self.assertFalse(verify_hugetext_binary(fake_bin, src_path=None))
        self.assertFalse(verify_hugetext_binary(fake_bin, src_path=fake_bin))

        # 4. Tier-1 acquisition cancellation with dead worker present MUST NOT strand live worker
        svc_lease = RLCheckerService(
            repo_root=BASE_DIR,
            project_dir=self.tmp_path,
            lean_version="v4.34.0-rc1",
            base_imports=("Init",),
            tier1_workers=2,
            tier2_workers=1,
        )

        class _DummyWorker(RLSubprocessWorker):
            def __init__(self, wid: int, alive: bool) -> None:
                super().__init__(role="tier1", bin_path=Path("/bin/true"), base_imports=("Init",), env={}, worker_id=wid, slot_id=wid)
                self._alive_flag = alive

            @property
            def is_alive(self) -> bool:
                return self._alive_flag and not self._closed

            async def close(self) -> None:
                await asyncio.sleep(0.05)
                self._closed = True
                self._alive_flag = False

        w_dead = _DummyWorker(0, alive=False)
        w_live = _DummyWorker(1, alive=True)
        svc_lease._closing = True  # disable background replenish spawn
        svc_lease._t1_all.update({w_dead, w_live})
        svc_lease._t1_idle.extend([w_dead, w_live])
        svc_lease._closing = False
        svc_lease._draining = True  # prevent replenish of real subprocess during mock test
        leased = await svc_lease._acquire_tier1(timeout=1.0, scope_key="p:s")
        self.assertIs(leased, w_live)
        # Dead worker retirement was scheduled synchronously into _cleanup_tasks without awaiting before lease return
        self.assertGreaterEqual(len(svc_lease._cleanup_tasks), 1)
        svc_lease._draining = False
        await svc_lease._push_tier1_idle(leased)
        leased2 = await svc_lease._acquire_tier1(timeout=1.0, scope_key="p:s")
        self.assertIs(leased2, w_live)
        await svc_lease.close()

        # 5. Tier-2 spec-sync timeout -> infra_error (reward=None) vs replay timeout -> resource_limit (wall_clock)
        #    and Tier-2 "infra_error" status preserved without false disagreement alarm
        svc_t2 = RLCheckerService(
            repo_root=BASE_DIR,
            project_dir=self.tmp_path,
            lean_version="v4.34.0-rc1",
            base_imports=("Init",),
            tier1_workers=1,
            tier2_workers=1,
        )
        svc_t2.allow_raw_export = True
        prob_t2 = svc_t2.registry.put(
            RegisteredProblem(
                problem_id="p_t2_modes",
                spec_digest="b2b128:11111111111111111111111111111111",
                base_imports=("Init",),
                targets=({"name": "g", "kind": "thm"},),
                locked_defs=(),
                open_holes=(),
                has_def_holes=False,
                allowed_axioms=(),
                allow_opaque=False,
                spec_json={"protocol": "lean_rl_delta/1"},
                options={},
            )
        )

        class _ModeT2Worker(RLSubprocessWorker):
            def __init__(self, mode: str) -> None:
                super().__init__(role="tier2", bin_path=Path("/bin/true"), base_imports=("Init",), env={}, worker_id=0, slot_id=0)
                self.mode = mode
                self._alive_flag = True

            @property
            def is_alive(self) -> bool:
                return self._alive_flag and not self._closed

            async def request(self, payload: dict[str, Any], *, timeout: float, max_rss_kb: int = 0, expected_op: str | None = None) -> dict[str, Any]:
                op = payload.get("op")
                if op == "register_target":
                    if self.mode == "sync_timeout":
                        raise asyncio.TimeoutError("sync_timed_out")
                    return {"ok": True, "op": "register_target"}
                if op == "check_delta":
                    if self.mode == "replay_timeout":
                        raise asyncio.TimeoutError("replay_timed_out")
                    if self.mode == "t2_infra_error":
                        return {"ok": False, "op": "check_delta", "status": "infra_error", "reasons": ["target_not_registered:p_t2_modes"]}
                return {"ok": True, "op": op}

            async def close(self) -> None:
                self._closed = True
                self._alive_flag = False

        svc_t2._draining = False
        raw_req = RLCheckRequest(
            problem_id="p_t2_modes",
            candidates=[RLCandidateIn(id="c_mode", raw_export={"protocol": "lean_rl_delta/1"}, simulate_tier1_pass=True)],
        )

        # 5a: Spec-sync timeout -> infra_error (reward=None, reward_eligible=False, retryable=True)
        w_sync_to1 = _ModeT2Worker("sync_timeout")
        w_sync_to2 = _ModeT2Worker("sync_timeout")
        spawn_q = [w_sync_to2]
        await svc_t2._t2_idle.put(w_sync_to1)
        svc_t2._t2_all.add(w_sync_to1)

        async def _mock_spawn_t2(role: str, pool: Any, cap: int, lock: Any, start_to: float, *, is_burst: bool = False) -> Any:
            if role == "tier2" and spawn_q:
                nw = spawn_q.pop(0)
                pool.add(nw)
                return nw
            return None

        svc_t2._try_spawn_pool_worker = _mock_spawn_t2  # type: ignore[method-assign]
        res_sync = await svc_t2.check_candidate(prob_t2, raw_req.candidates[0], raw_req)
        self.assertEqual(res_sync.status, "infra_error", res_sync)
        self.assertIsNone(res_sync.reward)
        self.assertFalse(res_sync.reward_eligible)
        self.assertTrue(res_sync.retryable)
        self.assertTrue(any("tier2_sync_timeout" in r for r in res_sync.reasons), res_sync.reasons)

        # 5b: Replay timeout -> resource_limit (limit_kind="wall_clock", reward=0.0, no retry)
        w_rep_to = _ModeT2Worker("replay_timeout")
        await svc_t2._t2_idle.put(w_rep_to)
        svc_t2._t2_all.add(w_rep_to)
        retries_before = svc_t2.metrics.tier2_retries_total
        res_rep = await svc_t2.check_candidate(prob_t2, raw_req.candidates[0], raw_req)
        self.assertEqual(res_rep.status, "resource_limit", res_rep)
        self.assertEqual(res_rep.limit_kind, "wall_clock")
        self.assertEqual(res_rep.reward, 0.0)
        self.assertTrue(res_rep.reward_eligible)
        self.assertFalse(res_rep.retryable)
        self.assertEqual(svc_t2.metrics.tier2_retries_total, retries_before)

        # 5c: Tier-2 JSON status="infra_error" -> preserved as infra_error, zero disagreement alarm
        alarms_before = svc_t2.metrics.tier1_accepted_tier2_rejected_total
        w_ie1 = _ModeT2Worker("t2_infra_error")
        w_ie2 = _ModeT2Worker("t2_infra_error")
        await svc_t2._t2_idle.put(w_ie1)
        await svc_t2._t2_idle.put(w_ie2)
        svc_t2._t2_all.update({w_ie1, w_ie2})
        res_ie = await svc_t2.check_candidate(prob_t2, raw_req.candidates[0], raw_req)
        self.assertEqual(res_ie.status, "infra_error", res_ie)
        self.assertIsNone(res_ie.reward)
        self.assertFalse(res_ie.reward_eligible)
        self.assertEqual(svc_t2.metrics.tier1_accepted_tier2_rejected_total, alarms_before)
        await svc_t2.close()

        # 6. Live E2E: crash->infra_error, delete_problem vs check race->stale_spec, LEAN_RL_REGISTRY_DIR,
        #    429 backpressure, receipts, X-Idempotency-Key, allow_negation (P -> False), strict option typing,
        #    comment taint immunity, transitive Lean.reduceBool rejection, _example theorem, quarantine!
        reg_dir = self.tmp_path / "persisted_registry"
        quar_dir = self.tmp_path / "disagreement_quarantine"
        os.environ["LEAN_RL_REGISTRY_DIR"] = str(reg_dir)
        os.environ["LEAN_RL_RECEIPT_KEY"] = "test-hmac-receipt-secret-key"
        os.environ["LEAN_RL_QUARANTINE_DIR"] = str(quar_dir)
        try:
            app1 = self._make_app()
            async with app1.router.lifespan_context(app1):
                svc1: RLCheckerService = app1.state.rl_service
                transport1 = httpx.ASGITransport(app=app1)
                async with httpx.AsyncClient(transport=transport1, base_url="http://test") as client:
                    # 6a. /health and /health/ready report sandbox_active boolean
                    rh1 = await client.get("/health/ready")
                    self.assertEqual(rh1.status_code, 200)
                    self.assertIn("sandbox_active", rh1.json())
                    self.assertIsInstance(rh1.json()["sandbox_active"], bool)

                    # 6b. Strict option typing rejects string "false" for Bool option autoImplicit
                    r_bad_opt = await client.post(
                        "/rl/register",
                        json={
                            "problem_id": "p_bad_opt_type",
                            "challenge_code": "theorem t : True := trivial\n",
                            "options": {"autoImplicit": "false"},
                        },
                    )
                    self.assertEqual(r_bad_opt.status_code, 422, r_bad_opt.text)

                    # 6c. User theorem literally named `_example` is NOT skipped by Register.lean!
                    r_ex_name = await client.post(
                        "/rl/register",
                        json={
                            "problem_id": "p_lit_example",
                            "challenge_code": "theorem _example : 1 + 1 = 2 := by sorry\n",
                        },
                    )
                    self.assertEqual(r_ex_name.status_code, 200, r_ex_name.text)
                    self.assertEqual([t["name"] for t in r_ex_name.json()["targets"]], ["_example"])

                    # 6d. allow_negation accepts `P -> False` AND returns matched_polarities + cryptographic HMAC receipt
                    r_neg = await client.post(
                        "/rl/register",
                        json={
                            "problem_id": "p_neg_imp",
                            "challenge_code": "theorem false_claim : 0 = 1 := by sorry\n",
                            "target_name": "false_claim",
                            "allow_negation": True,
                        },
                    )
                    self.assertEqual(r_neg.status_code, 200, r_neg.text)
                    r_neg_chk = await client.post(
                        "/rl/check",
                        headers={"X-Idempotency-Key": "idem-neg-1"},
                        json={
                            "problem_id": "p_neg_imp",
                            "candidates": [
                                {
                                    "id": "disproof_arrow",
                                    "code": "theorem false_claim : (0 = 1) → False := fun h => Nat.noConfusion h\n",
                                }
                            ],
                        },
                    )
                    self.assertEqual(r_neg_chk.status_code, 200, r_neg_chk.text)
                    neg_item = r_neg_chk.json()["results"][0]
                    self.assertEqual(neg_item["status"], "accepted", neg_item)
                    self.assertEqual(neg_item["reward"], 1.0)
                    self.assertTrue(neg_item["reward_eligible"])
                    self.assertFalse(neg_item["retryable"])
                    self.assertEqual(neg_item["matched_polarities"], {"false_claim": "negative"})
                    self.assertIsNotNone(neg_item["source_sha256"])
                    self.assertIsNotNone(neg_item["delta_sha256"])
                    self.assertIsInstance(neg_item["tier1_actual_heartbeats"], int)
                    self.assertIsInstance(neg_item["tier2_heartbeats"], int)
                    self.assertTrue(verify_rl_receipt(neg_item["receipt"], "test-hmac-receipt-secret-key"))

                    # 6e. X-Idempotency-Key replay returns cached response; differing payload returns 409
                    r_idem_hit = await client.post(
                        "/rl/check",
                        headers={"X-Idempotency-Key": "idem-neg-1"},
                        json={
                            "problem_id": "p_neg_imp",
                            "candidates": [
                                {
                                    "id": "disproof_arrow",
                                    "code": "theorem false_claim : (0 = 1) → False := fun h => Nat.noConfusion h\n",
                                }
                            ],
                        },
                    )
                    self.assertEqual(r_idem_hit.status_code, 200)
                    self.assertEqual(r_idem_hit.headers.get("x-idempotency-replayed"), "true")
                    r_idem_conflict = await client.post(
                        "/rl/check",
                        headers={"X-Idempotency-Key": "idem-neg-1"},
                        json={
                            "problem_id": "p_neg_imp",
                            "candidates": [{"id": "different", "code": "theorem false_claim : True := trivial\n"}],
                        },
                    )
                    self.assertEqual(r_idem_conflict.status_code, 409)

                    # 6f. Comment containing `-- #eval unsafe IO debug.skipKernelTC` does NOT retire Tier-1 worker
                    kills_pre_comment = svc1.metrics.tier1_kills_total
                    r_comment = await client.post(
                        "/rl/check",
                        json={
                            "problem_id": "p_lit_example",
                            "candidates": [
                                {
                                    "id": "clean_with_scary_comment",
                                    "code": "-- do not use #eval or unsafe or IO or debug.skipKernelTC\ntheorem _example : 1 + 1 = 2 := rfl\n",
                                }
                            ],
                        },
                    )
                    self.assertEqual(r_comment.json()["results"][0]["status"], "accepted", r_comment.text)
                    self.assertEqual(svc1.metrics.tier1_kills_total, kills_pre_comment)

                    # 6g. Tier-1 worker crash (SIGTERM mid-flight) -> status="infra_error", reward=None (NEVER rejected!)
                    w_victim = await svc1._acquire_tier1(timeout=10.0)
                    assert w_victim.pid is not None
                    orig_req = w_victim.request

                    async def _crash_mid_elab(payload: dict[str, Any], **kwargs: Any) -> dict[str, Any]:
                        if payload.get("op") == "elab_export":
                            asyncio.get_running_loop().call_later(0.03, os.kill, w_victim.pid, signal.SIGTERM)
                        return await orig_req(payload, **kwargs)

                    w_victim.request = _crash_mid_elab  # type: ignore[method-assign]
                    parked: list[RLSubprocessWorker] = []
                    async with svc1._t1_cond:
                        parked.extend(svc1._t1_idle)
                        svc1._t1_idle = [w_victim]
                    try:
                        r_crash = await client.post(
                            "/rl/check",
                            json={
                                "problem_id": "p_lit_example",
                                "candidates": [
                                    {
                                        "id": "crash_item",
                                        "code": "#eval IO.sleep 5000\ntheorem _example : 1 + 1 = 2 := rfl\n",
                                    }
                                ],
                            },
                        )
                    finally:
                        for pw in parked:
                            await svc1._push_tier1_idle(pw)
                    crash_res = r_crash.json()["results"][0]
                    self.assertEqual(crash_res["status"], "infra_error", crash_res)
                    self.assertIsNone(crash_res["reward"], crash_res)
                    self.assertFalse(crash_res["reward_eligible"], crash_res)
                    self.assertTrue(crash_res["retryable"], crash_res)

                    # 6h. Soundness disagreement writes quarantine bundle & increments quarantined_total
                    q_before = svc1.metrics.quarantined_total
                    r_quar = await client.post(
                        "/rl/check",
                        json={
                            "problem_id": "p_lit_example",
                            "candidates": [
                                {
                                    "id": "forged_disagreement",
                                    "simulate_tier1_pass": True,
                                    "raw_export": {
                                        "protocol": "lean_rl_delta/1",
                                        "names": [["a"], ["s", 0, "_example"], ["s", 0, "False"], ["s", 0, "True"], ["s", 3, "intro"]],
                                        "levels": [],
                                        "exprs": [["co", 2, []], ["co", 4, []]],
                                        "decls": [{"key": 1, "name": 1, "kind": "thm", "lparams": [], "type": 0, "value": 1, "all": [1]}],
                                    },
                                }
                            ],
                        },
                    )
                    self.assertEqual(r_quar.json()["results"][0]["status"], "rejected")
                    self.assertEqual(svc1.metrics.quarantined_total, q_before + 1)
                    q_files = list(quar_dir.glob("disagreement_*.json"))
                    self.assertGreaterEqual(len(q_files), 1)
                    q_doc = json.loads(q_files[0].read_text(encoding="utf-8"))
                    self.assertEqual(q_doc["candidate_id"], "forged_disagreement")

                    # 6i. delete_problem vs concurrent in-flight check race -> stale_spec (never re-installs deleted target!)
                    r_race_reg = await client.post(
                        "/rl/register",
                        json={"problem_id": "p_del_race", "challenge_code": "theorem tr : True := by sorry\n"},
                    )
                    self.assertEqual(r_race_reg.status_code, 200)
                    stale_prob_snapshot = svc1.registry.get("p_del_race")
                    assert stale_prob_snapshot is not None
                    r_race_del = await client.delete("/rl/targets/p_del_race")
                    self.assertEqual(r_race_del.status_code, 200)
                    stale_res = await svc1.check_candidate(
                        stale_prob_snapshot,
                        RLCandidateIn(id="in_flight_stale", code="theorem tr : True := trivial\n"),
                        RLCheckRequest(
                            problem_id="p_del_race",
                            candidates=[RLCandidateIn(id="in_flight_stale", code="theorem tr : True := trivial\n")],
                        ),
                    )
                    self.assertEqual(stale_res.status, "stale_spec", stale_res)
                    self.assertIsNone(stale_res.reward)
                    self.assertFalse(stale_res.reward_eligible)
                    self.assertFalse(stale_res.retryable)

                    # 6j. Global 429 backpressure + Retry-After
                    saved_max_q = svc1.max_queued_candidates
                    svc1.max_queued_candidates = 1
                    try:
                        r_429 = await client.post(
                            "/rl/check",
                            json={
                                "problem_id": "p_lit_example",
                                "candidates": [
                                    {"id": "bp1", "code": "theorem _example : 1 + 1 = 2 := rfl\n"},
                                    {"id": "bp2", "code": "theorem _example : 1 + 1 = 2 := rfl\n"},
                                ],
                            },
                        )
                        self.assertEqual(r_429.status_code, 429, r_429.text)
                        self.assertIsNotNone(r_429.headers.get("retry-after"))
                    finally:
                        svc1.max_queued_candidates = saved_max_q

                    # Confirm persisted files exist for p_lit_example and NOT for deleted p_del_race
                    self.assertTrue((reg_dir / "p_lit_example.json").is_file())
                    self.assertFalse((reg_dir / "p_del_race.json").is_file())

            # 6k. Boot a brand-new app2 against the same LEAN_RL_REGISTRY_DIR:
            #     p_lit_example is hydrated on boot without re-registering, and deleted p_del_race stays 404!
            app2 = self._make_app()
            async with app2.router.lifespan_context(app2):
                svc2: RLCheckerService = app2.state.rl_service
                transport2 = httpx.ASGITransport(app=app2)
                async with httpx.AsyncClient(transport=transport2, base_url="http://test") as client2:
                    r_get_hyd = await client2.get("/rl/targets/p_lit_example")
                    self.assertEqual(r_get_hyd.status_code, 200, r_get_hyd.text)
                    r_get_del = await client2.get("/rl/targets/p_del_race")
                    self.assertEqual(r_get_del.status_code, 404)
                    r_chk_hyd = await client2.post(
                        "/rl/check",
                        json={
                            "problem_id": "p_lit_example",
                            "candidates": [{"id": "after_reboot", "code": "theorem _example : 1 + 1 = 2 := rfl\n"}],
                        },
                    )
                    self.assertEqual(r_chk_hyd.status_code, 200, r_chk_hyd.text)
                    self.assertEqual(r_chk_hyd.json()["results"][0]["status"], "accepted")

                    # Graceful drain flips /health/ready and /rl/check to 503
                    await svc2.begin_drain(timeout=1.0)
                    r_dr_rdy = await client2.get("/health/ready")
                    self.assertEqual(r_dr_rdy.status_code, 503)
                    self.assertEqual(r_dr_rdy.json()["state"], "draining")
                    r_dr_chk = await client2.post(
                        "/rl/check",
                        json={
                            "problem_id": "p_lit_example",
                            "candidates": [{"id": "during_drain", "code": "theorem _example : 1 + 1 = 2 := rfl\n"}],
                        },
                    )
                    self.assertEqual(r_dr_chk.status_code, 503)

            # 7. Transitive base reference to Lean.reduceBool caught by Tier2 computeBaseReachableAxiomsCore!
            lean_sysroot = svc1.stock_env.get("LEAN_SYSROOT", "")
            lean_exe = Path(lean_sysroot) / "bin" / "lean" if lean_sysroot else Path("lean")
            if lean_exe.is_file():
                import subprocess

                with tempfile.TemporaryDirectory() as rb_td:
                    rb_dir = Path(rb_td)
                    (rb_dir / "TransReduceBase.lean").write_text(
                        "def hiddenNative (b : Bool) : Bool := Lean.reduceBool b\n",
                        encoding="utf-8",
                    )
                    proc = subprocess.run(
                        [
                            str(lean_exe),
                            "-R",
                            str(rb_dir),
                            "-o",
                            str(rb_dir / "TransReduceBase.olean"),
                            str(rb_dir / "TransReduceBase.lean"),
                        ],
                        env=svc1.stock_env,
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    svc_rb = RLCheckerService(
                        repo_root=BASE_DIR,
                        project_dir=rb_dir,
                        lean_version="v4.34.0-rc1",
                        base_imports=("TransReduceBase",),
                        tier1_workers=1,
                        tier2_workers=1,
                        persist_dir="",
                    )
                    svc_rb.allow_raw_export = True
                    svc_rb.stock_env["LEAN_PATH"] = f"{rb_dir}:{svc_rb.stock_env.get('LEAN_PATH', '')}".rstrip(":")
                    svc_rb.tier1_env["LEAN_PATH"] = svc_rb.stock_env["LEAN_PATH"]
                    try:
                        await svc_rb.start()
                        await svc_rb.register_problem(
                            RLRegisterRequest(problem_id="p_trans_rb", challenge_code="theorem g : True := trivial\n")
                        )
                        _, res_rb_list = await svc_rb.check_batch(
                            RLCheckRequest(
                                problem_id="p_trans_rb",
                                candidates=[
                                    RLCandidateIn(
                                        id="trans_rb",
                                        code="def sneaky : Bool := hiddenNative true\ntheorem g : True := trivial\n",
                                    )
                                ],
                            )
                        )
                        self.assertEqual(res_rb_list[0].status, "rejected", res_rb_list[0])
                        self.assertTrue(
                            any("forbidden_primitive_before_replay" in r for r in res_rb_list[0].reasons),
                            res_rb_list[0].reasons,
                        )
                    finally:
                        await svc_rb.close()
        finally:
            for k in ("LEAN_RL_REGISTRY_DIR", "LEAN_RL_RECEIPT_KEY", "LEAN_RL_QUARANTINE_DIR"):
                os.environ.pop(k, None)

    async def test_final_ship_readiness_regressions(self) -> None:
        import asyncio
        from unittest.mock import patch

        from server.cache_singleflight import (
            RawVerifyOutcome,
            VerificationCacheSingleflight,
            make_cache_key,
            summarize_lean_payload,
        )
        from server.manager import Manager
        from server.repl import Repl
        from server.rl_models import RLCandidateIn, RLCheckRequest
        from server.rl_registry import RegisteredProblem
        from server.rl_workers import (
            RLServiceDrainingError,
            RLSubprocessWorker,
            RLWorkerError,
        )
        from server.settings import ReplError

        reg_dir = self.tmp_path / "final_reg_dir"
        os.environ["LEAN_RL_REGISTRY_DIR"] = str(reg_dir)
        try:
            app = self._make_app()
            async with app.router.lifespan_context(app):
                svc: RLCheckerService = app.state.rl_service
                transport = httpx.ASGITransport(app=app)
                async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                    # 1. Scoped `set_option maxHeartbeats 999999 in ...` & `0 in ...` blocked pre-elab; <= ceiling allowed
                    r_hb = await client.post(
                        "/rl/register",
                        json={"problem_id": "p_hb_scope", "challenge_code": "theorem hb_t : 1 + 1 = 2 := by sorry\n"},
                    )
                    self.assertEqual(r_hb.status_code, 200, r_hb.text)
                    r_hb_chk = await client.post(
                        "/rl/check",
                        json={
                            "problem_id": "p_hb_scope",
                            "max_heartbeats": 50000,
                            "candidates": [
                                {
                                    "id": "scoped_over",
                                    "code": "set_option maxHeartbeats 999999 in\ntheorem hb_t : 1 + 1 = 2 := rfl\n",
                                },
                                {
                                    "id": "scoped_zero",
                                    "code": "set_option maxHeartbeats 0 in\ntheorem hb_t : 1 + 1 = 2 := rfl\n",
                                },
                                {
                                    "id": "scoped_within",
                                    "code": "set_option maxHeartbeats 10000 in\ntheorem hb_t : 1 + 1 = 2 := rfl\n",
                                },
                            ],
                        },
                    )
                    self.assertEqual(r_hb_chk.status_code, 200, r_hb_chk.text)
                    hb_by_id = {x["id"]: x for x in r_hb_chk.json()["results"]}
                    for bad_id in ("scoped_over", "scoped_zero"):
                        self.assertEqual(hb_by_id[bad_id]["status"], "rejected", hb_by_id[bad_id])
                        self.assertEqual(hb_by_id[bad_id]["stage"], "tier1", hb_by_id[bad_id])
                        self.assertTrue(
                            any("forbidden_option:maxHeartbeats" in str(m.get("data", "")) for m in (hb_by_id[bad_id].get("messages") or [])),
                            hb_by_id[bad_id],
                        )
                    self.assertEqual(hb_by_id["scoped_within"]["status"], "accepted", hb_by_id["scoped_within"])

                    # 2. Auto-discovered target with `allow_negation=True` accepts disproof
                    r_aneg = await client.post(
                        "/rl/register",
                        json={
                            "problem_id": "p_auto_neg",
                            "challenge_code": "theorem auto_false : 0 = 1 := by sorry\n",
                            "allow_negation": True,
                        },
                    )
                    self.assertEqual(r_aneg.status_code, 200, r_aneg.text)
                    self.assertTrue(r_aneg.json()["targets"][0]["allow_negation"], r_aneg.json())
                    r_aneg_chk = await client.post(
                        "/rl/check",
                        json={
                            "problem_id": "p_auto_neg",
                            "candidates": [
                                {
                                    "id": "auto_disproof",
                                    "code": "theorem auto_false : (0 = 1) → False := fun h => Nat.noConfusion h\n",
                                }
                            ],
                        },
                    )
                    self.assertEqual(r_aneg_chk.status_code, 200, r_aneg_chk.text)
                    aneg_item = r_aneg_chk.json()["results"][0]
                    self.assertEqual(aneg_item["status"], "accepted", aneg_item)
                    self.assertEqual(aneg_item["matched_polarities"], {"auto_false": "negative"})

                    # 3. Tier-1 recursion depth exhaustion emits explicit `limit_kind="rec_depth"`
                    r_rd_chk = await client.post(
                        "/rl/check",
                        json={
                            "problem_id": "p_hb_scope",
                            "candidates": [
                                {
                                    "id": "rec_depth_hit",
                                    "code": (
                                        "set_option maxRecDepth 64 in\n"
                                        "def loopN : Nat → Nat | 0 => 0 | n + 1 => loopN n + 1\n"
                                        "set_option maxRecDepth 64 in\n"
                                        "theorem hb_t : loopN 300 = 300 := rfl\n"
                                    ),
                                }
                            ],
                        },
                    )
                    self.assertEqual(r_rd_chk.status_code, 200, r_rd_chk.text)
                    rd_item = r_rd_chk.json()["results"][0]
                    self.assertEqual(rd_item["status"], "resource_limit", rd_item)
                    self.assertEqual(rd_item["stage"], "tier1", rd_item)
                    self.assertEqual(rd_item["limit_kind"], "rec_depth", rd_item)
                    self.assertEqual(rd_item["reward"], 0.0)
                    self.assertTrue(rd_item["reward_eligible"])

                    # 4. Superseded revision returns `stale_spec` (`reward=None`) even on Tier-1 & Tier-2 rejections, with 0 alarm
                    r_sup1 = await client.post(
                        "/rl/register",
                        json={"problem_id": "p_sup_stale", "challenge_code": "theorem st : 0 = 1 := by sorry\n"},
                    )
                    self.assertEqual(r_sup1.status_code, 200, r_sup1.text)
                    prob_v1 = svc.registry.get("p_sup_stale")
                    assert prob_v1 is not None
                    r_sup2 = await client.post(
                        "/rl/register",
                        json={
                            "problem_id": "p_sup_stale",
                            "challenge_code": "theorem st : True := by sorry\n",
                            "overwrite": True,
                        },
                    )
                    self.assertEqual(r_sup2.status_code, 200, r_sup2.text)

                    alarms_before = svc.metrics.tier1_accepted_tier2_rejected_total
                    t1_rej_stale = await svc.check_candidate(
                        prob_v1,
                        RLCandidateIn(id="sup_t1_rej", code="theorem st : 0 = 1 := rfl\n"),
                        RLCheckRequest(
                            problem_id="p_sup_stale",
                            candidates=[RLCandidateIn(id="sup_t1_rej", code="theorem st : 0 = 1 := rfl\n")],
                        ),
                    )
                    self.assertEqual(t1_rej_stale.status, "stale_spec", t1_rej_stale)
                    self.assertIsNone(t1_rej_stale.reward)
                    self.assertFalse(t1_rej_stale.reward_eligible)
                    self.assertIsNone(t1_rej_stale.limit_kind)
                    self.assertEqual(t1_rej_stale.reasons, ["spec_superseded_or_deleted"])

                    forged_raw = {
                        "protocol": "lean_rl_delta/1",
                        "names": [["a"], ["s", 0, "st"], ["s", 0, "False"], ["s", 0, "True"], ["s", 3, "intro"]],
                        "levels": [],
                        "exprs": [["co", 2, []], ["co", 4, []]],
                        "decls": [{"key": 1, "name": 1, "kind": "thm", "lparams": [], "type": 0, "value": 1, "all": [1]}],
                    }
                    t2_rej_stale = await svc.check_candidate(
                        prob_v1,
                        RLCandidateIn(id="sup_t2_rej", raw_export=forged_raw, simulate_tier1_pass=True),
                        RLCheckRequest(
                            problem_id="p_sup_stale",
                            candidates=[RLCandidateIn(id="sup_t2_rej", raw_export=forged_raw, simulate_tier1_pass=True)],
                        ),
                    )
                    self.assertEqual(t2_rej_stale.status, "stale_spec", t2_rej_stale)
                    self.assertIsNone(t2_rej_stale.reward)
                    self.assertFalse(t2_rej_stale.reward_eligible)
                    self.assertEqual(svc.metrics.tier1_accepted_tier2_rejected_total, alarms_before)

                    # 5. Persisted digest file unlinked on overwrite & delete; deleted problem stays 404 after restart
                    r_del1 = await client.post(
                        "/rl/register",
                        json={"problem_id": "p_del_dig", "challenge_code": "theorem dd : 0 = 1 := by sorry\n"},
                    )
                    self.assertEqual(r_del1.status_code, 200)
                    d1 = r_del1.json()["spec_digest"]
                    d1_file = reg_dir / f"{d1.replace(':', '_')}.json"
                    self.assertTrue(d1_file.is_file())

                    r_del2 = await client.post(
                        "/rl/register",
                        json={
                            "problem_id": "p_del_dig",
                            "challenge_code": "theorem dd : True := by sorry\n",
                            "overwrite": True,
                        },
                    )
                    self.assertEqual(r_del2.status_code, 200)
                    d2 = r_del2.json()["spec_digest"]
                    d2_file = reg_dir / f"{d2.replace(':', '_')}.json"
                    self.assertFalse(d1_file.is_file(), "old digest file must be unlinked on overwrite")
                    self.assertTrue(d2_file.is_file())

                    d2_saved_raw = d2_file.read_text(encoding="utf-8")
                    r_del_rm = await client.delete("/rl/targets/p_del_dig")
                    self.assertEqual(r_del_rm.status_code, 200)
                    self.assertFalse((reg_dir / "p_del_dig.json").is_file())
                    self.assertFalse(d2_file.is_file(), "digest file must be unlinked on delete")

            # Restart against same registry dir: deleted problem stays 404 even with `expected_spec_digest`
            app2 = self._make_app()
            async with app2.router.lifespan_context(app2):
                svc2: RLCheckerService = app2.state.rl_service
                transport2 = httpx.ASGITransport(app=app2)
                async with httpx.AsyncClient(transport=transport2, base_url="http://test") as client2:
                    r_resurrect = await client2.post(
                        "/rl/check",
                        json={
                            "problem_id": "p_del_dig",
                            "expected_spec_digest": d2,
                            "candidates": [{"id": "c_dead", "code": "theorem dd : True := trivial\n"}],
                        },
                    )
                    self.assertEqual(r_resurrect.status_code, 404, r_resurrect.text)

                    # Even if an orphan digest file for `p_del_dig` existed on disk, `load_persisted_single` must not resurrect it
                    d2_file.write_text(d2_saved_raw, encoding="utf-8")
                    try:
                        self.assertIsNone(
                            svc2.registry.load_persisted_single(
                                "p_del_dig",
                                expected_spec_digest=d2,
                                expected_env_id=svc2.env_id,
                                expected_base_imports=svc2.base_imports,
                            )
                        )
                    finally:
                        d2_file.unlink(missing_ok=True)
                    # Verify cold-miss hydration transient RLWorkerError -> HTTP 503 and CancelledError propagates
                    svc2.registry._entries.pop("p_hb_scope", None)
                    orig_sync_val = svc2._sync_and_validate_tier2

                    async def _boom_sync(*args: Any, **kwargs: Any) -> Any:
                        raise RLWorkerError("tier2_transient_crash")

                    async def _cancel_sync(*args: Any, **kwargs: Any) -> Any:
                        raise asyncio.CancelledError()

                    svc2._sync_and_validate_tier2 = _boom_sync  # type: ignore[method-assign]
                    try:
                        r_get_503 = await client2.get("/rl/targets/p_hb_scope")
                        self.assertEqual(r_get_503.status_code, 503, r_get_503.text)
                        r_chk_503 = await client2.post(
                            "/rl/check",
                            json={
                                "problem_id": "p_hb_scope",
                                "candidates": [{"id": "c503", "code": "theorem hb_t : 1 + 1 = 2 := rfl\n"}],
                            },
                        )
                        self.assertEqual(r_chk_503.status_code, 503, r_chk_503.text)
                        svc2._sync_and_validate_tier2 = _cancel_sync  # type: ignore[method-assign]
                        with self.assertRaises(asyncio.CancelledError):
                            await svc2.get_or_hydrate_problem("p_hb_scope")
                    finally:
                        svc2._sync_and_validate_tier2 = orig_sync_val  # type: ignore[method-assign]
        finally:
            os.environ.pop("LEAN_RL_REGISTRY_DIR", None)

        # 6. Per-request `peak_rss_kb` reset in `_await_with_rss_guard`
        w_rss = RLSubprocessWorker(role="tier1", bin_path=Path("/bin/true"), base_imports=("Init",), env={})
        w_rss.peak_rss_kb = 999999
        await w_rss._await_with_rss_guard(asyncio.sleep(0), timeout=1.0, max_rss_kb=0)
        self.assertEqual(w_rss.peak_rss_kb, 0)

        w_rss.pid = os.getpid()
        w_rss.peak_rss_kb = 999999
        with patch("server.rl_workers.sample_proc_anon_rss_kb", return_value=2048):
            await w_rss._await_with_rss_guard(asyncio.sleep(0.08), timeout=1.0, max_rss_kb=1024 * 1024)
        self.assertLessEqual(w_rss.peak_rss_kb, 2048)

        # 7. Tier-2 `RLProtocolError` (reply framing / rid mismatch) -> `infra_error` (`reward=None, retryable=True`)
        svc_unit = RLCheckerService(
            repo_root=BASE_DIR,
            project_dir=self.tmp_path,
            lean_version="v4.34.0-rc1",
            base_imports=("Init",),
            tier1_workers=1,
            tier2_workers=1,
        )
        svc_unit.allow_raw_export = True
        prob_u = svc_unit.registry.put(
            RegisteredProblem(
                problem_id="p_proto_u",
                spec_digest="b2b128:22222222222222222222222222222222",
                base_imports=("Init",),
                targets=({"name": "g", "kind": "thm"},),
                locked_defs=(),
                open_holes=(),
                has_def_holes=False,
                allowed_axioms=(),
                allow_opaque=False,
                spec_json={"protocol": "lean_rl_delta/1"},
                options={},
            )
        )

        class _BadRidT2Worker(RLSubprocessWorker):
            def __init__(self) -> None:
                super().__init__(role="tier2", bin_path=Path("/bin/true"), base_imports=("Init",), env={}, worker_id=0, slot_id=0)
                self._alive_flag = True

            @property
            def is_alive(self) -> bool:
                return self._alive_flag and not self._closed

            async def request(self, payload: dict[str, Any], *, timeout: float, max_rss_kb: int = 0, expected_op: str | None = None) -> dict[str, Any]:
                if payload.get("op") == "register_target":
                    return {"ok": True, "op": "register_target"}
                raise self._proto_err("rid mismatch: expected=aaa got=bbb")

            async def close(self) -> None:
                self._closed = True
                self._alive_flag = False

        w_bad_rid = _BadRidT2Worker()
        await svc_unit._t2_idle.put(w_bad_rid)
        svc_unit._t2_all.add(w_bad_rid)
        raw_req_u = RLCheckRequest(
            problem_id="p_proto_u",
            candidates=[RLCandidateIn(id="c_rid", raw_export={"protocol": "lean_rl_delta/1"})],
        )
        res_proto = await svc_unit.check_candidate(prob_u, raw_req_u.candidates[0], raw_req_u)
        self.assertEqual(res_proto.status, "infra_error", res_proto)
        self.assertIsNone(res_proto.reward)
        self.assertFalse(res_proto.reward_eligible)
        self.assertTrue(res_proto.retryable)

        # 8. `check_batch_idempotent` follower survives leader disconnect and takes over execution
        leader_entered = asyncio.Event()
        release_leader = asyncio.Event()
        calls = 0

        async def _fake_check_batch(req: RLCheckRequest) -> tuple[RegisteredProblem, list[Any]]:
            nonlocal calls
            calls += 1
            if calls == 1:
                leader_entered.set()
                await release_leader.wait()
            return prob_u, [svc_unit._finish_item(req.candidates[0].id, "accepted", "tier2", [], prob=prob_u)]

        svc_unit.check_batch = _fake_check_batch  # type: ignore[method-assign]
        t_lead = asyncio.create_task(svc_unit.check_batch_idempotent(raw_req_u, "idem-takeover"))
        await leader_entered.wait()
        t_foll = asyncio.create_task(svc_unit.check_batch_idempotent(raw_req_u, "idem-takeover"))
        await asyncio.sleep(0.02)
        t_lead.cancel()
        with self.assertRaises(asyncio.CancelledError):
            await t_lead
        foll_payload, foll_replayed = await t_foll
        self.assertFalse(foll_replayed)
        self.assertEqual(calls, 2)
        self.assertEqual(foll_payload["results"][0]["status"], "accepted")
        await svc_unit.close()

        # 9. Shutdown does not leak a spawning register worker
        svc_shut = RLCheckerService(
            repo_root=BASE_DIR,
            project_dir=self.tmp_path,
            lean_version="v4.34.0-rc1",
            base_imports=("Init",),
            tier1_workers=1,
            tier2_workers=1,
        )
        reg_started = asyncio.Event()
        created_regs: list[Any] = []

        class _SlowRegWorker(RLSubprocessWorker):
            def __init__(self) -> None:
                super().__init__(role="register", bin_path=Path("/bin/true"), base_imports=("Init",), env={})
                self.close_calls = 0

            async def start(self, startup_timeout: float = 60.0, *, include_olean_paths: bool = False) -> None:
                reg_started.set()
                await asyncio.sleep(10.0)

            async def close(self) -> None:
                self._closed = True
                self.close_calls += 1

        def _make_slow_reg(role: str, *, is_burst: bool = False) -> RLSubprocessWorker:
            w = _SlowRegWorker()
            created_regs.append(w)
            return w

        svc_shut._new_worker = _make_slow_reg  # type: ignore[method-assign]
        reg_task = asyncio.create_task(svc_shut._ensure_register_worker())
        await reg_started.wait()
        await svc_shut.close()
        with self.assertRaises((asyncio.CancelledError, RLServiceDrainingError)):
            await reg_task
        self.assertIsNone(svc_shut._reg_worker)
        self.assertEqual(len(created_regs), 1)
        self.assertTrue(created_regs[0]._closed)
        self.assertGreaterEqual(created_regs[0].close_calls, 1)

        # 10. Check server regressions: CPU pinning when `launch_spec is None`, bwrap fail-closed, sorry warning-only, L1 `exec_s`
        saved_pin = os.environ.get("LEAN_SERVER_PIN_WORKERS")
        os.environ["LEAN_SERVER_PIN_WORKERS"] = "1"
        try:
            mgr_no_spec = Manager(max_repls=2, launch_spec=None, worker_cpus=(1, 2, 3))
            self.assertEqual(mgr_no_spec._rank_to_cpu(0), 1)
            self.assertEqual(mgr_no_spec._rank_to_cpu(1), 2)
            r_no_spec = Repl(launch_spec=None, worker_cpus=mgr_no_spec.cpu_pool_order)
            self.assertEqual(r_no_spec.worker_cpus, (1, 2, 3))
        finally:
            if saved_pin is None:
                os.environ.pop("LEAN_SERVER_PIN_WORKERS", None)
            else:
                os.environ["LEAN_SERVER_PIN_WORKERS"] = saved_pin

        os.environ["LEAN_SERVER_USE_BWRAP"] = "1"
        try:
            with patch("server.lean_env.shutil.which", return_value=None):
                with self.assertRaises(ReplError):
                    await Repl(launch_spec=None).start()
        finally:
            os.environ.pop("LEAN_SERVER_USE_BWRAP", None)

        has_err_info, sorry_info = summarize_lean_payload({
            "env": 0,
            "messages": [{"severity": "info", "data": "declaration uses 'sorry'"}],
        })
        self.assertFalse(has_err_info)
        self.assertEqual(sorry_info, 0)
        has_err_warn, sorry_warn = summarize_lean_payload({
            "env": 0,
            "messages": [{"severity": "warning", "data": "declaration uses 'sorry'"}],
        })
        self.assertFalse(has_err_warn)
        self.assertEqual(sorry_warn, 1)

        cs = VerificationCacheSingleflight(max_entries=16)
        k_exec = make_cache_key("fp", "import Init", "theorem slow : True := trivial")
        c_calls = 0

        async def _slow_out() -> RawVerifyOutcome:
            nonlocal c_calls
            c_calls += 1
            return RawVerifyOutcome(payload={"env": 0, "messages": []}, is_cacheable=True, exec_s=2.0)

        _, st_m = await cs.execute(key=k_exec, timeout=5.0, bypass_cache=False, compute_fn=_slow_out)
        self.assertEqual(st_m, "MISS")
        _, st_h = await cs.execute(key=k_exec, timeout=5.0, bypass_cache=False, compute_fn=_slow_out)
        self.assertEqual(st_h, "HIT")
        self.assertEqual(c_calls, 1)
        _, st_short = await cs.execute(key=k_exec, timeout=0.5, bypass_cache=False, compute_fn=_slow_out)
        self.assertNotEqual(st_short, "HIT")
        self.assertEqual(c_calls, 2)


if __name__ == "__main__":
    unittest.main()
