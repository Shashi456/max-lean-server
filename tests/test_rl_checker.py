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

    def tearDown(self) -> None:
        for k in (
            "LEAN_SERVER_STANDBY_COUNT",
            "LEAN_RL_BASE_IMPORTS",
            "LEAN_RL_TIER1_WORKERS",
            "LEAN_RL_TIER2_WORKERS",
            "LEAN_RL_PREWARM_TIER1",
            "LEAN_RL_PREWARM_TIER2",
            "LEAN_RL_TIER1_MAX_RSS_MB",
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
                self.assertGreaterEqual(mj["tier1_accepted_tier2_rejected_total"], 5)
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


if __name__ == "__main__":
    unittest.main()
