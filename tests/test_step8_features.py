"""Unit and E2E tests for `failure_goals`, FD-3 cooperative `cancelTk`, `group_id`, and elastic `[min, max]`."""

from __future__ import annotations

import asyncio
import json
import os
from pathlib import Path
import tempfile
import time
from typing import Any
import unittest

import _shims
_shims.bootstrap_paths_and_shims()
import httpx  # noqa: E402

from server.main import create_app  # noqa: E402
from server.repl import project_failure_goals_from_infotree  # noqa: E402
from server.settings import Environment, Settings  # noqa: E402


def _tactic_node(sl: int, sc: int, fl: int, fc: int, pp: str, goals: list[str], children: list[Any] | None = None) -> dict[str, Any]:
    return {
        "node": {"stx": {"range": {"start": {"line": sl, "column": sc}, "finish": {"line": fl, "column": fc}}, "pp": pp}, "goalsBefore": goals, "goalsAfter": []},
        "children": children or [],
    }


class TestStep8S8S9Server(unittest.IsolatedAsyncioTestCase):
    def setUp(self) -> None:
        self._tmpdir = tempfile.TemporaryDirectory()
        self.root = Path(self._tmpdir.name)
        self.proj = self.root / "mathlib4"
        self.proj.mkdir()
        (self.proj / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n", encoding="utf-8")
        (self.proj / "Mathlib.lean").write_text("import Init\n", encoding="utf-8")
        self.repl_bin = _shims.write_mock_repl(self.root / "mock_repl.py")
        self._saved_env = dict(os.environ)
        os.environ.update({"LEAN_SERVER_PIN_ORCHESTRATOR": "0", "LEAN_SERVER_PIN_WORKERS": "0", "LEAN_SERVER_CANCEL_GRACE_MS": "120"})

    def tearDown(self) -> None:
        os.environ.clear()
        os.environ.update(self._saved_env)
        self._tmpdir.cleanup()

    def _make_app(self, *, max_repls: int = 4, failure_goals: bool = True, cancel_fd: bool = True, extra_env: dict[str, str] | None = None) -> Any:
        cfg = Settings(
            host="127.0.0.1", port=0, environment=Environment.dev, lean_version="v4.34.0-rc1",
            repl_path=self.repl_bin, project_dir=self.proj, max_repls=max_repls, max_repl_uses=-1, max_repl_mem=4, max_wait=10,
        )
        spec = _shims.make_test_spec(self.repl_bin, self.proj, ndjson=True, failure_goals=failure_goals, cancel_fd=cancel_fd, extra_env=extra_env, fp="fp_step8_test")
        return create_app(cfg, launch_spec_override=spec)

    def test_python_failure_goals_projection_tiebreak_and_4kb_cap(self) -> None:
        huge = "h : " + ("Nat -> " * 1200) + "Prop\n⊢ False"
        raw = {
            "env": 0, "messages": [{"severity": "error", "pos": {"line": 4, "column": 6}, "data": "tactic failed"}],
            "infotree": [_tactic_node(4, 6, 4, 12, "by exact h", [huge], [_tactic_node(4, 6, 4, 12, "exact h", ["lose_tie"])])],
        }
        p_def = project_failure_goals_from_infotree(raw)
        self.assertEqual((len(p_def), p_def[0]["node"]["stx"]["pp"], p_def[0]["node"].get("truncated", False)), (1, "by exact h", False))
        self.assertEqual(p_def[0]["node"]["goalsBefore"][0], huge)

        p_4k = project_failure_goals_from_infotree(raw, max_bytes=4096)
        self.assertTrue(p_4k[0]["node"].get("truncated") and p_4k[0]["node"]["goalsAfter"] == [])
        self.assertLessEqual(len(json.dumps(p_4k, ensure_ascii=False, separators=(",", ":")).encode("utf-8")), 4096)

        # Multi-line tighter span and >10,000-column long-line parent must not beat tighter child
        ml = {"env": 0, "messages": [{"severity": "error", "pos": {"line": 3, "column": 4}, "data": "err"}], "infotree": [_tactic_node(2, 0, 3, 9, "outer", ["outer_g"], [_tactic_node(2, 4, 3, 9, "inner", ["inner_g"])])]}
        ll = {"env": 0, "messages": [{"severity": "error", "pos": {"line": 2, "column": 1}, "data": "err"}], "infotree": [_tactic_node(1, 20001, 2, 3, "outer", ["outer_20k"], [_tactic_node(2, 0, 2, 3, "rfl", ["inner_l2"])])]}
        self.assertEqual(project_failure_goals_from_infotree(ml)[0]["node"]["goalsBefore"], ["inner_g"])
        self.assertEqual(project_failure_goals_from_infotree(ll)[0]["node"]["goalsBefore"], ["inner_l2"])
        self.assertEqual(project_failure_goals_from_infotree({"env": 0, "messages": [], "infotree": raw["infotree"]}), [])

    async def test_failure_goals_native_and_stock_fallback_on_check_and_verify(self) -> None:
        fail_code = "import Mathlib\ntheorem f : False := by\n    FAIL_TACTIC\n"
        for native_cap in (True, False):
            app = self._make_app(max_repls=2, failure_goals=native_cap)
            async with app.router.lifespan_context(app):
                async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                    r_ok = await client.post("/api/check", json={"snippets": [{"id": "ok1", "code": "import Mathlib\ntheorem t : 1 = 1 := rfl"}], "infotree": "failure_goals", "timeout": 5})
                    self.assertEqual((r_ok.status_code, r_ok.json()["results"][0]["response"]["infotree"]), (200, []))

                    r_f = await client.post("/api/check", json={"snippets": [{"id": "f1", "code": fail_code}], "infotree": "failure_goals", "timeout": 5})
                    trees = r_f.json()["results"][0]["response"]["infotree"]
                    self.assertEqual((len(trees), trees[0]["node"]["stx"]["pp"], trees[0]["node"]["goalsAfter"]), (1, "omega", []))
                    self.assertIn("⊢ x + 1 = y", trees[0]["node"]["goalsBefore"][0])

                    r_v = await client.post("/verify", json={"codes": [{"custom_id": "vf1", "proof": fail_code}], "infotree_type": "failure_goals", "timeout": 5})
                    v_resp = r_v.json()["results"][0]["response"]
                    self.assertEqual((r_v.status_code, r_v.headers.get("x-cache-status"), len(v_resp["infotree"])), (200, "HIT", 1))
                    self.assertIsInstance(v_resp["time"], float)

                    self.assertEqual((await client.post("/api/check", json={"snippets": [{"id": "b1", "code": "import Mathlib"}], "infotree": "nonexistent_mode", "timeout": 5})).status_code, 422)
                    self.assertEqual((await client.post("/api/check", json={"snippets": [{"id": "b2", "code": "import Mathlib"}], "timeout": 0})).status_code, 422)

    async def test_cooperative_cancel_fd_soft_recovery_and_noncoop_sigkill_escalation(self) -> None:
        os.environ["LEAN_SERVER_STANDBY_COUNT"] = "0"
        app = self._make_app(max_repls=1, cancel_fd=True, extra_env={"STALE_FLAG_FILE": str(self.root / "stale.flag")})
        async with app.router.lifespan_context(app):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                hdr = {"X-Bypass-Cache": "1"}
                r0 = await client.post("/api/check", json={"snippets": [{"id": "w0", "code": "import Mathlib\ntheorem w0 : 1 = 1 := rfl"}], "timeout": 5, "debug": True})
                first_uuid = r0.json()["results"][0]["diagnostics"]["repl_uuid"]

                # 1. Cooperative timeout recovers worker warm without kill
                r_c = await client.post("/api/check", headers=hdr, json={"snippets": [{"id": "c", "code": "import Mathlib\ntheorem c : 1 = 1 := COOP_SLEEP_2S"}], "timeout": 0.08})
                self.assertIn("timed out", r_c.json()["results"][0]["error"])
                await asyncio.sleep(0.08)
                m1 = (await client.get("/metrics")).json()["pool"]["counters"]
                self.assertEqual((m1["soft_cancels_succeeded_total"], m1["kills_total"]), (1, 0))
                r1 = await client.post("/api/check", headers=hdr, json={"snippets": [{"id": "w1", "code": "import Mathlib\ntheorem w1 : 2 = 2 := rfl"}], "timeout": 5, "debug": True})
                self.assertEqual((r1.json()["results"][0]["response"]["messages"], r1.json()["results"][0]["diagnostics"]["repl_uuid"]), ([], first_uuid))

                # 2. Meta/IO extern forces immediate SIGKILL; 3. 1-shot retry on StaleWorkerFrameError; 4. Non-coop escalates
                r_m = await client.post("/api/check", headers=hdr, json={"snippets": [{"id": "m", "code": 'import Mathlib\n@[inline, extern "c_fn"] opaque extFn : Nat\ntheorem m : 1 = 1 := COOP_SLEEP_2S'}], "timeout": 0.06})
                self.assertIn("timed out", r_m.json()["results"][0]["error"])
                await asyncio.sleep(0.05)
                self.assertEqual((await client.get("/metrics")).json()["pool"]["counters"]["kills_total"], 1)

                r_st = await client.post("/api/check", headers=hdr, json={"snippets": [{"id": "st", "code": "import Mathlib\ntheorem st : 5 = 5 := EMIT_STALE_RID_ONCE"}], "timeout": 5, "debug": True})
                self.assertNotIn("error", r_st.json()["results"][0])
                post_stale_uuid = r_st.json()["results"][0]["diagnostics"]["repl_uuid"]

                r_sk = await client.post("/api/check", headers=hdr, json={"snippets": [{"id": "sk", "code": "import Mathlib\ntheorem s : 1 = 1 := NONCOOP_STUCK_5S"}], "timeout": 0.06})
                self.assertIn("timed out", r_sk.json()["results"][0]["error"])
                await asyncio.sleep(0.22)
                m2 = (await client.get("/metrics")).json()["pool"]["counters"]
                self.assertGreaterEqual(m2["soft_cancels_escalated_total"], 1)
                self.assertGreaterEqual(m2["kills_total"], 2)
                r2 = await client.post("/api/check", headers=hdr, json={"snippets": [{"id": "w2", "code": "import Mathlib\ntheorem w2 : 3 = 3 := rfl"}], "timeout": 5, "debug": True})
                self.assertNotEqual(r2.json()["results"][0]["diagnostics"]["repl_uuid"], post_stale_uuid)

    async def test_group_id_bon_early_sibling_cancel_sorry_guard_and_tenant_isolation(self) -> None:
        app = self._make_app(max_repls=6, cancel_fd=True)
        async with app.router.lifespan_context(app):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                await client.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={"snippets": [{"id": f"pw{i}", "code": f"import Mathlib\ntheorem pw{i} : {i} = {i} := SLEEP_120MS"} for i in range(6)], "timeout": 5})

                # 1. Default stop_on_first_pass=False never cancels siblings
                r_pk = await client.post("/api/check", json={"group_id": "passk_grp", "snippets": [{"id": "pk1", "code": "import Mathlib\ntheorem pk1 : 1 = 1 := rfl"}, {"id": "pk2", "code": "import Mathlib\ntheorem pk2 : 2 = 2 := SLEEP_120MS"}], "timeout": 5})
                self.assertTrue(all(not it.get("cancelled") and it["response"]["messages"] == [] for it in r_pk.json()["results"]))

                # 2. stop_on_first_pass=True ignores cheats; genuine cand_win cancels cand_slow
                t0 = time.perf_counter()
                r_bon = await client.post("/api/check", json={
                    "group_id": "minif2f_p1", "stop_on_first_pass": True, "timeout": 5,
                    "snippets": [
                        {"id": "c_empty", "code": "import Mathlib\n-- comment only\n"},
                        {"id": "c_exit", "code": "import Mathlib\n#exit\ntheorem ce : False := by sorry"},
                        {"id": "c_native", "code": "import Mathlib\ntheorem cn : 1 = 1 := by native_decide"},
                        {"id": "c_sorry", "code": "import Mathlib\ntheorem cs : True := MACRO_SORRY_WARN"},
                        {"id": "cand_win", "code": "import Mathlib\ntheorem cw : 1 + 1 = 2 := SLEEP_120MS"},
                        {"id": "cand_slow", "code": "import Mathlib\ntheorem csl : 2 + 2 = 4 := COOP_SLEEP_2S"},
                    ],
                })
                self.assertLess((time.perf_counter() - t0) * 1000.0, 900.0)
                by_id = {it["id"]: it for it in r_bon.json()["results"]}
                self.assertEqual((by_id["cand_win"]["response"]["messages"], by_id["cand_slow"].get("cancelled"), by_id["cand_slow"].get("verdict"), by_id["cand_slow"].get("cancelled_by")), ([], True, "cancelled", "cand_win"))

                # 3. group_join=False default runs normally; 4. group_join=True on /verify short-circuits late sibling; 5. tenant isolation
                r_nj = await client.post("/api/check", json={"group_id": "minif2f_p1", "stop_on_first_pass": True, "snippets": [{"id": "nj", "code": "import Mathlib\ntheorem nj : 9 = 9 := rfl"}], "timeout": 5})
                self.assertFalse(r_nj.json()["results"][0].get("cancelled"))

                r_vj = await client.post("/verify", json={"group_id": "minif2f_p1", "stop_on_first_pass": True, "group_join": True, "codes": [{"custom_id": "cand_win", "proof": "import Mathlib\ntheorem cw : 1 + 1 = 2 := SLEEP_120MS"}, {"custom_id": "late_sib", "proof": "import Mathlib\ntheorem ls : 3 = 3 := rfl"}], "timeout": 5})
                v_by = {it["custom_id"]: it for it in r_vj.json()["results"]}
                self.assertFalse(v_by["cand_win"].get("cancelled"))
                self.assertEqual((v_by["late_sib"].get("cancelled"), v_by["late_sib"].get("verdict"), v_by["late_sib"]["response"]["messages"][0]["severity"]), (True, "cancelled", "error"))

                r_ten = await client.post("/api/check", headers={"X-Tenant-Id": "tenant_b"}, json={"group_id": "minif2f_p1", "stop_on_first_pass": True, "group_join": True, "snippets": [{"id": "t2", "code": "import Mathlib\ntheorem t2 : 7 = 7 := rfl"}], "timeout": 5})
                self.assertFalse(r_ten.json()["results"][0].get("cancelled"))

                # 6. POST /api/groups/{group_id}/cancel works with default stop_on_first_pass=False
                inflight = asyncio.create_task(client.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={"group_id": "client_cancel_grp", "snippets": [{"id": "cc", "code": "import Mathlib\ntheorem ccs : 4 = 4 := COOP_SLEEP_2S"}], "timeout": 5}))
                await asyncio.sleep(0.08)
                r_api = await client.post("/api/groups/client_cancel_grp/cancel", json={"winner_id": "external_solver"})
                self.assertGreaterEqual(r_api.json()["cancelled_inflight"], 1)
                cc_it = (await inflight).json()["results"][0]
                self.assertEqual((cc_it.get("cancelled"), cc_it.get("cancelled_by")), (True, "external_solver"))

                await asyncio.sleep(0.08)
                cnt = (await client.get("/metrics")).json()["pool"]["counters"]
                self.assertTrue(cnt["group_cancels_triggered_total"] >= 2 and cnt["group_siblings_cancelled_total"] >= 2 and cnt["kills_total"] == 0)

    async def test_bounded_elastic_scaling_drain_guard_reaper_and_scale_to_zero(self) -> None:
        os.environ.update({
            "LEAN_SERVER_MIN_REPLS": "1", "LEAN_SERVER_STANDBY_COUNT": "0",
            "LEAN_SERVER_IDLE_TTL_S": "0.16", "LEAN_SERVER_SCALE_COOLDOWN_S": "0.08",
            "LEAN_SERVER_INIT_EWMA_EXEC_S": "0.01", "LEAN_SERVER_INIT_EWMA_IMPORT_S": "0.50",
        })
        app = self._make_app(max_repls=4, extra_env={"IMPORT_DELAY_60MS": "1"})
        async with app.router.lifespan_context(app):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                hdr = {"X-Bypass-Cache": "1"}
                for _ in range(40):
                    t1 = (await client.get("/metrics")).json()["pool"]["tier1_mathlib"]
                    if t1["free"] == 1 and t1["bg_warming"] == 0:
                        break
                    await asyncio.sleep(0.02)
                self.assertEqual((t1["min"], t1["max"], t1["free"]), (1, 4, 1))

                # 1. Drain-time guard blocks scale-up on 3 fast proofs
                await client.post("/api/check", headers=hdr, json={"snippets": [{"id": f"f{i}", "code": f"import Mathlib\ntheorem f{i} : {i} = {i} := rfl"} for i in range(3)], "timeout": 5})
                m_f = (await client.get("/metrics")).json()["pool"]
                self.assertEqual((m_f["counters"]["scale_ups_total"], m_f["tier1_mathlib"]["free"]), (0, 1))

                # 2. Continuous closed-loop saturation scales up
                app.state.manager._ewma_exec_s, app.state.manager._ewma_import_s, app.state.manager.saturation_window_s = 0.002, 0.06, 0.08

                async def _cl(w: int) -> None:
                    for s in range(4):
                        self.assertEqual((await client.post("/api/check", headers=hdr, json={"snippets": [{"id": f"cl_{w}_{s}", "code": f"import Mathlib\ntheorem cl_{w}_{s} : 1 = 1 := SLEEP_120MS"}], "timeout": 5})).status_code, 200)

                await asyncio.gather(*(_cl(w) for w in range(3)))
                m_pk = (await client.get("/metrics")).json()["pool"]
                self.assertTrue(m_pk["counters"]["scale_ups_total"] >= 1 and m_pk["tier1_mathlib"]["free"] > 1)

                # 2b. Memory pressure blocks standby ratchet
                os.environ["LEAN_SERVER_FORCE_MEM_PRESSURE"] = "1"
                app.state.manager.standby_target = 1
                app.state.manager._ensure_standby_replenished()
                await asyncio.sleep(0.10)
                prev_su = (await client.get("/metrics")).json()["pool"]["counters"]["scale_ups_total"]
                await client.post("/api/check", headers=hdr, json={"snippets": [{"id": f"mp{i}", "code": f"import Mathlib\ntheorem mp{i} : 1 = 1 := SLEEP_120MS"} for i in range(4)], "timeout": 5})
                self.assertEqual((await client.get("/metrics")).json()["pool"]["counters"]["scale_ups_total"], prev_su)
                app.state.manager.standby_target = 0
                while app.state.manager._standby_free:
                    await app.state.manager._standby_free.popleft().close()
                os.environ.pop("LEAN_SERVER_FORCE_MEM_PRESSURE", None)

                # 3. Idle reaper scales back down to tier1_min=1 keeping core_rank=0
                for _ in range(30):
                    m_now = (await client.get("/metrics")).json()["pool"]
                    if m_now["tier1_mathlib"]["free"] == 1 and m_now["counters"]["scale_downs_total"] >= 1:
                        break
                    await asyncio.sleep(0.05)
                self.assertTrue(m_now["tier1_mathlib"]["free"] == 1 and m_now["counters"]["scale_downs_total"] >= 1)
                m_wrks = [w for w in (await client.get("/debug/workers")).json()["workers"] if w["tier"] == "mathlib"]
                self.assertEqual((len(m_wrks), m_wrks[0]["core_rank"]), (1, 0))

        # 4. Scale-to-zero (min=0) stays 200 healthy and spawns 1 inline worker without stampede
        os.environ.update({"LEAN_SERVER_MIN_REPLS": "0", "LEAN_SERVER_INIT_EWMA_EXEC_S": "0.005", "LEAN_SERVER_INIT_EWMA_IMPORT_S": "2.50", "LEAN_SERVER_SATURATION_WINDOW_S": "5.0"})
        os.environ.pop("LEAN_SERVER_STANDBY_COUNT", None)
        app0 = self._make_app(max_repls=4, extra_env={"IMPORT_DELAY_60MS": "1"})
        async with app0.router.lifespan_context(app0):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app0), base_url="http://test") as c0:
                self.assertEqual(((await c0.get("/health/ready")).status_code, (await c0.get("/metrics")).json()["pool"]["tier1_mathlib"]["free"]), (200, 0))
                rb = await c0.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={"snippets": [{"id": f"z{i}", "code": f"import Mathlib\ntheorem z{i} : {i} = {i} := rfl"} for i in range(4)], "timeout": 5})
                self.assertTrue(all(it["response"]["messages"] == [] for it in rb.json()["results"]))
                self.assertEqual((await c0.get("/metrics")).json()["pool"]["counters"]["direct_spawns_total"], 1)

        # 5. Broken launcher at min=0 transitions /health/ready to 503
        app_bad = self._make_app(max_repls=2, extra_env={"FAIL_ON_IMPORT": "1"})
        async with app_bad.router.lifespan_context(app_bad):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app_bad), base_url="http://test") as cb:
                for i in range(2):
                    await cb.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={"snippets": [{"id": f"bf{i}", "code": "import Mathlib\ntheorem bf : 1 = 1 := rfl"}], "timeout": 2})
                self.assertEqual((await cb.get("/health/ready")).status_code, 503)


if __name__ == "__main__":
    unittest.main()
