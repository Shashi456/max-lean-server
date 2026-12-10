"""End-to-end ASGI + subprocess tests for `max-lean-server`."""

from __future__ import annotations

import asyncio
import json
import os
from pathlib import Path
import tempfile
from typing import Any
import unittest

import _shims
_shims.bootstrap_paths_and_shims()
import httpx  # noqa: E402
from kimina_client import Snippet  # noqa: E402

from server.main import create_app  # noqa: E402
from server.routers.check import run_checks_dicts  # noqa: E402
from server.settings import Settings  # noqa: E402


class TestStep7S6S7Server(unittest.IsolatedAsyncioTestCase):
    def setUp(self) -> None:
        self._tmpdir = tempfile.TemporaryDirectory()
        self.tmp_path = Path(self._tmpdir.name)
        self.count_file = self.tmp_path / "repl_execs.txt"
        self.count_file.write_text("", encoding="utf-8")
        self.mock_repl = _shims.write_mock_repl(self.tmp_path / "mock_repl.py")
        self.telem_file = self.tmp_path / "telemetry.jsonl"
        (self.tmp_path / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n", encoding="utf-8")
        (self.tmp_path / "lake-manifest.json").write_text('{"packages":[{"name":"mathlib","rev":"f4fd7f7e1234567890abcdef"}]}', encoding="utf-8")
        self._saved_env = dict(os.environ)
        os.environ.update({
            "LEAN_SERVER_PIN_WORKERS": "0",
            "LEAN_SERVER_PIN_ORCHESTRATOR": "0",
            "LEAN_SERVER_STANDBY_COUNT": "0",
            "LEAN_SERVER_TELEMETRY_LOG": str(self.telem_file),
        })

    def tearDown(self) -> None:
        os.environ.clear()
        os.environ.update(self._saved_env)
        self._tmpdir.cleanup()

    def _exec_count(self) -> int:
        return len(self.count_file.read_text().splitlines())

    def _make_app(self, max_repls: int = 3) -> Any:
        cfg = Settings(
            host="127.0.0.1", port=8000, repl_path=self.mock_repl, project_dir=self.tmp_path,
            max_repls=max_repls, max_repl_uses=-1, max_repl_mem=12, init_repls={},
        )
        spec = _shims.make_test_spec(
            self.mock_repl, self.tmp_path, ndjson=False,
            extra_env={"MOCK_COUNT_FILE": str(self.count_file)}, fp="fp_v4_34_0_rc1_test",
        )
        return create_app(cfg, launch_spec_override=spec)

    async def test_cache_hit_bypass_iso6_iso7_iso8_and_metrics(self) -> None:
        app = self._make_app(max_repls=3)
        async with app.router.lifespan_context(app):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                # 1. iso_6 header-keyed cache isolation, HIT, and explicit BYPASS on /api/check & /verify
                shared = "theorem ring_id (x : Nat) : x = x := by ring\n"
                r_m1 = await client.post("/api/check", json={"snippets": [{"id": "m1", "code": f"import Mathlib\n{shared}"}], "timeout": 5})
                self.assertEqual((r_m1.headers.get("x-cache-status"), r_m1.json()["results"][0]["response"]["messages"], self._exec_count()), ("MISS", [], 1))

                r_init = await client.post("/api/check", json={"snippets": [{"id": "i1", "code": f"import Init\n{shared}"}], "timeout": 5})
                self.assertEqual((r_init.headers.get("x-cache-status"), self._exec_count()), ("MISS", 2))
                self.assertTrue(any(m["severity"] == "error" for m in r_init.json()["results"][0]["response"]["messages"]))

                r_m2 = await client.post("/api/check", json={"snippets": [{"id": "m2", "code": f"import Mathlib\n{shared}"}], "timeout": 5})
                self.assertEqual((r_m2.headers.get("x-cache-status"), self._exec_count()), ("HIT", 2))

                r_byp = await client.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={"snippets": [{"id": "m3", "code": f"import Mathlib\n{shared}"}], "timeout": 5})
                r_vbyp = await client.post("/verify", json={"codes": [{"custom_id": "v1", "proof": f"import Mathlib\n{shared}"}], "timeout": 5, "bypass_cache": True})
                self.assertEqual((r_byp.headers.get("x-cache-status"), r_vbyp.headers.get("x-cache-status"), self._exec_count()), ("BYPASS", "BYPASS", 4))

                # /verify MISS -> HIT byte-spliced time + infotree_type="original"
                v_code = "import Mathlib\ntheorem v_frag_it : 10 = 10 := rfl\n"
                r_vm = await client.post("/verify", json={"codes": [{"custom_id": "vm1", "proof": v_code}], "timeout": 5, "infotree_type": "original"})
                r_vh = await client.post("/verify", json={"codes": [{"custom_id": "vh1", "proof": v_code}], "timeout": 5, "infotree_type": "original"})
                vm_it, vh_it = r_vm.json()["results"][0], r_vh.json()["results"][0]
                self.assertEqual((r_vm.headers.get("x-cache-status"), r_vh.headers.get("x-cache-status")), ("MISS", "HIT"))
                self.assertIsInstance(vm_it["response"]["time"], float)
                self.assertIsInstance(vh_it["response"]["time"], float)
                self.assertTrue(vm_it["response"].get("infotree"))
                self.assertEqual(vh_it["response"]["infotree"], vm_it["response"]["infotree"])

                # 2. iso_7 short timeout does not poison cache; 3. iso_8 impatient leader + patient waiter
                async def _run_one(sid: str, code: str, to: float) -> Any:
                    return await run_checks_dicts([Snippet(id=sid, code=code)], to, False, app.state.manager, app.state.cache, app.state.workspace_fingerprint, True, None, bypass_cache=False)

                slow7 = "import Init\ntheorem slow_iso7_SLEEP_140MS : 1 = 1 := rfl\n"
                r_s, _ = await _run_one("iso7_s", slow7, 0.04)
                r_l, st_l = await _run_one("iso7_l", slow7, 5.0)
                self.assertIn("timed out", r_s[0]["error"])
                self.assertEqual((st_l, r_l[0]["response"]["messages"]), ("MISS", []))

                slow8 = "import Init\ntheorem slow_iso8_SLEEP_140MS : 2 = 2 := rfl\n"
                before8 = self._exec_count()
                t_lead = asyncio.create_task(_run_one("iso8_l", slow8, 0.04))
                await asyncio.sleep(0.01)
                t_wait = asyncio.create_task(_run_one("iso8_w", slow8, 5.0))
                (rl8, _), (rw8, st8) = await asyncio.gather(t_lead, t_wait)
                self.assertIn("timed out", rl8[0]["error"])
                self.assertEqual((st8, rw8[0]["response"]["messages"], self._exec_count() - before8), ("COALESCE", [], 1))

                # 4. /metrics JSON & Prometheus + 5. /health, /health/live, /health/ready, /api/info
                m_json = (await client.get("/metrics")).json()
                self.assertEqual(m_json["workspace_fingerprint"], "fp_v4_34_0_rc1_test")
                self.assertGreaterEqual(m_json["cache"]["hits"], 1)
                self.assertGreaterEqual(m_json["cache"]["singleflight_coalesced"], 1)
                self.assertGreaterEqual(m_json["cache"]["bypassed"], 2)
                prom = (await client.get("/metrics?format=prometheus")).text
                for token in ("kimina_cache_hits", "kimina_tier1_mathlib_free", "kimina_build_info{", "kimina_snippet_duration_seconds_bucket{"):
                    self.assertIn(token, prom)

                h_json = (await client.get("/health")).json()
                self.assertEqual((h_json["status"], h_json["schema"], h_json["lean_version"], h_json["mathlib_rev"]), ("ok", "leanpool.health/1", "v4.34.0-rc1", "f4fd7f7e1234567890abcdef"))
                self.assertTrue(h_json["pins"]["fingerprint"].startswith("b2b128:") and h_json["pool_ready"])
                self.assertGreaterEqual(h_json["tier1_closure_modules_count"], 5)
                self.assertEqual((await client.get("/health/live")).status_code, 200)
                self.assertEqual((await client.get("/health/ready")).status_code, 200)
                self.assertEqual((await client.get("/api/info")).json()["pins"]["fingerprint"], h_json["pins"]["fingerprint"])

                # 6. Mathlib-first closure vs reversed order vs promote_mathlib + response headers
                r_aug = await client.post("/api/check", json={"snippets": [{"id": "aug7", "code": "import Mathlib\nimport Aesop\ntheorem aug_ring : x + y = y + x := by ring"}], "timeout": 5})
                self.assertEqual((r_aug.json()["results"][0]["response"]["messages"], r_aug.headers.get("x-leanpool-fingerprint"), r_aug.headers.get("x-lean-version")), ([], h_json["pins"]["fingerprint"], "v4.34.0-rc1"))
                self.assertIn("total;dur=", r_aug.headers.get("server-timing", ""))
                c_hits = app.state.manager.metrics.tier1_closure_hits_total
                self.assertGreaterEqual(c_hits, 1)

                await client.post("/api/check", json={"snippets": [{"id": "rev7", "code": "import Aesop\nimport Mathlib\ntheorem rev_t : 1 = 1 := rfl"}], "timeout": 5})
                self.assertEqual(app.state.manager.metrics.tier1_closure_hits_total, c_hits)

                r_prom_pol = await client.post("/api/check", json={"snippets": [{"id": "prom7", "code": "import Aesop\ntheorem prom_ring : x + y = y + x := by ring"}], "timeout": 5, "import_policy": "promote_mathlib"})
                self.assertEqual(r_prom_pol.json()["results"][0]["response"]["messages"], [])
                self.assertTrue(r_prom_pol.json()["results"][0].get("header_promoted"))

                # 7. Zero-line-shift options={"autoImplicit": False}
                ai_code = "import Mathlib\n\n\ntheorem bad_ty : UNBOUND_VAR_X = UNBOUND_VAR_X := rfl\n"
                r_ai0 = await client.post("/api/check", json={"snippets": [{"id": "ai0", "code": ai_code}], "timeout": 5})
                r_ai1 = await client.post("/api/check", json={"snippets": [{"id": "ai1", "code": ai_code}], "timeout": 5, "options": {"autoImplicit": False}})
                self.assertEqual(r_ai0.json()["results"][0]["response"]["messages"], [])
                sr = r_ai1.json()["results"][0]
                self.assertFalse(sr.get("positions_shifted", False))
                self.assertEqual((sr["response"]["messages"][0]["severity"], sr["response"]["messages"][0]["pos"]["line"]), ("error", 4))

                # 8. Uncacheable REPL {"message": ...} error must not double-wrap
                r_err = await client.post("/api/check", json={"snippets": [{"id": "e1", "code": "import Mathlib\nTRIGGER_REPL_MESSAGE_ERR"}], "timeout": 5})
                r_verr = await client.post("/verify", json={"codes": [{"custom_id": "ve1", "proof": "import Mathlib\nTRIGGER_REPL_MESSAGE_ERR"}], "timeout": 5})
                err_resp = r_err.json()["results"][0]["response"]
                self.assertEqual(err_resp["message"], "Could not parse JSON: unexpected token")
                self.assertEqual(err_resp["messages"], [{"severity": "error", "data": "Could not parse JSON: unexpected token"}])
                self.assertNotIn("response", err_resp)
                self.assertEqual(r_verr.json()["results"][0]["response"]["message"], "Could not parse JSON: unexpected token")
                self.assertNotIn("response", r_verr.json()["results"][0]["response"])

                # 9. /debug/requests & /debug/workers + 10. Dead pre-warmed pool -> 503 + bogus co-import
                self.assertGreaterEqual(len((await client.get("/debug/requests?limit=5")).json()["requests"]), 5)
                self.assertGreaterEqual(len((await client.get("/debug/workers")).json()["workers"]), 1)

                mgr = app.state.manager
                saved_h, saved_t2a = list(mgr._tier1_free_heap), list(mgr._tier2a_free)
                mgr._tier1_free_heap.clear()
                mgr._tier2a_free.clear()
                mgr.prewarm_configured = True
                try:
                    r_dead = await client.get("/health")
                    self.assertEqual((r_dead.status_code, r_dead.json()["status"]), (503, "unhealthy"))
                    self.assertIn("tier1_unavailable", r_dead.json()["degraded_reasons"])
                finally:
                    mgr._tier1_free_heap.extend(saved_h)
                    mgr._tier2a_free.extend(saved_t2a)
                    mgr.prewarm_configured = False

                r_bog = await client.post("/api/check", json={"snippets": [{"id": "bog7", "code": "import Mathlib\nimport Mathlib.BogusNonExistent\ntheorem b : 1 = 1 := rfl"}], "timeout": 5})
                self.assertTrue(any(m["severity"] == "error" for m in r_bog.json()["results"][0]["response"]["messages"]))

        telem_lines = [json.loads(ln) for ln in self.telem_file.read_text(encoding="utf-8").splitlines() if ln.strip()]
        self.assertGreaterEqual(len(telem_lines), 4)
        self.assertEqual(telem_lines[0]["lean_version"], "v4.34.0-rc1")
        self.assertIn(telem_lines[0]["endpoint"], ("/api/check", "/verify"))

    async def test_profile_repro_physical_only_and_independent_env_toggles(self) -> None:
        os.environ.update({
            "LEAN_SERVER_PROFILE": "repro", "LEAN_SERVER_CACHE_ENABLED": "0",
            "LEAN_SERVER_SINGLEFLIGHT": "1", "LEAN_SERVER_PREWARM_WAVE1": "0",
        })
        app = self._make_app(max_repls=32)
        async with app.router.lifespan_context(app):
            mgr = app.state.manager
            self.assertEqual((mgr.profile, mgr.smt_cpus, mgr.cpu_pool_order, mgr.tier1_max), ("repro", (), (1, 8, 16, 24), 4))
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                hj = (await client.get("/health")).json()
                self.assertEqual((hj["profile"], hj["smt_enabled"], hj["cache_enabled"], hj["singleflight_enabled"]), ("repro", False, False, True))
                rp = (await client.get("/metrics?format=prometheus")).text
                for tok in ("kimina_profile_repro 1", "kimina_cache_enabled 0", "kimina_singleflight_enabled 1"):
                    self.assertIn(tok, rp)


if __name__ == "__main__":
    unittest.main()
