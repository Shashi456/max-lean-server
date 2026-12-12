"""Targeted regression tests for verification integrity, pool lifecycle, dotenv, options, and client behavior."""

from __future__ import annotations

import asyncio
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import time
from typing import Any
import unittest

import _shims
_shims.bootstrap_paths_and_shims()

import httpx  # noqa: E402
from kimina_client import AsyncKiminaClient, KiminaClient, ReplResponse, Snippet, SnippetStatus, VerifyResponse  # noqa: E402
from kimina_client.models import CheckResponse, is_valid  # noqa: E402
from server.cache_singleflight import has_command_side_effects, is_deterministic_for_cache  # noqa: E402
from server.header_parser import (  # noqa: E402
    inject_options_into_aligned_body,
    inject_options_into_whole_file,
    parse_lakefile_lean_options,
    parse_lean_snippet,
)
from server.lean_env import compute_workspace_fingerprint, resolve_dynlib_paths, resolve_hugetext_path  # noqa: E402
from server.main import create_app  # noqa: E402
from server.manager import Manager  # noqa: E402
from server.repl import project_failure_goals_from_infotree  # noqa: E402
from server.routers.check import _normalize_repl_command_response  # noqa: E402
from server.settings import Environment, Settings  # noqa: E402


class TestClientAndUnitRegressions(unittest.IsolatedAsyncioTestCase):
    def setUp(self) -> None:
        self._saved_env = dict(os.environ)
        self._saved_cwd = os.getcwd()

    def tearDown(self) -> None:
        os.chdir(self._saved_cwd)
        os.environ.clear()
        os.environ.update(self._saved_env)

    def test_client_response_classification_and_provenance(self) -> None:
        r_mixed = ReplResponse(id="x", response={"env": 0, "message": "failed", "messages": []})
        self.assertEqual(r_mixed.response.get("message"), "failed")  # type: ignore[union-attr]
        self.assertEqual(r_mixed.analyze().status, SnippetStatus.repl_error)

        for bad_resp in ({}, {"dirty": True}, {"env": 0, "dirty": True}, {"env": 0, "cancelled": True}, {"env": -1}, {"env": True, "messages": []}):
            r_bad = ReplResponse(id="x", response=bad_resp)
            self.assertEqual(r_bad.analyze().status, SnippetStatus.repl_error, f"Expected repl_error for {bad_resp}")
            self.assertFalse(is_valid(bad_resp))  # type: ignore[arg-type]

        r_ok = ReplResponse(id="x", response={"env": 0}, header_promoted=True, positions_shifted=True)
        self.assertTrue(r_ok.header_promoted)
        self.assertTrue(r_ok.positions_shifted)
        ana = r_ok.analyze()
        self.assertEqual((ana.status, ana.header_promoted, ana.positions_shifted), (SnippetStatus.valid, True, True))

        v_cancel = VerifyResponse.model_validate({
            "results": [{
                "custom_id": "1",
                "cancelled": True,
                "error": "cancel",
                "response": {"messages": [{"severity": "error", "data": "cancel"}], "time": 0},
            }]
        })
        self.assertTrue(v_cancel.results[0].get("cancelled"))
        self.assertEqual(v_cancel.results[0]["response"]["messages"][0]["data"], "cancel")  # type: ignore[index]

        v_mixed = VerifyResponse.model_validate({
            "results": [{
                "custom_id": "2",
                "response": {"env": 0, "message": "failed", "messages": [], "time": 0.1},
            }]
        })
        self.assertEqual(v_mixed.results[0]["response"].get("message"), "failed")  # type: ignore[union-attr]

        norm_bad, proto_err = _normalize_repl_command_response({"env": 0, "message": "failed", "messages": []})
        self.assertIsNone(norm_bad)
        self.assertIsNotNone(proto_err)

        norm_msg, proto_err2 = _normalize_repl_command_response({"message": "failed", "messages": []})
        self.assertIsNone(proto_err2)
        assert norm_msg is not None
        self.assertEqual(norm_msg["messages"][0], {"severity": "error", "data": "failed"})

    def test_hugetext_rollback_and_dual_digest_sidecar(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td).resolve()
            p, h = d / "repl", d / "stage"
            h.mkdir()
            (h / "repl").write_bytes(b"A-opt")
            a_dig = hashlib.blake2b(b"A", digest_size=16).hexdigest()
            a_opt_dig = hashlib.blake2b(b"A-opt", digest_size=16).hexdigest()

            # Legacy 1-token sidecar without binary digest must NOT validate A-opt
            (h / "repl.src_b2b").write_text(a_dig + "\n", encoding="ascii")
            p.write_bytes(b"A")
            os.environ["LEAN_SERVER_HUGETEXT_AUTO_STAGE"] = "0"
            chosen_legacy, ok_legacy = resolve_hugetext_path(str(p), str(h))
            self.assertFalse(ok_legacy)
            self.assertEqual(Path(chosen_legacy).read_bytes(), b"A")

            # Valid dual-digest sidecar accepts A-opt, then A -> B -> A rollback must NOT execute B
            os.environ["LEAN_SERVER_HUGETEXT_AUTO_STAGE"] = "1"
            (h / "repl.src_b2b").write_text(f"{a_dig} {a_opt_dig}\n", encoding="ascii")
            observed = []
            for data in (b"A", b"B", b"A"):
                p.write_bytes(data)
                chosen, _ = resolve_hugetext_path(str(p), str(h))
                observed.append(Path(chosen).read_bytes())
            self.assertEqual(observed, [b"A-opt", b"B", b"A"])
            self.assertFalse((h / "repl.src_b2b").exists())

            # Workspace fingerprint hashes actual repl bytes (even with identical size & mtime)
            proj = d / "proj"
            proj.mkdir()
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n", encoding="utf-8")
            p.write_bytes(b"ABCD")
            st = p.stat()
            fp1 = compute_workspace_fingerprint(str(proj), str(p))
            p.write_bytes(b"WXYZ")
            os.utime(p, ns=(st.st_atime_ns, st.st_mtime_ns))
            fp2 = compute_workspace_fingerprint(str(proj), str(p))
            self.assertNotEqual(fp1, fp2)

    def test_dynlib_sha256_and_cwd_relative_resolution(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td).resolve()
            proj, nt_dir = base / "mathlib4", base / "native_tactics"
            proj.mkdir()
            nt_dir.mkdir()
            so = nt_dir / "libmathlib_tactics_demo.so"
            so.write_bytes(b"ELF_BYTES")
            good_sha = hashlib.sha256(b"ELF_BYTES").hexdigest()

            Path(f"{so}.meta.json").write_text(json.dumps({"sha256": "0" * 64}), encoding="utf-8")
            os.chdir(base)
            paths_bad, ok_bad = resolve_dynlib_paths("./native_tactics/libmathlib_tactics_demo.so", str(proj))
            self.assertFalse(ok_bad)
            self.assertEqual(paths_bad, [])

            Path(f"{so}.meta.json").write_text(json.dumps({"sha256": good_sha}), encoding="utf-8")
            paths_ok, ok_ok = resolve_dynlib_paths("./native_tactics/libmathlib_tactics_demo.so", str(proj))
            self.assertTrue(ok_ok)
            self.assertEqual(paths_ok, [str(so)])

    def test_options_strict_types_lakefile_comments_and_whole_file_indent(self) -> None:
        # 0 != False with baked bool options
        p_check = parse_lean_snippet("#check Nat")
        body_int, shifted_int = inject_options_into_aligned_body(p_check, {"autoImplicit": 0}, baked_options={"autoImplicit": False})
        self.assertTrue(shifted_int)
        self.assertIn("set_option autoImplicit 0", body_int)

        # Reject float for int option
        with self.assertRaises(ValueError):
            inject_options_into_aligned_body(p_check, {"maxRecDepth": 1.0})

        # Preserve exact leading indentation on whole-file option injection
        indented = "import Mathlib\n  theorem t : True := trivial\n"
        inj_wf, wf_sh = inject_options_into_whole_file(indented, parse_lean_snippet(indented), {"autoImplicit": False})
        self.assertTrue(wf_sh)
        self.assertEqual(inj_wf.splitlines(), ["import Mathlib", "set_option autoImplicit false", "  theorem t : True := trivial"])

        # Skip # comments in lakefile.toml and -- comments + .ofBool in lakefile.lean
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            (d / "lakefile.toml").write_text("# autoImplicit = false\nautoImplicit = true\n", encoding="utf-8")
            self.assertEqual(parse_lakefile_lean_options(d), {"autoImplicit": True})

            (d / "lakefile.toml").unlink()
            (d / "lakefile.lean").write_text(
                "-- ⟨`autoImplicit, false⟩\n"
                "/- ⟨`pp.unicode.fun, false⟩ -/\n"
                "leanOptions := #[⟨`autoImplicit, .ofBool true⟩, ⟨`pp.unicode.fun, Lean.DataValue.ofBool true⟩]\n",
                encoding="utf-8",
            )
            self.assertEqual(parse_lakefile_lean_options(d), {"autoImplicit": True, "pp.unicode.fun": True})

        # Invalid LEAN_SERVER_DEFAULT_OPTIONS fails fast at startup
        os.environ["LEAN_SERVER_DEFAULT_OPTIONS"] = '{"bad-name": 1}'
        with self.assertRaises(ValueError):
            Manager(max_repls=1)

    def test_unified_taint_predicate_and_failure_goals_strict_budget(self) -> None:
        for impure in (
            "import Std\n#eval Std.Time.Timestamp.now",
            "run_meta pure ()",
            "run_tac pure ()",
            "def f := Task.spawn (fun _ => 1)",
            "elab \"foo\" : term => pure default",
            "IO.FS.readFile \"/etc/hosts\"",
        ):
            self.assertTrue(has_command_side_effects(impure), impure)
            self.assertFalse(is_deterministic_for_cache(impure), impure)
        self.assertFalse(has_command_side_effects("import Mathlib\ntheorem ok : 1 + 1 = 2 := by ring"))

        # Strict failure_goals budget enforcement even for tiny max_bytes=128
        raw = {
            "env": 0,
            "messages": [{"severity": "error", "pos": {"line": 1, "column": 1}, "data": "err"}],
            "infotree": [{
                "node": {
                    "stx": {"range": {"start": {"line": 1, "column": 1}, "finish": {"line": 1, "column": 1}}, "pp": "simp"},
                    "goalsBefore": ["x" * 400],
                    "goalsAfter": [],
                },
                "children": [],
            }],
        }
        proj = project_failure_goals_from_infotree(raw, max_bytes=128)
        self.assertLessEqual(len(json.dumps(proj, separators=(",", ":")).encode("utf-8")), 128)

    async def test_dotenv_direct_launch_and_environment_default(self) -> None:
        for k in list(os.environ):
            if k.startswith("LEAN_SERVER_"):
                os.environ.pop(k, None)
        with tempfile.TemporaryDirectory() as td:
            os.chdir(td)
            self.assertEqual(Settings().environment, Environment.prod)
            (Path(td) / ".env").write_text(
                "LEAN_SERVER_MAX_REPLS=7\n"
                "LEAN_SERVER_PROFILE=repro  # physical cores only\n"
                "LEAN_SERVER_CACHE_ENABLED=0\n"
                "LEAN_SERVER_SINGLEFLIGHT=0\n"
                "LEAN_SERVER_TIER1_MIN=0\n",
                encoding="utf-8",
            )
            cfg = Settings()
            self.assertEqual(cfg.max_repls, 7)
            mgr = Manager(max_repls=cfg.max_repls)
            self.assertEqual((mgr.profile, mgr.tier1_min, mgr.standby_target), ("repro", 0, 0))

            app = create_app(cfg, launch_spec_override=None)
            async with app.router.lifespan_context(app):
                self.assertFalse(app.state.cache.cache_enabled)
                self.assertFalse(app.state.cache.singleflight_enabled)
                self.assertEqual(app.state.manager.profile, "repro")

            # Process environment strictly overrides .env
            os.environ["LEAN_SERVER_PROFILE"] = "throughput"
            self.assertEqual(Manager(max_repls=cfg.max_repls).profile, "throughput")

    async def test_sync_client_order_and_nonpositive_max_workers(self) -> None:
        sync_c = KiminaClient(api_url="http://127.0.0.1:1")
        try:
            with self.assertRaises(ValueError):
                sync_c.check(["#check Nat"], max_workers=0, show_progress=False)

            def _stub_api_check(snippets: list[Snippet], *_: Any, **__: Any) -> CheckResponse:
                if "SLOW" in snippets[0].code:
                    time.sleep(0.08)
                return CheckResponse(results=[ReplResponse(id=snippets[0].id, response={"env": 0, "messages": [{"severity": "info", "data": snippets[0].code}]})])

            sync_c.api_check = _stub_api_check  # type: ignore[method-assign]
            res = sync_c.check(["SLOW_FIRST", "FAST_SECOND"], batch_size=1, max_workers=2, show_progress=False)
            self.assertEqual([r.response["messages"][0]["data"] for r in res.results], ["SLOW_FIRST", "FAST_SECOND"])  # type: ignore[index]
        finally:
            sync_c.close()

        async_c = AsyncKiminaClient(api_url="http://127.0.0.1:1")
        try:
            with self.assertRaises(ValueError):
                await asyncio.wait_for(async_c.check(["#check Nat"], max_workers=0, show_progress=False), timeout=0.5)
        finally:
            await async_c.close()

        # Permanent 422 responses must not be retried by _query
        attempts = 0

        def _handler_422(req: httpx.Request) -> httpx.Response:
            nonlocal attempts
            attempts += 1
            return httpx.Response(422, json={"detail": "bad input"}, request=req)

        c422 = KiminaClient(api_url="http://test", n_retries=3)
        c422.session = httpx.Client(transport=httpx.MockTransport(_handler_422))
        try:
            with self.assertRaises(httpx.HTTPStatusError):
                c422.api_check([Snippet(id="a", code="#check Nat")], safe=False)
            self.assertEqual(attempts, 1)
        finally:
            c422.close()


class TestServerLifecycleAndRouterRegressions(unittest.IsolatedAsyncioTestCase):
    def setUp(self) -> None:
        self._tmpdir = tempfile.TemporaryDirectory()
        self.root = Path(self._tmpdir.name).resolve()
        self.proj = self.root / "mathlib4"
        self.proj.mkdir()
        (self.proj / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n", encoding="utf-8")
        self.repl_bin = _shims.write_mock_repl(self.root / "mock_repl.py")
        self._saved_env = dict(os.environ)
        os.environ.update({"LEAN_SERVER_PIN_ORCHESTRATOR": "0", "LEAN_SERVER_PIN_WORKERS": "0", "LEAN_SERVER_STANDBY_COUNT": "0"})

    def tearDown(self) -> None:
        os.environ.clear()
        os.environ.update(self._saved_env)
        self._tmpdir.cleanup()

    def _make_app(self, *, max_repls: int = 4, repl_bin: Path | None = None, extra_env: dict[str, str] | None = None) -> Any:
        rb = repl_bin or self.repl_bin
        cfg = Settings(
            host="127.0.0.1", port=0, environment=Environment.prod, lean_version="v4.34.0-rc1",
            repl_path=rb, project_dir=self.proj, max_repls=max_repls, max_repl_uses=-1, max_repl_mem=4, max_wait=10,
        )
        spec = _shims.make_test_spec(rb, self.proj, ndjson=True, extra_env=extra_env, fp="fp_audit_test")
        return create_app(cfg, launch_spec_override=spec)

    async def test_verify_422_and_request_validation_and_eval_cache_and_header_diag(self) -> None:
        # Custom mock that reports Bogus column from actual command text
        col_mock = self.root / "col_mock.py"
        col_src = _shims.MOCK_REPL_SCRIPT.format(python=sys.executable).replace(
            'msgs.append({"severity": "error", "pos": {"line": 1, "column": 0}, "data": "unknown module prefix \'Bogus\'"})',
            'col_b = next((ln.find("Bogus") for ln in cmd.splitlines() if "Bogus" in ln), 0)\n        msgs.append({"severity": "error", "pos": {"line": 1, "column": col_b}, "data": "unknown module prefix \'Bogus\'"})',
        )
        col_mock.write_text(col_src, encoding="utf-8")
        os.chmod(col_mock, 0o755)

        os.environ["LEAN_SERVER_TIER1_CLOSURE_MODULES"] = "Bogus"
        app = self._make_app(max_repls=2, repl_bin=col_mock)
        async with app.router.lifespan_context(app):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                # P0.2: /verify & /one_pass_verify_batch reject empty codes and missing proof with 422
                for ep in ("/verify", "/one_pass_verify_batch"):
                    self.assertEqual((await client.post(ep, json={"codes": []})).status_code, 422)
                    self.assertEqual((await client.post(ep, json={"codes": [{"custom_id": 1}]})).status_code, 422)
                    self.assertEqual((await client.post(ep, json={"codes": [{"custom_id": 1, "proof": None}]})).status_code, 422)
                    self.assertEqual((await client.post(ep, json={"codes": [{"custom_id": 1, "proof": 123}]})).status_code, 422)
                    self.assertEqual((await client.post(ep, json={"codes": [{"custom_id": 1, "proof": ""}]})).status_code, 200)

                # P1.12 & P1.19: strict option scalar types, strict booleans, whitespace group_id, stripped infotree
                self.assertEqual((await client.post("/api/check", json={"snippets": [{"id": "o1", "code": "#check Nat"}], "options": {"maxRecDepth": 1.0}})).status_code, 422)
                self.assertEqual((await client.post("/api/check", json={"snippets": [{"id": "b1", "code": "#check Nat"}], "reuse": "false"})).status_code, 422)
                self.assertEqual((await client.post("/api/check", json={"snippets": [{"id": "b2", "code": "#check Nat"}], "bypass_cache": "true"})).status_code, 422)
                self.assertEqual((await client.post("/api/check", json={"snippets": [{"id": "g1", "code": "#check Nat"}], "group_id": "   "})).status_code, 422)
                self.assertEqual((await client.post("/api/check", json={"snippets": [{"id": "t1", "code": "#check Nat"}], "timeout": True})).status_code, 422)
                r_it = await client.post("/api/check", json={"snippets": [{"id": "it1", "code": "#check Nat"}], "infotree": " full "})
                self.assertEqual(r_it.status_code, 200)

                # P0.3: Stale TIER1_CLOSURE_MODULES=Bogus NEVER makes invalid import succeed on warm path
                bogus_code = "import Mathlib\nimport Bogus\nexample : True := trivial\n"
                r_warm = await client.post("/api/check", json={"snippets": [{"id": "bw", "code": bogus_code}], "timeout": 5})
                r_fresh = await client.post("/api/check", json={"snippets": [{"id": "bf", "code": bogus_code}], "reuse": False, "timeout": 5})
                self.assertTrue(any(m["severity"] == "error" for m in r_warm.json()["results"][0]["response"]["messages"]))
                self.assertTrue(any(m["severity"] == "error" for m in r_fresh.json()["results"][0]["response"]["messages"]))
                self.assertNotIn("Bogus", app.state.manager.mathlib_closure_modules)

                # P1.1 + P2.11: #eval is NEVER cached and taint retirement does NOT inflate rss_recycles_total
                eval_code = "import Mathlib\n#eval Std.Time.Timestamp.now\n"
                r_e1 = await client.post("/api/check", json={"snippets": [{"id": "e1", "code": eval_code}], "timeout": 5})
                r_e2 = await client.post("/api/check", json={"snippets": [{"id": "e2", "code": eval_code}], "timeout": 5})
                self.assertEqual((r_e1.headers.get("x-cache-status"), r_e2.headers.get("x-cache-status")), ("BYPASS", "BYPASS"))
                self.assertEqual((await client.get("/metrics")).json()["pool"]["counters"]["rss_recycles_total"], 0)

                # P1.2: Header failure diagnostics are NOT conflated across different raw header indentations (sequential + concurrent)
                r_h1 = await client.post("/api/check", json={"snippets": [{"id": "h1", "code": "  import Bogus\n#check Nat"}], "timeout": 5})
                r_h2 = await client.post("/api/check", json={"snippets": [{"id": "h2", "code": "import Bogus\n#check Nat"}], "timeout": 5})
                c1 = r_h1.json()["results"][0]["response"]["messages"][0]["pos"]["column"]
                c2 = r_h2.json()["results"][0]["response"]["messages"][0]["pos"]["column"]
                self.assertEqual((c1, c2), (9, 7))
                self.assertEqual((r_h1.headers.get("x-cache-status"), r_h2.headers.get("x-cache-status")), ("MISS", "MISS"))

                r_hc1, r_hc2 = await asyncio.gather(
                    client.post("/api/check", json={"snippets": [{"id": "hc1", "code": "  import Bogus\n#check Bool -- SLEEP_120MS"}], "timeout": 5}),
                    client.post("/api/check", json={"snippets": [{"id": "hc2", "code": "import Bogus\n#check Bool -- SLEEP_120MS"}], "timeout": 5}),
                )
                cc1 = r_hc1.json()["results"][0]["response"]["messages"][0]["pos"]["column"]
                cc2 = r_hc2.json()["results"][0]["response"]["messages"][0]["pos"]["column"]
                self.assertEqual((cc1, cc2), (9, 7))

                # P1.10: run_meta timeout kills worker immediately (consistent with normal completion taint retirement)
                r_rm = await client.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={"snippets": [{"id": "rm1", "code": "import Mathlib\nrun_meta pure () -- COOP_SLEEP_2S"}], "timeout": 0.08})
                self.assertIn("timed out", r_rm.json()["results"][0]["error"])
                await asyncio.sleep(0.05)
                cnt = (await client.get("/metrics")).json()["pool"]["counters"]
                self.assertEqual(cnt["soft_cancels_succeeded_total"], 0)
                self.assertGreaterEqual(cnt["kills_total"], 1)

        # P0.3 filter check: TIER1_CLOSURE_MODULES=Aesop,Bogus admits verified Aesop, rejects Bogus, filters out Std
        os.environ["LEAN_SERVER_TIER1_CLOSURE_MODULES"] = "Aesop,Bogus"
        app_f = self._make_app(max_repls=2, repl_bin=col_mock)
        async with app_f.router.lifespan_context(app_f):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app_f), base_url="http://test") as client:
                await client.post("/api/check", json={"snippets": [{"id": "warm", "code": "import Mathlib\ntheorem w : True := trivial"}], "timeout": 5})
                self.assertIn("Aesop", app_f.state.manager.mathlib_closure_modules)
                self.assertNotIn("Bogus", app_f.state.manager.mathlib_closure_modules)
                self.assertNotIn("Std", app_f.state.manager.mathlib_closure_modules)

    async def test_wave2_exact_count_and_standby_at_min_one(self) -> None:
        # Wave 2 must produce exactly tier1_min=2 workers (not 3)
        os.environ.update({"LEAN_SERVER_PREWARM_WAVE1": "1", "LEAN_SERVER_TIER1_MIN": "2", "LEAN_SERVER_TIER1_MAX": "4", "LEAN_SERVER_STANDBY_COUNT": "0"})
        app2 = self._make_app(max_repls=4)
        async with app2.router.lifespan_context(app2):
            mgr = app2.state.manager
            for _ in range(100):
                if mgr.wave2_settled and mgr._live_tier1_count() >= 2:
                    break
                await asyncio.sleep(0.02)
            self.assertEqual(mgr._live_tier1_count(), 2)

        # tier1_min=1 with standby=1 must still replenish standby
        os.environ.update({"LEAN_SERVER_PREWARM_WAVE1": "1", "LEAN_SERVER_TIER1_MIN": "1", "LEAN_SERVER_TIER1_MAX": "4", "LEAN_SERVER_STANDBY_COUNT": "1"})
        app1 = self._make_app(max_repls=4)
        async with app1.router.lifespan_context(app1):
            mgr1 = app1.state.manager
            for _ in range(100):
                if mgr1.wave2_settled and mgr1._live_tier1_count() == 1 and len(mgr1._standby_free) == 1:
                    break
                await asyncio.sleep(0.02)
            self.assertEqual((mgr1._live_tier1_count(), len(mgr1._standby_free)), (1, 1))

    async def test_fg_spawn_cancel_wakes_queued_waiter(self) -> None:
        os.environ.update({"LEAN_SERVER_PREWARM_WAVE1": "0", "LEAN_SERVER_TIER1_MIN": "1", "LEAN_SERVER_TIER1_MAX": "1", "LEAN_SERVER_STANDBY_COUNT": "0"})
        spec = _shims.make_test_spec(self.repl_bin, self.proj, ndjson=True, fp="fp_fg")
        mgr = Manager(max_repls=1, launch_spec=spec)
        await mgr.initialize_repls()
        try:
            first_entered, release_first = asyncio.Event(), asyncio.Event()
            orig_create = mgr._create_and_prep_worker
            calls = 0

            async def _hooked_create(*args: Any, **kwargs: Any) -> Any:
                nonlocal calls
                calls += 1
                if calls == 1:
                    first_entered.set()
                    await release_first.wait()
                return await orig_create(*args, **kwargs)

            mgr._create_and_prep_worker = _hooked_create  # type: ignore[method-assign]
            t_a = asyncio.create_task(mgr.acquire_mathlib_repl(timeout=2.0))
            await asyncio.wait_for(first_entered.wait(), timeout=2.0)
            t_b = asyncio.create_task(mgr.acquire_mathlib_repl(timeout=2.0))
            await asyncio.sleep(0.02)
            self.assertEqual(len(mgr._tier1_waiter_heap), 1)

            t_a.cancel()
            with self.assertRaises(asyncio.CancelledError):
                await t_a

            repl_b, fail_b = await asyncio.wait_for(t_b, timeout=3.0)
            self.assertIsNone(fail_b)
            self.assertIsNotNone(repl_b)
            assert repl_b is not None
            await mgr.release_repl(repl_b)
        finally:
            await mgr.cleanup()

    async def test_readiness_requires_mathlib_when_tier1_min_positive(self) -> None:
        # Mock where ONLY `import Mathlib` fails while Init succeeds
        mathlib_fail = self.root / "mathlib_fail_mock.py"
        src = _shims.MOCK_REPL_SCRIPT.format(python=sys.executable).replace(
            'if "FAIL_ON_IMPORT" in os.environ and base_env is None:\n        sys.exit(1)',
            'if "FAIL_MATHLIB_ONLY" in os.environ and base_env is None and "import Mathlib" in cmd:\n        sys.exit(1)',
        )
        mathlib_fail.write_text(src, encoding="utf-8")
        os.chmod(mathlib_fail, 0o755)

        os.environ.update({"LEAN_SERVER_PREWARM_WAVE1": "1", "LEAN_SERVER_TIER1_MIN": "1", "LEAN_SERVER_TIER1_MAX": "2", "LEAN_SERVER_STANDBY_COUNT": "0"})
        app = self._make_app(max_repls=2, repl_bin=mathlib_fail, extra_env={"FAIL_MATHLIB_ONLY": "1"})
        async with app.router.lifespan_context(app):
            mgr = app.state.manager
            for _ in range(100):
                if mgr._tier1_bg_inflight == 0 and len(mgr._tier2a_free) >= 1:
                    break
                await asyncio.sleep(0.02)
            self.assertGreaterEqual(len(mgr._tier2a_free), 1)
            self.assertFalse(mgr.pool_ready)
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                r_ready = await client.get("/health/ready")
                r_health = await client.get("/health")
                self.assertEqual(r_ready.status_code, 503)
                self.assertEqual(r_health.status_code, 503)
                self.assertEqual(r_ready.json()["status"], "unhealthy")


if __name__ == "__main__":
    unittest.main()
