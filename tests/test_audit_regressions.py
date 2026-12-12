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
from unittest import mock
from kimina_client import AsyncKiminaClient, Diagnostics, KiminaClient, OutcomeKind, ReplResponse, Snippet, SnippetStatus, VerifyResponse  # noqa: E402
from kimina_client.models import CheckResponse, has_sorry, is_valid  # noqa: E402
from server.cache_singleflight import (  # noqa: E402
    FlightMeta,
    InflightFlight,
    RawVerifyOutcome,
    VerificationCacheSingleflight,
    has_command_side_effects,
    is_deterministic_for_cache,
    make_cache_key,
    summarize_lean_payload,
)
from server.header_parser import (  # noqa: E402
    inject_options_into_aligned_body,
    inject_options_into_whole_file,
    parse_lakefile_lean_options,
    parse_lean_snippet,
    strip_lean_comments_and_strings,
)
from server.lean_env import build_bwrap_prefix, compute_workspace_fingerprint, resolve_dynlib_paths, resolve_hugetext_path  # noqa: E402
from server.main import create_app  # noqa: E402
from server.manager import Manager, PoolLifecycle, WorkerSlotState  # noqa: E402
from server.repl import Repl, ReplState, project_failure_goals_from_infotree  # noqa: E402
from server.routers.check import (  # noqa: E402
    _classify_lean_payload_outcome,
    _classify_raw_cached_outcome,
    _is_clean_verified_pass,
    _normalize_repl_command_response,
)
from server.settings import (  # noqa: E402
    Environment,
    LeanError,
    LeanExecTimeoutError,
    QueueTimeoutError,
    ReplError,
    Settings,
    dumps_bytes,
    loads_bytes_strict_repl,
)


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

            # Valid dual-digest sidecar accepts A-opt; content-addressed B stages to <b2b16(B)>/repl without clobbering A!
            os.environ["LEAN_SERVER_HUGETEXT_AUTO_STAGE"] = "1"
            (h / "repl.src_b2b").write_text(f"{a_dig} {a_opt_dig}\n", encoding="ascii")
            b_b2b16 = hashlib.blake2b(b"B", digest_size=16).hexdigest()[:16]
            observed = []
            for data in (b"A", b"B", b"A"):
                p.write_bytes(data)
                chosen, ok_ch = resolve_hugetext_path(str(p), str(h))
                self.assertTrue(ok_ch)
                observed.append(Path(chosen).read_bytes())
            self.assertEqual(observed, [b"A-opt", b"B", b"A-opt"])
            self.assertTrue((h / b_b2b16 / "repl").is_file())
            self.assertTrue((h / b_b2b16 / "repl.src_b2b").is_file())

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

    def test_bench_api_adapter_malformed_corpus(self) -> None:
        bench_dir = str(_shims.REPO_ROOT / "bench")
        if bench_dir not in sys.path:
            sys.path.insert(0, bench_dir)
        import api_adapter as aa  # type: ignore[import-not-found]

        malformed_items = [
            {"id": "no_env", "response": {"messages": []}},
            {"id": "neg_env", "response": {"env": -1, "messages": []}},
            {"id": "bool_env", "response": {"env": True, "messages": []}},
            {"id": "empty_resp", "response": {}},
            {"id": "msg_with_empty_msgs", "response": {"env": 0, "message": "boom", "messages": []}},
            {"id": "msg_no_env_empty_msgs", "response": {"message": "boom", "messages": []}},
            {"id": "dirty_frame", "response": {"env": 0, "dirty": True, "messages": []}},
            {"id": "cancelled_frame", "response": {"env": 0, "cancelled": True, "messages": []}},
            {"id": "top_cancelled", "cancelled": True, "outcome_kind": "cancelled", "error": "cancelled"},
            {"id": "unknown_err", "error": "unexpected transport failure"},
            {"id": "queue_to", "error": "Timed out waiting for a Mathlib REPL", "outcome_kind": "queue_timeout"},
            {"id": "overloaded", "error": "saturated", "outcome_kind": "overloaded"},
            {"id": "shutting_down", "error": "draining", "outcome_kind": "shutting_down"},
            {"id": "bad_severity", "response": {"env": 0, "messages": [{"severity": "mystery", "data": "x"}]}},
            {"id": "valid_kind_corrupt_resp", "outcome_kind": "valid", "response": {"env": -1, "messages": []}},
        ]
        for item in malformed_items:
            outcome, _, _, _, _ = aa.classify_response_item(item, 200)
            self.assertEqual(outcome, aa.OUTCOME_SERVER_ERROR, f"Expected server_error for {item}, got {outcome}")

        self.assertEqual(aa.classify_response_item({"id": "lt", "error": "Lean REPL command timed out in 5s", "outcome_kind": "lean_timeout"}, 200)[0], aa.OUTCOME_TIMEOUT)
        self.assertEqual(aa.classify_response_item({"id": "hb", "outcome_kind": "heartbeat_limit", "response": {"env": 0, "messages": [{"severity": "error", "data": "deterministic timeout"}]}}, 200)[0], aa.OUTCOME_INVALID)
        self.assertEqual(aa.classify_response_item({"id": "ok", "outcome_kind": "valid", "response": {"env": 0, "messages": []}}, 200)[0], aa.OUTCOME_VALID)
        self.assertEqual(aa.classify_response_item({"id": "sr", "outcome_kind": "sorry", "response": {"env": 0, "messages": [{"severity": "warning", "data": "declaration uses 'sorry'"}]}}, 200)[0], aa.OUTCOME_SORRY)

    async def test_l1_exec_s_timeout_rejection_and_singleflight_exec_started_split(self) -> None:
        cache = VerificationCacheSingleflight(max_entries=128, server_max_timeout=30.0)
        key = make_cache_key("fp", "import Mathlib", "theorem slow_cached : True := trivial")

        async def _slow_outcome(_flight: InflightFlight) -> RawVerifyOutcome:
            _flight.mark_executing()
            return RawVerifyOutcome(payload={"env": 0, "messages": []}, is_cacheable=True, exec_s=0.35, positions_shifted=True)

        meta1 = FlightMeta()
        _, st1 = await cache.execute(key=key, timeout=5.0, bypass_cache=False, compute_fn=_slow_outcome, pass_flight=True, out_meta=meta1)
        self.assertEqual(st1, "MISS")
        self.assertTrue(meta1.positions_shifted)

        # L1 hit with tighter timeout (< exec_s=0.35) MUST reject with LeanExecTimeoutError!
        with self.assertRaises(LeanExecTimeoutError):
            await cache.execute(key=key, timeout=0.10, bypass_cache=False, compute_fn=_slow_outcome, pass_flight=True)
        self.assertEqual(cache.stats.timeout_budget_rejected, 1)

        # L1 hit with sufficient timeout (>= exec_s) succeeds and preserves positions_shifted!
        meta2 = FlightMeta()
        _, st2 = await cache.execute(key=key, timeout=1.0, bypass_cache=False, compute_fn=_slow_outcome, pass_flight=True, out_meta=meta2)
        self.assertEqual(st2, "HIT")
        self.assertTrue(meta2.positions_shifted)

        # Singleflight exec_started queue-vs-exec split
        key_q = make_cache_key("fp", "import Mathlib", "theorem queued_split : True := trivial")
        release_queue = asyncio.Event()
        entered_queue = asyncio.Event()

        async def _queued_compute(flight: InflightFlight) -> RawVerifyOutcome:
            entered_queue.set()
            await release_queue.wait()
            flight.mark_executing()
            await asyncio.sleep(0.03)
            return RawVerifyOutcome(payload={"env": 0, "messages": []}, is_cacheable=True, exec_s=0.03, positions_shifted=True)

        t_leader = asyncio.create_task(cache.execute(key=key_q, timeout=0.08, queue_timeout=1.0, bypass_cache=False, compute_fn=_queued_compute, pass_flight=True))
        await asyncio.wait_for(entered_queue.wait(), timeout=1.0)
        # Waiter with tiny queue_timeout fails with QueueTimeoutError (NOT LeanExecTimeoutError)
        with self.assertRaises(QueueTimeoutError):
            await cache.execute(key=key_q, timeout=5.0, queue_timeout=0.03, bypass_cache=False, compute_fn=_queued_compute, pass_flight=True)
        # Coalesced waiter with tight execution timeout (0.08) still succeeds after 0.10s queue wait + 0.03s exec!
        meta_coal = FlightMeta()
        t_coal = asyncio.create_task(cache.execute(key=key_q, timeout=0.08, queue_timeout=1.0, bypass_cache=False, compute_fn=_queued_compute, pass_flight=True, out_meta=meta_coal))
        await asyncio.sleep(0.10)
        release_queue.set()
        (_, st_l), (_, st_c) = await asyncio.gather(t_leader, t_coal)
        self.assertEqual((st_l, st_c), ("MISS", "COALESCE"))
        self.assertTrue(meta_coal.positions_shifted)
        await cache.close_and_join()

    async def test_cleanup_tasks_survive_cleanup_cancellation(self) -> None:
        mgr = Manager(max_repls=1)
        close_started = asyncio.Event()
        close_finished = False

        async def _slow_close() -> None:
            nonlocal close_finished
            close_started.set()
            await asyncio.sleep(0.06)
            close_finished = True

        mgr._spawn_cleanup(_slow_close())
        await asyncio.wait_for(close_started.wait(), timeout=1.0)
        await mgr.cleanup()
        self.assertTrue(close_finished)
        self.assertEqual(mgr.lifecycle, PoolLifecycle.STOPPED)
        self.assertEqual(len(mgr._cleanup_tasks), 0)

    async def test_health_ready_503_when_pool_ready_false_and_during_drain(self) -> None:
        os.environ.update({"LEAN_SERVER_PREWARM_WAVE1": "0", "LEAN_SERVER_TIER1_MIN": "1", "LEAN_SERVER_TIER1_MAX": "1", "LEAN_SERVER_STANDBY_COUNT": "0"})
        app = self._make_app(max_repls=1)
        async with app.router.lifespan_context(app):
            mgr = app.state.manager
            self.assertFalse(mgr.pool_ready)
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                r_unready = await client.get("/health/ready")
                self.assertEqual(r_unready.status_code, 503)
                self.assertNotEqual(r_unready.json()["state"], "ready")

                # Warm one worker so pool becomes ready
                r_ok = await client.post("/api/check", json={"snippets": [{"id": "w1", "code": "import Mathlib\ntheorem w1 : 1 = 1 := rfl"}], "timeout": 5})
                self.assertEqual(r_ok.status_code, 200)
                self.assertEqual(r_ok.json()["results"][0]["outcome_kind"], "valid")
                self.assertFalse(r_ok.json()["results"][0]["retryable"])
                self.assertEqual((await client.get("/health/ready")).status_code, 200)

                # begin_drain flips /health/ready to 503 + Retry-After: 5 and rejects new admissions with 503
                mgr.begin_drain(30.0)
                r_dr = await client.get("/health/ready")
                self.assertEqual(r_dr.status_code, 503)
                self.assertEqual(r_dr.headers.get("retry-after"), "5")
                self.assertEqual(r_dr.json()["state"], "draining")
                r_admit = await client.post("/api/check", json={"snippets": [{"id": "d1", "code": "import Mathlib\ntheorem d1 : 1 = 1 := rfl"}], "timeout": 5})
                self.assertEqual(r_admit.status_code, 503)
                self.assertEqual(r_admit.headers.get("retry-after"), "5")

    async def test_tier2b_lost_wakeup_cascade_and_deque_pruning(self) -> None:
        os.environ.update({"LEAN_SERVER_TIER2B_MAX": "1", "LEAN_SERVER_PREWARM_WAVE1": "0"})
        spec = _shims.make_test_spec(self.repl_bin, self.proj, ndjson=True, fp="fp_2b")
        mgr = Manager(max_repls=1, launch_spec=spec)
        await mgr.initialize_repls()
        try:
            r1, f1 = await mgr.acquire_fallback_repl("import Mathlib.Tactic", timeout=5.0)
            self.assertIsNone(f1)
            assert r1 is not None

            # Enqueue W1 (will cancel right as woken with None) and W2 (must wake via cascade!)
            t_w1 = asyncio.create_task(mgr.acquire_fallback_repl("import Aesop", timeout=5.0))
            t_w2 = asyncio.create_task(mgr.acquire_fallback_repl("import Std", timeout=5.0))
            await asyncio.sleep(0.03)
            self.assertEqual(len(mgr._tier2b_waiters), 2)

            # Cancel W1 synchronously right after releasing r1 so W1 receives fut.set_result(None) then hits orphan reclaim(None)
            await mgr.release_repl(r1)
            t_w1.cancel()
            try:
                r_w1, _ = await t_w1
                if r_w1 is not None:
                    await mgr.release_repl(r_w1)
            except asyncio.CancelledError:
                pass

            r_w2, f_w2 = await asyncio.wait_for(t_w2, timeout=3.0)
            self.assertIsNone(f_w2)
            self.assertIsNotNone(r_w2)
            assert r_w2 is not None
            await mgr.release_repl(r_w2)
        finally:
            await mgr.cleanup()

    async def test_expected_fingerprint_409_and_native_declarations_winner(self) -> None:
        decl_mock = self.root / "decl_mock.py"
        src = _shims.MOCK_REPL_SCRIPT.format(python=sys.executable)
        src = src.replace(
            '"load_dynlib": True, "fast_sorry_scan": True,',
            '"load_dynlib": True, "fast_sorry_scan": True, "declarations": True, "maxHeartbeats": True, "patchId": "repl-fastpath-v3",',
        )
        src = src.replace(
            'resp = {"env": assigned, "messages": msgs, "heartbeats": 900}',
            'resp = {"env": assigned, "messages": msgs, "heartbeats": 900}\n'
            '    if req.get("includeDecls"):\n'
            '        if "DEF_ONLY" in cmd:\n'
            '            resp["declarations"] = [{"name": "helper", "kind": "defn", "axioms": [], "hasSorryInType": False, "hasSorryInValue": False, "isUnsafe": False, "isPartial": False, "isAux": False}]\n'
            '        elif "BAD_AXIOM" in cmd:\n'
            '            resp["declarations"] = [{"name": "target_p", "kind": "thm", "axioms": ["evilAx"], "hasSorryInType": False, "hasSorryInValue": False, "isUnsafe": False, "isPartial": False, "isAux": False}]\n'
            '        elif "GOOD_TARGET" in cmd:\n'
            '            resp["declarations"] = [{"name": "target_p", "kind": "thm", "axioms": ["propext"], "hasSorryInType": False, "hasSorryInValue": False, "isUnsafe": False, "isPartial": False, "isAux": False}]\n'
            '        else:\n'
            '            resp["declarations"] = [{"name": "other_p", "kind": "thm", "axioms": [], "hasSorryInType": False, "hasSorryInValue": False, "isUnsafe": False, "isPartial": False, "isAux": False}]',
        )
        decl_mock.write_text(src, encoding="utf-8")
        os.chmod(decl_mock, 0o755)

        spec = _shims.make_test_spec(decl_mock, self.proj, ndjson=True, fp="fp_decl")
        from dataclasses import replace as dc_replace
        spec = dc_replace(spec, capabilities=dc_replace(spec.capabilities, declarations=True, max_heartbeats=True, patch_id="repl-fastpath-v3"))
        cfg = Settings(host="127.0.0.1", port=0, environment=Environment.prod, lean_version="v4.34.0-rc1", repl_path=decl_mock, project_dir=self.proj, max_repls=4, max_repl_uses=-1, max_repl_mem=4, max_wait=10)
        app = create_app(cfg, launch_spec_override=spec)
        async with app.router.lifespan_context(app):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app), base_url="http://test") as client:
                fp = app.state.health_pins["fingerprint"]
                # Mismatched expected_fingerprint and If-Match both return 409 Conflict
                r409_body = await client.post("/api/check", json={"snippets": [{"id": "f1", "code": "import Mathlib\ntheorem f1 : 1 = 1 := rfl"}], "expected_fingerprint": "b2b128:00000000000000000000000000000000"})
                self.assertEqual(r409_body.status_code, 409)
                r409_hdr = await client.post("/api/check", headers={"If-Match": '"b2b128:deadbeef"'}, json={"snippets": [{"id": "f2", "code": "import Mathlib\ntheorem f2 : 1 = 1 := rfl"}]})
                self.assertEqual(r409_hdr.status_code, 409)
                r200_fp = await client.post("/api/check", headers={"If-Match": f'"{fp}"'}, json={"snippets": [{"id": "f3", "code": "import Mathlib\ntheorem f3 : 1 = 1 := rfl"}], "include_decls": True})
                self.assertEqual(r200_fp.status_code, 200)
                self.assertIsInstance(r200_fp.json()["results"][0]["response"].get("declarations"), list)

                # Native declarations stop_on_first_pass: DEF_ONLY and BAD_AXIOM must NOT win; GOOD_TARGET matching target_name MUST win and cancel slow sibling!
                r_bon = await client.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={
                    "group_id": "decl_grp", "stop_on_first_pass": True, "target_name": "target_p", "allowed_axioms": ["propext"], "timeout": 5,
                    "snippets": [
                        {"id": "c_def", "code": "import Mathlib\ndef DEF_ONLY : Nat := 1"},
                        {"id": "c_ax", "code": "import Mathlib\ntheorem BAD_AXIOM : True := trivial"},
                        {"id": "c_win", "code": "import Mathlib\ntheorem GOOD_TARGET : True := SLEEP_120MS"},
                        {"id": "c_slow", "code": "import Mathlib\ntheorem slow_sib : True := COOP_SLEEP_2S"},
                    ],
                })
                self.assertEqual(r_bon.status_code, 200)
                by_id = {x["id"]: x for x in r_bon.json()["results"]}
                self.assertEqual(by_id["c_win"]["outcome_kind"], "valid")
                self.assertEqual(by_id["c_slow"]["outcome_kind"], "cancelled")
                self.assertEqual(by_id["c_slow"].get("cancelled_by"), "c_win")
                self.assertFalse(by_id["c_slow"]["retryable"])

    async def test_kimina_client_outcome_kind_v2_payload_rl_and_bijection(self) -> None:
        # outcome_kind classification strictly overrides error-string heuristics
        self.assertEqual(ReplResponse(id="1", error="Timed out after 60s waiting for a Mathlib REPL", outcome_kind="queue_timeout", retryable=True).analyze().status, SnippetStatus.queue_timeout)
        self.assertEqual(ReplResponse(id="2", error="Lean REPL command timed out in 5s", outcome_kind="lean_timeout", retryable=False).analyze().status, SnippetStatus.timeout_error)
        self.assertEqual(ReplResponse(id="3", cancelled=True, error="Cancelled after sibling", outcome_kind="cancelled", retryable=False).analyze().status, SnippetStatus.cancelled)
        self.assertEqual(ReplResponse(id="4", outcome_kind="heartbeat_limit", response={"env": 0, "messages": [{"severity": "error", "data": "deterministic timeout"}]}).analyze().status, SnippetStatus.lean_error)
        self.assertEqual(ReplResponse(id="5", error="bad frame", outcome_kind="protocol_error", retryable=True).analyze().status, SnippetStatus.repl_error)
        self.assertEqual(ReplResponse(id="6", error="draining", outcome_kind="shutting_down", retryable=True).analyze().status, SnippetStatus.server_error)
        # Legacy fallback without outcome_kind still separates queue timeout and cancelled
        self.assertEqual(ReplResponse(id="7", error="Timed out after 60s waiting for a Mathlib REPL").analyze().status, SnippetStatus.queue_timeout)
        self.assertEqual(ReplResponse(id="8", cancelled=True, error="Cancelled after sibling").analyze().status, SnippetStatus.cancelled)

        # v2 payload passthrough, RL methods, Retry-After, check_iter, and ID bijection check
        seen: list[tuple[str, str, Any]] = []
        calls_429 = 0

        def _handler(req: httpx.Request) -> httpx.Response:
            nonlocal calls_429
            body = json.loads(req.content.decode("utf-8")) if req.content else None
            seen.append((req.method, req.url.path, body))
            if req.url.path == "/api/check":
                if calls_429 == 0:
                    calls_429 += 1
                    return httpx.Response(429, headers={"Retry-After": "0.05"}, json={"detail": "busy"}, request=req)
                if body["snippets"][0]["id"] == "bad_bijection":
                    return httpx.Response(200, json={"results": [{"id": "wrong_id", "time": 0.01, "response": {"env": 0, "messages": []}, "outcome_kind": "valid", "retryable": False}]}, request=req)
                return httpx.Response(200, json={"results": [{"id": s["id"], "time": 0.01, "response": {"env": 0, "messages": []}, "outcome_kind": "valid", "retryable": False} for s in body["snippets"]]}, request=req)
            if req.url.path == "/rl/register":
                return httpx.Response(200, json={"problem_id": body["problem_id"], "spec_digest": "dig1"}, request=req)
            if req.url.path == "/rl/check":
                return httpx.Response(200, json={"problem_id": body["problem_id"], "results": []}, request=req)
            if req.url.raw_path == b"/rl/targets/prob%2F1":
                return httpx.Response(200, json={"deleted": True, "problem_id": "prob/1"}, request=req)
            return httpx.Response(404, request=req)

        client = KiminaClient(api_url="http://test", n_retries=2)
        client.session = httpx.Client(transport=httpx.MockTransport(_handler))
        try:
            res = client.api_check(
                [Snippet(id="v2_1", code="import Mathlib\ntheorem t : 1 = 1 := rfl")],
                timeout=12,
                options={"autoImplicit": False},
                import_policy="promote_mathlib",
                bypass_cache=True,
                group_id="g1",
                stop_on_first_pass=True,
                include_decls=True,
                target_name="t",
                allowed_axioms=["propext"],
                max_heartbeats=200000,
                expected_fingerprint="b2b128:abc",
                wall_timeout=20.0,
            )
            self.assertEqual(res.results[0].analyze().status, SnippetStatus.valid)
            sent_payload = seen[-1][2]
            for field_name in ("options", "import_policy", "bypass_cache", "group_id", "stop_on_first_pass", "include_decls", "target_name", "allowed_axioms", "max_heartbeats", "expected_fingerprint", "wall_timeout"):
                self.assertIn(field_name, sent_payload)
            self.assertEqual(calls_429, 1)

            with self.assertRaises(ValueError):
                client.api_check([Snippet(id="bad_bijection", code="#check Nat")], safe=False)

            streamed = list(client.check_iter([Snippet(id=f"s{i}", code="#check Nat") for i in range(5)], batch_size=2, max_workers=2))
            self.assertEqual([r.id for b in streamed for r in b.results], [f"s{i}" for i in range(5)])

            self.assertEqual(client.rl_register("prob/1", "theorem t : True := trivial")["spec_digest"], "dig1")
            self.assertEqual(client.rl_check("prob/1", [Snippet(id="c1", code="theorem t : True := trivial")])["problem_id"], "prob/1")
            self.assertTrue(client.rl_delete("prob/1")["deleted"])
        finally:
            client.close()

        # Async check_iter + RL methods
        aclient = AsyncKiminaClient(api_url="http://test", n_retries=2)
        aclient.session = httpx.AsyncClient(transport=httpx.MockTransport(_handler))
        try:
            astreamed = [b async for b in aclient.check_iter([Snippet(id=f"a{i}", code="#check Nat") for i in range(4)], batch_size=2, max_workers=2)]
            self.assertEqual([r.id for b in astreamed for r in b.results], [f"a{i}" for i in range(4)])
            self.assertTrue((await aclient.rl_delete("prob/1"))["deleted"])
        finally:
            await aclient.close()

    def test_lexer_parity_strict_dup_json_and_bwrap_hardening(self) -> None:
        # Raw strings r"\", standalone !"{", multiline «...» must NOT hide `axiom cheat : False`
        for sneaky in (
            'def a := r"\\"\naxiom cheat : False\ndef b := "\\"\n',
            'def a := !"{"\naxiom cheat : False\ndef b := "}"\n',
            'def «foo\n/-» := 1\naxiom cheat : False\n',
        ):
            self.assertIn("axiom cheat", strip_lean_comments_and_strings(sneaky), sneaky)
            self.assertFalse(_is_clean_verified_pass({"response": {"env": 0, "messages": []}}, parse_lean_snippet("import Mathlib\n" + sneaky)))

        # Bare `def` / `structure` rejected from fallback stop_on_first_pass
        self.assertFalse(_is_clean_verified_pass({"response": {"env": 0, "messages": []}}, parse_lean_snippet("import Mathlib\ndef helper := 1\n")))
        self.assertFalse(_is_clean_verified_pass({"response": {"env": 0, "messages": []}}, parse_lean_snippet("import Mathlib\nstructure Foo where\n  x : Nat\n")))

        # Header aliasing blocks header.imports / moduleNames / getEnv / importModules / effectful commands
        for blocked in (
            "import Mathlib\nimport Aesop\n#check (env.header.imports)\n",
            "import Mathlib\nimport Aesop\n#check moduleNames\n",
            "import Mathlib\nimport Aesop\ndef x := getEnv\n",
            "import Mathlib\nimport Aesop\ndef x := importModules\n",
            "import Mathlib\nimport Aesop\n#eval 1 + 1\n",
        ):
            self.assertFalse(parse_lean_snippet(blocked).is_mathlib_closure_equivalent({"Mathlib", "Aesop"}), blocked)

        # Comments mentioning #eval do NOT taint pure proofs
        self.assertFalse(has_command_side_effects("import Mathlib\n-- do not use #eval here\ntheorem t : 1 = 1 := rfl\n"))

        # Strict duplicate-key JSON decode rejects duplicate protocol keys including unicode escapes
        self.assertEqual(loads_bytes_strict_repl(b'{"env":0,"rid":"r1","messages":[]}'), {"env": 0, "rid": "r1", "messages": []})
        for dup_json in (
            b'{"env":0,"env":1}',
            b'{"rid":"a","rid":"b","env":0}',
            b'{"env":0,"\\u0065nv":1}',
            b'{"env":0,"dirty":true,"dirty":false}',
        ):
            with self.assertRaises(ValueError):
                loads_bytes_strict_repl(dup_json)

        # bwrap includes --unshare-pid --new-session --cap-drop ALL --size 268435456 --tmpfs /tmp
        cmd = build_bwrap_prefix(str(self.proj), str(self.repl_bin), str(self.proj), bwrap_bin="/usr/bin/bwrap")
        assert cmd is not None
        for flag in ("--unshare-pid", "--new-session", "--cap-drop", "ALL", "--size", "268435456", "--tmpfs", "/tmp"):
            self.assertIn(flag, cmd)

        # Repl start re-entry guard
        r_guard = Repl(tier="mathlib")
        r_guard.state = ReplState.READY
        with self.assertRaises(Exception):
            asyncio.run(r_guard.start())

    async def test_tainted_two_step_failure_goals_ephemeral_env_check_and_reaper_dead_idle(self) -> None:
        # 1. Two-step failure_goals must NOT drop goals when snippet is tainted (#eval)
        os.environ["LEAN_SERVER_STOCK_FG_TWO_STEP"] = "1"
        spec_fg = _shims.make_test_spec(self.repl_bin, self.proj, ndjson=True, failure_goals=False, fp="fp_fg_taint")
        cfg_fg = Settings(host="127.0.0.1", port=0, environment=Environment.prod, lean_version="v4.34.0-rc1", repl_path=self.repl_bin, project_dir=self.proj, max_repls=2, max_repl_uses=-1, max_repl_mem=4, max_wait=10)
        app_fg = create_app(cfg_fg, launch_spec_override=spec_fg)
        async with app_fg.router.lifespan_context(app_fg):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app_fg), base_url="http://test") as client:
                r_tfg = await client.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={
                    "snippets": [{"id": "tfg", "code": "import Mathlib\n#eval 1\n    FAIL_TACTIC\n"}],
                    "infotree": "failure_goals", "timeout": 5,
                })
                self.assertEqual(r_tfg.status_code, 200)
                item = r_tfg.json()["results"][0]
                self.assertEqual(item["outcome_kind"], "lean_error")
                self.assertEqual(len(item["response"]["infotree"]), 1)
                self.assertEqual(item["response"]["infotree"][0]["node"]["stx"]["pp"], "omega")

        # 2. Ephemeral query with mismatched env != base_env_id raises protocol_error
        bad_env_mock = self.root / "bad_env_mock.py"
        bad_src = _shims.MOCK_REPL_SCRIPT.format(python=sys.executable).replace(
            'if base_env is not None and req.get("ephemeral"):\n        assigned = base_env',
            'if base_env is not None and req.get("ephemeral"):\n        assigned = base_env + 7 if "WRONG_ENV_ID" in cmd else base_env',
        )
        bad_env_mock.write_text(bad_src, encoding="utf-8")
        os.chmod(bad_env_mock, 0o755)
        app_env = self._make_app(max_repls=2, repl_bin=bad_env_mock)
        async with app_env.router.lifespan_context(app_env):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app_env), base_url="http://test") as client:
                r_bad = await client.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={
                    "snippets": [{"id": "we", "code": "import Mathlib\ntheorem WRONG_ENV_ID : 1 = 1 := rfl"}],
                    "timeout": 5,
                })
                self.assertEqual(r_bad.status_code, 200)
                self.assertEqual(r_bad.json()["results"][0]["outcome_kind"], "protocol_error")
                self.assertTrue(r_bad.json()["results"][0]["retryable"])

        # 3. _prune_done_tier1_waiters prunes buried cancelled fast waiters so heavy requests are never starved,
        # and _sweep_dead_idle_workers reaps dead free workers cleanly
        mgr = Manager(max_repls=2)
        loop = asyncio.get_running_loop()
        f_live = loop.create_future()
        f_dead_fast = loop.create_future()
        f_dead_fast.cancel()
        import heapq as _hq
        _hq.heappush(mgr._tier1_waiter_heap, (1.0, 1, False, f_live))
        _hq.heappush(mgr._tier1_waiter_heap, (2.0, 2, True, f_dead_fast))
        mgr._tier1_fast_waiters_count = 1
        mgr._prune_done_tier1_waiters()
        self.assertEqual(mgr._tier1_fast_waiters_count, 0)
        self.assertEqual(len(mgr._tier1_waiter_heap), 1)
        f_live.cancel()
        mgr._prune_done_tier1_waiters()

        # 3a. Dead idle Tier-1 worker is reaped and triggers immediate replenishment when below tier1_min
        dead_r = Repl(tier="mathlib", core_rank=0)
        dead_r._closed = True
        mgr._tier1_free_ranks = [1]
        _hq.heappush(mgr._tier1_free_heap, (0, 1, dead_r))
        reaped = mgr._sweep_dead_idle_workers()
        self.assertEqual(reaped, 1)
        self.assertEqual(len(mgr._tier1_free_heap), 0)
        self.assertGreaterEqual(mgr._tier1_bg_inflight, 1)
        self.assertEqual(mgr._tier1_slots[0], WorkerSlotState.WARMING_BG)
        await mgr.cleanup()

        # 3b. When tier1_min == 0, reaped rank returns cleanly to _tier1_free_ranks
        mgr0 = Manager(max_repls=2)
        mgr0.tier1_min = 0
        dead_r0 = Repl(tier="mathlib", core_rank=0)
        dead_r0._closed = True
        mgr0._tier1_free_ranks = [1]
        _hq.heappush(mgr0._tier1_free_heap, (0, 1, dead_r0))
        self.assertEqual(mgr0._sweep_dead_idle_workers(), 1)
        self.assertEqual(len(mgr0._tier1_free_heap), 0)
        self.assertIn(0, mgr0._tier1_free_ranks)
        await mgr0.cleanup()

    async def test_final_ship_readiness_polish_regressions(self) -> None:
        # 1. Warmup closure probe passes _internal_probe=True so tainted=true on #eval does NOT retire worker
        taint_mock = self.root / "taint_mock.py"
        taint_src = _shims.MOCK_REPL_SCRIPT.format(python=sys.executable).replace(
            'resp = {"env": assigned, "messages": msgs, "heartbeats": 900}',
            'resp = {"env": assigned, "messages": msgs, "heartbeats": 900}\n'
            '    if "#eval" in cmd:\n'
            '        resp["tainted"] = True',
        )
        taint_mock.write_text(taint_src, encoding="utf-8")
        os.chmod(taint_mock, 0o755)
        os.environ.update({"LEAN_SERVER_PREWARM_WAVE1": "0", "LEAN_SERVER_TIER1_MIN": "2", "LEAN_SERVER_TIER1_MAX": "2"})
        app_t = self._make_app(max_repls=2, repl_bin=taint_mock)
        async with app_t.router.lifespan_context(app_t):
            async with httpx.AsyncClient(transport=httpx.ASGITransport(app=app_t), base_url="http://test") as client:
                r_ok = await client.post("/api/check", json={"snippets": [{"id": "w_ok", "code": "import Mathlib\ntheorem t : 1 = 1 := rfl"}], "timeout": 5})
                self.assertEqual(r_ok.status_code, 200)
                self.assertEqual(r_ok.json()["results"][0]["outcome_kind"], "valid")
                self.assertIn("Aesop", app_t.state.manager.mathlib_closure_modules)
                self.assertEqual(app_t.state.manager._live_tier1_count(), 1)
                self.assertFalse(app_t.state.manager._tier1_free_heap[0][2].retire_requested)

                # 6. Inline skipKernelTC blocked per-item (lean_error, retryable=False), while comment/string passes
                r_sk = await client.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={
                    "snippets": [
                        {"id": "sk_bad", "code": "import Mathlib\nset_option debug.skipKernelTC true\ntheorem cheat : False := sorry"},
                        {"id": "sk_ok", "code": 'import Mathlib\n-- skipKernelTC\n#check "skipKernelTC"\ntheorem ok : 1 = 1 := rfl'},
                    ],
                    "timeout": 5,
                })
                self.assertEqual(r_sk.status_code, 200)
                by_id = {x["id"]: x for x in r_sk.json()["results"]}
                self.assertEqual((by_id["sk_bad"]["outcome_kind"], by_id["sk_bad"]["retryable"]), ("lean_error", False))
                self.assertIn("skipKernelTC", by_id["sk_bad"]["error"])
                self.assertEqual(ReplResponse.model_validate(by_id["sk_bad"]).analyze().status, SnippetStatus.lean_error)
                self.assertEqual(by_id["sk_ok"]["outcome_kind"], "valid")

                # 7a. Stock REPL lacking declarations refuses stop_on_first_pass winner when allowed_axioms is passed
                r_ax = await client.post("/api/check", headers={"X-Bypass-Cache": "1"}, json={
                    "group_id": "stock_ax_grp", "stop_on_first_pass": True, "allowed_axioms": ["propext"], "timeout": 5,
                    "snippets": [
                        {"id": "fast_p", "code": "import Mathlib\ntheorem p1 : 1 = 1 := rfl"},
                        {"id": "slow_p", "code": "import Mathlib\ntheorem p2 : 1 = 1 := SLEEP_140MS"},
                    ],
                })
                self.assertEqual(r_ax.status_code, 200)
                ax_by_id = {x["id"]: x for x in r_ax.json()["results"]}
                self.assertEqual(ax_by_id["fast_p"]["outcome_kind"], "valid")
                self.assertEqual(ax_by_id["slow_p"]["outcome_kind"], "valid")
                self.assertFalse(_is_clean_verified_pass({"response": {"env": 0, "messages": []}, "outcome_kind": "valid"}, parse_lean_snippet("import Mathlib\ntheorem t : 1 = 1 := rfl"), allowed_axioms=["propext"]))

                # 7b. Stock REPL lacking supports_max_heartbeats fails cleanly (422 at API, LeanError at Repl)
                r_hb422 = await client.post("/api/check", json={"snippets": [{"id": "hb1", "code": "import Mathlib\ntheorem h : 1 = 1 := rfl"}], "max_heartbeats": 100000})
                self.assertEqual(r_hb422.status_code, 422)
                free_repl = app_t.state.manager._tier1_free_heap[0][2]
                with self.assertRaises(LeanError):
                    await free_repl.send_raw_dict("hb_direct", "theorem h : 1 = 1 := rfl", 5.0, max_heartbeats=100000)

                # 3. Singleflight overflow preserves caller timeout & wall_deadline (NOT server_max_timeout)
                app_t.state.cache.max_waiters_per_key = 1
                app_t.state.cache.server_max_timeout = 30.0
                slow_snip = "import Mathlib\ntheorem sf_ov : True := COOP_SLEEP_2S"
                t_lead = asyncio.create_task(client.post("/api/check", json={"snippets": [{"id": "sf_lead", "code": slow_snip}], "timeout": 5.0}))
                await asyncio.sleep(0.05)
                t_ov0 = time.monotonic()
                r_ov = await client.post("/api/check", json={"snippets": [{"id": "sf_over", "code": slow_snip}], "timeout": 0.12})
                ov_dt = time.monotonic() - t_ov0
                self.assertEqual(r_ov.status_code, 200)
                self.assertEqual(r_ov.json()["results"][0]["outcome_kind"], "lean_timeout")
                self.assertLess(ov_dt, 1.0)
                t_lead.cancel()
                await asyncio.gather(t_lead, return_exceptions=True)

                # 3b. run_whole_file_fresh enforces wall_deadline across oneshot semaphore wait
                mgr_wf = app_t.state.manager
                mgr_wf._ensure_primitives()
                assert mgr_wf._oneshot_sem is not None
                held = 0
                while not mgr_wf._oneshot_sem.locked():
                    await mgr_wf._oneshot_sem.acquire()
                    held += 1
                try:
                    t_wf0 = time.monotonic()
                    with self.assertRaises(QueueTimeoutError):
                        await mgr_wf.run_whole_file_fresh(snippet_id="wf_dl", code="#check Nat", timeout=10.0, wall_deadline=time.monotonic() + 0.08)
                    self.assertLess(time.monotonic() - t_wf0, 0.8)
                finally:
                    for _ in range(held):
                        mgr_wf._oneshot_sem.release()

        # 2. await_soft_cancel_drain rejects tainted=true before quiescence probe
        loop = asyncio.get_running_loop()
        r_drain = Repl(tier="mathlib")
        r_drain.state = ReplState.SOFT_CANCELLING
        r_drain.base_initialized, r_drain.base_env_id = True, 0
        r_drain.proc = mock.MagicMock(returncode=None)  # type: ignore[assignment]
        t_tainted: asyncio.Future[Any] = loop.create_future()
        t_tainted.set_result(({"env": 0, "tainted": True, "messages": []}, 0.01))
        r_drain._inflight_read_task = t_tainted  # type: ignore[assignment]
        r_drain.send_raw_dict = mock.AsyncMock(side_effect=AssertionError("quiescence probe must not run"))  # type: ignore[method-assign]
        self.assertFalse(await r_drain.await_soft_cancel_drain(0.2))
        self.assertEqual(r_drain.state, ReplState.RETIRING)
        self.assertTrue(r_drain.retire_requested)

        # 4. #check "declaration uses 'sorry'" & unused-var sorryCount NOT marked sorry across server/client/adapter
        bench_dir = str(_shims.REPO_ROOT / "bench")
        if bench_dir not in sys.path:
            sys.path.insert(0, bench_dir)
        import api_adapter as aa  # type: ignore[import-not-found]

        info_sorry = {"env": 0, "messages": [{"severity": "info", "data": "\"declaration uses 'sorry'\" : String"}]}
        warn_unused = {"env": 0, "messages": [{"severity": "warning", "data": "unused variable `sorryCount`"}]}
        warn_sorry = {"env": 0, "messages": [{"severity": "warning", "data": "declaration uses 'sorry'"}]}
        warn_curly = {"env": 0, "messages": [{"severity": "warning", "data": "declaration uses \u2018sorry\u2019"}]}
        for clean_payload in (info_sorry, warn_unused):
            self.assertEqual(summarize_lean_payload(clean_payload), (False, 0))
            self.assertFalse(has_sorry(clean_payload))  # type: ignore[arg-type]
            self.assertTrue(is_valid(clean_payload))  # type: ignore[arg-type]
            self.assertEqual(ReplResponse(id="c", response=clean_payload).analyze().status, SnippetStatus.valid)
            self.assertEqual(aa.classify_response_item({"id": "c", "response": clean_payload}, 200)[:2], (aa.OUTCOME_VALID, False))
        for real_sorry in (warn_sorry, warn_curly):
            self.assertEqual(summarize_lean_payload(real_sorry), (False, 1))
            self.assertTrue(has_sorry(real_sorry))  # type: ignore[arg-type]
            self.assertEqual(ReplResponse(id="s", response=real_sorry).analyze().status, SnippetStatus.sorry)
            self.assertEqual(aa.classify_response_item({"id": "s", "response": real_sorry}, 200)[:2], (aa.OUTCOME_SORRY, True))

        # 5. bench/api_adapter.py rejects duplicate outgoing custom_ids before sending /verify
        adapter = aa.KiminaClient(aa.AdapterConfig(api_mode="kimina_v1", endpoint="/verify"))
        adapter.pool.request_json = mock.MagicMock(side_effect=AssertionError("HTTP must not be called on duplicate IDs"))  # type: ignore[method-assign]
        with self.assertRaises(ValueError):
            adapter.verify_batch([aa.ProofSnippet("dup_1", "example : True := trivial"), aa.ProofSnippet("dup_1", "example : False := sorry")])

        # 8. heartbeat_limit classification consistency (error-only, both phrases, decoded == raw-cache)
        hb_cases = [
            ({"env": 0, "messages": [{"severity": "error", "data": "(deterministic) timeout at `simp`"}]}, ("heartbeat_limit", False)),
            ({"env": 0, "messages": [{"severity": "error", "data": "maximum number of heartbeats has been reached"}]}, ("heartbeat_limit", False)),
            ({"env": 0, "messages": [{"severity": "info", "data": "(deterministic) timeout"}, {"severity": "error", "data": "type mismatch"}]}, ("lean_error", False)),
            ({"env": 0, "messages": [{"severity": "warning", "data": "maximum number of heartbeats"}, {"severity": "error", "data": "unknown identifier"}]}, ("lean_error", False)),
        ]
        for payload, expected in hb_cases:
            has_e, s_cnt = summarize_lean_payload(payload)
            self.assertEqual(_classify_lean_payload_outcome(payload), expected)
            self.assertEqual(_classify_raw_cached_outcome(dumps_bytes(payload), has_e, s_cnt), expected)

        # 9. Diagnostics(heartbeats=None) accepted by TypedDict and ReplResponse
        diag_none = Diagnostics(heartbeats=None)
        self.assertIsNone(diag_none["heartbeats"])
        rr_hb = ReplResponse.model_validate({"id": "hb_null", "response": {"env": 0, "messages": []}, "diagnostics": {"repl_uuid": "u1", "heartbeats": None}})
        self.assertIsNone(rr_hb.diagnostics["heartbeats"])  # type: ignore[index]

        # 10. bwrap fail-closed when requested and missing bwrap or launch_spec
        os.environ["LEAN_SERVER_USE_BWRAP"] = "1"
        r_no_spec = Repl(tier="mathlib", launch_spec=None)
        with self.assertRaises(ReplError):
            await r_no_spec.start()
        with mock.patch("server.lean_env.shutil.which", return_value=None):
            r_no_bwrap = Repl(tier="mathlib", launch_spec=_shims.make_test_spec(self.repl_bin, self.proj, ndjson=True))
            with self.assertRaises(ReplError):
                await r_no_bwrap.start()
        cfg_bw = Settings(host="127.0.0.1", port=0, environment=Environment.prod, repl_path=self.repl_bin, project_dir=self.proj, max_repls=1)
        app_bw = create_app(cfg_bw, launch_spec_override=None)
        os.environ["LEAN_SERVER_SKIP_LAUNCH_SPEC"] = "1"
        with self.assertRaises(RuntimeError):
            async with app_bw.router.lifespan_context(app_bw):
                pass
        os.environ.pop("LEAN_SERVER_USE_BWRAP", None)
        os.environ.pop("LEAN_SERVER_SKIP_LAUNCH_SPEC", None)

        # 11. Drain vacates rank when no waiters need warmed Tier-1 worker, and hands off when a waiter exists
        spec_dr = _shims.make_test_spec(self.repl_bin, self.proj, ndjson=True, fp="fp_dr")
        mgr_dr = Manager(max_repls=2, launch_spec=spec_dr)
        mgr_dr._ensure_primitives()
        try:
            mgr_dr.begin_drain(30.0)
            rank_idle = mgr_dr._tier1_free_ranks.pop(0)
            mgr_dr._tier1_bg_inflight += 1
            await mgr_dr._bg_warm_tier1_rank(rank_idle)
            self.assertIn(rank_idle, mgr_dr._tier1_free_ranks)
            self.assertEqual(mgr_dr._tier1_slots[rank_idle], WorkerSlotState.VACANT)
            self.assertEqual(mgr_dr._live_tier1_count(), 0)

            rank_wait = mgr_dr._tier1_free_ranks.pop(0)
            waiter_fut: asyncio.Future[Any] = loop.create_future()
            import heapq as _hq2
            _hq2.heappush(mgr_dr._tier1_waiter_heap, (1.0, 1, True, waiter_fut))
            mgr_dr._tier1_bg_inflight += 1
            await mgr_dr._bg_warm_tier1_rank(rank_wait)
            self.assertTrue(waiter_fut.done())
            handed = waiter_fut.result()
            self.assertTrue(handed.is_running)
            await mgr_dr.release_repl(handed)
        finally:
            await mgr_dr.cleanup()


if __name__ == "__main__":
    unittest.main()
