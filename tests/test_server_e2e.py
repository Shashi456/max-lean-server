"""End-to-end ASGI + subprocess tests for `max-lean-server`."""

from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
import json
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
from server.settings import Settings  # noqa: E402


MOCK_STEP7_REPL = """#!/usr/bin/env python3
import json
import sys
import time

count_file = sys.argv[1]
env_states = {}
next_env = 0

def read_cmd():
    lines = []
    while True:
        line = sys.stdin.readline()
        if not line:
            return None
        if line.strip() == "":
            if lines:
                return "".join(lines)
            continue
        lines.append(line.rstrip("\\r\\n"))

while True:
    raw = read_cmd()
    if raw is None:
        break
    req = json.loads(raw)
    cmd = req.get("cmd", "")
    base_env = req.get("env")

    if base_env is not None:
        imports = set(env_states.get(base_env, set()))
    else:
        imports = set()
        for ln in cmd.splitlines():
            s = ln.strip()
            if s.startswith("import "):
                imports.add(s[len("import "):].strip())

    if base_env is not None and "KIMINA_CLOSURE:" not in cmd:
        with open(count_file, "a") as f:
            f.write("1\\n")

    if "SLEEP_140MS" in cmd:
        time.sleep(0.14)

    if "TRIGGER_REPL_MESSAGE_ERR" in cmd:
        sys.stdout.write(json.dumps({"message": "Could not parse JSON: unexpected token"}) + "\\n\\n")
        sys.stdout.flush()
        continue

    messages = []
    if "KIMINA_CLOSURE:" in cmd:
        messages.append({
            "severity": "info",
            "pos": {"line": 1, "column": 0},
            "data": "KIMINA_CLOSURE:Init,Std,Batteries,Aesop,Qq,Mathlib,Mathlib.Tactic",
        })
    elif any("Bogus" in imp for imp in imports):
        messages.append({
            "severity": "error",
            "pos": {"line": 1, "column": 0},
            "data": "unknown module prefix 'Bogus'",
        })
    elif "UNBOUND_VAR_X" in cmd and "set_option autoImplicit false" in cmd:
        line_no = next(
            (i + 1 for i, ln in enumerate(cmd.splitlines()) if "UNBOUND_VAR_X" in ln),
            1,
        )
        messages.append({
            "severity": "error",
            "pos": {"line": line_no, "column": 0},
            "data": "unknown identifier 'UNBOUND_VAR_X'",
        })
    elif "by ring" in cmd and "Mathlib" not in imports:
        messages.append({
            "severity": "error",
            "pos": {"line": 1, "column": 0},
            "data": "unknown tactic 'ring'",
        })

    assigned = next_env
    next_env += 1
    env_states[assigned] = imports

    out_payload = {"env": assigned, "messages": messages}
    if req.get("infotree"):
        out_payload["infotree"] = [{"kind": str(req["infotree"]), "range": {"start": {"line": 2, "column": 0}}}]
    sys.stdout.write(json.dumps(out_payload) + "\\n\\n")
    sys.stdout.flush()
"""


@dataclass
class _MockTopo:
    orchestrator_cpu: int = 0
    housekeeping_cpu: int | None = 48
    physical_worker_cpus: tuple[int, ...] = (1, 8, 16, 24)
    smt_worker_cpus: tuple[int, ...] = (49, 56, 64, 72)
    ccd_count: int = 4

    @property
    def cpu_pool_order(self) -> tuple[int, ...]:
        return self.physical_worker_cpus + self.smt_worker_cpus


@dataclass
class _MockCaps:
    ndjson: bool = False
    ephemeral: bool = False
    leak_env: bool = False


@dataclass
class _MockSpec:
    repl_bin: str
    project_dir: str
    args: tuple[str, ...]
    env: dict[str, str]
    workspace_fingerprint: str = "fp_v4_34_0_rc1_test"
    lean_toolchain: str = "leanprover/lean4:v4.34.0-rc1"
    protocol: str = "pretty_double_newline"
    capabilities: _MockCaps = field(default_factory=_MockCaps)
    topology: _MockTopo = field(default_factory=_MockTopo)
    stream_limit: int = 16 * 1024 * 1024


class TestStep7S6S7Server(unittest.IsolatedAsyncioTestCase):
    def setUp(self) -> None:
        self._tmpdir = tempfile.TemporaryDirectory()
        self.tmp_path = Path(self._tmpdir.name)
        self.count_file = self.tmp_path / "repl_execs.txt"
        self.count_file.write_text("", encoding="utf-8")
        self.mock_repl = self.tmp_path / "mock_step7_repl.py"
        self.mock_repl.write_text(MOCK_STEP7_REPL, encoding="utf-8")
        os.chmod(self.mock_repl, 0o755)
        self.telem_file = self.tmp_path / "telemetry.jsonl"
        (self.tmp_path / "lean-toolchain").write_text(
            "leanprover/lean4:v4.34.0-rc1\n", encoding="utf-8"
        )
        (self.tmp_path / "lake-manifest.json").write_text(
            '{"packages":[{"name":"mathlib","rev":"f4fd7f7e1234567890abcdef"}]}',
            encoding="utf-8",
        )
        os.environ["LEAN_SERVER_PIN_WORKERS"] = "0"
        os.environ["LEAN_SERVER_PIN_ORCHESTRATOR"] = "0"
        os.environ["LEAN_SERVER_STANDBY_COUNT"] = "0"
        os.environ["LEAN_SERVER_TELEMETRY_LOG"] = str(self.telem_file)

    def tearDown(self) -> None:
        os.environ.pop("LEAN_SERVER_STANDBY_COUNT", None)
        os.environ.pop("LEAN_SERVER_TELEMETRY_LOG", None)
        self._tmpdir.cleanup()

    def _exec_count(self) -> int:
        return len(self.count_file.read_text().splitlines())

    def _make_app(self, max_repls: int = 3) -> Any:
        cfg = Settings(
            host="127.0.0.1",
            port=8000,
            repl_path=self.mock_repl,
            project_dir=self.tmp_path,
            max_repls=max_repls,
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
        return create_app(cfg, launch_spec_override=spec)

    async def test_cache_hit_bypass_iso6_iso7_iso8_and_metrics(self) -> None:
        app = self._make_app(max_repls=3)
        async with app.router.lifespan_context(app):
            transport = httpx.ASGITransport(app=app)
            async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                # 1. `iso_6`: `import Mathlib` vs `import Init` with IDENTICAL body!
                shared_body = "theorem ring_id (x : Nat) : x = x := by ring\n"
                r_m1 = await client.post(
                    "/api/check",
                    json={"snippets": [{"id": "m1", "code": f"import Mathlib\n{shared_body}"}], "timeout": 5},
                )
                self.assertEqual(r_m1.headers.get("x-cache-status"), "MISS")
                self.assertEqual(r_m1.json()["results"][0]["response"]["messages"], [])
                c_after_m1 = self._exec_count()
                self.assertEqual(c_after_m1, 1)

                r_init = await client.post(
                    "/api/check",
                    json={"snippets": [{"id": "i1", "code": f"import Init\n{shared_body}"}], "timeout": 5},
                )
                self.assertEqual(r_init.headers.get("x-cache-status"), "MISS")
                self.assertTrue(
                    any(m["severity"] == "error" for m in r_init.json()["results"][0]["response"]["messages"]),
                    "iso_6 failed: header-stripped cache collision!",
                )
                self.assertEqual(self._exec_count(), 2)

                # Repeat `import Mathlib` -> instant L1 `HIT`, 0 extra REPL executions!
                r_m2 = await client.post(
                    "/api/check",
                    json={"snippets": [{"id": "m2", "code": f"import Mathlib\n{shared_body}"}], "timeout": 5},
                )
                self.assertEqual(r_m2.headers.get("x-cache-status"), "HIT")
                self.assertEqual(r_m2.json()["results"][0]["response"]["messages"], [])
                self.assertEqual(self._exec_count(), 2)

                # Explicit `X-Bypass-Cache: 1` -> `BYPASS`, executes on real REPL (`exec_count` -> 3)!
                r_byp = await client.post(
                    "/api/check",
                    headers={"X-Bypass-Cache": "1"},
                    json={"snippets": [{"id": "m3", "code": f"import Mathlib\n{shared_body}"}], "timeout": 5},
                )
                self.assertEqual(r_byp.headers.get("x-cache-status"), "BYPASS")
                self.assertEqual(self._exec_count(), 3)

                # Explicit JSON `"bypass_cache": true` on `/verify` -> `BYPASS` (`exec_count` -> 4)!
                r_vbyp = await client.post(
                    "/verify",
                    json={
                        "codes": [{"custom_id": "v1", "proof": f"import Mathlib\n{shared_body}"}],
                        "timeout": 5,
                        "bypass_cache": True,
                    },
                )
                self.assertEqual(r_vbyp.headers.get("x-cache-status"), "BYPASS")
                self.assertEqual(self._exec_count(), 4)

                # `/verify` `MISS -> HIT` zero-copy byte-spliced `"time"` inside `response` + `infotree_type="original"`
                v_it_code = "import Mathlib\ntheorem v_frag_it : 10 = 10 := rfl\n"
                r_vm = await client.post(
                    "/verify",
                    json={
                        "codes": [{"custom_id": "vm1", "proof": v_it_code}],
                        "timeout": 5,
                        "infotree_type": "original",
                    },
                )
                self.assertEqual(r_vm.status_code, 200)
                self.assertEqual(r_vm.headers.get("x-cache-status"), "MISS")
                vm_item = r_vm.json()["results"][0]
                self.assertEqual(vm_item["custom_id"], "vm1")
                self.assertIsInstance(vm_item["response"]["time"], float)
                self.assertTrue(vm_item["response"].get("infotree"))

                r_vh = await client.post(
                    "/verify",
                    json={
                        "codes": [{"custom_id": "vh1", "proof": v_it_code}],
                        "timeout": 5,
                        "infotree_type": "original",
                    },
                )
                self.assertEqual(r_vh.status_code, 200)
                self.assertEqual(r_vh.headers.get("x-cache-status"), "HIT")
                vh_item = r_vh.json()["results"][0]
                self.assertEqual(vh_item["custom_id"], "vh1")
                self.assertIsInstance(vh_item["response"]["time"], float)
                self.assertEqual(vh_item["response"]["infotree"], vm_item["response"]["infotree"])

                # 2. `iso_7`: Short timeout (`0.04s` on `0.14s` proof) MUST NOT poison cache!
                slow_code = "import Init\ntheorem slow_iso7_SLEEP_140MS : 1 = 1 := rfl\n"
                from server.routers.check import run_checks_dicts
                from kimina_client import Snippet

                res_short, _ = await run_checks_dicts(
                    [Snippet(id="iso7_short", code=slow_code)],
                    0.04,
                    False,
                    app.state.manager,
                    app.state.cache,
                    app.state.workspace_fingerprint,
                    True,
                    None,
                    bypass_cache=False,
                )
                self.assertIn("timed out", res_short[0]["error"])

                res_long, st_long = await run_checks_dicts(
                    [Snippet(id="iso7_long", code=slow_code)],
                    5.0,
                    False,
                    app.state.manager,
                    app.state.cache,
                    app.state.workspace_fingerprint,
                    True,
                    None,
                    bypass_cache=False,
                )
                self.assertEqual(st_long, "MISS")
                self.assertEqual(res_long[0]["response"]["messages"], [])

                # 3. `iso_8`: Impatient Leader (`0.04s`) + Patient Coalesced Waiter (`5.0s`)
                iso8_code = "import Init\ntheorem slow_iso8_SLEEP_140MS : 2 = 2 := rfl\n"
                before_iso8 = self._exec_count()
                t_leader = asyncio.create_task(
                    run_checks_dicts(
                        [Snippet(id="iso8_leader", code=iso8_code)],
                        0.04,
                        False,
                        app.state.manager,
                        app.state.cache,
                        app.state.workspace_fingerprint,
                        True,
                        None,
                        bypass_cache=False,
                    )
                )
                await asyncio.sleep(0.01)
                t_waiter = asyncio.create_task(
                    run_checks_dicts(
                        [Snippet(id="iso8_waiter", code=iso8_code)],
                        5.0,
                        False,
                        app.state.manager,
                        app.state.cache,
                        app.state.workspace_fingerprint,
                        True,
                        None,
                        bypass_cache=False,
                    )
                )
                (r_lead, _), (r_wait, st_wait) = await asyncio.gather(t_leader, t_waiter)
                self.assertIn("timed out", r_lead[0]["error"])
                self.assertEqual(st_wait, "COALESCE")
                self.assertEqual(r_wait[0]["response"]["messages"], [])
                self.assertEqual(self._exec_count() - before_iso8, 1)

                # 4. `GET /metrics` JSON & Prometheus formats
                r_met = await client.get("/metrics")
                self.assertEqual(r_met.status_code, 200)
                m_json = r_met.json()
                self.assertEqual(m_json["workspace_fingerprint"], "fp_v4_34_0_rc1_test")
                self.assertGreaterEqual(m_json["cache"]["hits"], 1)
                self.assertGreaterEqual(m_json["cache"]["singleflight_coalesced"], 1)
                self.assertGreaterEqual(m_json["cache"]["bypassed"], 2)

                r_prom = await client.get("/metrics?format=prometheus")
                self.assertEqual(r_prom.status_code, 200)
                self.assertIn("kimina_cache_hits", r_prom.text)
                self.assertIn("kimina_tier1_mathlib_free", r_prom.text)
                self.assertIn("kimina_build_info{", r_prom.text)
                self.assertIn("kimina_snippet_duration_seconds_bucket{", r_prom.text)

                # 5. Enriched `GET /health` v1, `/health/live`, `/health/ready`, `/api/info` & headers
                r_hlth = await client.get("/health")
                self.assertEqual(r_hlth.status_code, 200)
                h_json = r_hlth.json()
                self.assertEqual(h_json["status"], "ok")
                self.assertEqual(h_json["schema"], "leanpool.health/1")
                self.assertTrue(h_json["pins"]["fingerprint"].startswith("b2b128:"))
                self.assertEqual(h_json["lean_version"], "v4.34.0-rc1")
                self.assertEqual(h_json["lean_toolchain"], "leanprover/lean4:v4.34.0-rc1")
                self.assertEqual(h_json["mathlib_rev"], "f4fd7f7e1234567890abcdef")
                self.assertTrue(h_json["pool_ready"])
                self.assertIn("capabilities", h_json)
                self.assertIn("verifier_version", h_json)
                self.assertGreaterEqual(h_json["tier1_closure_modules_count"], 5)

                r_live = await client.get("/health/live")
                self.assertEqual(r_live.status_code, 200)
                r_ready = await client.get("/health/ready")
                self.assertEqual(r_ready.status_code, 200)
                r_info = await client.get("/api/info")
                self.assertEqual(r_info.status_code, 200)
                self.assertEqual(r_info.json()["pins"]["fingerprint"], h_json["pins"]["fingerprint"])

                # 6. `Mathlib`-first closure routing vs `Aesop`-first exact routing + response headers
                r_aug = await client.post(
                    "/api/check",
                    json={
                        "snippets": [
                            {
                                "id": "aug7",
                                "code": "import Mathlib\nimport Aesop\ntheorem aug_ring : x + y = y + x := by ring",
                            }
                        ],
                        "timeout": 5,
                    },
                )
                self.assertEqual(r_aug.status_code, 200)
                self.assertEqual(r_aug.json()["results"][0]["response"]["messages"], [])
                self.assertEqual(
                    r_aug.headers.get("x-leanpool-fingerprint"), h_json["pins"]["fingerprint"]
                )
                self.assertEqual(r_aug.headers.get("x-lean-version"), "v4.34.0-rc1")
                self.assertIn("total;dur=", r_aug.headers.get("server-timing", ""))
                closure_before = app.state.manager.metrics.tier1_closure_hits_total
                self.assertGreaterEqual(closure_before, 1)

                # `import Aesop\nimport Mathlib` MUST NOT auto-alias to Tier-1 (DFS order differs!)
                r_rev = await client.post(
                    "/api/check",
                    json={
                        "snippets": [
                            {
                                "id": "rev7",
                                "code": "import Aesop\nimport Mathlib\ntheorem rev_t : 1 = 1 := rfl",
                            }
                        ],
                        "timeout": 5,
                    },
                )
                self.assertEqual(r_rev.status_code, 200)
                self.assertEqual(app.state.manager.metrics.tier1_closure_hits_total, closure_before)

                # Explicit opt-in `import_policy="promote_mathlib"` promotes narrow `import Aesop` to Tier-1!
                r_prom_pol = await client.post(
                    "/api/check",
                    json={
                        "snippets": [
                            {
                                "id": "prom7",
                                "code": "import Aesop\ntheorem prom_ring : x + y = y + x := by ring",
                            }
                        ],
                        "timeout": 5,
                        "import_policy": "promote_mathlib",
                    },
                )
                self.assertEqual(r_prom_pol.status_code, 200)
                self.assertEqual(r_prom_pol.json()["results"][0]["response"]["messages"], [])
                self.assertTrue(r_prom_pol.json()["results"][0].get("header_promoted"))

                # 7. Zero-line-shift `options={"autoImplicit": False}` (`af_dataset` parity + distinct cache key!)
                ai_code = "import Mathlib\n\n\ntheorem bad_ty : UNBOUND_VAR_X = UNBOUND_VAR_X := rfl\n"
                r_ai_default = await client.post(
                    "/api/check",
                    json={"snippets": [{"id": "ai_def", "code": ai_code}], "timeout": 5},
                )
                self.assertEqual(r_ai_default.json()["results"][0]["response"]["messages"], [])

                r_ai_strict = await client.post(
                    "/api/check",
                    json={
                        "snippets": [{"id": "ai_strict", "code": ai_code}],
                        "timeout": 5,
                        "options": {"autoImplicit": False},
                    },
                )
                strict_res = r_ai_strict.json()["results"][0]
                self.assertFalse(strict_res.get("positions_shifted", False))
                strict_msgs = strict_res["response"]["messages"]
                self.assertEqual(len(strict_msgs), 1)
                self.assertEqual(strict_msgs[0]["severity"], "error")
                # Theorem `bad_ty` is on line 4 -> exact line number preserved!
                self.assertEqual(strict_msgs[0]["pos"]["line"], 4)

                # 8. CRITICAL (Astra 6.2 P0 #1): Uncacheable REPL `{"message": ...}` error MUST NEVER double-wrap!
                r_repl_msg = await client.post(
                    "/api/check",
                    json={
                        "snippets": [{"id": "msg_err", "code": "import Mathlib\nTRIGGER_REPL_MESSAGE_ERR"}],
                        "timeout": 5,
                    },
                )
                self.assertEqual(r_repl_msg.status_code, 200)
                msg_item = r_repl_msg.json()["results"][0]
                self.assertEqual(
                    msg_item["response"], {"message": "Could not parse JSON: unexpected token"}
                )
                self.assertNotIn("response", msg_item["response"])

                r_v_msg = await client.post(
                    "/verify",
                    json={
                        "codes": [{"custom_id": "v_msg_err", "proof": "import Mathlib\nTRIGGER_REPL_MESSAGE_ERR"}],
                        "timeout": 5,
                    },
                )
                self.assertEqual(r_v_msg.status_code, 200)
                v_msg_resp = r_v_msg.json()["results"][0]["response"]
                self.assertEqual(v_msg_resp["message"], "Could not parse JSON: unexpected token")
                self.assertNotIn("response", v_msg_resp)

                # 9. `/debug/requests` & `/debug/workers` endpoints
                r_dbg_req = await client.get("/debug/requests?limit=5")
                self.assertEqual(r_dbg_req.status_code, 200)
                self.assertGreaterEqual(len(r_dbg_req.json()["requests"]), 5)
                r_dbg_wrk = await client.get("/debug/workers")
                self.assertEqual(r_dbg_wrk.status_code, 200)
                self.assertGreaterEqual(len(r_dbg_wrk.json()["workers"]), 1)

                # 10. Fable 5.2 F1: Simulate dead pre-warmed pool -> `/health` MUST return HTTP 503 `"unhealthy"`!
                mgr = app.state.manager
                saved_heap = list(mgr._tier1_free_heap)
                saved_t2a = list(mgr._tier2a_free)
                mgr._tier1_free_heap.clear()
                mgr._tier2a_free.clear()
                mgr.prewarm_configured = True
                try:
                    r_dead = await client.get("/health")
                    self.assertEqual(r_dead.status_code, 503)
                    self.assertEqual(r_dead.json()["status"], "unhealthy")
                    self.assertIn("tier1_unavailable", r_dead.json()["degraded_reasons"])
                finally:
                    mgr._tier1_free_heap.extend(saved_heap)
                    mgr._tier2a_free.extend(saved_t2a)
                    mgr.prewarm_configured = False

                r_bogus = await client.post(
                    "/api/check",
                    json={
                        "snippets": [
                            {
                                "id": "bog7",
                                "code": "import Mathlib\nimport Mathlib.BogusNonExistent\ntheorem b : 1 = 1 := rfl",
                            }
                        ],
                        "timeout": 5,
                    },
                )
                self.assertEqual(r_bogus.status_code, 200)
                self.assertTrue(
                    any(
                        m["severity"] == "error"
                        for m in r_bogus.json()["results"][0]["response"]["messages"]
                    )
                )

        # After lifespan exit (`telemetry_sink.aclose()`), verify flushed JSONL telemetry lines!
        telem_lines = [
            json.loads(ln)
            for ln in self.telem_file.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        self.assertGreaterEqual(len(telem_lines), 4)
        self.assertEqual(telem_lines[0]["lean_version"], "v4.34.0-rc1")
        self.assertIn(telem_lines[0]["endpoint"], ("/api/check", "/verify"))

    async def test_profile_repro_physical_only_and_independent_env_toggles(self) -> None:
        os.environ["LEAN_SERVER_PROFILE"] = "repro"
        os.environ["LEAN_SERVER_CACHE_ENABLED"] = "0"
        os.environ["LEAN_SERVER_SINGLEFLIGHT"] = "1"
        os.environ["LEAN_SERVER_PREWARM_WAVE1"] = "0"
        try:
            # 4 physical cores + 4 SMT siblings in `_MockTopo`; with `max_repls=32` & `profile=repro`,
            # `tier1_max` MUST clamp strictly to `len(physical_worker_cpus) == 4` (SMT disabled)!
            app = self._make_app(max_repls=32)
            async with app.router.lifespan_context(app):
                mgr = app.state.manager
                self.assertEqual(mgr.profile, "repro")
                self.assertEqual(mgr.smt_cpus, ())
                self.assertEqual(mgr.cpu_pool_order, (1, 8, 16, 24))
                self.assertEqual(mgr.tier1_max, 4)

                transport = httpx.ASGITransport(app=app)
                async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                    rh = await client.get("/health")
                    self.assertEqual(rh.status_code, 200)
                    hj = rh.json()
                    self.assertEqual(hj["profile"], "repro")
                    self.assertFalse(hj["smt_enabled"])
                    self.assertFalse(hj["cache_enabled"])
                    self.assertTrue(hj["singleflight_enabled"])
                    self.assertEqual(hj["pins"]["defaults"]["profile"], "repro")

                    rp = await client.get("/metrics?format=prometheus")
                    self.assertIn("kimina_profile_repro 1", rp.text)
                    self.assertIn("kimina_cache_enabled 0", rp.text)
                    self.assertIn("kimina_singleflight_enabled 1", rp.text)
        finally:
            os.environ.pop("LEAN_SERVER_PROFILE", None)
            os.environ.pop("LEAN_SERVER_CACHE_ENABLED", None)
            os.environ.pop("LEAN_SERVER_SINGLEFLIGHT", None)
            os.environ.pop("LEAN_SERVER_PREWARM_WAVE1", None)


if __name__ == "__main__":
    unittest.main()
