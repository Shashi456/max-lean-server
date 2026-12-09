"""Unit and E2E tests for Step 8/9: `failure_goals`, FD-3 cooperative `cancelTk`, `group_id`, and elastic `[min, max]`."""

from __future__ import annotations

import asyncio
from dataclasses import dataclass
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest

import _shims

_shims.bootstrap_paths_and_shims()
import httpx  # noqa: E402

from server.main import create_app  # noqa: E402
from server.repl import project_failure_goals_from_infotree  # noqa: E402
from server.settings import Environment, Settings  # noqa: E402


_MOCK_STEP8_REPL_SCRIPT = """#!/usr/bin/env python3
import json, os, sys, threading, time

cancel_event = threading.Event()
cancel_lock = threading.Lock()
cancelled_rids = set()

cancel_fd_raw = os.environ.get("LEAN_REPL_CANCEL_FD")
if cancel_fd_raw and cancel_fd_raw.isdigit():
    cfd = int(cancel_fd_raw)
    def _watch_cancel():
        buf = b""
        while True:
            try:
                chunk = os.read(cfd, 4096)
            except OSError:
                break
            if not chunk:
                break
            buf += chunk
            while b"\\n" in buf:
                line, buf = buf.split(b"\\n", 1)
                line = line.strip()
                if not line:
                    continue
                try:
                    msg = json.loads(line.decode("utf-8"))
                    rid = msg.get("rid")
                    with cancel_lock:
                        if rid:
                            cancelled_rids.add(rid)
                    cancel_event.set()
                except Exception:
                    cancel_event.set()
    t = threading.Thread(target=_watch_cancel, daemon=True)
    t.start()

next_env = 0
env_states = {}
last_seen_rid = None
emitted_stale_once_flag = os.environ.get("STALE_FLAG_FILE", "")

while True:
    raw_line = sys.stdin.readline()
    if not raw_line:
        break
    s = raw_line.strip()
    if not s:
        continue
    req = json.loads(s)
    cmd = req.get("cmd", "")
    rid = req.get("rid")
    infotree_mode = req.get("infotree")
    base_env = req.get("env")

    if "FAIL_ON_IMPORT" in os.environ and base_env is None:
        sys.exit(1)

    if base_env is not None:
        imports = set(env_states.get(base_env, set()))
    else:
        imports = {
            ln.strip()[len("import "):].strip()
            for ln in cmd.splitlines()
            if ln.strip().startswith("import ")
        }

    if "IMPORT_DELAY_60MS" in os.environ and base_env is None:
        time.sleep(0.06)

    if "NONCOOP_STUCK_5S" in cmd:
        time.sleep(5.0)

    was_cancelled = False
    if "COOP_SLEEP_2S" in cmd:
        deadline = time.monotonic() + 2.0
        while time.monotonic() < deadline:
            with cancel_lock:
                if rid and rid in cancelled_rids:
                    was_cancelled = True
                    break
            time.sleep(0.005)
    elif "SLEEP_120MS" in cmd:
        time.sleep(0.12)

    messages = []
    if "KIMINA_CLOSURE:" in cmd:
        messages.append({
            "severity": "info",
            "pos": {"line": 1, "column": 0},
            "data": "KIMINA_CLOSURE:Init,Std,Batteries,Aesop,Mathlib",
        })
    elif "MACRO_SORRY_WARN" in cmd:
        messages.append({
            "severity": "warning",
            "pos": {"line": 2, "column": 0},
            "data": "declaration uses `sorry`",
        })
    elif "#exit" in cmd:
        messages.append({
            "severity": "warning",
            "pos": {"line": 2, "column": 0},
            "data": "using '#exit' to interrupt Lean",
        })
    elif "FAIL_TACTIC" in cmd:
        messages.append({
            "severity": "error",
            "pos": {"line": 3, "column": 4},
            "endPos": {"line": 3, "column": 9},
            "data": "omega could not prove the goal",
        })

    if base_env is not None and req.get("ephemeral"):
        assigned = base_env
    else:
        assigned = next_env
        next_env += 1
        env_states[assigned] = imports

    resp = {"env": assigned, "messages": messages, "heartbeats": 900}
    if rid is not None:
        if (
            "EMIT_STALE_RID_ONCE" in cmd
            and last_seen_rid is not None
            and emitted_stale_once_flag
            and not os.path.exists(emitted_stale_once_flag)
        ):
            open(emitted_stale_once_flag, "w").close()
            resp["rid"] = last_seen_rid
        else:
            resp["rid"] = rid
        last_seen_rid = rid
    if was_cancelled:
        resp["cancelled"] = True

    if infotree_mode == "failure_goals":
        if any(m.get("severity") == "error" for m in messages):
            resp["infotree"] = [{
                "node": {
                    "stx": {
                        "range": {"start": {"line": 3, "column": 4}, "finish": {"line": 3, "column": 9}},
                        "pp": "omega",
                    },
                    "goalsBefore": ["x y : Nat\\n⊢ x + 1 = y"],
                    "goalsAfter": [],
                },
                "children": [],
            }]
        else:
            resp["infotree"] = []
    elif infotree_mode:
        resp["infotree"] = [{
            "node": {
                "stx": {
                    "range": {"start": {"line": 2, "column": 0}, "finish": {"line": 3, "column": 9}},
                    "pp": "by\\n  intro x\\n  omega",
                },
                "goalsBefore": ["⊢ ∀ x y : Nat, x + 1 = y"],
                "goalsAfter": [],
            },
            "children": [
                {
                    "node": {
                        "stx": {
                            "range": {"start": {"line": 2, "column": 2}, "finish": {"line": 2, "column": 9}},
                            "pp": "intro x",
                        },
                        "goalsBefore": ["⊢ ∀ x y : Nat, x + 1 = y"],
                        "goalsAfter": ["x : Nat\\n⊢ ∀ y : Nat, x + 1 = y"],
                    },
                    "children": [],
                },
                {
                    "node": {
                        "stx": {
                            "range": {"start": {"line": 3, "column": 4}, "finish": {"line": 3, "column": 9}},
                            "pp": "omega",
                        },
                        "goalsBefore": ["x y : Nat\\n⊢ x + 1 = y"],
                        "goalsAfter": [],
                    },
                    "children": [],
                },
            ],
        }]

    sys.stdout.write(json.dumps(resp, separators=(",", ":")) + "\\n")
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
    ndjson: bool = True
    ephemeral: bool = True
    leak_env: bool = True
    rid_echo: bool = True
    heartbeats: bool = True
    failure_goals: bool = True
    cancel_fd: bool = True
    native_tactics: bool = False
    native_tactics_sha: str = ""
    zygote_available: bool = False


@dataclass
class _MockLaunchSpec:
    repl_bin: str
    project_dir: str
    args: tuple[str, ...]
    env: dict[str, str]
    protocol: str
    capabilities: _MockCaps
    topology: _MockTopo
    workspace_fingerprint: str = "fp_step8_test"
    lean_toolchain: str = "leanprover/lean4:v4.34.0-rc1"
    tmpfs_active: bool = False
    stream_limit: int = 16 * 1024 * 1024


class TestStep8S8S9Server(unittest.IsolatedAsyncioTestCase):
    def setUp(self) -> None:
        self._tmpdir = tempfile.TemporaryDirectory()
        self.root = Path(self._tmpdir.name)
        self.proj = self.root / "mathlib4"
        self.proj.mkdir()
        (self.proj / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc1\n", encoding="utf-8")
        (self.proj / "Mathlib.lean").write_text("import Init\n", encoding="utf-8")

        self.repl_bin = self.root / "mock_step8_repl.py"
        script_body = _MOCK_STEP8_REPL_SCRIPT.replace("#!/usr/bin/env python3", f"#!{sys.executable}", 1)
        self.repl_bin.write_text(script_body, encoding="utf-8")
        os.chmod(self.repl_bin, 0o755)

        self._saved_env = dict(os.environ)
        os.environ["LEAN_SERVER_PIN_ORCHESTRATOR"] = "0"
        os.environ["LEAN_SERVER_PIN_WORKERS"] = "0"
        os.environ["LEAN_SERVER_CANCEL_GRACE_MS"] = "120"

    def tearDown(self) -> None:
        os.environ.clear()
        os.environ.update(self._saved_env)
        self._tmpdir.cleanup()

    def _make_cfg_and_spec(
        self,
        *,
        max_repls: int = 4,
        api_key: str | None = None,
        failure_goals_cap: bool = True,
        cancel_fd_cap: bool = True,
        extra_env: dict[str, str] | None = None,
    ) -> tuple[Settings, _MockLaunchSpec]:
        cfg = Settings(
            host="127.0.0.1",
            port=0,
            environment=Environment.dev,
            lean_version="v4.34.0-rc1",
            repl_path=self.repl_bin,
            project_dir=self.proj,
            max_repls=max_repls,
            max_repl_uses=-1,
            max_repl_mem=4,
            max_wait=10,
            api_key=api_key,
        )
        worker_env = {
            "PATH": os.environ.get("PATH", ""),
            "PYTHONUNBUFFERED": "1",
        }
        if extra_env:
            worker_env.update(extra_env)
        spec = _MockLaunchSpec(
            repl_bin=str(self.repl_bin),
            project_dir=str(self.proj),
            args=("--ndjson",),
            env=worker_env,
            protocol="ndjson",
            capabilities=_MockCaps(
                failure_goals=failure_goals_cap,
                cancel_fd=cancel_fd_cap,
            ),
            topology=_MockTopo(),
        )
        return cfg, spec

    def test_python_failure_goals_projection_tiebreak_and_4kb_cap(self) -> None:
        huge_goal = "h : " + ("Nat -> " * 1200) + "Prop\n⊢ False"
        raw_resp = {
            "env": 0,
            "messages": [
                {"severity": "error", "pos": {"line": 4, "column": 6}, "data": "tactic failed"}
            ],
            "infotree": [
                {
                    "node": {
                        "stx": {
                            "range": {
                                "start": {"line": 4, "column": 6},
                                "finish": {"line": 4, "column": 12},
                            },
                            "pp": "by exact h",
                        },
                        "goalsBefore": [huge_goal],
                        "goalsAfter": [],
                    },
                    "children": [
                        {
                            "node": {
                                "stx": {
                                    "range": {
                                        "start": {"line": 4, "column": 6},
                                        "finish": {"line": 4, "column": 12},
                                    },
                                    "pp": "exact h",
                                },
                                "goalsBefore": ["should_lose_preorder_tie"],
                                "goalsAfter": [],
                            },
                            "children": [],
                        }
                    ],
                }
            ],
        }
        proj_default = project_failure_goals_from_infotree(raw_resp)
        self.assertEqual(len(proj_default), 1)
        self.assertEqual(proj_default[0]["node"]["stx"]["pp"], "by exact h")
        self.assertFalse(proj_default[0]["node"].get("truncated", False))
        self.assertEqual(proj_default[0]["node"]["goalsBefore"][0], huge_goal)

        proj = project_failure_goals_from_infotree(raw_resp, max_bytes=4096)
        self.assertEqual(len(proj), 1)
        self.assertEqual(proj[0]["node"]["stx"]["pp"], "by exact h")
        self.assertEqual(proj[0]["node"]["goalsAfter"], [])
        self.assertTrue(proj[0]["node"].get("truncated"))
        import json as _json

        self.assertLessEqual(
            len(_json.dumps(proj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")),
            4096,
        )

        # Multi-line scalar span `(fl - sl) * 10000 + (fc - sc)` must pick inner `(2, 4)..(3, 9)` over outer `(2, 0)..(3, 9)`
        multiline_resp = {
            "env": 0,
            "messages": [
                {"severity": "error", "pos": {"line": 3, "column": 4}, "data": "omega failed"}
            ],
            "infotree": [
                {
                    "node": {
                        "stx": {
                            "range": {
                                "start": {"line": 2, "column": 0},
                                "finish": {"line": 3, "column": 9},
                            },
                            "pp": "· intro x\n  omega",
                        },
                        "goalsBefore": ["outer_bullet_goal"],
                        "goalsAfter": [],
                    },
                    "children": [
                        {
                            "node": {
                                "stx": {
                                    "range": {
                                        "start": {"line": 2, "column": 4},
                                        "finish": {"line": 3, "column": 9},
                                    },
                                    "pp": "intro x\n  omega",
                                },
                                "goalsBefore": ["inner_seq_goal"],
                                "goalsAfter": [],
                            },
                            "children": [],
                        }
                    ],
                }
            ],
        }
        ml_proj = project_failure_goals_from_infotree(multiline_resp)
        self.assertEqual(ml_proj[0]["node"]["goalsBefore"], ["inner_seq_goal"])

        # Long-line (>10,000 columns) multi-line parent `(1, 20001)..(2, 3)` must NOT beat inner child `(2, 0)..(2, 3)`
        longline_resp = {
            "env": 0,
            "messages": [
                {"severity": "error", "pos": {"line": 2, "column": 1}, "data": "tactic failed"}
            ],
            "infotree": [
                {
                    "node": {
                        "stx": {
                            "range": {
                                "start": {"line": 1, "column": 20001},
                                "finish": {"line": 2, "column": 3},
                            },
                            "pp": "by\n  rfl",
                        },
                        "goalsBefore": ["outer_20k_col_goal"],
                        "goalsAfter": [],
                    },
                    "children": [
                        {
                            "node": {
                                "stx": {
                                    "range": {
                                        "start": {"line": 2, "column": 0},
                                        "finish": {"line": 2, "column": 3},
                                    },
                                    "pp": "rfl",
                                },
                                "goalsBefore": ["inner_line2_goal"],
                                "goalsAfter": [],
                            },
                            "children": [],
                        }
                    ],
                }
            ],
        }
        ll_proj = project_failure_goals_from_infotree(longline_resp)
        self.assertEqual(ll_proj[0]["node"]["goalsBefore"], ["inner_line2_goal"])

        ok_resp = {"env": 0, "messages": [], "infotree": raw_resp["infotree"]}
        self.assertEqual(project_failure_goals_from_infotree(ok_resp), [])

    async def test_failure_goals_native_and_stock_fallback_on_check_and_verify(self) -> None:
        for native_cap in (True, False):
            cfg, spec = self._make_cfg_and_spec(max_repls=2, failure_goals_cap=native_cap)
            app = create_app(cfg, launch_spec_override=spec)
            async with app.router.lifespan_context(app):
                transport = httpx.ASGITransport(app=app)
                async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                    r_pass = await client.post(
                        "/api/check",
                        json={
                            "snippets": [{"id": "ok1", "code": "import Mathlib\ntheorem t : 1 = 1 := rfl"}],
                            "infotree": "failure_goals",
                            "timeout": 5,
                        },
                    )
                    self.assertEqual(r_pass.status_code, 200)
                    self.assertEqual(r_pass.json()["results"][0]["response"]["infotree"], [])

                    fail_code = "import Mathlib\ntheorem f : False := by\n    FAIL_TACTIC\n"
                    r_fail = await client.post(
                        "/api/check",
                        json={
                            "snippets": [{"id": "f1", "code": fail_code}],
                            "infotree": "failure_goals",
                            "timeout": 5,
                        },
                    )
                    self.assertEqual(r_fail.status_code, 200)
                    trees = r_fail.json()["results"][0]["response"]["infotree"]
                    self.assertEqual(len(trees), 1)
                    self.assertEqual(trees[0]["node"]["stx"]["pp"], "omega")
                    self.assertIn("⊢ x + 1 = y", trees[0]["node"]["goalsBefore"][0])
                    self.assertEqual(trees[0]["node"]["goalsAfter"], [])

                    r_v = await client.post(
                        "/verify",
                        json={
                            "codes": [{"custom_id": "vf1", "proof": fail_code}],
                            "infotree_type": "failure_goals",
                            "timeout": 5,
                        },
                    )
                    self.assertEqual(r_v.status_code, 200)
                    self.assertEqual(r_v.headers.get("x-cache-status"), "HIT")
                    v_item = r_v.json()["results"][0]["response"]
                    self.assertEqual(len(v_item["infotree"]), 1)
                    self.assertIsInstance(v_item["time"], float)

                    r_bad = await client.post(
                        "/api/check",
                        json={
                            "snippets": [{"id": "b1", "code": "import Mathlib\ntheorem t : 1 = 1 := rfl"}],
                            "infotree": "nonexistent_mode",
                            "timeout": 5,
                        },
                    )
                    self.assertEqual(r_bad.status_code, 422)

                    r_bad_to = await client.post(
                        "/api/check",
                        json={
                            "snippets": [{"id": "b_to", "code": "import Mathlib\ntheorem t : 1 = 1 := rfl"}],
                            "timeout": 0,
                        },
                    )
                    self.assertEqual(r_bad_to.status_code, 422)

    async def test_cooperative_cancel_fd_soft_recovery_and_noncoop_sigkill_escalation(self) -> None:
        os.environ["LEAN_SERVER_STANDBY_COUNT"] = "0"
        stale_flag = str(self.root / "stale_emitted.flag")
        cfg, spec = self._make_cfg_and_spec(
            max_repls=1, cancel_fd_cap=True, extra_env={"STALE_FLAG_FILE": stale_flag}
        )
        app = create_app(cfg, launch_spec_override=spec)
        async with app.router.lifespan_context(app):
            transport = httpx.ASGITransport(app=app)
            async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                r_warm = await client.post(
                    "/api/check",
                    json={
                        "snippets": [{"id": "w0", "code": "import Mathlib\ntheorem w0 : 1 = 1 := rfl"}],
                        "timeout": 5,
                        "debug": True,
                    },
                )
                first_uuid = r_warm.json()["results"][0]["diagnostics"]["repl_uuid"]

                # 1. Cooperative 2s sleep cancelled at 0.08s -> worker survives warm via FD-3 + quiescence ping!
                r_coop = await client.post(
                    "/api/check",
                    headers={"X-Bypass-Cache": "1"},
                    json={
                        "snippets": [{"id": "c_to", "code": "import Mathlib\ntheorem c : 1 = 1 := COOP_SLEEP_2S"}],
                        "timeout": 0.08,
                    },
                )
                self.assertIn("timed out", r_coop.json()["results"][0]["error"])
                await asyncio.sleep(0.08)

                m1 = (await client.get("/metrics")).json()["pool"]["counters"]
                self.assertEqual(m1["soft_cancels_succeeded_total"], 1)
                self.assertEqual(m1["kills_total"], 0)

                r_reuse = await client.post(
                    "/api/check",
                    headers={"X-Bypass-Cache": "1"},
                    json={
                        "snippets": [{"id": "w1", "code": "import Mathlib\ntheorem w1 : 2 = 2 := rfl"}],
                        "timeout": 5,
                        "debug": True,
                    },
                )
                self.assertEqual(r_reuse.json()["results"][0]["response"]["messages"], [])
                self.assertEqual(r_reuse.json()["results"][0]["diagnostics"]["repl_uuid"], first_uuid)

                # 2. Meta/IO taint (`@[inline, extern "f"]` / `builtin_initialize`) bypasses soft-cancel and forces hard SIGKILL!
                r_meta = await client.post(
                    "/api/check",
                    headers={"X-Bypass-Cache": "1"},
                    json={
                        "snippets": [
                            {
                                "id": "m_to",
                                "code": 'import Mathlib\n@[inline, extern "c_fn"] opaque extFn : Nat\ntheorem m : 1 = 1 := COOP_SLEEP_2S',
                            }
                        ],
                        "timeout": 0.06,
                    },
                )
                self.assertIn("timed out", r_meta.json()["results"][0]["error"])
                await asyncio.sleep(0.05)
                m_meta = (await client.get("/metrics")).json()["pool"]["counters"]
                self.assertEqual(m_meta["kills_total"], 1)

                # 3. Transparent 1-shot retry on StaleWorkerFrameError (late prior-request rid frame)
                r_stale = await client.post(
                    "/api/check",
                    headers={"X-Bypass-Cache": "1"},
                    json={
                        "snippets": [
                            {
                                "id": "st_retry",
                                "code": "import Mathlib\ntheorem st : 5 = 5 := EMIT_STALE_RID_ONCE",
                            }
                        ],
                        "timeout": 5,
                        "debug": True,
                    },
                )
                self.assertEqual(r_stale.status_code, 200)
                self.assertNotIn("error", r_stale.json()["results"][0])
                self.assertEqual(r_stale.json()["results"][0]["response"]["messages"], [])
                post_stale_uuid = r_stale.json()["results"][0]["diagnostics"]["repl_uuid"]

                # 4. Non-cooperative stuck loop ignores FD-3 -> escalates to SIGKILL after grace!
                r_stuck = await client.post(
                    "/api/check",
                    headers={"X-Bypass-Cache": "1"},
                    json={
                        "snippets": [{"id": "s_to", "code": "import Mathlib\ntheorem s : 1 = 1 := NONCOOP_STUCK_5S"}],
                        "timeout": 0.06,
                    },
                )
                self.assertIn("timed out", r_stuck.json()["results"][0]["error"])
                await asyncio.sleep(0.22)

                m2 = (await client.get("/metrics")).json()["pool"]["counters"]
                self.assertGreaterEqual(m2["soft_cancels_escalated_total"], 1)
                self.assertGreaterEqual(m2["kills_total"], 2)

                r_after = await client.post(
                    "/api/check",
                    headers={"X-Bypass-Cache": "1"},
                    json={
                        "snippets": [{"id": "w2", "code": "import Mathlib\ntheorem w2 : 3 = 3 := rfl"}],
                        "timeout": 5,
                        "debug": True,
                    },
                )
                self.assertEqual(r_after.json()["results"][0]["response"]["messages"], [])
                self.assertNotEqual(r_after.json()["results"][0]["diagnostics"]["repl_uuid"], post_stale_uuid)

    async def test_group_id_bon_early_sibling_cancel_sorry_guard_and_tenant_isolation(self) -> None:
        cfg, spec = self._make_cfg_and_spec(max_repls=6, cancel_fd_cap=True)
        app = create_app(cfg, launch_spec_override=spec)
        async with app.router.lifespan_context(app):
            transport = httpx.ASGITransport(app=app)
            async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                await client.post(
                    "/api/check",
                    headers={"X-Bypass-Cache": "1"},
                    json={
                        "snippets": [
                            {"id": f"pw{i}", "code": f"import Mathlib\ntheorem pw{i} : {i} = {i} := SLEEP_120MS"}
                            for i in range(6)
                        ],
                        "timeout": 5,
                    },
                )

                # 1. Default `stop_on_first_pass=False`: `group_id` alone NEVER cancels siblings (`pass@k`-safe!)
                r_passk = await client.post(
                    "/api/check",
                    json={
                        "group_id": "passk_telemetry_group",
                        "snippets": [
                            {"id": "pk_fast", "code": "import Mathlib\ntheorem pk1 : 1 = 1 := rfl"},
                            {"id": "pk_slow", "code": "import Mathlib\ntheorem pk2 : 2 = 2 := SLEEP_120MS"},
                        ],
                        "timeout": 5,
                    },
                )
                self.assertEqual(r_passk.status_code, 200)
                self.assertTrue(
                    all(not it.get("cancelled") and it["response"]["messages"] == [] for it in r_passk.json()["results"])
                )

                # 2. Opt-in `stop_on_first_pass=True`: cheats (`#exit`, `native_decide`, empty/comment, macro-sorry)
                # MUST NOT cancel siblings; genuine `cand_win` cancels `cand_slow` with `"verdict": "cancelled"`.
                t0 = time.perf_counter()
                r_bon = await client.post(
                    "/api/check",
                    json={
                        "group_id": "minif2f_amc12a_p1",
                        "stop_on_first_pass": True,
                        "snippets": [
                            {"id": "cand_empty", "code": "import Mathlib\n-- comment only\n"},
                            {"id": "cand_exit", "code": "import Mathlib\n#exit\ntheorem ce : False := by sorry"},
                            {"id": "cand_native", "code": "import Mathlib\ntheorem cn : 1 = 1 := by native_decide"},
                            {"id": "cand_sorry", "code": "import Mathlib\ntheorem cs : True := MACRO_SORRY_WARN"},
                            {"id": "cand_win", "code": "import Mathlib\ntheorem cw : 1 + 1 = 2 := SLEEP_120MS"},
                            {"id": "cand_slow", "code": "import Mathlib\ntheorem csl : 2 + 2 = 4 := COOP_SLEEP_2S"},
                        ],
                        "timeout": 5,
                    },
                )
                elapsed_ms = (time.perf_counter() - t0) * 1000.0
                self.assertEqual(r_bon.status_code, 200)
                self.assertLess(elapsed_ms, 900.0)
                by_id = {it["id"]: it for it in r_bon.json()["results"]}
                self.assertEqual(by_id["cand_win"]["response"]["messages"], [])
                self.assertTrue(by_id["cand_slow"].get("cancelled"))
                self.assertEqual(by_id["cand_slow"].get("verdict"), "cancelled")
                self.assertEqual(by_id["cand_slow"].get("cancelled_by"), "cand_win")

                # 3. `group_join=False` default allows a fresh batch with same `group_id` to run normally
                r_nojoin = await client.post(
                    "/api/check",
                    json={
                        "group_id": "minif2f_amc12a_p1",
                        "stop_on_first_pass": True,
                        "snippets": [{"id": "nj_ok", "code": "import Mathlib\ntheorem nj : 9 = 9 := rfl"}],
                        "timeout": 5,
                    },
                )
                self.assertFalse(r_nojoin.json()["results"][0].get("cancelled"))

                # 4. `group_join=True` short-circuits non-winner siblings, while letting `cand_win` retry through,
                # and legacy `/verify` attaches fail-closed error `response.messages` on cancelled items!
                r_vjoin = await client.post(
                    "/verify",
                    json={
                        "group_id": "minif2f_amc12a_p1",
                        "stop_on_first_pass": True,
                        "group_join": True,
                        "codes": [
                            {"custom_id": "cand_win", "proof": "import Mathlib\ntheorem cw : 1 + 1 = 2 := SLEEP_120MS"},
                            {"custom_id": "late_sib", "proof": "import Mathlib\ntheorem ls : 3 = 3 := rfl"},
                        ],
                        "timeout": 5,
                    },
                )
                v_by_id = {it["custom_id"]: it for it in r_vjoin.json()["results"]}
                self.assertFalse(v_by_id["cand_win"].get("cancelled"))
                self.assertEqual(v_by_id["cand_win"]["response"]["messages"], [])
                self.assertTrue(v_by_id["late_sib"].get("cancelled"))
                self.assertEqual(v_by_id["late_sib"].get("verdict"), "cancelled")
                self.assertEqual(v_by_id["late_sib"]["response"]["messages"][0]["severity"], "error")

                # 5. Different tenant (`X-Tenant-Id` or `Authorization`) and long (>128 char) `group_id` are isolated!
                r_other_tenant = await client.post(
                    "/api/check",
                    headers={"X-Tenant-Id": "tenant_b"},
                    json={
                        "group_id": "minif2f_amc12a_p1",
                        "stop_on_first_pass": True,
                        "group_join": True,
                        "snippets": [{"id": "t2_ok", "code": "import Mathlib\ntheorem t2 : 7 = 7 := rfl"}],
                        "timeout": 5,
                    },
                )
                self.assertEqual(r_other_tenant.status_code, 200)
                self.assertFalse(r_other_tenant.json()["results"][0].get("cancelled"))

                # 6. `POST /api/groups/{group_id}/cancel` works WITH DEFAULT `stop_on_first_pass=False`!
                inflight_task = asyncio.create_task(
                    client.post(
                        "/api/check",
                        headers={"X-Bypass-Cache": "1"},
                        json={
                            "group_id": "client_cancel_grp",
                            "snippets": [
                                {"id": "cc_slow", "code": "import Mathlib\ntheorem ccs : 4 = 4 := COOP_SLEEP_2S"}
                            ],
                            "timeout": 5,
                        },
                    )
                )
                await asyncio.sleep(0.08)
                r_cancel_api = await client.post(
                    "/api/groups/client_cancel_grp/cancel",
                    json={"winner_id": "external_solver"},
                )
                self.assertEqual(r_cancel_api.status_code, 200)
                self.assertGreaterEqual(r_cancel_api.json()["cancelled_inflight"], 1)
                r_inflight_done = await inflight_task
                cc_item = r_inflight_done.json()["results"][0]
                self.assertTrue(cc_item.get("cancelled"))
                self.assertEqual(cc_item.get("cancelled_by"), "external_solver")

                await asyncio.sleep(0.08)
                cnt = (await client.get("/metrics")).json()["pool"]["counters"]
                self.assertGreaterEqual(cnt["group_cancels_triggered_total"], 2)
                self.assertGreaterEqual(cnt["group_siblings_cancelled_total"], 2)
                self.assertEqual(cnt["kills_total"], 0)

    async def test_bounded_elastic_scaling_drain_guard_reaper_and_scale_to_zero(self) -> None:
        os.environ["LEAN_SERVER_MIN_REPLS"] = "1"
        os.environ["LEAN_SERVER_STANDBY_COUNT"] = "0"
        os.environ["LEAN_SERVER_IDLE_TTL_S"] = "0.16"
        os.environ["LEAN_SERVER_SCALE_COOLDOWN_S"] = "0.08"
        os.environ["LEAN_SERVER_INIT_EWMA_EXEC_S"] = "0.01"
        os.environ["LEAN_SERVER_INIT_EWMA_IMPORT_S"] = "0.50"

        cfg, spec = self._make_cfg_and_spec(
            max_repls=4, extra_env={"IMPORT_DELAY_60MS": "1"}
        )
        app = create_app(cfg, launch_spec_override=spec)
        async with app.router.lifespan_context(app):
            transport = httpx.ASGITransport(app=app)
            async with httpx.AsyncClient(transport=transport, base_url="http://test") as client:
                for _ in range(40):
                    m0 = (await client.get("/metrics")).json()["pool"]["tier1_mathlib"]
                    if m0["free"] == 1 and m0["bg_warming"] == 0:
                        break
                    await asyncio.sleep(0.02)

                m0 = (await client.get("/metrics")).json()["pool"]
                self.assertEqual(m0["tier1_mathlib"]["min"], 1)
                self.assertEqual(m0["tier1_mathlib"]["max"], 4)
                self.assertEqual(m0["tier1_mathlib"]["free"], 1)

                # 1. Drain-Time Guard blocks scale-up on 3 fast proofs (est_drain << 1.5 * ewma_import)
                r_fast = await client.post(
                    "/api/check",
                    headers={"X-Bypass-Cache": "1"},
                    json={
                        "snippets": [
                            {"id": f"f{i}", "code": f"import Mathlib\ntheorem f{i} : {i} = {i} := rfl"}
                            for i in range(3)
                        ],
                        "timeout": 5,
                    },
                )
                self.assertEqual(r_fast.status_code, 200)
                m_after_fast = (await client.get("/metrics")).json()["pool"]
                self.assertEqual(m_after_fast["counters"]["scale_ups_total"], 0)
                self.assertEqual(m_after_fast["tier1_mathlib"]["free"], 1)

                # 2. Closed-loop Little's Law fast-turnover continuous saturation (`_saturated_since`) triggers scale-up!
                app.state.manager._ewma_exec_s = 0.002
                app.state.manager._ewma_import_s = 0.06
                app.state.manager.saturation_window_s = 0.08

                async def _closed_loop_worker(wid: int) -> None:
                    for step in range(4):
                        r_cl = await client.post(
                            "/api/check",
                            headers={"X-Bypass-Cache": "1"},
                            json={
                                "snippets": [
                                    {
                                        "id": f"cl_{wid}_{step}",
                                        "code": f"import Mathlib\ntheorem cl_{wid}_{step} : 1 = 1 := SLEEP_120MS",
                                    }
                                ],
                                "timeout": 5,
                            },
                        )
                        self.assertEqual(r_cl.status_code, 200)

                await asyncio.gather(*(_closed_loop_worker(w) for w in range(3)))
                m_peak = (await client.get("/metrics")).json()["pool"]
                self.assertGreaterEqual(m_peak["counters"]["scale_ups_total"], 1)
                self.assertGreater(m_peak["tier1_mathlib"]["free"], 1)

                # 2b. Under memory pressure (`LEAN_SERVER_FORCE_MEM_PRESSURE=1`), standby replenishment NEVER ratchets Tier-1!
                os.environ["LEAN_SERVER_FORCE_MEM_PRESSURE"] = "1"
                app.state.manager.standby_target = 1
                app.state.manager._ensure_standby_replenished()
                await asyncio.sleep(0.10)
                prev_scales = (await client.get("/metrics")).json()["pool"]["counters"]["scale_ups_total"]
                await client.post(
                    "/api/check",
                    headers={"X-Bypass-Cache": "1"},
                    json={
                        "snippets": [
                            {"id": f"mp{i}", "code": f"import Mathlib\ntheorem mp{i} : 1 = 1 := SLEEP_120MS"}
                            for i in range(4)
                        ],
                        "timeout": 5,
                    },
                )
                after_mp = (await client.get("/metrics")).json()["pool"]
                self.assertEqual(after_mp["counters"]["scale_ups_total"], prev_scales)
                app.state.manager.standby_target = 0
                while app.state.manager._standby_free:
                    await app.state.manager._standby_free.popleft().close()
                os.environ.pop("LEAN_SERVER_FORCE_MEM_PRESSURE", None)

                # 3. Idle TTL reaper scales back down to tier1_min=1, keeping physical rank 0!
                for _ in range(30):
                    m_now = (await client.get("/metrics")).json()["pool"]
                    if m_now["tier1_mathlib"]["free"] == 1 and m_now["counters"]["scale_downs_total"] >= 1:
                        break
                    await asyncio.sleep(0.05)

                m_reaped = (await client.get("/metrics")).json()["pool"]
                self.assertEqual(m_reaped["tier1_mathlib"]["free"], 1)
                self.assertGreaterEqual(m_reaped["counters"]["scale_downs_total"], 1)
                workers = (await client.get("/debug/workers")).json()["workers"]
                mathlib_workers = [w for w in workers if w["tier"] == "mathlib"]
                self.assertEqual(len(mathlib_workers), 1)
                self.assertEqual(mathlib_workers[0]["core_rank"], 0)

        # 4. Scale-to-zero (`LEAN_SERVER_MIN_REPLS=0`) stays 200 healthy at 0 workers & guards cold-burst stampedes
        os.environ["LEAN_SERVER_MIN_REPLS"] = "0"
        os.environ["LEAN_SERVER_INIT_EWMA_EXEC_S"] = "0.005"
        os.environ["LEAN_SERVER_INIT_EWMA_IMPORT_S"] = "2.50"
        os.environ["LEAN_SERVER_SATURATION_WINDOW_S"] = "5.0"
        os.environ.pop("LEAN_SERVER_STANDBY_COUNT", None)
        cfg0, spec0 = self._make_cfg_and_spec(
            max_repls=4, extra_env={"IMPORT_DELAY_60MS": "1"}
        )
        app0 = create_app(cfg0, launch_spec_override=spec0)
        async with app0.router.lifespan_context(app0):
            transport0 = httpx.ASGITransport(app=app0)
            async with httpx.AsyncClient(transport=transport0, base_url="http://test") as client0:
                rh = await client0.get("/health/ready")
                self.assertEqual(rh.status_code, 200)
                m_zero = (await client0.get("/metrics")).json()["pool"]["tier1_mathlib"]
                self.assertEqual(m_zero["free"], 0)

                # 4 concurrent fast arrivals at min=0, live=0 must bootstrap 1 inline worker, NOT stampede 4 spawns!
                r_boot = await client0.post(
                    "/api/check",
                    headers={"X-Bypass-Cache": "1"},
                    json={
                        "snippets": [
                            {"id": f"z{i}", "code": f"import Mathlib\ntheorem z{i} : {i} = {i} := rfl"}
                            for i in range(4)
                        ],
                        "timeout": 5,
                    },
                )
                self.assertEqual(r_boot.status_code, 200)
                self.assertTrue(
                    all(it["response"]["messages"] == [] for it in r_boot.json()["results"])
                )
                m_after_boot = (await client0.get("/metrics")).json()["pool"]
                self.assertEqual(m_after_boot["counters"]["direct_spawns_total"], 1)

        # 5. Broken launcher at `min=0` transitions `/health/ready` to 503 after consecutive spawn failures
        cfg_bad, spec_bad = self._make_cfg_and_spec(
            max_repls=2, extra_env={"FAIL_ON_IMPORT": "1"}
        )
        app_bad = create_app(cfg_bad, launch_spec_override=spec_bad)
        async with app_bad.router.lifespan_context(app_bad):
            transport_bad = httpx.ASGITransport(app=app_bad)
            async with httpx.AsyncClient(transport=transport_bad, base_url="http://test") as client_bad:
                for i in range(2):
                    await client_bad.post(
                        "/api/check",
                        headers={"X-Bypass-Cache": "1"},
                        json={"snippets": [{"id": f"bf{i}", "code": "import Mathlib\ntheorem bf : 1 = 1 := rfl"}], "timeout": 2},
                    )
                rh_bad = await client_bad.get("/health/ready")
                self.assertEqual(rh_bad.status_code, 503)


if __name__ == "__main__":
    unittest.main()
