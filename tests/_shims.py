"""Test shims, unified mock Lean REPL, and launch-spec helpers."""

from __future__ import annotations

import os
from pathlib import Path
import sys
import types
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent


def bootstrap_paths_and_shims() -> None:
    for p in (str(REPO_ROOT), str(REPO_ROOT / "client"), str(REPO_ROOT / "server")):
        if p not in sys.path:
            sys.path.insert(0, p)

    def _ensure(name: str, attrs: dict[str, Any]) -> None:
        if name in sys.modules:
            return
        try:
            __import__(name)
        except ImportError:
            mod = types.ModuleType(name)
            for k, v in attrs.items():
                setattr(mod, k, v)
            sys.modules[name] = mod

    class _EmptyStrs:
        RESET = WHITE = GREEN = YELLOW = RED = MAGENTA = CYAN = ""
        RESET_ALL = BRIGHT = DIM = NORMAL = ""

    class _DummyLogger:
        def bind(self, **kw: Any) -> "_DummyLogger":
            return self

        opt = bind

        def level(self, name: str) -> Any:
            return types.SimpleNamespace(name=name)

        def add(self, *a: Any, **kw: Any) -> int:
            return 0

        def __getattr__(self, _name: str) -> Any:
            return lambda *a, **kw: None

    noop = lambda *a, **kw: None
    _ensure("colorama", {"Fore": _EmptyStrs, "Style": _EmptyStrs, "init": noop})
    _ensure("tabulate", {"tabulate": lambda *a, **kw: ""})
    _ensure("tenacity", {
        "RetryError": Exception, "retry": lambda *a, **kw: (lambda fn: fn),
        "before_sleep_log": noop, "retry_if_exception": noop, "retry_if_exception_type": noop,
        "stop_after_attempt": noop, "wait_exponential": noop,
    })
    _tqdm_fn = lambda x, *a, **kw: x
    _ensure("tqdm", {"tqdm": _tqdm_fn})
    _ensure("tqdm.asyncio", {"tqdm": _tqdm_fn, "tqdm_asyncio": _tqdm_fn})
    _ensure("loguru", {"logger": _DummyLogger()})
    if "pydantic_settings" not in sys.modules:
        try:
            __import__("pydantic_settings")
        except ImportError:
            try:
                from pydantic import BaseModel, ConfigDict

                class BaseSettings(BaseModel):
                    model_config = ConfigDict(extra="ignore")

                _ensure("pydantic_settings", {
                    "BaseSettings": BaseSettings,
                    "SettingsConfigDict": lambda **kw: {"extra": "ignore"},
                })
            except ImportError:
                pass


MOCK_REPL_SCRIPT = """#!{python}
import json, os, sys, threading, time

args = sys.argv[1:]
ndjson = "--ndjson" in args
loaded, failed = [], []
i = 0
while i < len(args):
    if args[i] == "--load-dynlib" and i + 1 < len(args):
        p = os.path.realpath(args[i + 1])
        if b"BAD" in open(p, "rb").read():
            failed.append(p)
            print(f"warning: could not load {{p}}: bad", file=sys.stderr, flush=True)
        else:
            loaded.append(p)
        i += 2
    else:
        i += 1

if "--capabilities" in args:
    print(json.dumps({{
        "repl_capabilities": True, "ndjson": True, "ephemeral": True, "leak_env": True,
        "stats": True, "rid": True, "rid_echo": True, "heartbeats": True,
        "failure_goals": True, "infotree_failure_goals": True, "cancel_fd": True,
        "load_dynlib": True, "fast_sorry_scan": True, "lean_githash": "deadbeef1234",
        "loaded_dynlibs": loaded, "failed_dynlibs": failed,
    }}), flush=True)
    sys.exit(0)

cancel_lock = threading.Lock()
cancelled_rids = set()
cfd_raw = os.environ.get("LEAN_REPL_CANCEL_FD", "")
if cfd_raw.isdigit():
    cfd = int(cfd_raw)
    def _watch():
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
                ln, buf = buf.split(b"\\n", 1)
                if not ln.strip():
                    continue
                try:
                    rid = json.loads(ln.decode("utf-8")).get("rid")
                    if rid:
                        with cancel_lock:
                            cancelled_rids.add(rid)
                except Exception:
                    pass
    threading.Thread(target=_watch, daemon=True).start()

count_file = os.environ.get("MOCK_COUNT_FILE", "")
stale_flag = os.environ.get("STALE_FLAG_FILE", "")
env_states, next_env, last_rid = {{}}, 0, None

def read_req():
    if ndjson:
        for ln in sys.stdin:
            if ln.strip():
                return json.loads(ln)
        return None
    buf = []
    while True:
        ln = sys.stdin.readline()
        if not ln:
            return json.loads("".join(buf)) if buf else None
        if ln.strip() == "":
            if buf:
                return json.loads("".join(buf))
            continue
        buf.append(ln.rstrip("\\r\\n"))

while (req := read_req()) is not None:
    cmd, rid, base_env, it_mode = req.get("cmd", ""), req.get("rid"), req.get("env"), req.get("infotree")
    if req.get("stats"):
        out = {{"cmdStatesSize": next_env, "proofStatesSize": 0}}
        if rid is not None:
            out["rid"] = rid
        sys.stdout.write(json.dumps(out) + ("\\n" if ndjson else "\\n\\n"))
        sys.stdout.flush()
        continue
    if "FAIL_ON_IMPORT" in os.environ and base_env is None:
        sys.exit(1)
    if base_env is not None:
        imports = set(env_states.get(base_env, set()))
        if count_file and "KIMINA_CLOSURE:" not in cmd:
            with open(count_file, "a") as f:
                f.write("1\\n")
    else:
        imports = {{ln.strip()[7:].strip() for ln in cmd.splitlines() if ln.strip().startswith("import ")}}
        if "IMPORT_DELAY_60MS" in os.environ:
            time.sleep(0.06)

    if "TRIGGER_REPL_MESSAGE_ERR" in cmd:
        sys.stdout.write(json.dumps({{"message": "Could not parse JSON: unexpected token"}}) + ("\\n" if ndjson else "\\n\\n"))
        sys.stdout.flush()
        continue

    was_cancelled = False
    if "NONCOOP_STUCK_5S" in cmd:
        time.sleep(5.0)
    elif "COOP_SLEEP_2S" in cmd:
        dl = time.monotonic() + 2.0
        while time.monotonic() < dl:
            with cancel_lock:
                if rid and rid in cancelled_rids:
                    was_cancelled = True
                    break
            time.sleep(0.005)
    elif "SLEEP_140MS" in cmd:
        time.sleep(0.14)
    elif "SLEEP_120MS" in cmd:
        time.sleep(0.12)

    msgs = []
    if "KIMINA_CLOSURE:" in cmd:
        msgs.append({{"severity": "info", "pos": {{"line": 1, "column": 0}}, "data": "KIMINA_CLOSURE:Init,Std,Batteries,Aesop,Qq,Mathlib,Mathlib.Tactic"}})
    elif any("Bogus" in imp for imp in imports):
        msgs.append({{"severity": "error", "pos": {{"line": 1, "column": 0}}, "data": "unknown module prefix 'Bogus'"}})
    elif "UNBOUND_VAR_X" in cmd and "set_option autoImplicit false" in cmd:
        lno = next((i + 1 for i, ln in enumerate(cmd.splitlines()) if "UNBOUND_VAR_X" in ln), 1)
        msgs.append({{"severity": "error", "pos": {{"line": lno, "column": 0}}, "data": "unknown identifier 'UNBOUND_VAR_X'"}})
    elif "by ring" in cmd and "Mathlib" not in imports:
        msgs.append({{"severity": "error", "pos": {{"line": 1, "column": 0}}, "data": "unknown tactic 'ring'"}})
    elif "MACRO_SORRY_WARN" in cmd:
        msgs.append({{"severity": "warning", "pos": {{"line": 2, "column": 0}}, "data": "declaration uses `sorry`"}})
    elif "#exit" in cmd:
        msgs.append({{"severity": "warning", "pos": {{"line": 2, "column": 0}}, "data": "using '#exit' to interrupt Lean"}})
    elif "FAIL_TACTIC" in cmd:
        msgs.append({{"severity": "error", "pos": {{"line": 3, "column": 4}}, "endPos": {{"line": 3, "column": 9}}, "data": "omega could not prove the goal"}})

    if base_env is not None and req.get("ephemeral"):
        assigned = base_env
    else:
        assigned = next_env
        next_env += 1
        env_states[assigned] = imports

    resp = {{"env": assigned, "messages": msgs, "heartbeats": 900}}
    if rid is not None:
        if "EMIT_STALE_RID_ONCE" in cmd and last_rid and stale_flag and not os.path.exists(stale_flag):
            open(stale_flag, "w").close()
            resp["rid"] = last_rid
        else:
            resp["rid"] = rid
        last_rid = rid
    if was_cancelled:
        resp["cancelled"] = True
    if it_mode == "failure_goals":
        if any(m.get("severity") == "error" for m in msgs) or "example : False" in cmd:
            resp["infotree"] = [{{"node": {{"stx": {{"range": {{"start": {{"line": 3, "column": 4}}, "finish": {{"line": 3, "column": 9}}}}, "pp": "omega"}}, "goalsBefore": ["x y : Nat\\n⊢ x + 1 = y"], "goalsAfter": []}}, "children": []}}]
        else:
            resp["infotree"] = []
    elif it_mode:
        resp["infotree"] = [{{"node": {{"stx": {{"range": {{"start": {{"line": 2, "column": 0}}, "finish": {{"line": 3, "column": 9}}}}, "pp": "by\\n  intro x\\n  omega"}}, "goalsBefore": ["⊢ ∀ x y : Nat, x + 1 = y"], "goalsAfter": []}}, "children": [
            {{"node": {{"stx": {{"range": {{"start": {{"line": 2, "column": 2}}, "finish": {{"line": 2, "column": 9}}}}, "pp": "intro x"}}, "goalsBefore": ["⊢ ∀ x y : Nat, x + 1 = y"], "goalsAfter": ["x : Nat\\n⊢ ∀ y : Nat, x + 1 = y"]}}, "children": []}},
            {{"node": {{"stx": {{"range": {{"start": {{"line": 3, "column": 4}}, "finish": {{"line": 3, "column": 9}}}}, "pp": "omega"}}, "goalsBefore": ["x y : Nat\\n⊢ x + 1 = y"], "goalsAfter": []}}, "children": []}},
        ]}}]
    sys.stdout.write(json.dumps(resp, separators=(",", ":")) + ("\\n" if ndjson else "\\n\\n"))
    sys.stdout.flush()
"""


def write_mock_repl(path: Path) -> Path:
    path.write_text(MOCK_REPL_SCRIPT.format(python=sys.executable), encoding="utf-8")
    os.chmod(path, 0o755)
    return path


def make_test_spec(
    repl_bin: Path,
    project_dir: Path,
    *,
    ndjson: bool = True,
    failure_goals: bool = True,
    cancel_fd: bool = True,
    extra_env: dict[str, str] | None = None,
    fp: str = "fp_test",
) -> Any:
    from server.lean_env import CpuTopologyPlan, ReplCapabilities, ReplLaunchSpec

    env = {"PATH": os.environ.get("PATH", ""), "PYTHONUNBUFFERED": "1", **(extra_env or {})}
    return ReplLaunchSpec(
        project_dir=str(project_dir),
        repl_bin=str(repl_bin),
        lean_toolchain="leanprover/lean4:v4.34.0-rc1",
        lean_sysroot="",
        workspace_fingerprint=fp,
        args=("--ndjson",) if ndjson else (),
        env=env,
        protocol="ndjson" if ndjson else "pretty_double_newline",
        capabilities=ReplCapabilities(
            ndjson=ndjson, ephemeral=ndjson, leak_env=ndjson, rid=ndjson,
            heartbeats=ndjson, failure_goals=ndjson and failure_goals, cancel_fd=ndjson and cancel_fd,
        ),
        topology=CpuTopologyPlan(0, 48, (1, 8, 16, 24), (49, 56, 64, 72), 4),
    )
