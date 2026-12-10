"""Warm two-tier RL checker workers (`leancheck_register`, `leancheck_tier1`, `leancheck_tier2`)."""

from __future__ import annotations

import asyncio
from collections import deque
from dataclasses import dataclass, field
import hashlib
import os
from pathlib import Path
import re
import shutil
import signal
import sys
import time
from typing import Any

from loguru import logger
import psutil

from .fast_json import dumps_bytes, loads_bytes
from .header_parser import parse_lean_snippet
from .lean_env import ALLOWED_BASE_ENV_KEYS, build_bwrap_prefix
from .rl_models import (
    DEFAULT_ALLOWED_AXIOMS,
    RLCandidateIn,
    RLCheckItemResult,
    RLCheckRequest,
    RLOutcome,
    RLRegisterRequest,
)
from .rl_registry import RegisteredProblem, TargetRegistry, compute_spec_digest

MAX_EXPORT_BYTES = 16 * 1024 * 1024
MAX_FRAME_BYTES = MAX_EXPORT_BYTES + 1024 * 1024

_NEVER_ALLOWED_AXIOMS = frozenset({
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
})

DEFAULT_RL_MIMALLOC_ENV: dict[str, str] = {
    "MIMALLOC_ALLOW_THP": "1",
    "MIMALLOC_ALLOW_LARGE_OS_PAGES": "1",
    "MIMALLOC_EAGER_COMMIT": "1",
    "MIMALLOC_ARENA_EAGER_COMMIT": "1",
    "MIMALLOC_PURGE_DELAY": "-1",
    "MIMALLOC_PURGE_DECOMMITS": "0",
}

_TAINT_RE = re.compile(
    r"\b(?:run_elab|run_cmd|run_tac|run_meta|by_elab|term_elab|command_elab|tactic|"
    r"simproc|simproc_decl|dsimproc|dsimproc_decl|declare_aesop_rule_sets|"
    r"register_simp_attr|register_label_attr|register_option|inheritedTraceOptions|lintersRef|"
    r"elab|elab_rules|macro|macro_rules|syntax|initialize|builtin_initialize|unsafe|extern|"
    r"implemented_by|csimp|modifyEnv|setEnv|addDecl|IO|BaseIO|System)\b|"
    r"#eval\b|debug\.skipKernelTC|/dev/|/proc/|"
    r"@\[[^\]]*\b(?:(?:builtin_)?init|delab|norm_num|export)\b|"
    r"\battribute\s*\[[^\]]*\b(?:builtin_)?init\b"
)

_HEAVY_RE = re.compile(
    r"\bmaxHeartbeats\b|\bwhile\b|\bIO\.sleep\b|\bpartial\s+def\b|"
    r"\brepeat\s*\(|\bByteArray\b|\bArray\.(?:mkArray|replicate)\b|\bList\.replicate\b|"
    r"#eval\b|\brun_elab\b|\bIO\.Process\b"
)

_COSTLY_TACTIC_RE = re.compile(
    r"\b(?:omega|linarith|nlinarith|ring|ring_nf|aesop|decide|norm_num|simp|field_simp|positivity|polyrith|grind)\b"
)

_SAFE_OPT_EXACT = frozenset({
    "autoImplicit",
    "relaxedAutoImplicit",
    "maxHeartbeats",
    "maxRecDepth",
})
_SAFE_OPT_PREFIXES = ("linter.", "pp.", "synthInstance.", "tactic.")
_OPT_SEG_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")


class RLWorkerError(Exception):
    pass


class RLProtocolError(RLWorkerError):
    pass


class RLMemoryLimitError(RLWorkerError):
    pass


class RLQueueTimeoutError(RLWorkerError):
    pass


class RLTargetRejectedError(ValueError):
    pass


class RLConflictError(Exception):
    pass


def _is_tainted_candidate(code: str) -> bool:
    return _TAINT_RE.search(code) is not None


def _is_heavy_candidate(code: str, options: dict[str, Any] | None = None) -> bool:
    if len(code) > 8192 or _HEAVY_RE.search(code) is not None or _TAINT_RE.search(code) is not None:
        return True
    if options is not None and options.get("maxHeartbeats") == 0:
        return True
    return False


def _splitmix64(x: int) -> int:
    z = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    return (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF


def _hrw_score(scope_key: str, worker_id: int) -> int:
    anchor = int.from_bytes(
        hashlib.blake2b(scope_key.encode("utf-8"), digest_size=8).digest(), "little"
    )
    return _splitmix64(anchor ^ ((worker_id + 1) * 0x9E3779B97F4A7C15))


def _predict_candidate_cost(code: str, options: dict[str, Any] | None = None) -> int:
    base = len(code) + 40 * code.count("\n")
    tactic_hits = len(_COSTLY_TACTIC_RE.findall(code))
    cost = base + tactic_hits * 800
    if options and isinstance(options.get("maxHeartbeats"), int) and options["maxHeartbeats"] > 400000:
        cost += 4000
    return cost


def _bounded_lpt_band_key(cand: RLCandidateIn, idx: int) -> tuple[int, int, int]:
    """4-band Bounded-LPT batch order: fast raw exports & light proofs first (LPT within band),
    isolating heavy/tainted candidates behind light work so fast-lane reserve stays responsive."""
    if cand.raw_export is not None:
        raw_sz = len(cand.raw_export) if isinstance(cand.raw_export, str) else 4096
        return (0, -raw_sz, idx)
    code = cand.code or ""
    if _is_tainted_candidate(code) or _is_heavy_candidate(code, cand.options):
        return (3, -_predict_candidate_cost(code, cand.options), idx)
    cost = _predict_candidate_cost(code, cand.options)
    if cost >= 2400:
        return (1, -cost, idx)
    return (2, -cost, idx)


def _json_depth_exceeds(obj: Any, max_depth: int = 64) -> bool:
    stack: list[tuple[Any, int]] = [(obj, 1)]
    while stack:
        cur, depth = stack.pop()
        if depth > max_depth:
            return True
        if isinstance(cur, dict):
            for v in cur.values():
                if isinstance(v, (dict, list)):
                    stack.append((v, depth + 1))
        elif isinstance(cur, list):
            for v in cur:
                if isinstance(v, (dict, list)):
                    stack.append((v, depth + 1))
    return False


def _sanitize_candidate_options(
    prob_opts: dict[str, Any],
    cand_opts: dict[str, Any] | None,
    max_heartbeats: int,
) -> tuple[dict[str, Any], str | None]:
    merged: dict[str, Any] = dict(prob_opts)
    if not cand_opts:
        return merged, None
    for k, v in cand_opts.items():
        if not isinstance(k, str) or not k or k.startswith(".") or k.endswith("."):
            return {}, f"invalid_option_key:{k}"
        parts = k.split(".")
        if any(not _OPT_SEG_RE.match(p) for p in parts):
            return {}, f"invalid_option_key:{k}"
        if k not in _SAFE_OPT_EXACT and not k.startswith(_SAFE_OPT_PREFIXES):
            return {}, f"forbidden_option:{k}"
        if k == "maxHeartbeats":
            if isinstance(v, bool) or not isinstance(v, int) or v < 0:
                return {}, f"invalid_option_value:{k}"
            merged[k] = max_heartbeats if v == 0 else min(v, max_heartbeats)
        elif k == "maxRecDepth":
            if isinstance(v, bool) or not isinstance(v, int) or v < 1:
                return {}, f"invalid_option_value:{k}"
            merged[k] = max(64, min(v, 4096))
        else:
            merged[k] = v
    return merged, None


def _proc_descendant_pids(root_pid: int) -> list[int]:
    pids: list[int] = [root_pid]
    seen: set[int] = {root_pid}
    stack: list[int] = [root_pid]
    while stack:
        cur = stack.pop()
        task_dir = Path(f"/proc/{cur}/task")
        if not task_dir.is_dir():
            continue
        try:
            for tid_entry in task_dir.iterdir():
                cfile = tid_entry / "children"
                try:
                    raw = cfile.read_text(encoding="ascii")
                except OSError:
                    continue
                for tok in raw.split():
                    if tok.isdigit():
                        cpid = int(tok)
                        if cpid not in seen:
                            seen.add(cpid)
                            pids.append(cpid)
                            stack.append(cpid)
        except OSError:
            continue
    return pids


def _read_rss_kb(pid: int) -> int:
    """Measure private anonymous RSS (res - shr) across `pid` and descendants (bwrap-aware)."""
    if Path(f"/proc/{pid}/statm").is_file():
        page_sz = os.sysconf("SC_PAGE_SIZE")
        total_kb = 0
        for p in _proc_descendant_pids(pid):
            try:
                with open(f"/proc/{p}/statm", "rb") as f:
                    parts = f.read().split()
                if len(parts) > 2:
                    priv_pages = max(0, int(parts[1]) - int(parts[2]))
                    total_kb += (priv_pages * page_sz) // 1024
                elif len(parts) > 1:
                    total_kb += (int(parts[1]) * page_sz) // 1024
            except OSError:
                continue
        return total_kb
    try:
        proc = psutil.Process(pid)
        total = proc.memory_info().rss
        for child in proc.children(recursive=True):
            try:
                total += child.memory_info().rss
            except Exception:
                pass
        return total // 1024
    except Exception:
        return 0


def _safe_is_dir(p: str | Path) -> bool:
    try:
        return os.path.isdir(p)
    except OSError:
        return False


def _resolve_stock_sysroot(launch_spec: Any | None, lean_version: str) -> str:
    explicit = os.environ.get("LEAN_RL_STOCK_SYSROOT", "").strip()
    if explicit and _safe_is_dir(explicit):
        return explicit
    tc = lean_version.split(":")[-1].strip() or "v4.34.0-rc1"
    cand = Path.home() / ".elan" / "toolchains" / f"leanprover--lean4---{tc}"
    if _safe_is_dir(cand):
        return str(cand)
    if launch_spec is not None and isinstance(getattr(launch_spec, "env", None), dict):
        s = str(launch_spec.env.get("LEAN_SYSROOT", "")).strip()
        if s and _safe_is_dir(s):
            return s
    env_sys = os.environ.get("LEAN_SYSROOT", "").strip()
    return env_sys if env_sys and _safe_is_dir(env_sys) else ""


def _build_stock_env(
    launch_spec: Any | None,
    lean_version: str,
) -> dict[str, str]:
    """Build stripped environment for trusted stock roles (`leancheck_tier2`, `leancheck_register`).

    Never inherits `LD_PRELOAD` or `LD_LIBRARY_PATH` from turbo/Tier-1 builds so Tier 2 always
    executes against the pinned stock upstream Lean v4.34.0-rc1 runtime.
    """
    env: dict[str, str] = {}
    if launch_spec is not None and isinstance(getattr(launch_spec, "env", None), dict):
        for k, v in launch_spec.env.items():
            if k in ALLOWED_BASE_ENV_KEYS or k.startswith("MIMALLOC_"):
                env[k] = str(v)
    else:
        for k in ALLOWED_BASE_ENV_KEYS:
            v = os.environ.get(k)
            if v is not None:
                env[k] = v
        for k, v in os.environ.items():
            if k.startswith("MIMALLOC_"):
                env[k] = v

    # Strip ambient loader overrides from trusted roles (strict TCB boundary).
    env.pop("LD_PRELOAD", None)
    env.pop("LD_LIBRARY_PATH", None)
    env.pop("DYLD_INSERT_LIBRARIES", None)

    stock_sys = _resolve_stock_sysroot(launch_spec, lean_version)
    if stock_sys:
        env["LEAN_SYSROOT"] = stock_sys
        tc_bin = str(Path(stock_sys) / "bin")
        old_path = env.get("PATH", "")
        if tc_bin not in old_path.split(":"):
            env["PATH"] = f"{tc_bin}:{old_path}" if old_path else tc_bin

    for mk, mv in DEFAULT_RL_MIMALLOC_ENV.items():
        env.setdefault(mk, os.environ.get(mk, mv))

    env["LEAN_NUM_THREADS"] = "1"
    env.pop("LEAN_SERVER_API_KEY", None)
    env.pop("LEAN_RL_ADMIN_KEY", None)
    return env


def _build_tier1_env(
    launch_spec: Any | None,
    lean_version: str,
) -> dict[str, str]:
    """Build isolated environment for sandboxed `leancheck_tier1` (supports turbo sysroot & dynlibs)."""
    env = _build_stock_env(launch_spec, lean_version)
    t1_sys = os.environ.get("LEAN_RL_TIER1_SYSROOT", "").strip()
    if t1_sys and os.path.isdir(t1_sys):
        env["LEAN_SYSROOT"] = t1_sys
        tc_bin = str(Path(t1_sys) / "bin")
        old_path = env.get("PATH", "")
        if tc_bin not in old_path.split(":"):
            env["PATH"] = f"{tc_bin}:{old_path}" if old_path else tc_bin
        lib_lean = str(Path(t1_sys) / "lib" / "lean")
        if os.path.isdir(lib_lean):
            env["LD_LIBRARY_PATH"] = lib_lean
    t1_preload = os.environ.get("LEAN_RL_TIER1_LD_PRELOAD", "").strip()
    if t1_preload and os.path.isfile(t1_preload):
        env["LD_PRELOAD"] = t1_preload
    for key in ("LEAN_RL_PRECOMPILED_SO", "LEAN_SERVER_PRECOMPILED_SO", "LEAN_RL_PROFILE", "LEAN_RL_PREFIX_CACHE_DOCS", "LEAN_RL_PREFIX_CACHE_RSS_MB"):
        v = os.environ.get(key, "").strip()
        if v:
            env[key] = v
    return env


def _verify_hugetext_binary(bin_path: Path) -> bool:
    if not (bin_path.is_file() and os.access(bin_path, os.X_OK)):
        return False
    b2b_file = bin_path.with_name(bin_path.name + ".src_b2b")
    if b2b_file.is_file():
        try:
            expected = b2b_file.read_text(encoding="utf-8").strip()
            actual = hashlib.blake2b(bin_path.read_bytes(), digest_size=16).hexdigest()
            return bool(expected) and actual == expected
        except OSError:
            return False
    return True


def _discover_rl_bins(repo_root: Path) -> tuple[Path | None, Path | None, Path | None]:
    default_dir = repo_root / "lean_rl" / ".lake" / "build" / "bin"
    use_huge = os.environ.get("LEAN_RL_USE_HUGETEXT", "1").strip().lower() not in ("0", "false", "no", "off")
    huge_dir = Path(os.environ.get("LEAN_RL_HUGETEXT_DIR", "/opt/leanhuge"))

    def _resolve(env_key: str, filename: str) -> Path | None:
        raw = os.environ.get(env_key, "").strip()
        if raw:
            p = Path(raw)
            return p if p.is_file() and os.access(p, os.X_OK) else None
        if use_huge and huge_dir.is_dir():
            hp = huge_dir / filename
            if _verify_hugetext_binary(hp):
                return hp
        p = default_dir / filename
        return p if p.is_file() and os.access(p, os.X_OK) else None

    return (
        _resolve("LEAN_RL_TIER1_BIN", "leancheck_tier1"),
        _resolve("LEAN_RL_TIER2_BIN", "leancheck_tier2"),
        _resolve("LEAN_RL_REGISTER_BIN", "leancheck_register"),
    )


def _resolve_bwrap_policy() -> tuple[bool, bool]:
    """Return `(use_bwrap, bwrap_required)`.

    Fail-closed whenever `bwrap` is explicitly requested (`LEAN_RL_BWRAP=1` or
    `LEAN_SERVER_USE_BWRAP=1`) or auto-enabled on Linux where `bwrap` is installed.
    """
    raw = os.environ.get("LEAN_RL_BWRAP")
    if raw is None:
        raw = os.environ.get("LEAN_SERVER_USE_BWRAP")
    if raw is not None:
        val = raw.strip().lower()
        if val in ("1", "true", "yes", "on", "required"):
            return True, True
        if val in ("0", "false", "no", "off"):
            return False, False
    # Auto default: enable fail-closed on Linux whenever `bwrap` is available.
    if sys.platform.startswith("linux") and shutil.which("bwrap"):
        return True, True
    if os.environ.get("LEAN_RL_REQUIRE_BWRAP", "0").strip() == "1":
        return True, True
    return False, False


def _discover_tier1_dynlibs() -> tuple[str, ...]:
    out: list[str] = []
    seen: set[str] = set()
    for env_key in ("LEAN_RL_PRECOMPILED_SO", "LEAN_SERVER_PRECOMPILED_SO"):
        raw = os.environ.get(env_key, "").strip()
        if not raw:
            continue
        for entry in raw.split(":"):
            p = entry.strip()
            if p and os.path.isfile(p):
                rp = os.path.realpath(p)
                if rp not in seen:
                    seen.add(rp)
                    out.append(rp)
    return tuple(out)


def _resolve_base_imports(project_dir: Path, launch_spec: Any | None) -> tuple[str, ...]:
    env_raw = os.environ.get("LEAN_RL_BASE_IMPORTS", "").strip()
    if env_raw:
        mods = tuple(m.strip() for m in env_raw.split(",") if m.strip())
        if mods:
            return mods
    if (project_dir / "Mathlib.lean").is_file() or (
        launch_spec is not None and (Path(launch_spec.project_dir) / "Mathlib.lean").is_file()
    ):
        return ("Mathlib",)
    return ("Init",)


@dataclass(slots=True)
class RLMetrics:
    checks_total: int = 0
    register_total: int = 0
    tier1_fast_rejects_total: int = 0
    tier2_checks_total: int = 0
    tier1_accepted_tier2_rejected_total: int = 0
    tier1_kills_total: int = 0
    tier2_kills_total: int = 0
    tier2_respawns_total: int = 0
    tier2_retries_total: int = 0
    protocol_violations_total: int = 0
    outcomes: dict[str, int] = field(
        default_factory=lambda: {
            "accepted": 0,
            "rejected": 0,
            "invalid_export": 0,
            "resource_limit": 0,
            "cancelled": 0,
            "infra_error": 0,
        }
    )

    def record_outcome(self, status: RLOutcome) -> None:
        self.checks_total += 1
        self.outcomes[status] = self.outcomes.get(status, 0) + 1


class RLSubprocessWorker:
    def __init__(
        self,
        *,
        role: str,
        bin_path: Path,
        base_imports: tuple[str, ...],
        env: dict[str, str],
        cwd: str | None = None,
        use_leak_env: bool = False,
        use_result_fd: bool = False,
        use_cancel_fd: bool = False,
        use_bwrap: bool = False,
        bwrap_required: bool = False,
        project_dir: str | None = None,
        is_burst: bool = False,
        worker_id: int = 0,
        load_dynlibs: tuple[str, ...] = (),
        prefix_cache_docs: int | None = None,
        cpu_affinity: tuple[int, ...] | None = None,
    ) -> None:
        self.role = role
        self.bin_path = bin_path
        self.base_imports = base_imports
        self.env = env
        self.cwd = cwd
        self.use_leak_env = use_leak_env
        self.use_result_fd = use_result_fd
        self.use_cancel_fd = use_cancel_fd
        self.use_bwrap = use_bwrap
        self.bwrap_required = bwrap_required
        self.project_dir = project_dir
        self.is_burst = is_burst
        self.worker_id = worker_id
        self.load_dynlibs = load_dynlibs
        self.prefix_cache_docs = prefix_cache_docs
        self.cpu_affinity = cpu_affinity

        self.proc: asyncio.subprocess.Process | None = None
        self.pid: int | None = None
        self.pgid: int | None = None
        self._stdin: asyncio.StreamWriter | None = None
        self._resp_reader: asyncio.StreamReader | None = None
        self._resp_transport: asyncio.BaseTransport | None = None
        self._cancel_w: int | None = None
        self._drain_tasks: list[asyncio.Task[None]] = []
        self._stderr_tail: deque[bytes] = deque(maxlen=16)
        self._active_rid: str | None = None
        self.last_rid: str | None = None
        self._closed = False
        self.protocol_violation = False
        self.last_scope_key: str | None = None
        self.synced_targets: dict[str, str] = {}
        self.pending_unregisters: set[str] = set()

    @property
    def is_alive(self) -> bool:
        return not self._closed and self.proc is not None and self.proc.returncode is None

    async def start(self, startup_timeout: float = 60.0) -> None:
        loop = asyncio.get_running_loop()
        self._closed = False
        self.protocol_violation = False
        self.last_scope_key = None
        self.synced_targets.clear()
        self.pending_unregisters.clear()

        cmd: list[str] = [str(self.bin_path), "--imports", ",".join(self.base_imports)]
        if self.use_leak_env:
            cmd.append("--leak-env")
        for lib_path in self.load_dynlibs:
            cmd.extend(["--load-dynlib", lib_path])
        if self.prefix_cache_docs is not None:
            cmd.extend(["--prefix-cache-docs", str(self.prefix_cache_docs)])

        res_r: int | None = None
        res_w: int | None = None
        cancel_r: int | None = None
        cancel_w: int | None = None
        pass_fds_list: list[int] = []
        try:
            if self.use_cancel_fd:
                cancel_r, cancel_w = os.pipe()
                os.set_inheritable(cancel_r, True)
                os.set_inheritable(cancel_w, False)
                cmd.extend(["--cancel-fd", str(cancel_r)])
                pass_fds_list.append(cancel_r)

            if self.use_result_fd:
                res_r, res_w = os.pipe()
                os.set_inheritable(res_r, False)
                os.set_inheritable(res_w, True)
                if cancel_r is not None and res_w == cancel_r:
                    raise RLWorkerError("cancel_fd collided with result_fd")
                cmd.extend(["--result-fd", str(res_w)])
                pass_fds_list.append(res_w)

            if self.use_bwrap:
                bwrap_prefix: list[str] | None = None
                if shutil.which("bwrap") and self.project_dir:
                    extra_ro: list[str] = []
                    stock_sys = os.environ.get("LEAN_RL_STOCK_SYSROOT", "").strip()
                    if stock_sys:
                        extra_ro.append(stock_sys)
                    for lib_p in self.load_dynlibs:
                        extra_ro.append(os.path.dirname(os.path.realpath(lib_p)))
                    bwrap_prefix = build_bwrap_prefix(
                        project_dir=self.project_dir,
                        repl_bin=str(self.bin_path),
                        lean_sysroot=self.env.get("LEAN_SYSROOT", ""),
                        lean_path=self.env.get("LEAN_PATH", ""),
                        ld_library_path=self.env.get("LD_LIBRARY_PATH", ""),
                        extra_ro_paths=tuple(extra_ro),
                        unshare_pid=True,
                    )
                if not bwrap_prefix:
                    if self.bwrap_required:
                        raise RLWorkerError("bwrap_required_but_unavailable")
                else:
                    cmd = [*bwrap_prefix, *cmd]

            preexec: Any = None
            if self.cpu_affinity and hasattr(os, "sched_setaffinity"):
                aff_set = set(self.cpu_affinity)

                def _pin_cpus() -> None:
                    try:
                        os.sched_setaffinity(0, aff_set)
                    except OSError:
                        pass

                preexec = _pin_cpus

            self.proc = await asyncio.create_subprocess_exec(
                *cmd,
                cwd=self.cwd,
                env=self.env,
                stdin=asyncio.subprocess.PIPE,
                stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE,
                start_new_session=True,
                limit=MAX_FRAME_BYTES,
                pass_fds=tuple(pass_fds_list),
                preexec_fn=preexec,
            )
        except BaseException:
            for fd in (res_r, cancel_w):
                if fd is not None:
                    try:
                        os.close(fd)
                    except OSError:
                        pass
            raise
        finally:
            for fd in (res_w, cancel_r):
                if fd is not None:
                    try:
                        os.close(fd)
                    except OSError:
                        pass

        self.pid = self.proc.pid
        self.pgid = self.proc.pid
        self._stdin = self.proc.stdin
        self._cancel_w = cancel_w

        if res_r is not None:
            reader = asyncio.StreamReader(limit=MAX_FRAME_BYTES)
            proto = asyncio.StreamReaderProtocol(reader)
            pipe_file = os.fdopen(res_r, "rb", buffering=0)
            try:
                transport, _ = await loop.connect_read_pipe(lambda: proto, pipe_file)
            except BaseException:
                pipe_file.close()
                raise
            self._resp_reader = reader
            self._resp_transport = transport
            if self.proc.stdout is not None:
                self._drain_tasks.append(loop.create_task(self._drain_discard(self.proc.stdout)))
        else:
            self._resp_reader = self.proc.stdout

        if self.proc.stderr is not None:
            self._drain_tasks.append(loop.create_task(self._drain_stderr(self.proc.stderr)))

        pong = await self.request({"op": "ping"}, timeout=startup_timeout, expected_op="ping")
        if not pong.get("ok"):
            raise RLWorkerError(f"{self.role} ping failed: {pong}")

    async def _drain_discard(self, stream: asyncio.StreamReader) -> None:
        try:
            while True:
                chunk = await stream.read(8192)
                if not chunk:
                    break
        except (asyncio.CancelledError, Exception):
            pass

    async def _drain_stderr(self, stream: asyncio.StreamReader) -> None:
        try:
            while True:
                chunk = await stream.read(4096)
                if not chunk:
                    break
                self._stderr_tail.append(chunk)
        except (asyncio.CancelledError, Exception):
            pass

    def recent_stderr(self) -> str:
        return b"".join(self._stderr_tail).decode("utf-8", errors="replace").strip()[-2048:]

    def _next_rid(self) -> str:
        return os.urandom(16).hex()

    async def _read_reply_line(self) -> bytes:
        reader = self._resp_reader
        if reader is None:
            raise RLWorkerError(f"{self.role} reader closed")
        try:
            while True:
                line = await reader.readuntil(b"\n")
                stripped = line.strip()
                if stripped:
                    return stripped
        except (asyncio.LimitOverrunError, ValueError) as exc:
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} response exceeded frame limit") from exc
        except asyncio.IncompleteReadError as exc:
            rc = self.proc.returncode if self.proc else None
            err = self.recent_stderr()
            raise RLWorkerError(f"{self.role} EOF (rc={rc}){f': {err}' if err else ''}") from exc

    async def _await_with_rss_guard(
        self,
        coro: Any,
        *,
        timeout: float,
        max_rss_kb: int,
    ) -> Any:
        if max_rss_kb <= 0 or self.pid is None:
            return await asyncio.wait_for(coro, timeout=timeout)

        pid = self.pid
        work_task = asyncio.create_task(coro)

        async def _watch_rss() -> None:
            while True:
                await asyncio.sleep(0.05)
                rss_kb = _read_rss_kb(pid)
                if rss_kb > max_rss_kb:
                    raise RLMemoryLimitError(
                        f"RSS {rss_kb // 1024} MiB exceeded {max_rss_kb // 1024} MiB"
                    )

        watch_task = asyncio.create_task(_watch_rss())
        try:
            done, _ = await asyncio.wait(
                {work_task, watch_task},
                timeout=timeout,
                return_when=asyncio.FIRST_COMPLETED,
            )
            if not done:
                raise asyncio.TimeoutError()
            if watch_task in done:
                exc = watch_task.exception()
                if exc is not None:
                    raise exc
            return work_task.result()
        finally:
            for t in (work_task, watch_task):
                if not t.done():
                    t.cancel()
                    try:
                        await t
                    except (asyncio.CancelledError, Exception):
                        pass

    async def request(
        self,
        payload: dict[str, Any],
        *,
        timeout: float,
        max_rss_kb: int = 0,
        expected_op: str | None = None,
    ) -> dict[str, Any]:
        if not self.is_alive or self._stdin is None:
            raise RLWorkerError(f"{self.role} worker not running")
        rid = self._next_rid()
        frame: dict[str, Any] = {"rid": rid}
        frame.update(payload)
        raw_body = dumps_bytes(frame)
        if b"\n" in raw_body or b"\r" in raw_body:
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} ndjson_frame_injection_blocked")
        raw_out = raw_body + b"\n"
        self._active_rid = rid
        self.last_rid = rid

        async def _roundtrip() -> bytes:
            assert self._stdin is not None
            try:
                self._stdin.write(raw_out)
                await self._stdin.drain()
            except Exception as exc:
                raise RLWorkerError(f"{self.role} write failed: {exc}") from exc
            return await self._read_reply_line()

        try:
            raw_in = await self._await_with_rss_guard(
                _roundtrip(),
                timeout=timeout,
                max_rss_kb=max_rss_kb,
            )
        finally:
            self._active_rid = None
        try:
            resp = loads_bytes(raw_in)
        except Exception as exc:
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} invalid JSON frame") from exc

        if not isinstance(resp, dict) or resp.get("rid") != rid:
            self.protocol_violation = True
            raise RLProtocolError(
                f"{self.role} rid mismatch: expected={rid} got={resp.get('rid') if isinstance(resp, dict) else None}"
            )
        if expected_op is not None:
            got_op = resp.get("op")
            if (resp.get("ok") is True and got_op != expected_op) or (
                got_op is not None and got_op != expected_op
            ):
                self.protocol_violation = True
                raise RLProtocolError(
                    f"{self.role} op mismatch: expected={expected_op} got={got_op}"
                )
        return resp

    async def try_soft_cancel(self, rid: str | None, *, ack_timeout: float = 0.15) -> bool:
        """Send cooperative FD-3 cancel and wait briefly for a clean non-dirty ack."""
        if not rid or self._cancel_w is None or not self.is_alive:
            return False
        cancel_msg = dumps_bytes({"op": "cancel", "rid": rid}) + b"\n"
        try:
            os.write(self._cancel_w, cancel_msg)
        except OSError:
            return False
        try:
            raw_in = await asyncio.wait_for(self._read_reply_line(), timeout=ack_timeout)
            resp = loads_bytes(raw_in)
            if (
                isinstance(resp, dict)
                and resp.get("rid") == rid
                and resp.get("cancelled") is True
                and resp.get("dirty") is not True
            ):
                self.last_scope_key = None
                return True
        except Exception:
            pass
        return False

    async def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        for t in self._drain_tasks:
            t.cancel()
        self._drain_tasks.clear()
        if self._cancel_w is not None:
            try:
                os.close(self._cancel_w)
            except OSError:
                pass
            self._cancel_w = None
        if self._stdin is not None:
            try:
                self._stdin.close()
            except Exception:
                pass
        if self._resp_transport is not None:
            try:
                self._resp_transport.close()
            except Exception:
                pass
            self._resp_transport = None
        target_pgid = self.pgid or self.pid
        if target_pgid is not None:
            try:
                os.killpg(target_pgid, signal.SIGKILL)
            except OSError:
                if self.pid is not None:
                    try:
                        os.kill(self.pid, signal.SIGKILL)
                    except OSError:
                        pass
        if self.proc is not None:
            try:
                await asyncio.wait_for(self.proc.wait(), timeout=2.0)
            except Exception:
                pass


class RLCheckerService:
    def __init__(
        self,
        *,
        repo_root: Path,
        project_dir: Path,
        lean_version: str = "v4.34.0-rc1",
        launch_spec: Any | None = None,
        base_imports: tuple[str, ...] | None = None,
        tier1_bin: Path | None = None,
        tier2_bin: Path | None = None,
        register_bin: Path | None = None,
        tier1_workers: int | None = None,
        tier2_workers: int | None = None,
        mathlib_closure_modules: frozenset[str] | set[str] | None = None,
    ) -> None:
        self.repo_root = repo_root
        self.project_dir = project_dir
        self.lean_version = lean_version
        self.launch_spec = launch_spec
        self.base_imports = base_imports or _resolve_base_imports(project_dir, launch_spec)
        self.mathlib_closure_modules: frozenset[str] = frozenset(mathlib_closure_modules or ())

        disc_t1, disc_t2, disc_reg = _discover_rl_bins(repo_root)
        self.tier1_bin = tier1_bin or disc_t1
        self.tier2_bin = tier2_bin or disc_t2
        self.register_bin = register_bin or disc_reg

        self.stock_env = _build_stock_env(launch_spec, lean_version)
        self.tier1_env = _build_tier1_env(launch_spec, lean_version)
        self.worker_env = self.stock_env
        self.use_bwrap, self.bwrap_required = _resolve_bwrap_policy()
        self.tier1_one_shot = os.environ.get("LEAN_RL_TIER1_ONE_SHOT", "0") == "1"
        self.allow_raw_export = os.environ.get("LEAN_RL_ALLOW_RAW_EXPORT", "0") == "1"
        self.queue_timeout = float(os.environ.get("LEAN_RL_QUEUE_TIMEOUT_S", "20.0"))
        self.tier1_dynlibs = _discover_tier1_dynlibs()
        rl_profile = os.environ.get("LEAN_RL_PROFILE", "").strip().lower()
        if rl_profile in ("strict", "repro", "reproducible"):
            self.tier1_prefix_cache_docs = 0
        else:
            raw_pc = os.environ.get("LEAN_RL_PREFIX_CACHE_DOCS", "8").strip()
            self.tier1_prefix_cache_docs = int(raw_pc) if raw_pc.isdigit() else 8

        cpu_cnt = os.cpu_count() or 4
        default_t1 = max(4, min(8, cpu_cnt))
        default_t2 = max(2, min(4, cpu_cnt // 2))
        self.tier1_max = int(
            tier1_workers
            if tier1_workers is not None
            else os.environ.get("LEAN_RL_TIER1_WORKERS", str(default_t1))
        )
        self.tier2_max = int(
            tier2_workers
            if tier2_workers is not None
            else os.environ.get("LEAN_RL_TIER2_WORKERS", str(default_t2))
        )
        if self.tier1_max >= 4:
            self.fast_lane_reserve = max(2, self.tier1_max // 3)
        elif self.tier1_max >= 2:
            self.fast_lane_reserve = 1
        else:
            self.fast_lane_reserve = 0
        default_rss_mb = 4096 if "Mathlib" in self.base_imports else 1536
        self.tier1_max_rss_kb = (
            int(os.environ.get("LEAN_RL_TIER1_MAX_RSS_MB", str(default_rss_mb))) * 1024
        )
        self.startup_timeout = float(os.environ.get("LEAN_RL_STARTUP_TIMEOUT_S", "90"))

        self.registry = TargetRegistry()
        self.metrics = RLMetrics()

        self._started = False
        self._closing = False
        self._reg_lock = asyncio.Lock()
        self._reg_worker: RLSubprocessWorker | None = None

        self._t1_idle: list[RLSubprocessWorker] = []
        self._t1_cond = asyncio.Condition()
        self._t1_next_id = 0
        self._t2_next_id = 0
        self._worker_cpus: tuple[int, ...] = ()
        if hasattr(os, "sched_setaffinity"):
            topo = getattr(launch_spec, "topology", None)
            phys = list(getattr(topo, "physical_cpus", ()) or ())
            smt = list(getattr(topo, "smt_cpus", ()) or ())
            ordered = [c for c in (phys + smt) if c != 0]
            if not ordered:
                ordered = list(range(1, max(2, os.cpu_count() or 2)))
            self._worker_cpus = tuple(ordered)
        self._t1_all: set[RLSubprocessWorker] = set()
        self._t1_burst_all: set[RLSubprocessWorker] = set()
        self._t1_burst_max = max(1, self.fast_lane_reserve)
        self._t1_spawn_lock = asyncio.Lock()
        self._t1_heavy_sem = asyncio.Semaphore(max(1, self.tier1_max - self.fast_lane_reserve))

        self._t2_idle: asyncio.Queue[RLSubprocessWorker] = asyncio.Queue()
        self._t2_all: set[RLSubprocessWorker] = set()
        self._t2_spawn_lock = asyncio.Lock()

        self._bg_tasks: set[asyncio.Task[Any]] = set()

    @property
    def enabled(self) -> bool:
        return (
            self.tier1_bin is not None
            and self.tier2_bin is not None
            and self.register_bin is not None
        )

    @property
    def tier1_ready(self) -> int:
        return sum(1 for w in self._t1_all if w.is_alive)

    @property
    def tier2_ready(self) -> int:
        return sum(1 for w in self._t2_all if w.is_alive)

    def _spawn_bg(self, coro: Any) -> None:
        if self._closing:
            return
        t = asyncio.create_task(coro)
        self._bg_tasks.add(t)
        t.add_done_callback(self._bg_tasks.discard)

    def _pick_cpu(self, slot: int) -> tuple[int, ...] | None:
        if not self._worker_cpus:
            return None
        return (self._worker_cpus[slot % len(self._worker_cpus)],)

    def _new_worker(self, role: str, *, is_burst: bool = False) -> RLSubprocessWorker:
        if role == "tier1":
            assert self.tier1_bin is not None
            wid = self._t1_next_id
            self._t1_next_id += 1
            return RLSubprocessWorker(
                role="tier1",
                bin_path=self.tier1_bin,
                base_imports=self.base_imports,
                env=self.tier1_env,
                cwd=str(self.project_dir) if self.project_dir.is_dir() else None,
                use_leak_env=True,
                use_result_fd=True,
                use_cancel_fd=True,
                use_bwrap=self.use_bwrap,
                bwrap_required=self.bwrap_required,
                project_dir=str(self.project_dir),
                is_burst=is_burst,
                worker_id=wid,
                load_dynlibs=self.tier1_dynlibs,
                prefix_cache_docs=self.tier1_prefix_cache_docs,
                cpu_affinity=self._pick_cpu(wid),
            )
        if role == "tier2":
            assert self.tier2_bin is not None
            tid = self._t2_next_id
            self._t2_next_id += 1
            return RLSubprocessWorker(
                role="tier2",
                bin_path=self.tier2_bin,
                base_imports=self.base_imports,
                env=self.stock_env,
                cwd=str(self.project_dir) if self.project_dir.is_dir() else None,
                use_leak_env=False,
                use_result_fd=False,
                use_cancel_fd=False,
                use_bwrap=False,
                worker_id=tid,
                cpu_affinity=self._pick_cpu(self.tier1_max + tid),
            )
        assert self.register_bin is not None
        return RLSubprocessWorker(
            role="register",
            bin_path=self.register_bin,
            base_imports=self.base_imports,
            env=self.stock_env,
            cwd=str(self.project_dir) if self.project_dir.is_dir() else None,
            use_leak_env=True,
            use_result_fd=False,
            use_cancel_fd=False,
            use_bwrap=False,
            cpu_affinity=self._worker_cpus or None,
        )

    async def _push_tier1_idle(self, w: RLSubprocessWorker) -> None:
        async with self._t1_cond:
            self._t1_idle.append(w)
            self._t1_cond.notify(1)

    def _pop_best_tier1_idle_locked(self, scope_key: str) -> tuple[RLSubprocessWorker | None, list[RLSubprocessWorker]]:
        dead: list[RLSubprocessWorker] = []
        alive: list[RLSubprocessWorker] = []
        for w in self._t1_idle:
            if w.is_alive:
                alive.append(w)
            else:
                self._t1_all.discard(w)
                dead.append(w)
        if not alive:
            self._t1_idle = []
            return None, dead

        if scope_key:
            best_idx = max(
                range(len(alive)),
                key=lambda i: (
                    1 if alive[i].last_scope_key == scope_key else 0,
                    _hrw_score(scope_key, alive[i].worker_id),
                ),
            )
        else:
            best_idx = 0
        chosen = alive.pop(best_idx)
        self._t1_idle = alive
        return chosen, dead

    async def start(self) -> None:
        if self._started or not self.enabled:
            return
        self._started = True
        self._closing = False
        init_t1 = min(self.tier1_max, int(os.environ.get("LEAN_RL_PREWARM_TIER1", "2")))
        init_t2 = min(self.tier2_max, int(os.environ.get("LEAN_RL_PREWARM_TIER2", "2")))

        async def _boot_t1() -> None:
            w = self._new_worker("tier1")
            try:
                await w.start(startup_timeout=self.startup_timeout)
            except BaseException:
                await w.close()
                raise
            self._t1_all.add(w)
            await self._push_tier1_idle(w)

        async def _boot_t2() -> None:
            w = self._new_worker("tier2")
            try:
                await w.start(startup_timeout=self.startup_timeout)
            except BaseException:
                await w.close()
                raise
            self._t2_all.add(w)
            await self._t2_idle.put(w)

        async def _boot_reg() -> None:
            async with self._reg_lock:
                if self._reg_worker is None or not self._reg_worker.is_alive:
                    w = self._new_worker("register")
                    try:
                        await w.start(startup_timeout=self.startup_timeout)
                    except BaseException:
                        await w.close()
                        raise
                    self._reg_worker = w

        coros = (
            [_boot_reg()]
            + [_boot_t1() for _ in range(init_t1)]
            + [_boot_t2() for _ in range(init_t2)]
        )
        results = await asyncio.gather(*coros, return_exceptions=True)
        for res in results:
            if isinstance(res, Exception):
                logger.warning("RL checker warmup warning: {}", res)

    async def close(self) -> None:
        self._closing = True
        for t in list(self._bg_tasks):
            t.cancel()
        self._bg_tasks.clear()
        workers: list[RLSubprocessWorker] = (
            list(self._t1_all) + list(self._t1_burst_all) + list(self._t2_all)
        )
        if self._reg_worker is not None:
            workers.append(self._reg_worker)
            self._reg_worker = None
        self._t1_all.clear()
        self._t1_burst_all.clear()
        self._t2_all.clear()
        async with self._t1_cond:
            self._t1_idle.clear()
            self._t1_cond.notify_all()
        await asyncio.gather(*(w.close() for w in workers), return_exceptions=True)

    async def _ensure_register_worker(self) -> RLSubprocessWorker:
        if self._reg_worker is not None and self._reg_worker.is_alive:
            return self._reg_worker
        if self._reg_worker is not None:
            await self._reg_worker.close()
            self._reg_worker = None
        w = self._new_worker("register")
        try:
            await w.start(startup_timeout=self.startup_timeout)
        except BaseException:
            await w.close()
            raise
        self._reg_worker = w
        return w

    async def _acquire_tier1(
        self, timeout: float, *, scope_key: str = "", allow_burst: bool = False
    ) -> RLSubprocessWorker:
        async with self._t1_cond:
            w, dead = self._pop_best_tier1_idle_locked(scope_key)
        for dw in dead:
            await dw.close()
        if w is not None:
            return w

        spawn_w: RLSubprocessWorker | None = None
        async with self._t1_spawn_lock:
            if len(self._t1_all) < self.tier1_max:
                spawn_w = self._new_worker("tier1")
                self._t1_all.add(spawn_w)

        if spawn_w is not None:
            try:
                await spawn_w.start(startup_timeout=min(self.startup_timeout, max(timeout, 15.0)))
                return spawn_w
            except BaseException:
                self._t1_all.discard(spawn_w)
                await spawn_w.close()
                raise

        deadline = time.monotonic() + max(0.05, timeout)
        if allow_burst:
            brief_deadline = min(deadline, time.monotonic() + 0.25)
            while True:
                async with self._t1_cond:
                    w, dead = self._pop_best_tier1_idle_locked(scope_key)
                    if w is None:
                        rem_b = brief_deadline - time.monotonic()
                        if rem_b <= 0:
                            break
                        try:
                            await asyncio.wait_for(self._t1_cond.wait(), timeout=rem_b)
                        except asyncio.TimeoutError:
                            break
                        continue
                for dw in dead:
                    await dw.close()
                if w is not None:
                    return w
            for dw in dead:
                await dw.close()
            burst_w: RLSubprocessWorker | None = None
            async with self._t1_spawn_lock:
                if len(self._t1_burst_all) < self._t1_burst_max:
                    burst_w = self._new_worker("tier1", is_burst=True)
                    self._t1_burst_all.add(burst_w)
            if burst_w is not None:
                try:
                    await burst_w.start(
                        startup_timeout=min(self.startup_timeout, max(timeout, 15.0))
                    )
                    return burst_w
                except BaseException:
                    self._t1_burst_all.discard(burst_w)
                    await burst_w.close()
                    raise

        while True:
            async with self._t1_cond:
                w, dead = self._pop_best_tier1_idle_locked(scope_key)
                if w is None:
                    rem = deadline - time.monotonic()
                    if rem <= 0:
                        raise RLQueueTimeoutError("tier1_queue_timeout")
                    try:
                        await asyncio.wait_for(self._t1_cond.wait(), timeout=rem)
                    except asyncio.TimeoutError as exc:
                        raise RLQueueTimeoutError("tier1_queue_timeout") from exc
                    continue
            for dw in dead:
                await dw.close()
            return w

    async def _retire_tier1(self, w: RLSubprocessWorker, *, count_kill: bool = True) -> None:
        if w.is_burst:
            self._t1_burst_all.discard(w)
            if count_kill:
                self.metrics.tier1_kills_total += 1
            await w.close()
            return

        self._t1_all.discard(w)
        if count_kill:
            self.metrics.tier1_kills_total += 1
        await w.close()

        async def _replenish() -> None:
            if self._closing:
                return
            async with self._t1_spawn_lock:
                if self._closing or len(self._t1_all) >= self.tier1_max:
                    return
                nw = self._new_worker("tier1")
                self._t1_all.add(nw)
            try:
                await nw.start(startup_timeout=self.startup_timeout)
                if self._closing:
                    self._t1_all.discard(nw)
                    await nw.close()
                else:
                    await self._push_tier1_idle(nw)
            except BaseException as exc:
                self._t1_all.discard(nw)
                await nw.close()
                if not isinstance(exc, asyncio.CancelledError):
                    logger.warning("Tier-1 replenish failed: {}", exc)

        self._spawn_bg(_replenish())

    async def _release_tier1(self, w: RLSubprocessWorker, *, tainted: bool = False) -> None:
        if w.is_burst:
            await self._retire_tier1(w, count_kill=False)
        elif tainted or self.tier1_one_shot or not w.is_alive or w.protocol_violation or self._closing:
            await self._retire_tier1(w)
        else:
            await self._push_tier1_idle(w)

    async def _acquire_tier2(self, timeout: float) -> RLSubprocessWorker:
        while not self._t2_idle.empty():
            w = self._t2_idle.get_nowait()
            if w.is_alive:
                return w
            self._t2_all.discard(w)
            await w.close()

        spawn_w: RLSubprocessWorker | None = None
        async with self._t2_spawn_lock:
            if len(self._t2_all) < self.tier2_max:
                spawn_w = self._new_worker("tier2")
                self._t2_all.add(spawn_w)

        if spawn_w is not None:
            try:
                await spawn_w.start(startup_timeout=min(self.startup_timeout, max(timeout, 15.0)))
                return spawn_w
            except BaseException:
                self._t2_all.discard(spawn_w)
                await spawn_w.close()
                raise

        deadline = time.monotonic() + max(0.05, timeout)
        while True:
            rem = deadline - time.monotonic()
            if rem <= 0:
                raise RLQueueTimeoutError("tier2_queue_timeout")
            try:
                w = await asyncio.wait_for(self._t2_idle.get(), timeout=rem)
            except asyncio.TimeoutError as exc:
                raise RLQueueTimeoutError("tier2_queue_timeout") from exc
            if w.is_alive:
                return w
            self._t2_all.discard(w)
            await w.close()

    async def _retire_tier2(self, w: RLSubprocessWorker) -> None:
        self._t2_all.discard(w)
        self.metrics.tier2_kills_total += 1
        await w.close()

        async def _replenish() -> None:
            if self._closing:
                return
            async with self._t2_spawn_lock:
                if self._closing or len(self._t2_all) >= self.tier2_max:
                    return
                nw = self._new_worker("tier2")
                self._t2_all.add(nw)
            try:
                await nw.start(startup_timeout=self.startup_timeout)
                if self._closing:
                    self._t2_all.discard(nw)
                    await nw.close()
                else:
                    self.metrics.tier2_respawns_total += 1
                    await self._t2_idle.put(nw)
            except BaseException as exc:
                self._t2_all.discard(nw)
                await nw.close()
                if not isinstance(exc, asyncio.CancelledError):
                    logger.warning("Tier-2 replenish failed: {}", exc)

        self._spawn_bg(_replenish())

    async def _flush_worker_unregisters(self, w: RLSubprocessWorker, timeout: float) -> None:
        if not w.pending_unregisters:
            return
        for pid in list(w.pending_unregisters):
            resp = await w.request(
                {"op": "unregister_target", "problem_id": pid},
                timeout=min(timeout, 5.0),
                expected_op="unregister_target",
            )
            if not resp.get("ok"):
                raise RLWorkerError(f"Tier-2 unregister_target failed: {resp}")
            w.pending_unregisters.discard(pid)
            w.synced_targets.pop(pid, None)

    async def _sync_target_on_tier2(
        self,
        w: RLSubprocessWorker,
        prob: RegisteredProblem,
        timeout: float,
        *,
        replace: bool = True,
        force: bool = False,
    ) -> dict[str, Any] | None:
        await self._flush_worker_unregisters(w, timeout)
        if not force and w.synced_targets.get(prob.problem_id) == prob.spec_digest:
            return None
        resp = await w.request(
            {"op": "register_target", "spec": prob.spec_json, "replace": replace},
            timeout=timeout,
            expected_op="register_target",
        )
        if not resp.get("ok"):
            reasons = [str(r) for r in (resp.get("reasons") or [resp.get("error") or "register_target_failed"])]
            if any(r.startswith("target_already_registered:") for r in reasons):
                raise RLConflictError("; ".join(reasons))
            raise RLTargetRejectedError(f"Tier-2 register_target rejected: {reasons}")
        w.synced_targets[prob.problem_id] = prob.spec_digest
        return resp

    def _validate_candidate_imports(
        self, parsed: Any, prob: RegisteredProblem
    ) -> str | None:
        if getattr(parsed, "is_whole_file_fresh", False):
            return "malformed_or_unsupported_header"
        allowed = set(prob.base_imports) | {"Init"}
        if "Mathlib" in allowed:
            allowed |= self.mathlib_closure_modules
        for imp in parsed.imports:
            if imp not in allowed:
                return f"unauthorized_import:{imp}"
        return None

    async def register_problem(self, req: RLRegisterRequest) -> RegisteredProblem:
        if not self.enabled:
            raise RuntimeError("RL checker binaries are not built/available")
        async with self._reg_lock:
            return await self._register_problem_locked(req)

    async def _register_problem_locked(self, req: RLRegisterRequest) -> RegisteredProblem:
        if req.base_imports is not None and tuple(req.base_imports) != self.base_imports:
            raise ValueError(
                f"base_imports_mismatch:expected={list(self.base_imports)}:got={list(req.base_imports)}"
            )
        base_imports = self.base_imports
        allowed_axioms = list(
            req.allowed_axioms if req.allowed_axioms is not None else DEFAULT_ALLOWED_AXIOMS
        )
        for ax in allowed_axioms:
            if isinstance(ax, str) and ax in _NEVER_ALLOWED_AXIOMS:
                raise ValueError(f"forbidden_allowed_axiom:{ax}")
            if isinstance(ax, list) and ".".join(str(p) for p in ax) in _NEVER_ALLOWED_AXIOMS:
                raise ValueError(f"forbidden_allowed_axiom:{ax}")

        if req.spec is not None:
            if not isinstance(req.spec, dict) or req.spec.get("protocol") != "lean_rl_delta/1":
                raise ValueError("invalid_spec_protocol")
            spec_json = dict(req.spec)
            spec_json["problem_id"] = req.problem_id
            raw_ao = spec_json.get("allow_opaque")
            if raw_ao is not None and not isinstance(raw_ao, bool):
                raise ValueError("invalid_allow_opaque")
            if raw_ao is True and not req.allow_opaque:
                raise ValueError("spec_allow_opaque_disallowed")
            raw_hh = spec_json.get("has_def_holes")
            if raw_hh is not None and not isinstance(raw_hh, bool):
                raise ValueError("invalid_has_def_holes")
            spec_holes = spec_json.get("open_holes") or []
            if raw_hh is True and not spec_holes:
                raise ValueError("inconsistent_has_def_holes")
            if not req.allow_def_holes and spec_holes:
                raise ValueError("def_holes_not_allowed")
            spec_targets = spec_json.get("targets") or []
            has_defn_target = any(
                isinstance(t, dict) and t.get("kind") in ("def", "defn", "definition")
                for t in spec_targets
            )
            if (spec_holes or has_defn_target) and any(
                isinstance(t, dict) and t.get("allow_negation") is True
                for t in spec_targets
            ):
                raise ValueError("allow_negation_forbidden_with_holes_or_def_target")
            if req.allowed_axioms is not None:
                if spec_json.get("allowed_axioms") is not None:
                    if spec_json["allowed_axioms"] != list(req.allowed_axioms):
                        raise ValueError("spec_allowed_axioms_mismatch")
                else:
                    spec_json["allowed_axioms"] = list(req.allowed_axioms)
            req_opts = dict(req.options if req.options is not None else (spec_json.get("options") or {}))
            spec_digest = compute_spec_digest(
                base_imports=base_imports,
                spec_json=spec_json,
                problem_id=req.problem_id,
                options=req_opts,
            )
            spec_json["spec_digest"] = spec_digest
        else:
            assert req.challenge_code is not None
            parsed = parse_lean_snippet(req.challenge_code)
            if parsed.is_whole_file_fresh:
                raise ValueError("malformed_or_unsupported_challenge_header")
            if parsed.imports:
                allowed_base = set(self.base_imports) | {"Init"} | self.mathlib_closure_modules
                for imp in parsed.imports:
                    if imp not in allowed_base:
                        raise ValueError(f"challenge_import_not_in_base:{imp}")

            targets_payload: list[dict[str, Any]] = []
            if req.targets:
                for t in req.targets:
                    targets_payload.append(
                        {"name": t.name, "kind": t.kind, "allow_negation": t.allow_negation}
                    )
            elif req.target_name:
                targets_payload.append(
                    {
                        "name": req.target_name,
                        "kind": req.target_kind,
                        "allow_negation": req.allow_negation,
                    }
                )

            compile_req: dict[str, Any] = {
                "op": "compile_target",
                "problem_id": req.problem_id,
                "code": parsed.line_aligned_body,
                "targets": targets_payload,
                "allowed_axioms": allowed_axioms,
                "allow_opaque": req.allow_opaque,
                "allow_def_holes": req.allow_def_holes,
                "options": dict(req.options or {}),
            }
            if req.locked_defs is not None:
                compile_req["locked_defs"] = list(req.locked_defs)

            reg_w = await self._ensure_register_worker()
            try:
                resp = await reg_w.request(
                    compile_req, timeout=60.0, expected_op="compile_target"
                )
            except BaseException:
                await reg_w.close()
                self._reg_worker = None
                raise

            if not resp.get("ok"):
                raise ValueError(str(resp.get("error") or "compile_target_failed"))
            spec_json = dict(resp["spec"])
            raw_eff_opts = resp.get("effective_options")
            if isinstance(raw_eff_opts, dict):
                req_opts = dict(raw_eff_opts)
            else:
                req_opts = {"autoImplicit": False, **(req.options or {})}
            spec_digest = compute_spec_digest(
                base_imports=base_imports,
                spec_json=spec_json,
                problem_id=req.problem_id,
                options=req_opts,
            )
            spec_json["spec_digest"] = spec_digest

        existing = self.registry.get(req.problem_id)
        if (
            existing is not None
            and not req.overwrite
            and (existing.spec_digest != spec_digest or existing.options != req_opts)
        ):
            raise RLConflictError(f"Problem already registered with different spec: {req.problem_id}")

        probe = RegisteredProblem(
            problem_id=req.problem_id,
            spec_digest=spec_digest,
            base_imports=base_imports,
            targets=(),
            locked_defs=(),
            open_holes=(),
            has_def_holes=False,
            allowed_axioms=tuple(str(x) for x in allowed_axioms),
            allow_opaque=req.allow_opaque,
            spec_json=spec_json,
            options=req_opts,
        )

        t2_w = await self._acquire_tier2(timeout=30.0)
        t2_resp: dict[str, Any] | None = None
        try:
            t2_resp = await self._sync_target_on_tier2(
                t2_w, probe, timeout=30.0, replace=True, force=True
            )
        except (RLTargetRejectedError, RLConflictError):
            w_rel, t2_w = t2_w, None
            if w_rel.is_alive and not w_rel.protocol_violation:
                await self._t2_idle.put(w_rel)
            else:
                await self._retire_tier2(w_rel)
            raise
        except BaseException:
            if t2_w is not None:
                await self._retire_tier2(t2_w)
            raise
        else:
            w_rel, t2_w = t2_w, None
            await self._t2_idle.put(w_rel)

        assert t2_resp is not None
        raw_t2_axioms = t2_resp["allowed_axioms"] if "allowed_axioms" in t2_resp else allowed_axioms
        prob = RegisteredProblem(
            problem_id=req.problem_id,
            spec_digest=spec_digest,
            base_imports=base_imports,
            targets=tuple(t2_resp.get("targets") or ()),
            locked_defs=tuple(str(x) for x in (t2_resp.get("locked_defs") or ())),
            open_holes=tuple(str(x) for x in (t2_resp.get("open_holes") or ())),
            has_def_holes=bool(t2_resp.get("has_def_holes", False)),
            allowed_axioms=tuple(str(x) for x in raw_t2_axioms),
            allow_opaque=bool(t2_resp.get("allow_opaque", req.allow_opaque)),
            spec_json=spec_json,
            options=req_opts,
        )
        try:
            self.registry.put(prob, overwrite=req.overwrite)
        except KeyError as exc:
            raise RLConflictError(str(exc)) from exc
        self.metrics.register_total += 1
        return prob

    async def _run_tier2_with_retry(
        self,
        *,
        prob: RegisteredProblem,
        export_obj: dict[str, Any] | None = None,
        raw_export_str: str | None = None,
        timeout: float,
        max_heartbeats: int,
        max_rec_depth: int,
    ) -> tuple[RLOutcome, list[str], list[str], float]:
        self.metrics.tier2_checks_total += 1
        attempts = 0
        while True:
            attempts += 1
            w: RLSubprocessWorker | None = None
            t2_start = time.perf_counter()
            try:
                w = await self._acquire_tier2(timeout=self.queue_timeout)
            except RLQueueTimeoutError as exc:
                return "infra_error", [str(exc)], [], 0.0
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                if attempts < 2 and not self._closing:
                    self.metrics.tier2_retries_total += 1
                    continue
                return "infra_error", [f"tier2_unavailable:{exc}"], [], 0.0

            t2_start = time.perf_counter()
            try:
                await self._sync_target_on_tier2(w, prob, timeout=min(timeout, 15.0), replace=True)
                payload: dict[str, Any] = {
                    "op": "check_delta",
                    "problem_id": prob.problem_id,
                    "spec_digest": prob.spec_digest,
                    "max_heartbeats": max_heartbeats,
                    "max_rec_depth": max_rec_depth,
                }
                if raw_export_str is not None:
                    payload["raw_export_str"] = raw_export_str
                else:
                    payload["export"] = export_obj
                resp = await w.request(payload, timeout=timeout, expected_op="check_delta")
                t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                w_rel, w = w, None
                await self._t2_idle.put(w_rel)

                raw_status = str(resp.get("status", ""))
                reasons = [str(r) for r in (resp.get("reasons") or [])]
                axioms = [str(a) for a in (resp.get("axioms") or [])]
                if (
                    resp.get("ok") is True
                    and raw_status == "accepted"
                    and resp.get("problem_id") == prob.problem_id
                    and resp.get("spec_digest") == prob.spec_digest
                ):
                    return "accepted", [], axioms, t2_ms
                if raw_status in ("rejected", "invalid_export", "resource_limit"):
                    return raw_status, reasons or [raw_status], axioms, t2_ms  # type: ignore[return-value]
                return "invalid_export", reasons or ["unexpected_tier2_status"], [], t2_ms
            except asyncio.TimeoutError:
                t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                if w is not None:
                    w_ret, w = w, None
                    await self._retire_tier2(w_ret)
                return "resource_limit", ["tier2_timeout"], [], t2_ms
            except RLProtocolError as exc:
                self.metrics.protocol_violations_total += 1
                t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                if w is not None:
                    w_ret, w = w, None
                    await self._retire_tier2(w_ret)
                return "invalid_export", [str(exc)], [], t2_ms
            except asyncio.CancelledError:
                if w is not None:
                    w_ret, w = w, None
                    await self._retire_tier2(w_ret)
                raise
            except Exception as exc:
                t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                if w is not None:
                    w_ret, w = w, None
                    await self._retire_tier2(w_ret)
                if attempts < 2 and not self._closing:
                    self.metrics.tier2_retries_total += 1
                    continue
                return "infra_error", [f"tier2_unavailable:{exc}"], [], t2_ms

    def _finish_item(
        self,
        *,
        cand_id: str,
        status: RLOutcome,
        stage: str,
        reasons: list[str],
        axioms: list[str],
        tier1_ms: float,
        tier2_ms: float,
        total_ms: float,
        heartbeats: int | None = None,
        messages: list[dict[str, Any]] | None = None,
    ) -> RLCheckItemResult:
        self.metrics.record_outcome(status)
        verified = status == "accepted"
        return RLCheckItemResult(
            id=cand_id,
            status=status,
            verified=verified,
            reward=1.0 if verified else 0.0,
            stage=stage,  # type: ignore[arg-type]
            reasons=reasons,
            axioms=axioms if verified else [],
            tier1_ms=round(tier1_ms, 3),
            tier2_ms=round(tier2_ms, 3),
            total_ms=round(total_ms, 3),
            heartbeats=heartbeats,
            messages=messages,
        )

    async def check_candidate(
        self,
        prob: RegisteredProblem,
        cand: RLCandidateIn,
        req: RLCheckRequest,
    ) -> RLCheckItemResult:
        t0 = time.perf_counter()

        if cand.raw_export is not None:
            if not self.allow_raw_export:
                return self._finish_item(
                    cand_id=cand.id,
                    status="rejected",
                    stage="broker",
                    reasons=["raw_export_disabled"],
                    axioms=[],
                    tier1_ms=0.0,
                    tier2_ms=0.0,
                    total_ms=(time.perf_counter() - t0) * 1000.0,
                )
            use_export_obj: dict[str, Any] | None = None
            use_raw_str: str | None = None
            if isinstance(cand.raw_export, str):
                raw_str = cand.raw_export
                raw_bytes = raw_str.encode("utf-8")
                if len(raw_bytes) > MAX_EXPORT_BYTES or len(dumps_bytes(raw_str)) > MAX_FRAME_BYTES - 4096:
                    if cand.simulate_tier1_pass:
                        self.metrics.tier1_accepted_tier2_rejected_total += 1
                    return self._finish_item(
                        cand_id=cand.id,
                        status="invalid_export",
                        stage="tier2",
                        reasons=["export_too_large"],
                        axioms=[],
                        tier1_ms=0.0,
                        tier2_ms=0.0,
                        total_ms=(time.perf_counter() - t0) * 1000.0,
                    )
                use_raw_str = raw_str
            else:
                raw_bytes = dumps_bytes(cand.raw_export)
                if len(raw_bytes) > MAX_EXPORT_BYTES:
                    if cand.simulate_tier1_pass:
                        self.metrics.tier1_accepted_tier2_rejected_total += 1
                    return self._finish_item(
                        cand_id=cand.id,
                        status="invalid_export",
                        stage="tier2",
                        reasons=["export_too_large"],
                        axioms=[],
                        tier1_ms=0.0,
                        tier2_ms=0.0,
                        total_ms=(time.perf_counter() - t0) * 1000.0,
                    )
                raw_str = raw_bytes.decode("utf-8")
                if len(dumps_bytes(raw_str)) <= MAX_FRAME_BYTES - 4096:
                    use_raw_str = raw_str
                else:
                    if _json_depth_exceeds(cand.raw_export, 64):
                        if cand.simulate_tier1_pass:
                            self.metrics.tier1_accepted_tier2_rejected_total += 1
                        return self._finish_item(
                            cand_id=cand.id,
                            status="invalid_export",
                            stage="tier2",
                            reasons=["json_nesting_too_deep"],
                            axioms=[],
                            tier1_ms=0.0,
                            tier2_ms=0.0,
                            total_ms=(time.perf_counter() - t0) * 1000.0,
                        )
                    use_export_obj = cand.raw_export
            status, reasons, axioms, t2_ms = await self._run_tier2_with_retry(
                prob=prob,
                export_obj=use_export_obj,
                raw_export_str=use_raw_str,
                timeout=req.tier2_timeout,
                max_heartbeats=req.tier2_max_heartbeats,
                max_rec_depth=req.tier2_max_rec_depth,
            )
            if status in ("rejected", "invalid_export") and cand.simulate_tier1_pass:
                self.metrics.tier1_accepted_tier2_rejected_total += 1
                logger.warning(
                    "[RL-ALARM] tier1_accepted_tier2_rejected problem_id={} id={} status={} reasons={}",
                    prob.problem_id,
                    cand.id,
                    status,
                    reasons,
                )
            return self._finish_item(
                cand_id=cand.id,
                status=status,
                stage="tier2",
                reasons=reasons,
                axioms=axioms,
                tier1_ms=0.0,
                tier2_ms=t2_ms,
                total_ms=(time.perf_counter() - t0) * 1000.0,
            )

        assert cand.code is not None
        parsed = parse_lean_snippet(cand.code)
        imp_err = self._validate_candidate_imports(parsed, prob)
        if imp_err is not None:
            self.metrics.tier1_fast_rejects_total += 1
            return self._finish_item(
                cand_id=cand.id,
                status="rejected",
                stage="broker",
                reasons=[imp_err],
                axioms=[],
                tier1_ms=0.0,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
            )

        merged_opts, opt_err = _sanitize_candidate_options(
            prob.options, cand.options, req.max_heartbeats
        )
        if opt_err is not None:
            self.metrics.tier1_fast_rejects_total += 1
            return self._finish_item(
                cand_id=cand.id,
                status="rejected",
                stage="broker",
                reasons=[opt_err],
                axioms=[],
                tier1_ms=0.0,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
            )

        scope_key = f"{prob.problem_id}:{prob.spec_digest}"
        tainted = _is_tainted_candidate(cand.code)
        heavy = _is_heavy_candidate(cand.code, cand.options) or tainted
        w1: RLSubprocessWorker | None = None
        acquired_heavy = False
        acq_deadline = time.monotonic() + self.queue_timeout

        try:
            if heavy:
                try:
                    rem_h = max(0.05, acq_deadline - time.monotonic())
                    await asyncio.wait_for(self._t1_heavy_sem.acquire(), timeout=rem_h)
                    acquired_heavy = True
                except asyncio.TimeoutError as exc:
                    raise RLQueueTimeoutError("tier1_heavy_queue_timeout") from exc
            rem_w = acq_deadline - time.monotonic()
            if rem_w <= 0:
                raise RLQueueTimeoutError("tier1_queue_timeout")
            w1 = await self._acquire_tier1(
                timeout=rem_w, scope_key=scope_key, allow_burst=not heavy
            )
        except RLQueueTimeoutError as exc:
            if acquired_heavy:
                self._t1_heavy_sem.release()
            return self._finish_item(
                cand_id=cand.id,
                status="infra_error",
                stage="broker",
                reasons=[str(exc)],
                axioms=[],
                tier1_ms=0.0,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
            )
        except asyncio.CancelledError:
            if acquired_heavy:
                self._t1_heavy_sem.release()
            self.metrics.record_outcome("cancelled")
            raise
        except Exception as exc:
            if acquired_heavy:
                self._t1_heavy_sem.release()
            return self._finish_item(
                cand_id=cand.id,
                status="infra_error",
                stage="broker",
                reasons=[f"tier1_spawn_failed:{exc}"],
                axioms=[],
                tier1_ms=0.0,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
            )

        t1_start = time.perf_counter()
        try:
            t1_resp = await w1.request(
                {
                    "op": "elab_export",
                    "code": parsed.line_aligned_body,
                    "target_names": prob.target_names,
                    "options": merged_opts,
                    "max_heartbeats": req.max_heartbeats,
                    "scope_key": scope_key,
                    "prefix_cache": not req.bypass_cache,
                },
                timeout=req.timeout,
                max_rss_kb=self.tier1_max_rss_kb,
                expected_op="elab_export",
            )
            t1_ms = (time.perf_counter() - t1_start) * 1000.0
            resp_tainted = bool(t1_resp.get("tainted"))
            eff_tainted = tainted or resp_tainted
            w_rel, w1 = w1, None
            if not eff_tainted:
                w_rel.last_scope_key = scope_key
            await self._release_tier1(w_rel, tainted=eff_tainted)
        except asyncio.TimeoutError:
            t1_ms = (time.perf_counter() - t1_start) * 1000.0
            if w1 is not None:
                w_ret, w1 = w1, None
                reusable = (
                    not tainted
                    and not self.tier1_one_shot
                    and not w_ret.is_burst
                    and await w_ret.try_soft_cancel(w_ret.last_rid, ack_timeout=0.15)
                )
                if reusable:
                    await self._release_tier1(w_ret, tainted=False)
                else:
                    await self._retire_tier1(w_ret)
            return self._finish_item(
                cand_id=cand.id,
                status="resource_limit",
                stage="tier1",
                reasons=["tier1_timeout"],
                axioms=[],
                tier1_ms=t1_ms,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
            )
        except RLMemoryLimitError as exc:
            t1_ms = (time.perf_counter() - t1_start) * 1000.0
            if w1 is not None:
                w_ret, w1 = w1, None
                await self._retire_tier1(w_ret)
            return self._finish_item(
                cand_id=cand.id,
                status="resource_limit",
                stage="tier1",
                reasons=[f"tier1_memory_limit:{exc}"],
                axioms=[],
                tier1_ms=t1_ms,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
            )
        except RLProtocolError as exc:
            self.metrics.protocol_violations_total += 1
            t1_ms = (time.perf_counter() - t1_start) * 1000.0
            if w1 is not None:
                w_ret, w1 = w1, None
                await self._retire_tier1(w_ret)
            return self._finish_item(
                cand_id=cand.id,
                status="invalid_export",
                stage="tier1",
                reasons=[f"tier1_protocol_violation:{exc}"],
                axioms=[],
                tier1_ms=t1_ms,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
            )
        except asyncio.CancelledError:
            if w1 is not None:
                w_ret, w1 = w1, None
                await self._retire_tier1(w_ret)
            self.metrics.record_outcome("cancelled")
            raise
        except Exception as exc:
            t1_ms = (time.perf_counter() - t1_start) * 1000.0
            if w1 is not None:
                w_ret, w1 = w1, None
                await self._retire_tier1(w_ret)
            err_s = str(exc)
            if "rc=-9" in err_s or "rc=137" in err_s:
                return self._finish_item(
                    cand_id=cand.id,
                    status="resource_limit",
                    stage="tier1",
                    reasons=[f"tier1_oom_or_killed:{err_s}"],
                    axioms=[],
                    tier1_ms=t1_ms,
                    tier2_ms=0.0,
                    total_ms=(time.perf_counter() - t0) * 1000.0,
                )
            return self._finish_item(
                cand_id=cand.id,
                status="rejected",
                stage="tier1",
                reasons=[f"tier1_worker_crash:{err_s}"],
                axioms=[],
                tier1_ms=t1_ms,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
            )
        finally:
            if acquired_heavy:
                self._t1_heavy_sem.release()

        msgs = t1_resp.get("messages") if req.include_messages else None
        heartbeats = t1_resp.get("heartbeats") if isinstance(t1_resp.get("heartbeats"), int) else None

        if t1_resp.get("resource_limit") is True:
            self.metrics.tier1_fast_rejects_total += 1
            return self._finish_item(
                cand_id=cand.id,
                status="resource_limit",
                stage="tier1",
                reasons=[str(t1_resp.get("fast_reject_reason") or "tier1_resource_limit")],
                axioms=[],
                tier1_ms=t1_ms,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
                heartbeats=heartbeats,
                messages=msgs,
            )

        if t1_resp.get("export_error"):
            return self._finish_item(
                cand_id=cand.id,
                status="invalid_export",
                stage="tier1",
                reasons=[str(t1_resp["export_error"])],
                axioms=[],
                tier1_ms=t1_ms,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
                heartbeats=heartbeats,
                messages=msgs,
            )

        if not t1_resp.get("tier1_passed"):
            self.metrics.tier1_fast_rejects_total += 1
            reason = str(t1_resp.get("fast_reject_reason") or "tier1_rejected")
            return self._finish_item(
                cand_id=cand.id,
                status="rejected",
                stage="tier1",
                reasons=[reason],
                axioms=[],
                tier1_ms=t1_ms,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
                heartbeats=heartbeats,
                messages=msgs,
            )

        export_obj = t1_resp.get("export")
        if not isinstance(export_obj, dict):
            self.metrics.tier1_accepted_tier2_rejected_total += 1
            return self._finish_item(
                cand_id=cand.id,
                status="invalid_export",
                stage="tier2",
                reasons=["missing_tier1_export"],
                axioms=[],
                tier1_ms=t1_ms,
                tier2_ms=0.0,
                total_ms=(time.perf_counter() - t0) * 1000.0,
                heartbeats=heartbeats,
                messages=msgs,
            )

        status, reasons, axioms, t2_ms = await self._run_tier2_with_retry(
            prob=prob,
            export_obj=export_obj,
            timeout=req.tier2_timeout,
            max_heartbeats=req.tier2_max_heartbeats,
            max_rec_depth=req.tier2_max_rec_depth,
        )
        if status in ("rejected", "invalid_export"):
            self.metrics.tier1_accepted_tier2_rejected_total += 1
            logger.warning(
                "[RL-ALARM] tier1_accepted_tier2_rejected problem_id={} id={} status={} reasons={}",
                prob.problem_id,
                cand.id,
                status,
                reasons,
            )

        return self._finish_item(
            cand_id=cand.id,
            status=status,
            stage="tier2",
            reasons=reasons,
            axioms=axioms,
            tier1_ms=t1_ms,
            tier2_ms=t2_ms,
            total_ms=(time.perf_counter() - t0) * 1000.0,
            heartbeats=heartbeats,
            messages=msgs,
        )

    async def check_batch(
        self, req: RLCheckRequest
    ) -> tuple[RegisteredProblem, list[RLCheckItemResult]]:
        if not self.enabled:
            raise RuntimeError("RL checker binaries are not built/available")
        prob = self.registry.get(req.problem_id)
        if prob is None:
            raise KeyError(f"Unknown problem_id: {req.problem_id}")

        require_digest = os.environ.get("LEAN_RL_REQUIRE_SPEC_DIGEST", "0") == "1"
        if require_digest and not req.expected_spec_digest:
            raise RLConflictError("missing_expected_spec_digest")
        if req.expected_spec_digest and req.expected_spec_digest != prob.spec_digest:
            raise RLConflictError(
                f"spec_digest_mismatch:expected={req.expected_spec_digest}:actual={prob.spec_digest}"
            )

        n = len(req.candidates)
        order = sorted(
            range(n),
            key=lambda i: _bounded_lpt_band_key(req.candidates[i], i),
        )
        batch_sem = asyncio.Semaphore(max(2, self.tier1_max * 2))

        async def _run_item(c: RLCandidateIn) -> RLCheckItemResult:
            async with batch_sem:
                return await self.check_candidate(prob, c, req)

        tasks: list[asyncio.Task[RLCheckItemResult] | None] = [None] * n
        for idx in order:
            tasks[idx] = asyncio.create_task(_run_item(req.candidates[idx]))

        try:
            raw = await asyncio.gather(*(t for t in tasks if t is not None), return_exceptions=True)
        except asyncio.CancelledError:
            for t in tasks:
                if t is not None and not t.done():
                    t.cancel()
            await asyncio.gather(*(t for t in tasks if t is not None), return_exceptions=True)
            raise

        out: list[RLCheckItemResult] = []
        for idx, res in enumerate(raw):
            if isinstance(res, BaseException):
                if isinstance(res, asyncio.CancelledError):
                    for t in tasks:
                        if t is not None and not t.done():
                            t.cancel()
                    raise res
                out.append(
                    self._finish_item(
                        cand_id=req.candidates[idx].id,
                        status="infra_error",
                        stage="broker",
                        reasons=[f"internal_error:{res}"],
                        axioms=[],
                        tier1_ms=0.0,
                        tier2_ms=0.0,
                        total_ms=0.0,
                    )
                )
            else:
                out.append(res)
        return prob, out

    async def delete_problem(self, problem_id: str) -> bool:
        deleted = self.registry.delete(problem_id)
        if not deleted:
            return False
        for w in list(self._t2_all):
            w.synced_targets.pop(problem_id, None)
            w.pending_unregisters.add(problem_id)

        for _ in range(self._t2_idle.qsize()):
            try:
                w = self._t2_idle.get_nowait()
            except asyncio.QueueEmpty:
                break
            if not w.is_alive:
                self._t2_all.discard(w)
                await w.close()
                continue
            try:
                await self._flush_worker_unregisters(w, timeout=5.0)
            except BaseException as exc:
                await self._retire_tier2(w)
                if not isinstance(exc, Exception):
                    raise
            else:
                await self._t2_idle.put(w)
        return True

    def stats_snapshot(self) -> dict[str, Any]:
        return {
            "enabled": self.enabled,
            "base_imports": list(self.base_imports),
            "registered_targets": len(self.registry),
            "tier1_ready": self.tier1_ready,
            "tier1_max": self.tier1_max,
            "tier2_ready": self.tier2_ready,
            "tier2_max": self.tier2_max,
            "checks_total": self.metrics.checks_total,
            "register_total": self.metrics.register_total,
            "tier1_fast_rejects_total": self.metrics.tier1_fast_rejects_total,
            "tier2_checks_total": self.metrics.tier2_checks_total,
            "tier1_accepted_tier2_rejected_total": self.metrics.tier1_accepted_tier2_rejected_total,
            "tier1_kills_total": self.metrics.tier1_kills_total,
            "tier2_kills_total": self.metrics.tier2_kills_total,
            "tier2_respawns_total": self.metrics.tier2_respawns_total,
            "tier2_retries_total": self.metrics.tier2_retries_total,
            "protocol_violations_total": self.metrics.protocol_violations_total,
            "outcomes": dict(self.metrics.outcomes),
        }
