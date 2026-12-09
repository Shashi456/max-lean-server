"""Warm two-tier RL checker workers (`leancheck_register`, `leancheck_tier1`, `leancheck_tier2`)."""

from __future__ import annotations

import asyncio
from collections import deque
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import shutil
import signal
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
MAX_FRAME_BYTES = MAX_EXPORT_BYTES + 128 * 1024

_TAINT_TOKENS = (
    "run_elab",
    "run_cmd",
    "run_tac",
    "#eval",
    "IO.",
    "/dev/",
    "/proc/",
    "debug.skipKernelTC",
    "unsafe ",
    "implemented_by",
    "extern ",
    "initialize",
    "modifyEnv",
    "setEnv",
    "addDecl",
)

_HEAVY_BOMB_TOKENS = (
    "maxHeartbeats 0",
    "while true",
    "IO.sleep",
    "partial def",
    "ByteArray",
    "Array.mkArray",
    "List.replicate",
    "run_elab",
    "#eval",
    "IO.Process",
)

_FORBIDDEN_CANDIDATE_OPTION_KEYS = frozenset({
    "debug.skipKernelTC",
    "Elab.async",
    "warn.sorry",
})


class RLWorkerError(Exception):
    pass


class RLProtocolError(RLWorkerError):
    pass


class RLMemoryLimitError(RLWorkerError):
    pass


def _is_tainted_candidate(code: str) -> bool:
    return any(tok in code for tok in _TAINT_TOKENS)


def _is_heavy_candidate(code: str) -> bool:
    return len(code) > 8192 or any(tok in code for tok in _HEAVY_BOMB_TOKENS)


def _read_rss_kb(pid: int) -> int:
    try:
        with open(f"/proc/{pid}/statm", "rb") as f:
            parts = f.read().split()
        if len(parts) > 1:
            return (int(parts[1]) * os.sysconf("SC_PAGE_SIZE")) // 1024
    except OSError:
        pass
    try:
        return psutil.Process(pid).memory_info().rss // 1024
    except Exception:
        return 0


def _build_worker_env(
    launch_spec: Any | None,
    lean_version: str,
) -> dict[str, str]:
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

    if not env.get("LEAN_SYSROOT"):
        tc = lean_version.split(":")[-1].strip() or "v4.34.0-rc1"
        cand = Path.home() / ".elan" / "toolchains" / f"leanprover--lean4---{tc}"
        if cand.is_dir():
            env["LEAN_SYSROOT"] = str(cand)
            tc_bin = str(cand / "bin")
            old_path = env.get("PATH", "")
            if tc_bin not in old_path.split(":"):
                env["PATH"] = f"{tc_bin}:{old_path}" if old_path else tc_bin

    env["LEAN_NUM_THREADS"] = "1"
    env.pop("LEAN_SERVER_API_KEY", None)
    return env


def _discover_rl_bins(repo_root: Path) -> tuple[Path | None, Path | None, Path | None]:
    default_dir = repo_root / "lean_rl" / ".lake" / "build" / "bin"

    def _resolve(env_key: str, filename: str) -> Path | None:
        raw = os.environ.get(env_key, "").strip()
        p = Path(raw) if raw else (default_dir / filename)
        return p if p.is_file() and os.access(p, os.X_OK) else None

    return (
        _resolve("LEAN_RL_TIER1_BIN", "leancheck_tier1"),
        _resolve("LEAN_RL_TIER2_BIN", "leancheck_tier2"),
        _resolve("LEAN_RL_REGISTER_BIN", "leancheck_register"),
    )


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
        use_bwrap: bool = False,
        project_dir: str | None = None,
    ) -> None:
        self.role = role
        self.bin_path = bin_path
        self.base_imports = base_imports
        self.env = env
        self.cwd = cwd
        self.use_leak_env = use_leak_env
        self.use_result_fd = use_result_fd
        self.use_bwrap = use_bwrap
        self.project_dir = project_dir

        self.proc: asyncio.subprocess.Process | None = None
        self.pid: int | None = None
        self.pgid: int | None = None
        self._stdin: asyncio.StreamWriter | None = None
        self._resp_reader: asyncio.StreamReader | None = None
        self._resp_transport: asyncio.BaseTransport | None = None
        self._drain_tasks: list[asyncio.Task[None]] = []
        self._stderr_tail: deque[bytes] = deque(maxlen=16)
        self._rid_salt = os.urandom(6).hex()
        self._rid_seq = 0
        self._closed = False
        self.protocol_violation = False
        self.synced_targets: dict[str, str] = {}

    @property
    def is_alive(self) -> bool:
        return not self._closed and self.proc is not None and self.proc.returncode is None

    async def start(self, startup_timeout: float = 60.0) -> None:
        loop = asyncio.get_running_loop()
        self._closed = False
        self.protocol_violation = False
        self.synced_targets.clear()

        cmd: list[str] = [str(self.bin_path), "--imports", ",".join(self.base_imports)]
        if self.use_leak_env:
            cmd.append("--leak-env")

        res_r: int | None = None
        res_w: int | None = None
        pass_fds: tuple[int, ...] = ()
        if self.use_result_fd:
            res_r, res_w = os.pipe()
            os.set_inheritable(res_r, False)
            os.set_inheritable(res_w, True)
            cmd.extend(["--result-fd", str(res_w)])
            pass_fds = (res_w,)

        if self.use_bwrap and shutil.which("bwrap") and self.project_dir:
            bwrap_prefix = build_bwrap_prefix(
                project_dir=self.project_dir,
                repl_bin=str(self.bin_path),
                lean_sysroot=self.env.get("LEAN_SYSROOT", ""),
                lean_path=self.env.get("LEAN_PATH", ""),
                ld_library_path=self.env.get("LD_LIBRARY_PATH", ""),
                unshare_pid=False,
            )
            if bwrap_prefix:
                cmd = [*bwrap_prefix, *cmd]

        try:
            self.proc = await asyncio.create_subprocess_exec(
                *cmd,
                cwd=self.cwd,
                env=self.env,
                stdin=asyncio.subprocess.PIPE,
                stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE,
                start_new_session=True,
                limit=MAX_FRAME_BYTES,
                pass_fds=pass_fds,
            )
        finally:
            if res_w is not None:
                try:
                    os.close(res_w)
                except OSError:
                    pass

        self.pid = self.proc.pid
        self.pgid = self.proc.pid
        self._stdin = self.proc.stdin

        if res_r is not None:
            reader = asyncio.StreamReader(limit=MAX_FRAME_BYTES)
            proto = asyncio.StreamReaderProtocol(reader)
            pipe_file = os.fdopen(res_r, "rb", buffering=0)
            transport, _ = await loop.connect_read_pipe(lambda: proto, pipe_file)
            self._resp_reader = reader
            self._resp_transport = transport
            if self.proc.stdout is not None:
                self._drain_tasks.append(loop.create_task(self._drain_discard(self.proc.stdout)))
        else:
            self._resp_reader = self.proc.stdout

        if self.proc.stderr is not None:
            self._drain_tasks.append(loop.create_task(self._drain_stderr(self.proc.stderr)))

        pong = await self.request({"op": "ping"}, timeout=startup_timeout)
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
        self._rid_seq += 1
        return f"{self._rid_salt}-{self._rid_seq}"

    async def _read_reply_line(self) -> bytes:
        reader = self._resp_reader
        if reader is None:
            raise RLWorkerError(f"{self.role} reader closed")
        try:
            while True:
                line = await reader.readline()
                if not line:
                    rc = self.proc.returncode if self.proc else None
                    err = self.recent_stderr()
                    raise RLWorkerError(f"{self.role} EOF (rc={rc}){f': {err}' if err else ''}")
                stripped = line.strip()
                if stripped:
                    return stripped
        except asyncio.LimitOverrunError as exc:
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} response exceeded frame limit") from exc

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
                    raise RLMemoryLimitError(f"RSS {rss_kb // 1024} MiB exceeded {max_rss_kb // 1024} MiB")

        watch_task = asyncio.create_task(_watch_rss())
        try:
            done, pending = await asyncio.wait(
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
    ) -> dict[str, Any]:
        if not self.is_alive or self._stdin is None:
            raise RLWorkerError(f"{self.role} worker not running")
        rid = self._next_rid()
        frame = dict(payload)
        frame["rid"] = rid
        raw_out = dumps_bytes(frame) + b"\n"
        try:
            self._stdin.write(raw_out)
            await self._stdin.drain()
        except Exception as exc:
            raise RLWorkerError(f"{self.role} write failed: {exc}") from exc

        raw_in = await self._await_with_rss_guard(
            self._read_reply_line(),
            timeout=timeout,
            max_rss_kb=max_rss_kb,
        )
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
        return resp

    async def request_raw_export_check(
        self,
        *,
        problem_id: str,
        spec_digest: str,
        raw_export_bytes: bytes,
        timeout: float,
        max_heartbeats: int,
        max_rec_depth: int,
    ) -> dict[str, Any]:
        if not self.is_alive or self._stdin is None:
            raise RLWorkerError(f"{self.role} worker not running")
        sanitized = raw_export_bytes.replace(b"\r", b" ").replace(b"\n", b" ")
        rid = self._next_rid()
        header = (
            b'{"op":"check_delta","rid":'
            + dumps_bytes(rid)
            + b',"problem_id":'
            + dumps_bytes(problem_id)
            + b',"spec_digest":'
            + dumps_bytes(spec_digest)
            + b',"max_heartbeats":'
            + str(max_heartbeats).encode("ascii")
            + b',"max_rec_depth":'
            + str(max_rec_depth).encode("ascii")
            + b',"export":'
        )
        frame = header + sanitized + b"}\n"
        try:
            self._stdin.write(frame)
            await self._stdin.drain()
        except Exception as exc:
            raise RLWorkerError(f"{self.role} raw write failed: {exc}") from exc

        raw_in = await asyncio.wait_for(self._read_reply_line(), timeout=timeout)
        try:
            resp = loads_bytes(raw_in)
        except Exception as exc:
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} invalid JSON frame") from exc

        if not isinstance(resp, dict):
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} non-object response")
        got_rid = resp.get("rid")
        if got_rid is not None and got_rid != rid:
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} rid mismatch: expected={rid} got={got_rid}")
        if got_rid is None and resp.get("status") != "invalid_export":
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} missing rid on non-error frame")
        return resp

    async def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        for t in self._drain_tasks:
            t.cancel()
        self._drain_tasks.clear()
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

        self.worker_env = _build_worker_env(launch_spec, lean_version)
        self.use_bwrap = os.environ.get("LEAN_SERVER_USE_BWRAP", "0") == "1"
        self.tier1_one_shot = os.environ.get("LEAN_RL_TIER1_ONE_SHOT", "0") == "1"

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
        self.fast_lane_reserve = max(1, self.tier1_max // 4) if self.tier1_max >= 2 else 0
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

        self._t1_idle: asyncio.Queue[RLSubprocessWorker] = asyncio.Queue()
        self._t1_all: set[RLSubprocessWorker] = set()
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

    def _new_worker(self, role: str) -> RLSubprocessWorker:
        if role == "tier1":
            assert self.tier1_bin is not None
            return RLSubprocessWorker(
                role="tier1",
                bin_path=self.tier1_bin,
                base_imports=self.base_imports,
                env=self.worker_env,
                cwd=str(self.project_dir) if self.project_dir.is_dir() else None,
                use_leak_env=True,
                use_result_fd=True,
                use_bwrap=self.use_bwrap,
                project_dir=str(self.project_dir),
            )
        if role == "tier2":
            assert self.tier2_bin is not None
            return RLSubprocessWorker(
                role="tier2",
                bin_path=self.tier2_bin,
                base_imports=self.base_imports,
                env=self.worker_env,
                cwd=str(self.project_dir) if self.project_dir.is_dir() else None,
                use_leak_env=False,
                use_result_fd=False,
                use_bwrap=False,
            )
        assert self.register_bin is not None
        return RLSubprocessWorker(
            role="register",
            bin_path=self.register_bin,
            base_imports=self.base_imports,
            env=self.worker_env,
            cwd=str(self.project_dir) if self.project_dir.is_dir() else None,
            use_leak_env=True,
            use_result_fd=False,
            use_bwrap=False,
        )

    async def start(self) -> None:
        if self._started or not self.enabled:
            return
        self._started = True
        self._closing = False
        init_t1 = min(self.tier1_max, int(os.environ.get("LEAN_RL_PREWARM_TIER1", "2")))
        init_t2 = min(self.tier2_max, int(os.environ.get("LEAN_RL_PREWARM_TIER2", "2")))

        async def _boot_t1() -> None:
            w = self._new_worker("tier1")
            await w.start(startup_timeout=self.startup_timeout)
            self._t1_all.add(w)
            await self._t1_idle.put(w)

        async def _boot_t2() -> None:
            w = self._new_worker("tier2")
            await w.start(startup_timeout=self.startup_timeout)
            self._t2_all.add(w)
            await self._t2_idle.put(w)

        async def _boot_reg() -> None:
            async with self._reg_lock:
                if self._reg_worker is None or not self._reg_worker.is_alive:
                    w = self._new_worker("register")
                    await w.start(startup_timeout=self.startup_timeout)
                    self._reg_worker = w

        coros = [_boot_reg()] + [_boot_t1() for _ in range(init_t1)] + [_boot_t2() for _ in range(init_t2)]
        results = await asyncio.gather(*coros, return_exceptions=True)
        for res in results:
            if isinstance(res, Exception):
                logger.warning("RL checker warmup warning: {}", res)

    async def close(self) -> None:
        self._closing = True
        for t in list(self._bg_tasks):
            t.cancel()
        self._bg_tasks.clear()
        workers: list[RLSubprocessWorker] = list(self._t1_all) + list(self._t2_all)
        if self._reg_worker is not None:
            workers.append(self._reg_worker)
            self._reg_worker = None
        self._t1_all.clear()
        self._t2_all.clear()
        await asyncio.gather(*(w.close() for w in workers), return_exceptions=True)

    async def _ensure_register_worker(self) -> RLSubprocessWorker:
        if self._reg_worker is not None and self._reg_worker.is_alive:
            return self._reg_worker
        if self._reg_worker is not None:
            await self._reg_worker.close()
        w = self._new_worker("register")
        await w.start(startup_timeout=self.startup_timeout)
        self._reg_worker = w
        return w

    async def _acquire_tier1(self, timeout: float) -> RLSubprocessWorker:
        while not self._t1_idle.empty():
            w = self._t1_idle.get_nowait()
            if w.is_alive:
                return w
            self._t1_all.discard(w)
            await w.close()

        spawn_w: RLSubprocessWorker | None = None
        async with self._t1_spawn_lock:
            if len(self._t1_all) < self.tier1_max:
                spawn_w = self._new_worker("tier1")
                self._t1_all.add(spawn_w)

        if spawn_w is not None:
            try:
                await spawn_w.start(startup_timeout=min(self.startup_timeout, max(timeout, 15.0)))
                return spawn_w
            except Exception:
                self._t1_all.discard(spawn_w)
                await spawn_w.close()
                raise

        while True:
            w = await asyncio.wait_for(self._t1_idle.get(), timeout=timeout)
            if w.is_alive:
                return w
            self._t1_all.discard(w)
            await w.close()

    async def _retire_tier1(self, w: RLSubprocessWorker) -> None:
        self._t1_all.discard(w)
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
                    await self._t1_idle.put(nw)
            except Exception as exc:
                self._t1_all.discard(nw)
                await nw.close()
                logger.warning("Tier-1 replenish failed: {}", exc)

        self._spawn_bg(_replenish())

    async def _release_tier1(self, w: RLSubprocessWorker, *, tainted: bool = False) -> None:
        if tainted or self.tier1_one_shot or not w.is_alive or w.protocol_violation or self._closing:
            await self._retire_tier1(w)
        else:
            await self._t1_idle.put(w)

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
            except Exception:
                self._t2_all.discard(spawn_w)
                await spawn_w.close()
                raise

        while True:
            w = await asyncio.wait_for(self._t2_idle.get(), timeout=timeout)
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
                    await self._t2_idle.put(nw)
            except Exception as exc:
                self._t2_all.discard(nw)
                await nw.close()
                logger.warning("Tier-2 replenish failed: {}", exc)

        self._spawn_bg(_replenish())

    async def _sync_target_on_tier2(
        self, w: RLSubprocessWorker, prob: RegisteredProblem, timeout: float
    ) -> None:
        if w.synced_targets.get(prob.problem_id) == prob.spec_digest:
            return
        resp = await w.request(
            {"op": "register_target", "spec": prob.spec_json},
            timeout=timeout,
        )
        if not resp.get("ok"):
            reasons = resp.get("reasons") or [resp.get("error") or "register_target_failed"]
            raise RLWorkerError(f"Tier-2 register_target rejected: {reasons}")
        w.synced_targets[prob.problem_id] = prob.spec_digest

    def _validate_candidate_imports(
        self, imports: tuple[str, ...], prob: RegisteredProblem
    ) -> str | None:
        allowed = set(prob.base_imports) | {"Init"}
        if "Mathlib" in allowed:
            allowed |= self.mathlib_closure_modules
        for imp in imports:
            if imp not in allowed:
                return f"unauthorized_import:{imp}"
        return None

    async def register_problem(self, req: RLRegisterRequest) -> RegisteredProblem:
        if not self.enabled:
            raise RuntimeError("RL checker binaries are not built/available")
        if not req.overwrite and self.registry.get(req.problem_id) is not None:
            raise ValueError(f"Problem already registered: {req.problem_id}")

        base_imports = tuple(req.base_imports) if req.base_imports else self.base_imports
        allowed_axioms = list(
            req.allowed_axioms if req.allowed_axioms is not None else DEFAULT_ALLOWED_AXIOMS
        )

        if req.spec is not None:
            spec_json = dict(req.spec)
            spec_json["problem_id"] = req.problem_id
            spec_digest = compute_spec_digest(base_imports=base_imports, spec_json=spec_json)
            spec_json["spec_digest"] = spec_digest
            targets_meta = [
                {
                    "name": str(t.get("name", "")),
                    "kind": str(t.get("kind", "thm")),
                    "level_params": [],
                    "allow_negation": bool(t.get("allow_negation", False)),
                }
                for t in (spec_json.get("targets") or [])
            ]
            locked_meta = [str(ld.get("name", "")) for ld in (spec_json.get("locked_defs") or [])]
        else:
            assert req.challenge_code is not None
            parsed = parse_lean_snippet(req.challenge_code)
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
                "options": dict(req.options or {}),
            }
            if req.locked_defs is not None:
                compile_req["locked_defs"] = list(req.locked_defs)

            async with self._reg_lock:
                reg_w = await self._ensure_register_worker()
                try:
                    resp = await reg_w.request(compile_req, timeout=60.0)
                except Exception:
                    await reg_w.close()
                    self._reg_worker = None
                    raise

            if not resp.get("ok"):
                raise ValueError(str(resp.get("error") or "compile_target_failed"))
            spec_json = dict(resp["spec"])
            spec_digest = compute_spec_digest(base_imports=base_imports, spec_json=spec_json)
            spec_json["spec_digest"] = spec_digest
            targets_meta = list(resp.get("targets") or [])
            locked_meta = [str(x) for x in (resp.get("locked_defs") or [])]
            allowed_axioms = [str(x) for x in (resp.get("allowed_axioms") or allowed_axioms)]

        prob = RegisteredProblem(
            problem_id=req.problem_id,
            spec_digest=spec_digest,
            base_imports=base_imports,
            targets=tuple(targets_meta),
            locked_defs=tuple(locked_meta),
            allowed_axioms=tuple(allowed_axioms),
            allow_opaque=req.allow_opaque,
            spec_json=spec_json,
            options=dict(req.options or {}),
        )

        # Validate spec immediately against a live Tier-2 worker (fail-closed registration!)
        t2_w = await self._acquire_tier2(timeout=30.0)
        try:
            await self._sync_target_on_tier2(t2_w, prob, timeout=30.0)
        except RLWorkerError as exc:
            await self._t2_idle.put(t2_w)
            raise ValueError(str(exc)) from exc
        except Exception:
            await self._retire_tier2(t2_w)
            raise
        else:
            await self._t2_idle.put(t2_w)

        self.registry.put(prob, overwrite=req.overwrite)
        self.metrics.register_total += 1
        return prob

    async def _run_tier2_with_retry(
        self,
        *,
        prob: RegisteredProblem,
        export_obj: dict[str, Any] | None = None,
        raw_export_bytes: bytes | None = None,
        timeout: float,
        max_heartbeats: int,
        max_rec_depth: int,
    ) -> tuple[RLOutcome, list[str], list[str], float]:
        self.metrics.tier2_checks_total += 1
        attempts = 0
        while True:
            attempts += 1
            t2_start = time.perf_counter()
            w: RLSubprocessWorker | None = None
            try:
                w = await self._acquire_tier2(timeout=timeout)
                await self._sync_target_on_tier2(w, prob, timeout=min(timeout, 15.0))
                if raw_export_bytes is not None:
                    resp = await w.request_raw_export_check(
                        problem_id=prob.problem_id,
                        spec_digest=prob.spec_digest,
                        raw_export_bytes=raw_export_bytes,
                        timeout=timeout,
                        max_heartbeats=max_heartbeats,
                        max_rec_depth=max_rec_depth,
                    )
                else:
                    resp = await w.request(
                        {
                            "op": "check_delta",
                            "problem_id": prob.problem_id,
                            "spec_digest": prob.spec_digest,
                            "max_heartbeats": max_heartbeats,
                            "max_rec_depth": max_rec_depth,
                            "export": export_obj,
                        },
                        timeout=timeout,
                    )
                t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                await self._t2_idle.put(w)
                w = None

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
                    await self._retire_tier2(w)
                return "resource_limit", ["tier2_timeout"], [], t2_ms
            except RLProtocolError as exc:
                self.metrics.protocol_violations_total += 1
                t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                if w is not None:
                    await self._retire_tier2(w)
                return "invalid_export", [str(exc)], [], t2_ms
            except asyncio.CancelledError:
                if w is not None:
                    await self._retire_tier2(w)
                raise
            except Exception as exc:
                t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                if w is not None:
                    await self._retire_tier2(w)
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

        # Direct crafted AST export check path (red-team & external exporter verification)
        if cand.raw_export is not None:
            if isinstance(cand.raw_export, str):
                raw_bytes = cand.raw_export.encode("utf-8")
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
            status, reasons, axioms, t2_ms = await self._run_tier2_with_retry(
                prob=prob,
                raw_export_bytes=raw_bytes,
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
        imp_err = self._validate_candidate_imports(parsed.imports, prob)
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

        merged_opts: dict[str, Any] = dict(prob.options)
        for k, v in (cand.options or {}).items():
            if k not in _FORBIDDEN_CANDIDATE_OPTION_KEYS:
                merged_opts[k] = v

        tainted = _is_tainted_candidate(cand.code)
        heavy = _is_heavy_candidate(cand.code)
        t1_start = time.perf_counter()
        w1: RLSubprocessWorker | None = None
        acquired_heavy = False

        try:
            if heavy:
                await asyncio.wait_for(self._t1_heavy_sem.acquire(), timeout=req.timeout)
                acquired_heavy = True
            rem_timeout = max(0.1, req.timeout - (time.perf_counter() - t1_start))
            w1 = await self._acquire_tier1(timeout=rem_timeout)
            rem_timeout = max(0.1, req.timeout - (time.perf_counter() - t1_start))
            t1_resp = await w1.request(
                {
                    "op": "elab_export",
                    "code": parsed.line_aligned_body,
                    "target_names": prob.target_names,
                    "options": merged_opts,
                    "max_heartbeats": req.max_heartbeats,
                },
                timeout=rem_timeout,
                max_rss_kb=self.tier1_max_rss_kb,
            )
            t1_ms = (time.perf_counter() - t1_start) * 1000.0
            await self._release_tier1(w1, tainted=tainted)
            w1 = None
        except asyncio.TimeoutError:
            t1_ms = (time.perf_counter() - t1_start) * 1000.0
            if w1 is not None:
                await self._retire_tier1(w1)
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
                await self._retire_tier1(w1)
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
                await self._retire_tier1(w1)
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
                await self._retire_tier1(w1)
            self.metrics.record_outcome("cancelled")
            raise
        except Exception as exc:
            t1_ms = (time.perf_counter() - t1_start) * 1000.0
            if w1 is not None:
                await self._retire_tier1(w1)
            err_s = str(exc)
            # Candidate-induced process crash / OOM kill (e.g. SIGKILL=-9 or IO.Process.exit)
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

        n = len(req.candidates)
        # Schedule clean fast-lane proofs before heavy/bomb candidates
        order = sorted(
            range(n),
            key=lambda i: (
                1 if (req.candidates[i].code and _is_heavy_candidate(req.candidates[i].code or "")) else 0,
                i,
            ),
        )
        tasks: list[asyncio.Task[RLCheckItemResult] | None] = [None] * n
        for idx in order:
            tasks[idx] = asyncio.create_task(self.check_candidate(prob, req.candidates[idx], req))

        raw = await asyncio.gather(*(t for t in tasks if t is not None), return_exceptions=True)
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

    def delete_problem(self, problem_id: str) -> bool:
        deleted = self.registry.delete(problem_id)
        if deleted:
            for w in list(self._t2_all):
                w.synced_targets.pop(problem_id, None)
        return deleted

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
            "tier2_retries_total": self.metrics.tier2_retries_total,
            "protocol_violations_total": self.metrics.protocol_violations_total,
            "outcomes": dict(self.metrics.outcomes),
        }
