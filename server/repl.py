"""Lean REPL subprocess wrapper with process-group containment, CPU affinity, and `rid` verification."""

from __future__ import annotations

import asyncio
from asyncio.subprocess import Process
from collections import deque
from datetime import datetime
import os
from pathlib import Path
import shutil
import signal
import sys
from typing import Any, Callable
from uuid import UUID, uuid4

from kimina_client import CommandResponse, Diagnostics, Error, Infotree, Snippet
from loguru import logger

from .db import db
from .errors import LeanError, ReplError
from .fast_json import dumps_newline_frame, loads_bytes
from .models import ReplStatus
from .prisma_client import prisma
from .settings import settings

DEFAULT_STREAM_LIMIT = 16 * 1024 * 1024
DEFAULT_ANON_RSS_MAX_MB = 2048
_CLK_TCK = os.sysconf("SC_CLK_TCK") if hasattr(os, "sysconf") else 100
_PAGE_SIZE = os.sysconf("SC_PAGE_SIZE") if hasattr(os, "sysconf") else 4096
_TASKSET_BIN = (
    shutil.which("taskset")
    if os.name == "posix" and hasattr(os, "sched_setaffinity")
    else None
)


_ALLOWED_FALLBACK_ENV_KEYS = (
    "PATH",
    "HOME",
    "USER",
    "LANG",
    "LC_ALL",
    "TMPDIR",
    "ELAN_HOME",
    "LEAN_PATH",
    "LEAN_SRC_PATH",
    "LEAN_SYSROOT",
    "LEAN_GITHASH",
    "LEAN_NUM_THREADS",
    "LEAN_IMPORT_WORKERS",
    "LD_LIBRARY_PATH",
    "DYLD_LIBRARY_PATH",
)


def _sanitize_fallback_worker_env() -> dict[str, str]:
    """Allowlist worker env so supervisor secrets (e.g. LEAN_SERVER_API_KEY) never leak into REPLs."""
    out: dict[str, str] = {}
    for k in _ALLOWED_FALLBACK_ENV_KEYS:
        v = os.environ.get(k)
        if v is not None:
            out[k] = v
    for k, v in os.environ.items():
        if k.startswith("MIMALLOC_"):
            out[k] = v
    out.setdefault("LEAN_NUM_THREADS", "1")
    return out


def _pin_all_tids_mask(pid: int, cpus: set[int]) -> None:
    if not cpus or not hasattr(os, "sched_setaffinity"):
        return
    task_dir = Path(f"/proc/{pid}/task")
    if task_dir.is_dir():
        for entry in task_dir.iterdir():
            if entry.name.isdigit():
                try:
                    os.sched_setaffinity(int(entry.name), cpus)
                except OSError:
                    pass
    else:
        try:
            os.sched_setaffinity(pid, cpus)
        except OSError:
            pass


def _pin_all_tids(pid: int, cpu_core: int) -> None:
    _pin_all_tids_mask(pid, {cpu_core})


def _try_set_oom_score_adj(pid: int, score: int = 500) -> None:
    try:
        with open(f"/proc/{pid}/oom_score_adj", "wb") as f:
            f.write(f"{score}\n".encode("ascii"))
    except OSError:
        pass


def _sample_proc_cpu_rss(pid: int) -> tuple[float, int]:
    cpu_s = 0.0
    rss_b = 0
    try:
        with open(f"/proc/{pid}/stat", "rb") as f:
            raw = f.read()
        rparen = raw.rfind(b")")
        if rparen != -1:
            fields = raw[rparen + 2 :].split()
            if len(fields) > 12:
                ticks = int(fields[11]) + int(fields[12])
                cpu_s = ticks / _CLK_TCK
    except OSError:
        pass
    try:
        with open(f"/proc/{pid}/statm", "rb") as f:
            parts = f.read().split()
        if len(parts) > 1:
            rss_b = int(parts[1]) * _PAGE_SIZE
    except OSError:
        pass
    return cpu_s, rss_b


def sample_proc_anon_rss_kb(pid: int) -> int:
    """Return private anonymous RSS (`resident - shared`) in KiB in < 15 µs."""
    try:
        with open(f"/proc/{pid}/statm", "rb") as f:
            parts = f.read().split()
        if len(parts) > 2:
            anon_pages = max(0, int(parts[1]) - int(parts[2]))
            return (anon_pages * _PAGE_SIZE) // 1024
    except OSError:
        pass
    return 0


def _resolve_bwrap_builder() -> Callable[..., Any] | None:
    for mod_name in ("server.lean_env", "lean_env", "runtime.lean_env"):
        mod = sys.modules.get(mod_name)
        if mod is not None:
            fn = getattr(mod, "build_bwrap_prefix", None)
            if fn is not None:
                return fn
        try:
            mod = __import__(mod_name, fromlist=["build_bwrap_prefix"])
            fn = getattr(mod, "build_bwrap_prefix", None)
            if fn is not None:
                return fn
        except ImportError:
            continue
    return None


def _resolve_zygote_spawner() -> Callable[..., Any] | None:
    for mod_name in ("server.lean_env", "lean_env", "runtime.lean_env"):
        mod = sys.modules.get(mod_name)
        if mod is not None:
            fn = getattr(mod, "spawn_from_zygote", None)
            if fn is not None:
                return fn
        try:
            mod = __import__(mod_name, fromlist=["spawn_from_zygote"])
            fn = getattr(mod, "spawn_from_zygote", None)
            if fn is not None:
                return fn
        except ImportError:
            continue
    return None


class Repl:
    def __init__(
        self,
        uuid: UUID,
        created_at: datetime,
        header: str = "",
        *,
        max_repl_mem: int,
        max_repl_uses: int,
        launch_spec: Any | None = None,
        tier: str = "fallback",
        core_rank: int | None = None,
        cpu_core: int | None = None,
        anon_rss_max_kb: int = DEFAULT_ANON_RSS_MAX_MB * 1024,
    ) -> None:
        self.uuid = uuid
        self.header = header
        self.tier = tier
        self.core_rank = core_rank
        self.cpu_core = cpu_core
        self.anon_rss_max_kb = anon_rss_max_kb

        self.use_count = 0
        self.user_queries = 0
        self.created_at = created_at
        self.last_check_at = created_at

        self.proc: Process | None = None
        self.pid: int | None = None
        self.pgid: int | None = None
        self.is_zygote_child: bool = False
        self._stdin: Any | None = None
        self._stdout: asyncio.StreamReader | None = None
        self._stderr: asyncio.StreamReader | None = None

        self.max_memory_bytes = max_repl_mem * 1024 * 1024
        self.max_repl_uses = max_repl_uses
        self.launch_spec = launch_spec

        self._loop: asyncio.AbstractEventLoop | None = None
        self._closed: bool = False
        self.retire_requested: bool = False
        self.last_anon_rss_kb: int = 0
        self.busy_since: float = 0.0

        self._stderr_chunks: deque[bytes] = deque(maxlen=32)
        self._stderr_task: asyncio.Task[None] | None = None

        self.protocol: str = (
            getattr(launch_spec, "protocol", "pretty_double_newline")
            if launch_spec is not None
            else "pretty_double_newline"
        )
        caps = (
            getattr(launch_spec, "capabilities", None)
            if launch_spec is not None
            else None
        )
        self.supports_ephemeral: bool = bool(getattr(caps, "ephemeral", False))
        self.supports_leak_env: bool = bool(getattr(caps, "leak_env", False))
        self.supports_rid_echo: bool = bool(
            getattr(caps, "rid_echo", False) or getattr(caps, "rid", False)
        )
        self._rid_salt: str = os.urandom(6).hex()
        self._rid_seq: int = 0
        self.protocol_violation: bool = False
        self.stream_limit: int = int(
            getattr(launch_spec, "stream_limit", DEFAULT_STREAM_LIMIT)
            if launch_spec is not None
            else DEFAULT_STREAM_LIMIT
        )
        topo = getattr(launch_spec, "topology", None) if launch_spec is not None else None
        prof = os.environ.get("LEAN_SERVER_PROFILE", "throughput").strip().lower()
        if prof in ("repro", "reproducible", "physical"):
            raw_pool = tuple(
                getattr(topo, "physical_worker_cpus", ())
                or getattr(topo, "cpu_pool_order", ())
                or ()
            )
        else:
            raw_pool = tuple(getattr(topo, "cpu_pool_order", ()) or ())
        self.worker_cpus: tuple[int, ...] = (
            raw_pool if os.environ.get("LEAN_SERVER_PIN_WORKERS", "1") != "0" else ()
        )
        self._worker_cpus_csv: str = (
            ",".join(str(c) for c in self.worker_cpus) if self.worker_cpus else ""
        )
        self.base_env_id: int = 0
        self.base_initialized: bool = False

    @classmethod
    async def create(
        cls,
        header: str,
        max_repl_uses: int,
        max_repl_mem: int,
        launch_spec: Any | None = None,
        tier: str = "fallback",
        core_rank: int | None = None,
        cpu_core: int | None = None,
        anon_rss_max_kb: int = DEFAULT_ANON_RSS_MAX_MB * 1024,
    ) -> "Repl":
        if db.connected:
            record = await prisma.repl.create(
                data={
                    "header": header,
                    "max_repl_uses": max_repl_uses,
                    "max_repl_mem": max_repl_mem,
                }
            )
            return cls(
                uuid=UUID(record.uuid),
                created_at=record.created_at,
                header=record.header,
                max_repl_uses=record.max_repl_uses,
                max_repl_mem=record.max_repl_mem,
                launch_spec=launch_spec,
                tier=tier,
                core_rank=core_rank,
                cpu_core=cpu_core,
                anon_rss_max_kb=anon_rss_max_kb,
            )
        return cls(
            uuid=uuid4(),
            created_at=datetime.now(),
            header=header,
            max_repl_uses=max_repl_uses,
            max_repl_mem=max_repl_mem,
            launch_spec=launch_spec,
            tier=tier,
            core_rank=core_rank,
            cpu_core=cpu_core,
            anon_rss_max_kb=anon_rss_max_kb,
        )

    def rebind_cpu(self, core_rank: int | None, cpu_core: int | None) -> None:
        self.core_rank = core_rank
        self.cpu_core = cpu_core
        if cpu_core is not None and self.pid is not None:
            _pin_all_tids(self.pid, cpu_core)

    @property
    def exhausted(self) -> bool:
        if self.retire_requested:
            return True
        if self.max_repl_uses < 0:
            return False
        return self.user_queries >= self.max_repl_uses

    @property
    def is_running(self) -> bool:
        if self._closed:
            return False
        if self.proc is not None:
            return self.proc.returncode is None
        if self.is_zygote_child and self.pid is not None:
            if self._stdout is not None and self._stdout.at_eof():
                return False
            try:
                os.kill(self.pid, 0)
                return True
            except ProcessLookupError:
                return False
            except PermissionError:
                return True
        return False

    async def start_from_zygote(
        self,
        zygote_socket: str,
        spawner_override: Callable[..., Any] | None = None,
    ) -> None:
        """Fork an already-warmed `import Mathlib` (`env: 0`) worker in ~10 ms via Zygote."""
        self._loop = asyncio.get_running_loop()
        self._closed = False
        self._stderr_chunks.clear()

        spawner = spawner_override or _resolve_zygote_spawner()
        if spawner is None:
            raise ReplError("Zygote spawner function not available")

        pid, pgid, stdout_r, stdin_w, stderr_r = await spawner(
            zygote_socket,
            cpu_core=self.cpu_core,
            oom_score_adj=500,
            stream_limit=self.stream_limit,
        )
        self.is_zygote_child = True
        self.proc = None
        self.pid = pid
        self.pgid = pgid
        self._stdout = stdout_r
        self._stdin = stdin_w
        self._stderr = stderr_r
        self.base_env_id = 0
        self.base_initialized = True
        self.use_count = 1
        if self.cpu_core is not None:
            _pin_all_tids(pid, self.cpu_core)
        elif self.worker_cpus:
            _pin_all_tids_mask(pid, set(self.worker_cpus))
        self._stderr_task = self._loop.create_task(self._drain_stderr())

    async def start(self) -> None:
        self._loop = asyncio.get_running_loop()
        self._closed = False
        self._stderr_chunks.clear()

        if self.launch_spec is not None:
            cmd = [self.launch_spec.repl_bin, *self.launch_spec.args]
            if (
                self.tier in ("mathlib", "standby")
                and self.supports_leak_env
                and "--leak-env" not in cmd
                and os.environ.get("LEAN_SERVER_LEAK_ENV", "1") != "0"
            ):
                cmd.append("--leak-env")
            cwd = self.launch_spec.project_dir
            child_env = self.launch_spec.env
        elif os.environ.get("LEAN_SERVER_DIRECT_REPL") == "1" or (
            not (settings.project_dir / "lakefile.lean").exists()
            and not (settings.project_dir / "lakefile.toml").exists()
        ):
            cmd = [str(settings.repl_path)]
            cwd = str(settings.project_dir) if settings.project_dir.exists() else None
            child_env = _sanitize_fallback_worker_env()
        else:
            cmd = ["lake", "env", str(settings.repl_path)]
            cwd = str(settings.project_dir)
            child_env = _sanitize_fallback_worker_env()

        if (
            self.launch_spec is not None
            and os.environ.get("LEAN_SERVER_USE_BWRAP", "0") == "1"
        ):
            bwrap_fn = _resolve_bwrap_builder()
            if bwrap_fn is not None:
                bwrap_prefix = bwrap_fn(
                    project_dir=self.launch_spec.project_dir,
                    repl_bin=self.launch_spec.repl_bin,
                    lean_sysroot=getattr(self.launch_spec, "lean_sysroot", ""),
                    lean_path=child_env.get("LEAN_PATH", ""),
                    ld_library_path=child_env.get("LD_LIBRARY_PATH", ""),
                    unshare_pid=False,
                )
                if bwrap_prefix:
                    cmd = [*bwrap_prefix, *cmd]

        if _TASKSET_BIN is not None:
            if self.cpu_core is not None:
                cmd = [_TASKSET_BIN, "-c", str(self.cpu_core), *cmd]
            elif self._worker_cpus_csv:
                # Override inherited supervisor CPU affinity on unranked workers.
                cmd = [_TASKSET_BIN, "-c", self._worker_cpus_csv, *cmd]

        self.proc = await asyncio.create_subprocess_exec(
            *cmd,
            cwd=cwd,
            env=child_env,
            stdin=asyncio.subprocess.PIPE,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE,
            start_new_session=True,
            limit=self.stream_limit,
        )
        self.is_zygote_child = False
        self.pid = self.proc.pid
        self.pgid = self.proc.pid
        self._stdin = self.proc.stdin
        self._stdout = self.proc.stdout
        self._stderr = self.proc.stderr

        _try_set_oom_score_adj(self.proc.pid, 500)
        if self.cpu_core is not None:
            _pin_all_tids(self.proc.pid, self.cpu_core)
        elif self.worker_cpus:
            _pin_all_tids_mask(self.proc.pid, set(self.worker_cpus))
        self._stderr_task = self._loop.create_task(self._drain_stderr())

    async def _drain_stderr(self) -> None:
        stderr = self._stderr
        if stderr is None:
            return
        try:
            while True:
                chunk = await stderr.read(4096)
                if not chunk:
                    break
                self._stderr_chunks.append(chunk)
        except asyncio.CancelledError:
            pass
        except Exception:
            pass

    def get_recent_stderr(self) -> str:
        if not self._stderr_chunks:
            return ""
        return b"".join(self._stderr_chunks).decode("utf-8", errors="replace").strip()[-4096:]

    async def send_raw_dict(
        self,
        snippet_id: str,
        code: str,
        timeout: float,
        *,
        is_header: bool = False,
        infotree: Infotree | str | None = None,
        debug: bool = False,
        force_no_env: bool = False,
    ) -> tuple[CommandResponse | Error, float, Diagnostics | None]:
        return await asyncio.wait_for(
            self._send_core(
                snippet_id=snippet_id,
                code=code,
                is_header=is_header,
                infotree=infotree,
                debug=debug,
                force_no_env=force_no_env,
            ),
            timeout=timeout,
        )

    async def _send_core(
        self,
        *,
        snippet_id: str,
        code: str,
        is_header: bool,
        infotree: Infotree | str | None,
        debug: bool,
        force_no_env: bool,
    ) -> tuple[CommandResponse | Error, float, Diagnostics | None]:
        if not self.is_running or self._stdin is None or self._stdout is None or self.pid is None:
            raise ReplError("REPL process not started or shut down")

        stdin = self._stdin
        stdout = self._stdout
        loop = self._loop or asyncio.get_running_loop()
        pid = self.pid

        cpu_before = 0.0
        if debug:
            cpu_before, _ = _sample_proc_cpu_rss(pid)

        input_cmd: dict[str, Any] = {"cmd": code}
        if not force_no_env and not is_header:
            if not self.base_initialized:
                raise ReplError("Attempted user query on uninitialized base environment")
            input_cmd["env"] = self.base_env_id
            if self.supports_ephemeral:
                input_cmd["ephemeral"] = True
            else:
                input_cmd["gc"] = True

        if infotree:
            input_cmd["infotree"] = (
                infotree.value if isinstance(infotree, Infotree) else str(infotree)
            )

        expected_rid: str | None = None
        if self.supports_rid_echo:
            self._rid_seq += 1
            expected_rid = f"{self._rid_salt}-{self._rid_seq}"
            input_cmd["rid"] = expected_rid

        payload = dumps_newline_frame(input_cmd, double_newline=True)
        start = loop.time()

        try:
            stdin.write(payload)
            await stdin.drain()
        except BrokenPipeError as exc:
            stderr_tail = self.get_recent_stderr()
            msg = f"Lean process broken pipe{f': {stderr_tail}' if stderr_tail else ''}"
            raise LeanError(msg) from exc
        except Exception as exc:
            raise LeanError(f"Failed to write to REPL stdin: {exc}") from exc

        raw = await self._read_response(stdout)
        elapsed = loop.time() - start

        try:
            resp: CommandResponse | Error = loads_bytes(raw)
        except Exception as exc:
            self.protocol_violation = True
            self.retire_requested = True
            logger.error("[{}] JSON decode error on frame ({} bytes)", self.uuid.hex[:8], len(raw))
            raise ReplError("JSON decode error") from exc

        if expected_rid is not None:
            got_rid = resp.get("rid") if isinstance(resp, dict) else None
            if got_rid != expected_rid:
                self.protocol_violation = True
                self.retire_requested = True
                logger.error(
                    "[{}] REPL frame protocol violation: expected rid={}, got={}",
                    self.uuid.hex[:8],
                    expected_rid,
                    got_rid,
                )
                raise ReplError(
                    "REPL frame protocol violation: rid mismatch (forged or desynced stdout frame)"
                )
            resp.pop("rid", None)

        if is_header and isinstance(resp, dict) and isinstance(resp.get("env"), int):
            self.base_env_id = resp["env"]
            self.base_initialized = True

        self.use_count += 1
        if not is_header:
            self.user_queries += 1
            # Sample private anonymous RSS (`RssAnon`) periodically or after heavy proofs (>200ms)
            if (self.user_queries & 7) == 0 or elapsed > 0.20 or self.last_anon_rss_kb == 0:
                anon_kb = sample_proc_anon_rss_kb(pid)
                if anon_kb > 0:
                    self.last_anon_rss_kb = anon_kb
                    if self.anon_rss_max_kb > 0 and anon_kb > self.anon_rss_max_kb:
                        self.retire_requested = True

        elapsed_time = round(elapsed, 6)
        diagnostics: Diagnostics | None = None
        if debug:
            cpu_after, rss_after = _sample_proc_cpu_rss(pid)
            cpu_delta = max(0.0, cpu_after - cpu_before)
            cpu_pct = (cpu_delta / elapsed * 100.0) if elapsed > 1e-6 else 0.0
            diagnostics = {
                "repl_uuid": str(self.uuid),
                "cpu_max": round(max(0.0, cpu_pct), 2),
                "cpu_ms": round(cpu_delta * 1000.0, 3),
                "memory_max": rss_after,
            }
            if isinstance(resp, dict) and isinstance(resp.get("heartbeats"), int):
                diagnostics["heartbeats"] = resp["heartbeats"]  # type: ignore[typeddict-unknown-key]

        return resp, elapsed_time, diagnostics

    async def _read_response(self, stdout: asyncio.StreamReader) -> bytes:
        try:
            if self.protocol == "ndjson":
                while True:
                    line = await stdout.readline()
                    if not line:
                        stderr_tail = self.get_recent_stderr()
                        rc = self.proc.returncode if self.proc else None
                        raise LeanError(
                            f"Lean REPL EOF (rc={rc}){f': {stderr_tail}' if stderr_tail else ''}"
                        )
                    stripped = line.strip()
                    if stripped:
                        return stripped
            else:
                while True:
                    chunk = await stdout.readuntil(b"\n\n")
                    stripped = chunk.strip()
                    if stripped:
                        return stripped
        except asyncio.IncompleteReadError as exc:
            stripped = exc.partial.strip()
            if stripped.startswith(b"{") and stripped.endswith(b"}"):
                return stripped
            stderr_tail = self.get_recent_stderr()
            rc = self.proc.returncode if self.proc else None
            raise LeanError(
                f"Lean REPL terminated mid-response (rc={rc}){f': {stderr_tail}' if stderr_tail else ''}"
            ) from exc
        except asyncio.LimitOverrunError as exc:
            raise LeanError(
                f"Lean REPL output exceeded StreamReader limit ({self.stream_limit} bytes)"
            ) from exc
        except LeanError:
            raise
        except Exception as exc:
            raise LeanError(f"Failed to read from REPL stdout: {exc}") from exc

    async def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        self.last_check_at = datetime.now()

        if self._stderr_task is not None:
            self._stderr_task.cancel()
            self._stderr_task = None

        if self._stdin is not None:
            try:
                self._stdin.close()
            except Exception:
                pass

        target_pgid = self.pgid or self.pid
        if target_pgid is not None:
            try:
                os.killpg(target_pgid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError, OSError):
                if self.pid is not None:
                    try:
                        os.kill(self.pid, signal.SIGKILL)
                    except (ProcessLookupError, OSError):
                        pass

        if self.proc is not None:
            try:
                await self.proc.wait()
            except Exception:
                pass
        elif self.is_zygote_child:
            # Close parent-side read pipe transports cleanly so FDs return immediately
            for reader in (self._stdout, self._stderr):
                transport = getattr(reader, "_transport", None) if reader is not None else None
                if transport is not None:
                    try:
                        transport.close()
                    except Exception:
                        pass

        if db.connected:
            try:
                await prisma.repl.update(
                    where={"uuid": str(self.uuid)},
                    data={"status": ReplStatus.STOPPED},  # type: ignore
                )
            except Exception:
                pass


async def close_verbose(repl: Repl) -> None:
    await repl.close()
