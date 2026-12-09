"""Lean REPL subprocess wrapper with process-group containment, FD-3 cooperative cancel, and `rid` checks."""

from __future__ import annotations

import asyncio
from asyncio.subprocess import Process
from collections import deque
from datetime import datetime
import fcntl
import os
from pathlib import Path
import re
import shutil
import signal
import sys
from typing import Any, Callable
from uuid import UUID, uuid4

from kimina_client import CommandResponse, Diagnostics, Error, Infotree
from loguru import logger

from .db import db
from .errors import LeanError, ReplError, StaleWorkerFrameError
from .fast_json import dumps_bytes, dumps_newline_frame, loads_bytes
from .models import ReplStatus
from .prisma_client import prisma
from .settings import settings

DEFAULT_STREAM_LIMIT = 16 * 1024 * 1024
DEFAULT_ANON_RSS_MAX_MB = 2048
DEFAULT_FAILURE_GOALS_MAX_BYTES = 65536
_F_SETPIPE_SZ = 1031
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
    "LD_LIBRARY_PATH",
    "DYLD_LIBRARY_PATH",
    "LEAN_NUM_THREADS",
    "LEAN_IMPORT_WORKERS",
)

_SOFT_CANCEL_UNSAFE_RE = re.compile(
    r"(?:#eval\b|\brun_elab\b|\brun_cmd\b|\bIO\.Process\b|\bIO\.FS\b|\bunsafe\b|\bextern\b|\binitialize\b|\bbuiltin_initialize\b)"
)


def _is_soft_safe_code(code: str) -> bool:
    return _SOFT_CANCEL_UNSAFE_RE.search(code) is None


def _sanitize_fallback_worker_env() -> dict[str, str]:
    out: dict[str, str] = {}
    for k, v in os.environ.items():
        if k in _ALLOWED_FALLBACK_ENV_KEYS or k.startswith("MIMALLOC_"):
            out[k] = v
    out.setdefault("LEAN_NUM_THREADS", "1")
    return out


def _strip_dynlib_args(args: list[str]) -> list[str]:
    out: list[str] = []
    skip_next = False
    for arg in args:
        if skip_next:
            skip_next = False
            continue
        if arg == "--load-dynlib":
            skip_next = True
            continue
        if arg.startswith("--load-dynlib="):
            continue
        out.append(arg)
    return out


def _try_set_oom_score_adj(pid: int, score: int = 500) -> None:
    if sys.platform != "linux":
        return
    try:
        with open(f"/proc/{pid}/oom_score_adj", "wb") as f:
            f.write(f"{score}\n".encode("ascii"))
    except OSError:
        pass


def _try_enlarge_pipe_buffer(transport: Any, target_bytes: int = 262144) -> None:
    if sys.platform != "linux" or transport is None:
        return
    pipe_obj = transport.get_extra_info("pipe") if hasattr(transport, "get_extra_info") else None
    fd = pipe_obj.fileno() if hasattr(pipe_obj, "fileno") else None
    if not isinstance(fd, int):
        return
    for size in (target_bytes, 131072):
        try:
            fcntl.fcntl(fd, _F_SETPIPE_SZ, size)
            return
        except OSError:
            continue


def _pin_all_tids(pid: int, cpu_core: int) -> None:
    if not hasattr(os, "sched_setaffinity"):
        return
    mask = {cpu_core}
    task_dir = Path(f"/proc/{pid}/task")
    if task_dir.is_dir():
        try:
            for entry in task_dir.iterdir():
                if entry.name.isdigit():
                    try:
                        os.sched_setaffinity(int(entry.name), mask)
                    except OSError:
                        pass
            return
        except OSError:
            pass
    try:
        os.sched_setaffinity(pid, mask)
    except OSError:
        pass


def _pin_all_tids_mask(pid: int, cpus: set[int]) -> None:
    if not cpus or not hasattr(os, "sched_setaffinity"):
        return
    task_dir = Path(f"/proc/{pid}/task")
    if task_dir.is_dir():
        try:
            for entry in task_dir.iterdir():
                if entry.name.isdigit():
                    try:
                        os.sched_setaffinity(int(entry.name), cpus)
                    except OSError:
                        pass
            return
        except OSError:
            pass
    try:
        os.sched_setaffinity(pid, cpus)
    except OSError:
        pass


def _sample_proc_ticks_and_rss(pid: int) -> tuple[int, int]:
    ticks = 0
    rss_bytes = 0
    if sys.platform != "linux":
        return ticks, rss_bytes
    try:
        with open(f"/proc/{pid}/stat", "rb") as f:
            raw = f.read()
        rparen = raw.rfind(b")")
        if rparen != -1:
            fields = raw[rparen + 2 :].split()
            ticks = int(fields[11]) + int(fields[12])
            rss_bytes = int(fields[21]) * _PAGE_SIZE
    except (OSError, IndexError, ValueError):
        pass
    return ticks, rss_bytes


def _sample_proc_cpu_rss(pid: int) -> tuple[float, int]:
    ticks, rss_bytes = _sample_proc_ticks_and_rss(pid)
    return ticks / _CLK_TCK, rss_bytes


async def _verify_linux_proc_quiescent(pid: int | None, window_s: float = 0.04) -> bool:
    if sys.platform != "linux" or pid is None:
        return True
    t0, _ = _sample_proc_ticks_and_rss(pid)
    await asyncio.sleep(window_s)
    t1, _ = _sample_proc_ticks_and_rss(pid)
    if (t1 - t0) > 1:
        return False
    task_dir = Path(f"/proc/{pid}/task")
    if task_dir.is_dir():
        try:
            for entry in task_dir.iterdir():
                if not entry.name.isdigit():
                    continue
                with open(entry / "stat", "rb") as f:
                    raw = f.read()
                rparen = raw.rfind(b")")
                if rparen != -1:
                    state = raw[rparen + 2 : rparen + 3]
                    if state == b"R":
                        return False
        except OSError:
            return False
    return True


def sample_proc_anon_rss_kb(pid: int) -> int:
    if sys.platform != "linux":
        return 0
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


def _utf8_truncate(text: str, max_bytes: int) -> tuple[str, bool]:
    encoded = text.encode("utf-8")
    if len(encoded) <= max_bytes:
        return text, False
    if max_bytes <= 3:
        return "", True
    clipped = encoded[: max_bytes - 3].decode("utf-8", errors="ignore")
    return clipped + "...", True


def project_failure_goals_from_infotree(
    resp: dict[str, Any], max_bytes: int | None = None
) -> list[dict[str, Any]]:
    """Extract tightest-span failing tactic `goalsBefore` nodes matching `extract_failure_goal`."""
    budget = (
        int(os.environ.get("LEAN_SERVER_FAILURE_GOALS_MAX_BYTES", str(DEFAULT_FAILURE_GOALS_MAX_BYTES)))
        if max_bytes is None
        else max_bytes
    )

    error_positions: list[tuple[int, int]] = []
    for msg in resp.get("messages") or []:
        if not isinstance(msg, dict) or msg.get("severity") != "error":
            continue
        pos = msg.get("pos")
        if isinstance(pos, dict) and isinstance(pos.get("line"), int) and isinstance(pos.get("column"), int):
            pt = (int(pos["line"]), int(pos["column"]))
            if pt not in error_positions:
                error_positions.append(pt)
                if len(error_positions) >= 3:
                    break

    if not error_positions:
        return []

    trees = resp.get("infotree")
    if not isinstance(trees, list) or not trees:
        return []

    selected: list[dict[str, Any]] = []
    seen_spans: set[tuple[int, int, int, int]] = set()
    used_bytes = 2

    for err_idx, (err_line, err_col) in enumerate(error_positions):
        best_span: tuple[int, int] | None = None
        best_node: dict[str, Any] | None = None
        best_key: tuple[int, int, int, int] | None = None

        stack: list[Any] = list(reversed(trees))
        while stack:
            entry = stack.pop()
            if not isinstance(entry, dict):
                continue
            node = entry.get("node") if isinstance(entry.get("node"), dict) else entry
            children = entry.get("children")
            if not isinstance(children, list):
                children = entry.get("kids") if isinstance(entry.get("kids"), list) else []

            stx = node.get("stx") if isinstance(node, dict) else None
            rng = stx.get("range") if isinstance(stx, dict) else None
            goals_before = node.get("goalsBefore") if isinstance(node, dict) else None
            if isinstance(rng, dict) and isinstance(goals_before, list):
                start = rng.get("start")
                finish = rng.get("finish") or rng.get("stop") or rng.get("end")
                if (
                    isinstance(start, dict)
                    and isinstance(finish, dict)
                    and isinstance(start.get("line"), int)
                    and isinstance(start.get("column"), int)
                    and isinstance(finish.get("line"), int)
                    and isinstance(finish.get("column"), int)
                ):
                    sl, sc = int(start["line"]), int(start["column"])
                    fl, fc = int(finish["line"]), int(finish["column"])
                    if (sl, sc) <= (err_line, err_col) <= (fl, fc):
                        span = (fl - sl, fc - sc)
                        if best_span is None or span < best_span:
                            best_span = span
                            best_key = (sl, sc, fl, fc)
                            best_node = {
                                "start": {"line": sl, "column": sc},
                                "finish": {"line": fl, "column": fc},
                                "pp": str(stx.get("pp") or ""),
                                "goalsBefore": [str(g) for g in goals_before],
                            }

            for child in reversed(children):
                stack.append(child)

        if best_node is None or best_key is None or best_key in seen_spans:
            continue
        seen_spans.add(best_key)

        full_entry: dict[str, Any] = {
            "node": {
                "stx": {
                    "range": {
                        "start": best_node["start"],
                        "finish": best_node["finish"],
                    },
                    "pp": best_node["pp"],
                },
                "goalsBefore": list(best_node["goalsBefore"]),
                "goalsAfter": [],
            },
            "children": [],
        }
        entry_sz = len(dumps_bytes(full_entry)) + 1
        if used_bytes + entry_sz <= budget:
            selected.append(full_entry)
            used_bytes += entry_sz
            continue

        if err_idx > 0 and selected:
            break

        rem_budget = max(256, budget - used_bytes)
        pp_txt, pp_trunc = _utf8_truncate(best_node["pp"], max(64, rem_budget // 4))
        raw_goals = best_node["goalsBefore"]
        kept_goals = raw_goals[:8]
        list_trunc = len(raw_goals) > len(kept_goals)
        per_goal = max(32, (rem_budget - len(pp_txt.encode("utf-8")) - 220) // max(1, len(kept_goals)))
        while True:
            capped_goals: list[str] = []
            any_g_trunc = False
            for g in kept_goals:
                cg, gt = _utf8_truncate(g, per_goal)
                capped_goals.append(cg)
                any_g_trunc = any_g_trunc or gt
            full_entry["node"]["stx"]["pp"] = pp_txt
            full_entry["node"]["goalsBefore"] = capped_goals
            if pp_trunc or list_trunc or any_g_trunc:
                full_entry["node"]["truncated"] = True
            entry_sz = len(dumps_bytes(full_entry)) + 1
            if used_bytes + entry_sz <= budget:
                break
            if per_goal <= 16:
                if len(kept_goals) > 1:
                    kept_goals = kept_goals[: max(1, len(kept_goals) // 2)]
                    list_trunc = True
                    continue
                break
            per_goal = max(16, int(per_goal * 0.7))

        selected.append(full_entry)
        used_bytes += entry_sz

    return selected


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
        self._cancel_w_fd: int | None = None

        self.max_memory_bytes = max_repl_mem * 1024 * 1024
        self.max_repl_uses = max_repl_uses
        self.launch_spec = launch_spec

        self._loop: asyncio.AbstractEventLoop | None = None
        self._closed: bool = False
        self.retire_requested: bool = False
        self.last_anon_rss_kb: int = 0
        self.busy_since: float = 0.0
        self.idle_since: float = 0.0
        self.consecutive_soft_cancels: int = 0

        self._inflight_read_task: asyncio.Task[tuple[CommandResponse | Error, float]] | None = None
        self._inflight_rid: str | None = None
        self._inflight_ephemeral_user: bool = False
        self._inflight_soft_safe: bool = False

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
        self.supports_failure_goals: bool = bool(getattr(caps, "failure_goals", False))
        self.supports_cancel_fd: bool = bool(
            getattr(caps, "cancel_fd", False)
            and os.environ.get("LEAN_SERVER_COOP_CANCEL", "1") != "0"
        )
        self._rid_salt: str = os.urandom(6).hex()
        self._rid_seq: int = 0
        self._recent_rids: deque[str] = deque(maxlen=8)
        self.protocol_violation: bool = False
        self.stream_limit: int = int(
            getattr(launch_spec, "stream_limit", DEFAULT_STREAM_LIMIT)
            if launch_spec is not None
            else DEFAULT_STREAM_LIMIT
        )
        topo = getattr(launch_spec, "topology", None) if launch_spec is not None else None
        prof = os.environ.get("LEAN_SERVER_PROFILE", "throughput").strip().lower()
        self._is_repro_profile: bool = prof in ("repro", "reproducible", "physical")
        if self._is_repro_profile:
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
            try:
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
            except Exception as exc:
                logger.warning("Database repl record skipped: {}", exc)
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
        if self.is_running and cpu_core is not None and self.pid is not None:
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

    def can_attempt_soft_cancel(self) -> bool:
        task = self._inflight_read_task
        if task is None:
            return False
        already_done = task.done()
        return (
            (self._cancel_w_fd is not None or already_done)
            and self._inflight_ephemeral_user
            and self._inflight_soft_safe
            and self.consecutive_soft_cancels < 2
            and self._inflight_rid is not None
            and self.supports_ephemeral
            and self.base_initialized
            and self.is_running
            and not self.exhausted
            and not self.protocol_violation
        )

    def send_cancel_signal(self) -> bool:
        task = self._inflight_read_task
        if task is not None and task.done():
            return True
        fd = self._cancel_w_fd
        rid = self._inflight_rid
        if fd is None or rid is None:
            return False
        frame = dumps_newline_frame({"op": "cancel", "rid": rid}, double_newline=False)
        try:
            return os.write(fd, frame) == len(frame)
        except OSError:
            return False

    async def await_soft_cancel_drain(self, grace_s: float) -> bool:
        task = self._inflight_read_task
        if task is None:
            return False
        try:
            resp, elapsed = await asyncio.wait_for(task, timeout=grace_s)
        except (asyncio.TimeoutError, asyncio.CancelledError, Exception):
            if not task.done():
                task.cancel()
            self._inflight_read_task = None
            self._inflight_rid = None
            self._inflight_ephemeral_user = False
            self._inflight_soft_safe = False
            return False

        self._inflight_read_task = None
        self._inflight_rid = None
        self._inflight_ephemeral_user = False
        self._inflight_soft_safe = False

        if not isinstance(resp, dict) or not self.is_running or self.protocol_violation:
            return False
        if resp.get("dirty") is True:
            return False
        clean_cancel_frame = resp.get("cancelled") is True or (
            resp.get("env") == self.base_env_id and "message" not in resp
        )
        if not clean_cancel_frame:
            return False
        if self._stdout is not None and bytes(getattr(self._stdout, "_buffer", b"")).strip():
            return False

        if not await _verify_linux_proc_quiescent(self.pid, window_s=min(0.04, grace_s * 0.25)):
            return False

        next_csc = self.consecutive_soft_cancels + 1
        saved_queries = self.user_queries
        try:
            ping_resp, _, _ = await self.send_raw_dict(
                snippet_id="quiesce",
                code="example : True := trivial",
                timeout=min(0.15, max(0.08, grace_s)),
                is_header=False,
                debug=False,
            )
        except Exception:
            return False
        finally:
            self.user_queries = saved_queries
            self.consecutive_soft_cancels = next_csc

        if not isinstance(ping_resp, dict) or "message" in ping_resp:
            return False
        if any(
            isinstance(m, dict) and m.get("severity") == "error"
            for m in (ping_resp.get("messages") or [])
        ):
            return False
        if self._stdout is not None and bytes(getattr(self._stdout, "_buffer", b"")).strip():
            return False

        self.user_queries += 1
        if self.pid is not None and (
            elapsed > 0.20 or (self.user_queries & 7) == 0 or self.last_anon_rss_kb == 0
        ):
            anon_kb = sample_proc_anon_rss_kb(self.pid)
            if anon_kb > 0:
                self.last_anon_rss_kb = anon_kb
                if self.anon_rss_max_kb > 0 and anon_kb > self.anon_rss_max_kb:
                    self.retire_requested = True
        return True

    async def start_from_zygote(
        self,
        zygote_socket: str,
        spawner_override: Callable[..., Any] | None = None,
    ) -> None:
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
            raw_args = list(self.launch_spec.args)
            if self._is_repro_profile:
                raw_args = _strip_dynlib_args(raw_args)
            cmd = [self.launch_spec.repl_bin, *raw_args]
            if (
                self.tier in ("mathlib", "standby")
                and self.supports_leak_env
                and "--leak-env" not in cmd
                and os.environ.get("LEAN_SERVER_LEAK_ENV", "1") != "0"
            ):
                cmd.append("--leak-env")
            cwd = self.launch_spec.project_dir
            child_env = dict(self.launch_spec.env)
            if self._is_repro_profile:
                child_env.pop("LEAN_SERVER_PRECOMPILED_SO", None)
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
                spec_args = list(self.launch_spec.args)
                dynlib_ro = tuple(
                    spec_args[i + 1]
                    for i, a in enumerate(spec_args[:-1])
                    if a == "--load-dynlib"
                )
                bwrap_kwargs: dict[str, Any] = {
                    "project_dir": self.launch_spec.project_dir,
                    "repl_bin": self.launch_spec.repl_bin,
                    "lean_sysroot": getattr(self.launch_spec, "lean_sysroot", ""),
                    "lean_path": child_env.get("LEAN_PATH", ""),
                    "ld_library_path": child_env.get("LD_LIBRARY_PATH", ""),
                    "unshare_pid": False,
                }
                try:
                    bwrap_prefix = bwrap_fn(**bwrap_kwargs, extra_ro_paths=dynlib_ro)
                except TypeError:
                    bwrap_prefix = bwrap_fn(**bwrap_kwargs)
                if bwrap_prefix:
                    cmd = [*bwrap_prefix, *cmd]

        if _TASKSET_BIN is not None:
            if self.cpu_core is not None:
                cmd = [_TASKSET_BIN, "-c", str(self.cpu_core), *cmd]
            elif self._worker_cpus_csv:
                cmd = [_TASKSET_BIN, "-c", self._worker_cpus_csv, *cmd]

        cancel_r: int | None = None
        cancel_w: int | None = None
        pass_fds: tuple[int, ...] = ()
        if self.supports_cancel_fd and self.supports_rid_echo and os.name == "posix":
            try:
                cancel_r, cancel_w = os.pipe()
                os.set_blocking(cancel_w, False)
                child_env["LEAN_REPL_CANCEL_FD"] = str(cancel_r)
                pass_fds = (cancel_r,)
            except OSError:
                if cancel_r is not None:
                    os.close(cancel_r)
                if cancel_w is not None:
                    os.close(cancel_w)
                cancel_r = None
                cancel_w = None

        try:
            self.proc = await asyncio.create_subprocess_exec(
                *cmd,
                cwd=cwd,
                env=child_env,
                stdin=asyncio.subprocess.PIPE,
                stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE,
                start_new_session=True,
                pass_fds=pass_fds,
                limit=self.stream_limit,
            )
        except BaseException:
            if cancel_w is not None:
                try:
                    os.close(cancel_w)
                except OSError:
                    pass
            raise
        finally:
            if cancel_r is not None:
                try:
                    os.close(cancel_r)
                except OSError:
                    pass

        self._cancel_w_fd = cancel_w
        self.is_zygote_child = False
        self.pid = self.proc.pid
        self.pgid = self.proc.pid
        self._stdin = self.proc.stdin
        self._stdout = self.proc.stdout
        self._stderr = self.proc.stderr

        _try_enlarge_pipe_buffer(getattr(self._stdout, "_transport", None))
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

    async def _read_and_decode_frame(
        self,
        stdout: asyncio.StreamReader,
        expected_rid: str | None,
        start_time: float,
        loop: asyncio.AbstractEventLoop,
    ) -> tuple[CommandResponse | Error, float]:
        raw = await self._read_response(stdout)
        elapsed = loop.time() - start_time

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
                self.retire_requested = True
                if isinstance(got_rid, str) and got_rid in self._recent_rids:
                    logger.warning(
                        "[{}] Late stale frame rid={} (expected={}); retiring worker for clean retry",
                        self.uuid.hex[:8],
                        got_rid,
                        expected_rid,
                    )
                    raise StaleWorkerFrameError("Stale frame from prior cancelled request on worker")
                self.protocol_violation = True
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

        return resp, elapsed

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

        requested_failure_goals = False
        two_step_stock_fg = False
        if infotree:
            it_val = infotree.value if isinstance(infotree, Infotree) else str(infotree)
            if it_val == "failure_goals":
                requested_failure_goals = True
                if self.supports_failure_goals:
                    input_cmd["infotree"] = "failure_goals"
                elif os.environ.get("LEAN_SERVER_STOCK_FG_TWO_STEP", "0") == "1":
                    two_step_stock_fg = True
                else:
                    input_cmd["infotree"] = "original"
            else:
                input_cmd["infotree"] = it_val

        expected_rid: str | None = None
        if self.supports_rid_echo:
            self._rid_seq += 1
            expected_rid = f"{self._rid_salt}-{self._rid_seq}"
            self._recent_rids.append(expected_rid)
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

        def _consume_unhandled_exc(t: asyncio.Task[Any]) -> None:
            if not t.cancelled():
                try:
                    t.exception()
                except Exception:
                    pass

        read_task = loop.create_task(
            self._read_and_decode_frame(stdout, expected_rid, start, loop)
        )
        read_task.add_done_callback(_consume_unhandled_exc)
        self._inflight_read_task = read_task
        self._inflight_rid = expected_rid
        self._inflight_ephemeral_user = (
            not is_header and not force_no_env and self.supports_ephemeral
        )
        self._inflight_soft_safe = _is_soft_safe_code(code)

        resp, elapsed = await asyncio.shield(read_task)
        self._inflight_read_task = None
        self._inflight_rid = None
        self._inflight_ephemeral_user = False
        self._inflight_soft_safe = False

        if isinstance(resp, dict) and (resp.get("cancelled") is True or resp.get("dirty") is True):
            self.retire_requested = True
            raise StaleWorkerFrameError("Unexpected cancelled or dirty frame on active request")

        if requested_failure_goals and isinstance(resp, dict) and "message" not in resp:
            if self.supports_failure_goals:
                if not isinstance(resp.get("infotree"), list):
                    resp["infotree"] = []
            elif not two_step_stock_fg:
                resp["infotree"] = project_failure_goals_from_infotree(resp)  # type: ignore[typeddict-item]
            else:
                has_err = any(
                    isinstance(m, dict) and m.get("severity") == "error"
                    for m in (resp.get("messages") or [])
                )
                if not has_err or is_header or not _is_soft_safe_code(code):
                    resp["infotree"] = []  # type: ignore[typeddict-item]
                else:
                    saved_use = self.use_count
                    saved_uq = self.user_queries
                    try:
                        orig_resp, orig_el, _ = await self._send_core(
                            snippet_id=f"{snippet_id}:fg",
                            code=code,
                            is_header=False,
                            infotree="original",
                            debug=False,
                            force_no_env=force_no_env,
                        )
                        elapsed += orig_el
                        if isinstance(orig_resp, dict) and "message" not in orig_resp:
                            resp["infotree"] = project_failure_goals_from_infotree(orig_resp)  # type: ignore[typeddict-item]
                        else:
                            resp["infotree"] = []  # type: ignore[typeddict-item]
                    except Exception:
                        self.retire_requested = True
                        resp["infotree"] = []  # type: ignore[typeddict-item]
                    finally:
                        self.use_count = saved_use
                        self.user_queries = saved_uq

        if is_header and isinstance(resp, dict) and isinstance(resp.get("env"), int):
            self.base_env_id = resp["env"]
            self.base_initialized = True

        self.use_count += 1
        if not is_header:
            self.consecutive_soft_cancels = 0
            self.user_queries += 1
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

        if self._inflight_read_task is not None and not self._inflight_read_task.done():
            self._inflight_read_task.cancel()
        self._inflight_read_task = None
        self._inflight_rid = None
        self._inflight_ephemeral_user = False
        self._inflight_soft_safe = False

        if self._cancel_w_fd is not None:
            try:
                os.close(self._cancel_w_fd)
            except OSError:
                pass
            self._cancel_w_fd = None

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
