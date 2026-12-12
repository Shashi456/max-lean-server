"""Lean REPL subprocess wrapper with process-group containment, cooperative cancel pipe, and `rid` checks."""

from __future__ import annotations

import asyncio
from asyncio.subprocess import Process
from collections import deque
from enum import Enum
import errno
import fcntl
import os
from pathlib import Path
import shutil
import signal
import sys
from typing import Any
from uuid import UUID, uuid4

from kimina_client import CommandResponse, Diagnostics, Error, Infotree
from loguru import logger

from .header_parser import has_command_side_effects
from .lean_env import ALLOWED_BASE_ENV_KEYS, build_bwrap_prefix, close_fd, collect_descendant_pids, is_repro_profile, set_process_tree_affinity
from .settings import LeanError, ReplError, StaleWorkerFrameError, dumps_bytes, dumps_newline_frame, get_env, is_valid_env_id, loads_bytes_strict_repl, settings

DEFAULT_STREAM_LIMIT = 16 * 1024 * 1024
DEFAULT_ANON_RSS_MAX_MB = 2048
DEFAULT_FAILURE_GOALS_MAX_BYTES = 65536
_F_SETPIPE_SZ = 1031
_CLK_TCK = os.sysconf("SC_CLK_TCK") if hasattr(os, "sysconf") else 100
_PAGE_SIZE = os.sysconf("SC_PAGE_SIZE") if hasattr(os, "sysconf") else 4096
_TASKSET_BIN = shutil.which("taskset") if os.name == "posix" and hasattr(os, "sched_setaffinity") else None
_utf8_truncate = lambda text, max_b: (text, False) if len(enc := text.encode("utf-8")) <= max_b else (("" if max_b <= 3 else enc[: max_b - 3].decode("utf-8", errors="ignore") + "..."), True)


class ReplState(str, Enum):
    CREATED = "created"
    STARTING = "starting"
    HEADER_INIT = "header_init"
    READY = "ready"
    INFLIGHT = "inflight"
    SOFT_CANCELLING = "soft_cancelling"
    RETIRING = "retiring"
    CLOSED = "closed"


def _sample_single_proc_ticks_and_rss(pid: int) -> tuple[int, int]:
    try:
        if (rparen := (raw := Path(f"/proc/{pid}/stat").read_bytes()).rfind(b")")) != -1:
            fields = raw[rparen + 2 :].split()
            return int(fields[11]) + int(fields[12]), int(fields[21]) * _PAGE_SIZE
    except (OSError, IndexError, ValueError):
        pass
    return 0, 0


def _sample_proc_ticks_and_rss(pid: int) -> tuple[int, int]:
    if sys.platform != "linux" or pid <= 0:
        return 0, 0
    total_ticks = total_rss = 0
    for p in collect_descendant_pids(pid):
        t, r = _sample_single_proc_ticks_and_rss(p)
        total_ticks += t
        total_rss += r
    return total_ticks, total_rss


def _sample_tree_anon_rss_kb(pid: int) -> int:
    if sys.platform != "linux" or pid <= 0:
        return 0
    total_kb = 0
    for p in collect_descendant_pids(pid):
        got_kb = 0
        try:
            for ln in Path(f"/proc/{p}/status").read_text(encoding="ascii", errors="ignore").splitlines():
                if ln.startswith("RssAnon:"):
                    parts = ln.split()
                    if len(parts) >= 2 and parts[1].isdigit():
                        got_kb = int(parts[1])
                    break
        except OSError:
            pass
        if got_kb == 0:
            try:
                if len(parts := Path(f"/proc/{p}/statm").read_bytes().split()) > 2:
                    got_kb = (max(0, int(parts[1]) - int(parts[2])) * _PAGE_SIZE) // 1024
            except (OSError, ValueError):
                pass
        total_kb += max(0, got_kb)
    return total_kb


def _apply_tree_oom_score_adj(pid: int, score: bytes = b"500\n") -> None:
    if sys.platform != "linux" or pid <= 0:
        return
    for p in collect_descendant_pids(pid):
        try:
            Path(f"/proc/{p}/oom_score_adj").write_bytes(score)
        except OSError:
            pass


def project_failure_goals_from_infotree(resp: dict[str, Any], max_bytes: int | None = None) -> list[dict[str, Any]]:
    budget = int(get_env("LEAN_SERVER_FAILURE_GOALS_MAX_BYTES", str(DEFAULT_FAILURE_GOALS_MAX_BYTES)) or str(DEFAULT_FAILURE_GOALS_MAX_BYTES)) if max_bytes is None else max_bytes
    err_pts: list[tuple[int, int]] = []
    for msg in resp.get("messages") or []:
        if isinstance(msg, dict) and msg.get("severity") == "error" and isinstance(pos := msg.get("pos"), dict):
            if isinstance(pos.get("line"), int) and isinstance(pos.get("column"), int) and (pt := (int(pos["line"]), int(pos["column"]))) not in err_pts:
                err_pts.append(pt)
                if len(err_pts) >= 3:
                    break
    if not err_pts or not isinstance(trees := resp.get("infotree"), list) or not trees:
        return []

    selected, seen_spans, used_bytes = [], set(), 2
    for err_idx, (err_line, err_col) in enumerate(err_pts):
        best_span, best_node, best_key, stack = None, None, None, list(reversed(trees))
        while stack:
            if not isinstance(entry := stack.pop(), dict):
                continue
            node = entry["node"] if isinstance(entry.get("node"), dict) else entry
            kids = entry.get("children") if isinstance(entry.get("children"), list) else (entry.get("kids") if isinstance(entry.get("kids"), list) else [])
            stx = node.get("stx") if isinstance(node, dict) else None
            rng, gb = (stx.get("range") if isinstance(stx, dict) else None), (node.get("goalsBefore") if isinstance(node, dict) else None)
            if isinstance(rng, dict) and isinstance(gb, list):
                st, fn = rng.get("start"), (rng.get("finish") or rng.get("stop") or rng.get("end"))
                if isinstance(st, dict) and isinstance(fn, dict) and all(isinstance(d.get(k), int) for d in (st, fn) for k in ("line", "column")):
                    sl, sc, fl, fc = int(st["line"]), int(st["column"]), int(fn["line"]), int(fn["column"])
                    if (sl, sc) <= (err_line, err_col) <= (fl, fc) and (best_span is None or (fl - sl, fc - sc) < best_span):
                        best_span, best_key = (fl - sl, fc - sc), (sl, sc, fl, fc)
                        best_node = {"start": {"line": sl, "column": sc}, "finish": {"line": fl, "column": fc}, "pp": str(stx.get("pp") or ""), "goalsBefore": [str(g) for g in gb]}
            stack.extend(reversed(kids))
        if best_node is None or best_key is None or best_key in seen_spans:
            continue
        seen_spans.add(best_key)
        full_entry: dict[str, Any] = {"node": {"stx": {"range": {"start": best_node["start"], "finish": best_node["finish"]}, "pp": best_node["pp"]}, "goalsBefore": list(best_node["goalsBefore"]), "goalsAfter": []}, "children": []}
        entry_sz = len(dumps_bytes(full_entry)) + 1
        if used_bytes + entry_sz > budget:
            if err_idx > 0 and selected:
                break
            rem = max(0, budget - used_bytes)
            pp_txt, pp_trunc = _utf8_truncate(best_node["pp"], min(rem // 4, max(0, rem - 160)))
            kept = best_node["goalsBefore"][:8]
            list_trunc = len(best_node["goalsBefore"]) > len(kept)
            per_goal = max(4, (rem - len(pp_txt.encode("utf-8")) - 180) // max(1, len(kept)))
            while True:
                capped = [_utf8_truncate(g, per_goal) for g in kept]
                full_entry["node"]["stx"]["pp"], full_entry["node"]["goalsBefore"] = pp_txt, [c[0] for c in capped]
                if pp_trunc or list_trunc or any(c[1] for c in capped):
                    full_entry["node"]["truncated"] = True
                if used_bytes + (entry_sz := len(dumps_bytes(full_entry)) + 1) <= budget:
                    break
                if per_goal > 4:
                    per_goal = max(4, int(per_goal * 0.65))
                elif len(kept) > 1:
                    kept, list_trunc = kept[: max(1, len(kept) // 2)], True
                elif pp_txt:
                    pp_txt, pp_trunc = "", True
                elif kept:
                    kept, list_trunc = [], True
                else:
                    break
        if len(dumps_bytes([*selected, full_entry])) <= budget:
            selected.append(full_entry)
            used_bytes += entry_sz
    return selected


class Repl:
    def __init__(self, *, header: str = "", max_repl_uses: int = -1, launch_spec: Any | None = None, tier: str = "fallback", core_rank: int | None = None, cpu_core: int | None = None, anon_rss_max_kb: int = DEFAULT_ANON_RSS_MAX_MB * 1024, hard_rss_max_kb: int = 0, uuid: UUID | None = None) -> None:
        self.uuid, self.header, self.tier, self.core_rank, self.cpu_core = uuid or uuid4(), header, tier, core_rank, cpu_core
        self.anon_rss_max_kb, self.hard_rss_max_kb, self.max_repl_uses, self.launch_spec = anon_rss_max_kb, hard_rss_max_kb, max_repl_uses, launch_spec
        self.state: ReplState = ReplState.CREATED
        self.user_queries = self.last_anon_rss_kb = self.consecutive_soft_cancels = self.base_env_id = 0
        self.busy_since = self.idle_since = 0.0
        self.proc: Process | None = None
        self.pid = self._cancel_w_fd = self._inflight_rid = None
        self._stdin = self._stdout = self._stderr = self._inflight_read_task = self._stderr_task = None
        self._result_reader: asyncio.StreamReader | None = None
        self._result_transport: asyncio.BaseTransport | None = None
        self._stdout_drain_task: asyncio.Task[None] | None = None
        self._closed = self.retire_requested = self.protocol_violation = self.base_initialized = self._inflight_ephemeral_user = self._inflight_soft_safe = False
        self._using_bwrap = False
        self.retire_reason: str | None = None
        self._stderr_chunks: deque[bytes] = deque(maxlen=32)

        self.protocol = str(getattr(launch_spec, "protocol", "pretty_double_newline")) if launch_spec else "pretty_double_newline"
        caps = getattr(launch_spec, "capabilities", None) if launch_spec else None
        self.supports_ephemeral, self.supports_leak_env = bool(getattr(caps, "ephemeral", False)), bool(getattr(caps, "leak_env", False))
        self.supports_rid_echo, self.supports_failure_goals = bool(getattr(caps, "rid_echo", False) or getattr(caps, "rid", False)), bool(getattr(caps, "failure_goals", False))
        self.supports_cancel_fd = bool(getattr(caps, "cancel_fd", False) and get_env("LEAN_SERVER_COOP_CANCEL", "1") != "0")
        self.supports_declarations = bool(getattr(caps, "declarations", False))
        self.supports_max_heartbeats = bool(getattr(caps, "max_heartbeats", False))
        self.supports_result_fd = bool(getattr(caps, "result_fd", False))
        self._rid_salt, self._rid_seq, self._recent_rids = os.urandom(6).hex(), 0, deque(maxlen=8)
        self.stream_limit = int(getattr(launch_spec, "stream_limit", DEFAULT_STREAM_LIMIT)) if launch_spec else DEFAULT_STREAM_LIMIT
        topo = getattr(launch_spec, "topology", None) if launch_spec else None
        self._is_repro_profile = is_repro_profile()
        raw_pool = tuple(getattr(topo, "physical_worker_cpus", ()) or getattr(topo, "cpu_pool_order", ()) or ()) if self._is_repro_profile else tuple(getattr(topo, "cpu_pool_order", ()) or ())
        self.worker_cpus = raw_pool or (tuple(range(os.cpu_count() or 1)) if get_env("LEAN_SERVER_PIN_WORKERS", "1") == "0" else ())
        self._worker_cpus_csv = ",".join(str(c) for c in self.worker_cpus)

    def request_retire(self, reason: str) -> None:
        self.retire_requested = True
        if self.retire_reason is None:
            self.retire_reason = reason
        if self.state == ReplState.READY:
            self.state = ReplState.RETIRING

    def rebind_cpu(self, core_rank: int | None, cpu_core: int | None) -> None:
        self.core_rank, self.cpu_core = core_rank, cpu_core
        if self.is_running and cpu_core is not None and self.pid is not None:
            set_process_tree_affinity(self.pid, {cpu_core})

    @property
    def exhausted(self) -> bool:
        return self.retire_requested or (self.max_repl_uses >= 0 and self.user_queries >= self.max_repl_uses)

    @property
    def is_running(self) -> bool:
        return (not self._closed) and (self.state != ReplState.CLOSED) and (self.proc is not None) and (self.proc.returncode is None)

    def _clear_inflight(self) -> None:
        self._inflight_read_task = self._inflight_rid = None
        self._inflight_ephemeral_user = self._inflight_soft_safe = False

    def has_unread_stdout_bytes(self) -> bool:
        reader = self._result_reader if self._result_reader is not None else self._stdout
        return bool(reader is not None and bytes(getattr(reader, "_buffer", b"")).strip())

    def _has_unread_stdout(self) -> bool:
        return self.has_unread_stdout_bytes()

    def _maybe_sample_anon_rss(self, elapsed: float) -> None:
        if sys.platform == "linux" and self.pid is not None and (elapsed > 0.20 or (self.user_queries & 7) == 0 or self.last_anon_rss_kb == 0):
            if (anon_kb := _sample_tree_anon_rss_kb(self.pid)) > 0:
                self.last_anon_rss_kb = anon_kb
                if self.hard_rss_max_kb > 0 and anon_kb > self.hard_rss_max_kb:
                    self.request_retire("rss_hard")
                elif self.anon_rss_max_kb > 0 and anon_kb > self.anon_rss_max_kb:
                    self.request_retire("rss")

    def can_attempt_soft_cancel(self) -> bool:
        t = self._inflight_read_task
        return bool(
            t is not None
            and (self._cancel_w_fd is not None or t.done())
            and self.state in (ReplState.INFLIGHT, ReplState.SOFT_CANCELLING)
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
        if self._inflight_read_task is not None and self._inflight_read_task.done():
            self.state = ReplState.SOFT_CANCELLING
            return True
        if self._cancel_w_fd is None or self._inflight_rid is None:
            return False
        frame = dumps_newline_frame({"op": "cancel", "rid": self._inflight_rid}, double_newline=False)
        for _ in range(3):
            try:
                ok = os.write(self._cancel_w_fd, frame) == len(frame)
                if ok:
                    self.state = ReplState.SOFT_CANCELLING
                return ok
            except InterruptedError:
                continue
            except OSError as exc:
                if exc.errno == errno.EINTR:
                    continue
                return False
        return False

    async def await_soft_cancel_drain(self, grace_s: float) -> bool:
        if (task := self._inflight_read_task) is None or self.state not in (ReplState.SOFT_CANCELLING, ReplState.INFLIGHT):
            return False
        loop = asyncio.get_running_loop()
        deadline = loop.time() + max(0.01, grace_s)
        try:
            resp, elapsed = await asyncio.wait_for(task, timeout=max(0.01, deadline - loop.time()))
        except (asyncio.TimeoutError, asyncio.CancelledError, Exception):
            if not task.done():
                task.cancel()
            self._clear_inflight()
            self.state = ReplState.RETIRING
            return False
        self._clear_inflight()
        if not isinstance(resp, dict) or not self.is_running or self.protocol_violation or resp.get("dirty") is True:
            self.state = ReplState.RETIRING
            return False
        if not (resp.get("cancelled") is True or (resp.get("env") == self.base_env_id and "message" not in resp)) or self.has_unread_stdout_bytes():
            self.state = ReplState.RETIRING
            return False
        if sys.platform == "linux" and self.pid is not None:
            rem_q = deadline - loop.time()
            if rem_q <= 0.005:
                self.state = ReplState.RETIRING
                return False
            t0 = _sample_proc_ticks_and_rss(self.pid)[0]
            await asyncio.sleep(min(0.04, rem_q * 0.35))
            if (_sample_proc_ticks_and_rss(self.pid)[0] - t0) > 1:
                self.state = ReplState.RETIRING
                return False
            for dpid in collect_descendant_pids(self.pid):
                if (task_dir := Path(f"/proc/{dpid}/task")).is_dir():
                    try:
                        if any(e.name.isdigit() and (rp := (raw := (e / "stat").read_bytes()).rfind(b")")) != -1 and raw[rp + 2 : rp + 3] == b"R" for e in task_dir.iterdir()):
                            self.state = ReplState.RETIRING
                            return False
                    except OSError:
                        self.state = ReplState.RETIRING
                        return False
        next_csc, saved_q = self.consecutive_soft_cancels + 1, self.user_queries
        ping_to = max(0.02, deadline - loop.time())
        self.state = ReplState.READY
        try:
            ping_resp, _, _ = await self.send_raw_dict("quiesce", "example : True := trivial", ping_to, _internal_probe=True)
        except Exception:
            self.state = ReplState.RETIRING
            return False
        finally:
            self.user_queries, self.consecutive_soft_cancels = saved_q, next_csc
        if (
            not isinstance(ping_resp, dict)
            or "message" in ping_resp
            or (self.supports_ephemeral and ping_resp.get("env") != self.base_env_id)
            or self.has_unread_stdout_bytes()
            or any(isinstance(m, dict) and m.get("severity") == "error" for m in (ping_resp.get("messages") or []))
        ):
            self.state = ReplState.RETIRING
            return False
        self._maybe_sample_anon_rss(elapsed)
        if self.retire_requested:
            self.state = ReplState.RETIRING
        else:
            self.state = ReplState.READY
        return True

    async def start(self) -> None:
        if self.state != ReplState.CREATED:
            raise ReplError(f"Cannot start REPL in state {self.state.value}")
        self.state = ReplState.STARTING
        loop = asyncio.get_running_loop()
        self._closed = False
        self._stderr_chunks.clear()
        self._using_bwrap = False
        if self.launch_spec is not None:
            sa = list(self.launch_spec.args)
            raw_args = [a for i, a in enumerate(sa) if not (a == "--load-dynlib" or a.startswith("--load-dynlib=") or (i > 0 and sa[i - 1] == "--load-dynlib"))] if self._is_repro_profile else sa
            cmd = [self.launch_spec.repl_bin, *raw_args]
            if self.tier in ("mathlib", "standby") and self.supports_leak_env and "--leak-env" not in cmd and get_env("LEAN_SERVER_LEAK_ENV", "1") != "0":
                cmd.append("--leak-env")
            cwd, child_env = self.launch_spec.project_dir, dict(self.launch_spec.env)
            if self._is_repro_profile:
                child_env.pop("LEAN_SERVER_PRECOMPILED_SO", None)
            if get_env("LEAN_SERVER_USE_BWRAP", "0") == "1" or (get_env("LEAN_SERVER_SANDBOX_MODE", "") or "").strip().lower() == "bwrap":
                dynlib_ro = [*(raw_args[i + 1] for i, a in enumerate(raw_args[:-1]) if a == "--load-dynlib"), *(a.split("=", 1)[1] for a in raw_args if a.startswith("--load-dynlib=") and a.split("=", 1)[1])]
                extra_ro = (*dynlib_ro, *(p for p in (get_env("LEAN_SERVER_SANDBOX_EXTRA_RO", "") or "").split(":") if p))
                if bwrap := build_bwrap_prefix(project_dir=self.launch_spec.project_dir, repl_bin=self.launch_spec.repl_bin, lean_sysroot=getattr(self.launch_spec, "lean_sysroot", ""), lean_path=child_env.get("LEAN_PATH", ""), ld_library_path=child_env.get("LD_LIBRARY_PATH", ""), extra_ro_paths=extra_ro, unshare_pid=True):
                    cmd = [*bwrap, *cmd]
                    self._using_bwrap = True
        else:
            child_env = {k: v for k, v in os.environ.items() if k in ALLOWED_BASE_ENV_KEYS or k.startswith("MIMALLOC_")}
            child_env.setdefault("LEAN_NUM_THREADS", "1")
            direct = get_env("LEAN_SERVER_DIRECT_REPL") == "1" or not ((settings.project_dir / "lakefile.lean").exists() or (settings.project_dir / "lakefile.toml").exists())
            cmd = [str(settings.repl_path)] if direct else ["lake", "env", str(settings.repl_path)]
            cwd = (str(settings.project_dir) if settings.project_dir.exists() else None) if direct else str(settings.project_dir)

        if _TASKSET_BIN is not None and (target_cpus := (str(self.cpu_core) if self.cpu_core is not None else self._worker_cpus_csv)):
            cmd = [_TASKSET_BIN, "-c", target_cpus, *cmd]

        cancel_r = cancel_w = res_r = res_w = None
        pass_fds_list: list[int] = []
        if self.supports_cancel_fd and self.supports_rid_echo and os.name == "posix":
            try:
                cancel_r, cancel_w = os.pipe()
                os.set_blocking(cancel_w, False)
                child_env["LEAN_REPL_CANCEL_FD"] = str(cancel_r)
                pass_fds_list.append(cancel_r)
            except OSError:
                close_fd(cancel_r)
                close_fd(cancel_w)
                cancel_r = cancel_w = None
        if self.supports_result_fd and os.name == "posix" and get_env("LEAN_SERVER_USE_RESULT_FD", "0") == "1":
            try:
                res_r, res_w = os.pipe()
                child_env["LEAN_REPL_RESULT_FD"] = str(res_w)
                pass_fds_list.append(res_w)
            except OSError:
                close_fd(res_r)
                close_fd(res_w)
                res_r = res_w = None
        try:
            self.proc = await asyncio.create_subprocess_exec(*cmd, cwd=cwd, env=child_env, stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE, start_new_session=True, pass_fds=tuple(pass_fds_list), limit=self.stream_limit)
        except BaseException:
            close_fd(cancel_w)
            close_fd(res_r)
            self.state = ReplState.CLOSED
            self._closed = True
            raise
        finally:
            close_fd(cancel_r)
            close_fd(res_w)

        self._cancel_w_fd, self.pid = cancel_w, self.proc.pid
        self._stdin, self._stdout, self._stderr = self.proc.stdin, self.proc.stdout, self.proc.stderr
        if res_r is not None:
            try:
                reader = asyncio.StreamReader(limit=self.stream_limit, loop=loop)
                protocol = asyncio.StreamReaderProtocol(reader, loop=loop)
                res_file = os.fdopen(res_r, "rb", buffering=0)
                res_r = None
                transport, _ = await loop.connect_read_pipe(lambda: protocol, res_file)
                self._result_reader = reader
                self._result_transport = transport
            except Exception:
                close_fd(res_r)
                await self.close()
                raise
        if sys.platform == "linux":
            tr = self._result_transport if self._result_transport is not None else getattr(self._stdout, "_transport", None)
            pipe_obj = tr.get_extra_info("pipe") if hasattr(tr, "get_extra_info") else None
            for sz in ((262144, 131072) if hasattr(pipe_obj, "fileno") else ()):
                try:
                    fcntl.fcntl(pipe_obj.fileno(), _F_SETPIPE_SZ, sz)
                    break
                except OSError:
                    continue
            _apply_tree_oom_score_adj(self.proc.pid, b"500\n")
        if self.cpu_core is not None or self.worker_cpus:
            set_process_tree_affinity(self.proc.pid, {self.cpu_core} if self.cpu_core is not None else set(self.worker_cpus))

        async def _drain_stderr() -> None:
            if self._stderr is not None:
                try:
                    while chunk := await self._stderr.read(4096):
                        self._stderr_chunks.append(chunk)
                except (asyncio.CancelledError, Exception):
                    pass

        self._stderr_task = loop.create_task(_drain_stderr())
        if self._result_reader is not None and self._stdout is not None:
            async def _drain_user_stdout() -> None:
                if self._stdout is not None:
                    try:
                        while await self._stdout.read(4096):
                            pass
                    except (asyncio.CancelledError, Exception):
                        pass

            self._stdout_drain_task = loop.create_task(_drain_user_stdout())
        self.state = ReplState.HEADER_INIT

    def _eof_error(self, prefix: str) -> LeanError:
        tail = b"".join(self._stderr_chunks).decode("utf-8", errors="replace").strip()[-4096:] if self._stderr_chunks else ""
        suffix = f": {tail}" if tail else ""
        return LeanError(f"{prefix} (rc={self.proc.returncode if self.proc else None}){suffix}")

    async def send_raw_dict(self, snippet_id: str, code: str, timeout: float, *, is_header: bool = False, infotree: Infotree | str | None = None, debug: bool = False, force_no_env: bool = False, include_decls: bool = False, max_heartbeats: int | None = None, _internal_probe: bool = False) -> tuple[CommandResponse | Error, float, Diagnostics | None]:
        it_val = infotree.value if isinstance(infotree, Infotree) else (str(infotree) if infotree else None)
        if it_val == "failure_goals" and not self.supports_failure_goals and not is_header and get_env("LEAN_SERVER_STOCK_FG_TWO_STEP") == "1":
            t0 = asyncio.get_running_loop().time()
            resp, elapsed, diag = await asyncio.wait_for(self._send_core(code=code, is_header=False, infotree=None, debug=debug, force_no_env=force_no_env, include_decls=include_decls, max_heartbeats=max_heartbeats, _internal_probe=_internal_probe), timeout=timeout)
            if isinstance(resp, dict) and "message" not in resp:
                has_err = any(isinstance(m, dict) and m.get("severity") == "error" for m in (resp.get("messages") or []))
                taint_only_retire = (not self.retire_requested) or (self.retire_reason == "taint")
                if has_err and (rem := timeout - (asyncio.get_running_loop().time() - t0)) > 0.02 and self.is_running and not self.protocol_violation and taint_only_retire:
                    self.user_queries = max(0, self.user_queries - 1)
                    if self.state == ReplState.RETIRING and self.retire_reason == "taint":
                        self.state = ReplState.READY
                    r2, e2, d2 = await asyncio.wait_for(self._send_core(code=code, is_header=False, infotree="original", debug=debug, force_no_env=force_no_env, include_decls=include_decls, max_heartbeats=max_heartbeats, _internal_probe=_internal_probe), timeout=rem)
                    if isinstance(r2, dict) and "message" not in r2:
                        r2["infotree"] = project_failure_goals_from_infotree(r2)  # type: ignore[typeddict-item]
                        return r2, round(elapsed + e2, 6), (d2 or diag)
                resp["infotree"] = []
            return resp, elapsed, diag
        return await asyncio.wait_for(self._send_core(code=code, is_header=is_header, infotree=infotree, debug=debug, force_no_env=force_no_env, include_decls=include_decls, max_heartbeats=max_heartbeats, _internal_probe=_internal_probe), timeout=timeout)

    async def _read_and_decode_frame(self, stdout: asyncio.StreamReader, expected_rid: str | None, start_time: float, loop: asyncio.AbstractEventLoop) -> tuple[CommandResponse | Error, float]:
        try:
            while True:
                chunk = (await stdout.readline()) if self.protocol == "ndjson" else (await stdout.readuntil(b"\n\n"))
                if self.protocol == "ndjson" and not chunk:
                    raise self._eof_error("Lean REPL EOF")
                if raw := chunk.strip():
                    if self.protocol == "ndjson" and not chunk.endswith(b"\n") and not (raw.startswith(b"{") and raw.endswith(b"}")):
                        raise self._eof_error("Lean REPL terminated mid-response")
                    break
        except asyncio.IncompleteReadError as exc:
            if not ((raw := exc.partial.strip()).startswith(b"{") and raw.endswith(b"}")):
                raise self._eof_error("Lean REPL terminated mid-response") from exc
        except (asyncio.LimitOverrunError, ValueError) as exc:
            if isinstance(exc, asyncio.LimitOverrunError) or "exceed the limit" in str(exc):
                self.request_retire("overrun")
                self.state = ReplState.RETIRING
                raise LeanError(f"Lean REPL output exceeded StreamReader limit ({self.stream_limit} bytes)") from exc
            raise LeanError(f"Failed to read from REPL stdout: {exc}") from exc
        except LeanError:
            raise
        except Exception as exc:
            raise LeanError(f"Failed to read from REPL stdout: {exc}") from exc

        elapsed = loop.time() - start_time
        try:
            resp: CommandResponse | Error = loads_bytes_strict_repl(raw)
        except ValueError as exc:
            self.protocol_violation = True
            self.request_retire("protocol")
            self.state = ReplState.RETIRING
            logger.error("[{}] Protocol JSON error on frame ({} bytes): {}", self.uuid.hex[:8], len(raw), exc)
            raise ReplError(f"REPL frame protocol violation: {exc}") from exc
        except Exception as exc:
            self.protocol_violation = True
            self.request_retire("protocol")
            self.state = ReplState.RETIRING
            logger.error("[{}] JSON decode error on frame ({} bytes)", self.uuid.hex[:8], len(raw))
            raise ReplError("JSON decode error") from exc
        if isinstance(resp, dict):
            for flag_key in ("cancelled", "dirty", "tainted"):
                if flag_key in resp and resp[flag_key] is not None and not isinstance(resp[flag_key], bool):
                    self.protocol_violation = True
                    self.request_retire("protocol")
                    self.state = ReplState.RETIRING
                    raise ReplError(f"REPL frame protocol violation: non-bool {flag_key!r}")
        if expected_rid is not None:
            got_rid = resp.get("rid") if isinstance(resp, dict) else None
            if got_rid != expected_rid:
                if isinstance(got_rid, str) and got_rid in self._recent_rids:
                    self.request_retire("stale")
                    self.state = ReplState.RETIRING
                    raise StaleWorkerFrameError("Stale frame from prior cancelled request on worker")
                self.protocol_violation = True
                self.request_retire("protocol")
                self.state = ReplState.RETIRING
                logger.error("[{}] REPL frame protocol violation: expected rid={}, got={}", self.uuid.hex[:8], expected_rid, got_rid)
                raise ReplError("REPL frame protocol violation: rid mismatch (forged or desynced stdout frame)")
            resp.pop("rid", None)
        return resp, elapsed

    async def _send_core(self, *, code: str, is_header: bool, infotree: Infotree | str | None, debug: bool, force_no_env: bool, include_decls: bool = False, max_heartbeats: int | None = None, _internal_probe: bool = False) -> tuple[CommandResponse | Error, float, Diagnostics | None]:
        frame_reader = self._result_reader if self._result_reader is not None else self._stdout
        if not self.is_running or self._stdin is None or frame_reader is None or self.pid is None:
            raise ReplError("REPL process not started or shut down")
        if self.state not in (ReplState.HEADER_INIT, ReplState.READY):
            raise ReplError(f"REPL not ready for command (state={self.state.value})")
        stdin, stdout, pid, loop = self._stdin, frame_reader, self.pid, asyncio.get_running_loop()
        ticks_before = _sample_proc_ticks_and_rss(pid)[0] if debug else 0
        input_cmd: dict[str, Any] = {"cmd": code}
        is_ephemeral_user = False
        if not force_no_env and not is_header:
            if not self.base_initialized:
                raise ReplError("Attempted user query on uninitialized base environment")
            input_cmd["env"], input_cmd["ephemeral" if self.supports_ephemeral else "gc"] = self.base_env_id, True
            is_ephemeral_user = self.supports_ephemeral

        requested_fg = False
        if infotree:
            it_val = infotree.value if isinstance(infotree, Infotree) else str(infotree)
            requested_fg = it_val == "failure_goals"
            input_cmd["infotree"] = ("failure_goals" if self.supports_failure_goals else "original") if requested_fg else it_val
        if include_decls and self.supports_declarations and not is_header:
            input_cmd["includeDecls"] = True
        if max_heartbeats is not None and max_heartbeats > 0 and self.supports_max_heartbeats and not is_header:
            input_cmd["maxHeartbeats"] = int(max_heartbeats)

        expected_rid: str | None = None
        if self.supports_rid_echo:
            self._rid_seq += 1
            expected_rid = input_cmd["rid"] = f"{self._rid_salt}-{self._rid_seq}"
            self._recent_rids.append(expected_rid)

        start = loop.time()
        try:
            stdin.write(dumps_newline_frame(input_cmd, double_newline=(self.protocol != "ndjson")))
            await stdin.drain()
        except BrokenPipeError as exc:
            self.state = ReplState.RETIRING
            raise self._eof_error("Lean process broken pipe") from exc
        except Exception as exc:
            self.state = ReplState.RETIRING
            raise LeanError(f"Failed to write to REPL stdin: {exc}") from exc

        read_task = loop.create_task(self._read_and_decode_frame(stdout, expected_rid, start, loop))
        read_task.add_done_callback(lambda t: None if t.cancelled() else t.exception() and None)
        self._inflight_read_task, self._inflight_rid = read_task, expected_rid
        self._inflight_ephemeral_user = is_ephemeral_user and not _internal_probe
        self._inflight_soft_safe = (not _internal_probe) and (not has_command_side_effects(code))
        self.state = ReplState.INFLIGHT

        resp, elapsed = await asyncio.shield(read_task)
        self._clear_inflight()
        if isinstance(resp, dict) and (resp.get("cancelled") is True or resp.get("dirty") is True):
            self.request_retire("stale")
            self.state = ReplState.RETIRING
            raise StaleWorkerFrameError("Unexpected cancelled or dirty frame on active request")
        if is_ephemeral_user and isinstance(resp, dict) and "message" not in resp:
            if not is_valid_env_id(resp.get("env")) or resp.get("env") != self.base_env_id:
                self.protocol_violation = True
                self.request_retire("protocol")
                self.state = ReplState.RETIRING
                raise ReplError(f"REPL ephemeral env mismatch: expected {self.base_env_id}, got {resp.get('env')!r}")
        if not _internal_probe and isinstance(resp, dict) and resp.get("tainted") is True:
            self.request_retire("taint")
        if requested_fg and isinstance(resp, dict) and "message" not in resp:
            if not self.supports_failure_goals:
                resp["infotree"] = project_failure_goals_from_infotree(resp)  # type: ignore[typeddict-item]
            elif not isinstance(resp.get("infotree"), list):
                resp["infotree"] = []
        if is_header and isinstance(resp, dict) and is_valid_env_id(resp.get("env")):
            self.base_env_id, self.base_initialized = int(resp["env"]), True
            if self._using_bwrap and self.pid is not None:
                _apply_tree_oom_score_adj(self.pid, b"500\n")
                if self.cpu_core is not None or self.worker_cpus:
                    set_process_tree_affinity(self.pid, {self.cpu_core} if self.cpu_core is not None else set(self.worker_cpus))
        if not is_header and not _internal_probe:
            self.consecutive_soft_cancels, self.user_queries = 0, self.user_queries + 1
            self._maybe_sample_anon_rss(elapsed)
        self.state = ReplState.RETIRING if self.retire_requested else (ReplState.READY if (self.base_initialized or force_no_env) else ReplState.HEADER_INIT)

        diagnostics: Diagnostics | None = None
        if debug:
            ticks_after, rss_after = _sample_proc_ticks_and_rss(pid)
            cpu_delta = max(0.0, (ticks_after - ticks_before) / _CLK_TCK)
            diagnostics = {
                "repl_uuid": str(self.uuid),
                "cpu_max": round((cpu_delta / elapsed * 100.0) if elapsed > 1e-6 else 0.0, 2),
                "cpu_ms": round(cpu_delta * 1000.0, 3),
                "memory_max": rss_after,
                **({"heartbeats": resp["heartbeats"]} if (isinstance(resp, dict) and isinstance(resp.get("heartbeats"), int)) else {}),
                **({"prefix_reused_cmds": resp["prefixReusedCmds"]} if (isinstance(resp, dict) and isinstance(resp.get("prefixReusedCmds"), int)) else {}),
            }  # type: ignore[assignment]
        return resp, round(elapsed, 6), diagnostics

    async def close(self) -> None:
        if self._closed or self.state == ReplState.CLOSED:
            return
        self._closed = True
        self.state = ReplState.CLOSED
        for t in (self._inflight_read_task, self._stderr_task, self._stdout_drain_task):
            if t is not None and not t.done():
                t.cancel()
        self._stderr_task = self._stdout_drain_task = None
        self._clear_inflight()
        close_fd(self._cancel_w_fd)
        self._cancel_w_fd = None
        if self._result_transport is not None:
            try:
                self._result_transport.close()
            except Exception:
                pass
            self._result_transport = None
            self._result_reader = None
        if self._stdin is not None:
            try:
                self._stdin.close()
            except Exception:
                pass
        if self.pid is not None and (self.proc is None or self.proc.returncode is None):
            for sig_fn in (os.killpg, os.kill):
                try:
                    sig_fn(self.pid, signal.SIGKILL)  # type: ignore[arg-type]
                    break
                except OSError:
                    continue
        if self.proc is not None:
            try:
                await asyncio.wait_for(self.proc.wait(), timeout=2.0)
            except (asyncio.TimeoutError, Exception):
                pass
