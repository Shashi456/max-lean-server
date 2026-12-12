"""Lean REPL subprocess wrapper with process-group containment, cooperative cancel pipe, and `rid` checks."""

from __future__ import annotations

import asyncio
from asyncio.subprocess import Process
from collections import deque
import fcntl
import os
from pathlib import Path
import re
import shutil
import signal
import sys
from typing import Any
from uuid import UUID, uuid4

from kimina_client import CommandResponse, Diagnostics, Error, Infotree

from .lean_env import ALLOWED_BASE_ENV_KEYS, build_bwrap_prefix, is_repro_profile, safe_close_fds, set_process_tree_affinity
from .settings import LeanError, ReplError, StaleWorkerFrameError, dumps_bytes, dumps_newline_frame, loads_bytes, logger, settings

DEFAULT_STREAM_LIMIT = 16 * 1024 * 1024
DEFAULT_ANON_RSS_MAX_MB = 2048
DEFAULT_FAILURE_GOALS_MAX_BYTES = 65536
_F_SETPIPE_SZ = 1031
_CLK_TCK = os.sysconf("SC_CLK_TCK") if hasattr(os, "sysconf") else 100
_PAGE_SIZE = os.sysconf("SC_PAGE_SIZE") if hasattr(os, "sysconf") else 4096
_TASKSET_BIN = shutil.which("taskset") if os.name == "posix" and hasattr(os, "sched_setaffinity") else None
_SOFT_CANCEL_UNSAFE_RE = re.compile(r"(?:#eval\b|\brun_elab\b|\brun_cmd\b|\bIO\.Process\b|\bIO\.FS\b|\bunsafe\b|\bextern\b|\binitialize\b|\bbuiltin_initialize\b)")


def _strip_dynlib_args(args: list[str]) -> list[str]:
    out, skip = [], False
    for arg in args:
        if skip:
            skip = False
        elif arg == "--load-dynlib":
            skip = True
        elif not arg.startswith("--load-dynlib="):
            out.append(arg)
    return out


def _sample_proc_ticks_and_rss(pid: int) -> tuple[int, int]:
    if sys.platform == "linux":
        try:
            if (rparen := (raw := Path(f"/proc/{pid}/stat").read_bytes()).rfind(b")")) != -1:
                fields = raw[rparen + 2 :].split()
                return int(fields[11]) + int(fields[12]), int(fields[21]) * _PAGE_SIZE
        except (OSError, IndexError, ValueError):
            pass
    return 0, 0


async def _verify_linux_proc_quiescent(pid: int | None, window_s: float = 0.04) -> bool:
    if sys.platform != "linux" or pid is None:
        return True
    t0 = _sample_proc_ticks_and_rss(pid)[0]
    await asyncio.sleep(window_s)
    if (_sample_proc_ticks_and_rss(pid)[0] - t0) > 1:
        return False
    if (task_dir := Path(f"/proc/{pid}/task")).is_dir():
        try:
            return not any(
                e.name.isdigit() and (rp := (raw := (e / "stat").read_bytes()).rfind(b")")) != -1 and raw[rp + 2 : rp + 3] == b"R"
                for e in task_dir.iterdir()
            )
        except OSError:
            return False
    return True


def _repl_descendant_pids(root_pid: int) -> list[int]:
    pids, seen, stack = [root_pid], {root_pid}, [root_pid]
    while stack:
        if not (task_dir := Path(f"/proc/{stack.pop()}/task")).is_dir():
            continue
        try:
            for tid_entry in task_dir.iterdir():
                try:
                    raw = (tid_entry / "children").read_text(encoding="ascii")
                except OSError:
                    continue
                for tok in raw.split():
                    if tok.isdigit() and (cpid := int(tok)) not in seen:
                        seen.add(cpid)
                        pids.append(cpid)
                        stack.append(cpid)
        except OSError:
            continue
    return pids


def sample_proc_anon_rss_kb(pid: int) -> int:
    if sys.platform == "linux":
        total_kb = 0
        for p in _repl_descendant_pids(pid):
            read_status = False
            try:
                for ln in Path(f"/proc/{p}/status").read_text(encoding="ascii", errors="ignore").splitlines():
                    if ln.startswith("RssAnon:"):
                        parts = ln[8:].strip().split()
                        if parts and parts[0].isdigit():
                            total_kb += int(parts[0])
                            read_status = True
                        break
            except OSError:
                pass
            if not read_status:
                try:
                    if len(parts_b := Path(f"/proc/{p}/statm").read_bytes().split()) > 2:
                        total_kb += (max(0, int(parts_b[1]) - int(parts_b[2])) * _PAGE_SIZE) // 1024
                except (OSError, ValueError):
                    pass
        return total_kb
    return 0


def _utf8_truncate(text: str, max_bytes: int) -> tuple[str, bool]:
    encoded = text.encode("utf-8")
    return (text, False) if len(encoded) <= max_bytes else (("" if max_bytes <= 3 else encoded[: max_bytes - 3].decode("utf-8", errors="ignore") + "..."), True)


def project_failure_goals_from_infotree(resp: dict[str, Any], max_bytes: int | None = None) -> list[dict[str, Any]]:
    budget = int(os.environ.get("LEAN_SERVER_FAILURE_GOALS_MAX_BYTES", str(DEFAULT_FAILURE_GOALS_MAX_BYTES))) if max_bytes is None else max_bytes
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
        best_span = best_node = best_key = None
        stack = list(reversed(trees))
        while stack:
            if not isinstance(entry := stack.pop(), dict):
                continue
            node = entry["node"] if isinstance(entry.get("node"), dict) else entry
            kids = entry.get("children") if isinstance(entry.get("children"), list) else (entry.get("kids") if isinstance(entry.get("kids"), list) else [])
            stx, gb = (node.get("stx") if isinstance(node, dict) else None), (node.get("goalsBefore") if isinstance(node, dict) else None)
            rng = stx.get("range") if isinstance(stx, dict) else None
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
        if used_bytes + entry_sz <= budget:
            selected.append(full_entry)
            used_bytes += entry_sz
            continue
        if err_idx > 0 and selected:
            break
        rem = max(256, budget - used_bytes)
        pp_txt, pp_trunc = _utf8_truncate(best_node["pp"], max(64, rem // 4))
        kept, list_trunc = best_node["goalsBefore"][:8], len(best_node["goalsBefore"]) > 8
        per_goal = max(32, (rem - len(pp_txt.encode("utf-8")) - 220) // max(1, len(kept)))
        while True:
            capped = [_utf8_truncate(g, per_goal) for g in kept]
            full_entry["node"]["stx"]["pp"], full_entry["node"]["goalsBefore"] = pp_txt, [c[0] for c in capped]
            if pp_trunc or list_trunc or any(c[1] for c in capped):
                full_entry["node"]["truncated"] = True
            entry_sz = len(dumps_bytes(full_entry)) + 1
            if used_bytes + entry_sz <= budget:
                break
            if per_goal <= 16:
                if len(kept) <= 1:
                    break
                kept, list_trunc = kept[: max(1, len(kept) // 2)], True
            else:
                per_goal = max(16, int(per_goal * 0.7))
        selected.append(full_entry)
        used_bytes += entry_sz
    return selected


class Repl:
    def __init__(
        self, *, header: str = "", max_repl_uses: int = -1, launch_spec: Any | None = None, tier: str = "fallback",
        core_rank: int | None = None, cpu_core: int | None = None, anon_rss_max_kb: int = DEFAULT_ANON_RSS_MAX_MB * 1024, uuid: UUID | None = None,
    ) -> None:
        self.uuid, self.header, self.tier = uuid or uuid4(), header, tier
        self.core_rank, self.cpu_core = core_rank, cpu_core
        self.anon_rss_max_kb, self.max_repl_uses, self.launch_spec = anon_rss_max_kb, max_repl_uses, launch_spec
        self.user_queries = self.last_anon_rss_kb = self.consecutive_soft_cancels = self.base_env_id = 0
        self.busy_since = self.idle_since = 0.0
        self.proc: Process | None = None
        self.pid = self._cancel_w_fd = self._inflight_rid = None
        self._stdin = self._stdout = self._stderr = self._inflight_read_task = self._stderr_task = None
        self._closed = self.retire_requested = self.protocol_violation = self.base_initialized = False
        self.retire_reason: str | None = None
        self._inflight_ephemeral_user = self._inflight_soft_safe = False
        self._stderr_chunks: deque[bytes] = deque(maxlen=32)

        self.protocol = str(getattr(launch_spec, "protocol", "pretty_double_newline")) if launch_spec else "pretty_double_newline"
        caps = getattr(launch_spec, "capabilities", None) if launch_spec else None
        self.supports_ephemeral, self.supports_leak_env = bool(getattr(caps, "ephemeral", False)), bool(getattr(caps, "leak_env", False))
        self.supports_rid_echo = bool(getattr(caps, "rid_echo", False) or getattr(caps, "rid", False))
        self.supports_failure_goals = bool(getattr(caps, "failure_goals", False))
        self.supports_cancel_fd = bool(getattr(caps, "cancel_fd", False) and os.environ.get("LEAN_SERVER_COOP_CANCEL", "1") != "0")
        self._rid_salt, self._rid_seq, self._recent_rids = os.urandom(6).hex(), 0, deque(maxlen=8)
        self.stream_limit = int(getattr(launch_spec, "stream_limit", DEFAULT_STREAM_LIMIT)) if launch_spec else DEFAULT_STREAM_LIMIT
        topo = getattr(launch_spec, "topology", None) if launch_spec else None
        self._is_repro_profile = is_repro_profile()
        raw_pool = tuple(getattr(topo, "physical_worker_cpus", ()) or getattr(topo, "cpu_pool_order", ()) or ()) if self._is_repro_profile else tuple(getattr(topo, "cpu_pool_order", ()) or ())
        self.worker_cpus = raw_pool or (tuple(range(os.cpu_count() or 1)) if os.environ.get("LEAN_SERVER_PIN_WORKERS", "1") == "0" else ())
        self._worker_cpus_csv = ",".join(str(c) for c in self.worker_cpus)

    def rebind_cpu(self, core_rank: int | None, cpu_core: int | None) -> None:
        self.core_rank, self.cpu_core = core_rank, cpu_core
        if self.is_running and cpu_core is not None and self.pid is not None:
            set_process_tree_affinity(self.pid, {cpu_core})

    @property
    def exhausted(self) -> bool:
        return self.retire_requested or (self.max_repl_uses >= 0 and self.user_queries >= self.max_repl_uses)

    @property
    def is_running(self) -> bool:
        return (not self._closed) and (self.proc is not None) and (self.proc.returncode is None)

    def _clear_inflight(self) -> None:
        self._inflight_read_task = self._inflight_rid = None
        self._inflight_ephemeral_user = self._inflight_soft_safe = False

    def _maybe_sample_anon_rss(self, elapsed: float) -> None:
        if self.pid is not None and (elapsed > 0.20 or (self.user_queries & 7) == 0 or self.last_anon_rss_kb == 0) and (anon_kb := sample_proc_anon_rss_kb(self.pid)) > 0:
            self.last_anon_rss_kb = anon_kb
            if self.anon_rss_max_kb > 0 and anon_kb > self.anon_rss_max_kb:
                self.retire_requested = True
                if self.retire_reason is None:
                    self.retire_reason = "rss"

    def can_attempt_soft_cancel(self) -> bool:
        t = self._inflight_read_task
        return bool(
            t is not None and (self._cancel_w_fd is not None or t.done()) and self._inflight_ephemeral_user
            and self._inflight_soft_safe and self.consecutive_soft_cancels < 2 and self._inflight_rid is not None
            and self.supports_ephemeral and self.base_initialized and self.is_running and not self.exhausted and not self.protocol_violation
        )

    def send_cancel_signal(self) -> bool:
        if self._inflight_read_task is not None and self._inflight_read_task.done():
            return True
        if self._cancel_w_fd is None or self._inflight_rid is None:
            return False
        frame = dumps_newline_frame({"op": "cancel", "rid": self._inflight_rid}, double_newline=False)
        try:
            return os.write(self._cancel_w_fd, frame) == len(frame)
        except OSError:
            return False

    async def await_soft_cancel_drain(self, grace_s: float) -> bool:
        if (task := self._inflight_read_task) is None:
            return False
        try:
            resp, elapsed = await asyncio.wait_for(task, timeout=grace_s)
        except (asyncio.TimeoutError, asyncio.CancelledError, Exception):
            if not task.done():
                task.cancel()
            self._clear_inflight()
            return False
        self._clear_inflight()
        if not isinstance(resp, dict) or not self.is_running or self.protocol_violation or resp.get("dirty") is True:
            return False
        if not (resp.get("cancelled") is True or (resp.get("env") == self.base_env_id and "message" not in resp)):
            return False
        if (self._stdout is not None and bytes(getattr(self._stdout, "_buffer", b"")).strip()) or not await _verify_linux_proc_quiescent(self.pid, window_s=min(0.04, grace_s * 0.25)):
            return False
        next_csc, saved_q = self.consecutive_soft_cancels + 1, self.user_queries
        try:
            ping_resp, _, _ = await self.send_raw_dict("quiesce", "example : True := trivial", min(0.15, max(0.08, grace_s)))
        except Exception:
            return False
        finally:
            self.user_queries, self.consecutive_soft_cancels = saved_q, next_csc
        if not isinstance(ping_resp, dict) or "message" in ping_resp or any(isinstance(m, dict) and m.get("severity") == "error" for m in (ping_resp.get("messages") or [])):
            return False
        if self._stdout is not None and bytes(getattr(self._stdout, "_buffer", b"")).strip():
            return False
        self.user_queries += 1
        self._maybe_sample_anon_rss(elapsed)
        return True

    async def start(self) -> None:
        loop = asyncio.get_running_loop()
        self._closed = False
        self._stderr_chunks.clear()
        if self.launch_spec is not None:
            raw_args = _strip_dynlib_args(list(self.launch_spec.args)) if self._is_repro_profile else list(self.launch_spec.args)
            cmd = [self.launch_spec.repl_bin, *raw_args]
            if self.tier in ("mathlib", "standby") and self.supports_leak_env and "--leak-env" not in cmd and os.environ.get("LEAN_SERVER_LEAK_ENV", "1") != "0":
                cmd.append("--leak-env")
            cwd, child_env = self.launch_spec.project_dir, dict(self.launch_spec.env)
            if self._is_repro_profile:
                child_env.pop("LEAN_SERVER_PRECOMPILED_SO", None)
            if os.environ.get("LEAN_SERVER_USE_BWRAP", "0") == "1":
                dynlib_ro = tuple([
                    *(raw_args[i + 1] for i, a in enumerate(raw_args[:-1]) if a == "--load-dynlib"),
                    *(a.split("=", 1)[1] for a in raw_args if a.startswith("--load-dynlib=") and a.split("=", 1)[1]),
                ])
                if bwrap := build_bwrap_prefix(
                    project_dir=self.launch_spec.project_dir, repl_bin=self.launch_spec.repl_bin,
                    lean_sysroot=getattr(self.launch_spec, "lean_sysroot", ""), lean_path=child_env.get("LEAN_PATH", ""),
                    ld_library_path=child_env.get("LD_LIBRARY_PATH", ""), extra_ro_paths=dynlib_ro, unshare_pid=False,
                ):
                    cmd = [*bwrap, *cmd]
        else:
            child_env = {k: v for k, v in os.environ.items() if k in ALLOWED_BASE_ENV_KEYS or k.startswith("MIMALLOC_")}
            child_env.setdefault("LEAN_NUM_THREADS", "1")
            direct = os.environ.get("LEAN_SERVER_DIRECT_REPL") == "1" or not ((settings.project_dir / "lakefile.lean").exists() or (settings.project_dir / "lakefile.toml").exists())
            cmd = [str(settings.repl_path)] if direct else ["lake", "env", str(settings.repl_path)]
            cwd = (str(settings.project_dir) if settings.project_dir.exists() else None) if direct else str(settings.project_dir)

        if _TASKSET_BIN is not None and (target_cpus := (str(self.cpu_core) if self.cpu_core is not None else self._worker_cpus_csv)):
            cmd = [_TASKSET_BIN, "-c", target_cpus, *cmd]

        cancel_r = cancel_w = None
        pass_fds: tuple[int, ...] = ()
        if self.supports_cancel_fd and self.supports_rid_echo and os.name == "posix":
            try:
                cancel_r, cancel_w = os.pipe()
                os.set_blocking(cancel_w, False)
                child_env["LEAN_REPL_CANCEL_FD"] = str(cancel_r)
                pass_fds = (cancel_r,)
            except OSError:
                safe_close_fds(cancel_r, cancel_w)
                cancel_r = cancel_w = None
        try:
            self.proc = await asyncio.create_subprocess_exec(
                *cmd, cwd=cwd, env=child_env, stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE, start_new_session=True, pass_fds=pass_fds, limit=self.stream_limit,
            )
        except BaseException:
            safe_close_fds(cancel_w)
            raise
        finally:
            safe_close_fds(cancel_r)

        self._cancel_w_fd, self.pid = cancel_w, self.proc.pid
        self._stdin, self._stdout, self._stderr = self.proc.stdin, self.proc.stdout, self.proc.stderr
        if sys.platform == "linux":
            tr = getattr(self._stdout, "_transport", None)
            pipe_obj = tr.get_extra_info("pipe") if hasattr(tr, "get_extra_info") else None
            if hasattr(pipe_obj, "fileno"):
                for sz in (262144, 131072):
                    try:
                        fcntl.fcntl(pipe_obj.fileno(), _F_SETPIPE_SZ, sz)
                        break
                    except OSError:
                        continue
            try:
                Path(f"/proc/{self.proc.pid}/oom_score_adj").write_bytes(b"500\n")
            except OSError:
                pass
        if self.cpu_core is not None:
            set_process_tree_affinity(self.proc.pid, {self.cpu_core})
        elif self.worker_cpus:
            set_process_tree_affinity(self.proc.pid, set(self.worker_cpus))
        self._stderr_task = loop.create_task(self._drain_stderr())

    async def _drain_stderr(self) -> None:
        if self._stderr is not None:
            try:
                while chunk := await self._stderr.read(4096):
                    self._stderr_chunks.append(chunk)
            except (asyncio.CancelledError, Exception):
                pass

    def _eof_error(self, prefix: str) -> LeanError:
        tail = b"".join(self._stderr_chunks).decode("utf-8", errors="replace").strip()[-4096:] if self._stderr_chunks else ""
        return LeanError(f"{prefix} (rc={self.proc.returncode if self.proc else None}){f': {tail}' if tail else ''}")

    async def send_raw_dict(
        self, snippet_id: str, code: str, timeout: float, *, is_header: bool = False,
        infotree: Infotree | str | None = None, debug: bool = False, force_no_env: bool = False,
    ) -> tuple[CommandResponse | Error, float, Diagnostics | None]:
        it_val = infotree.value if isinstance(infotree, Infotree) else (str(infotree) if infotree else None)
        if it_val == "failure_goals" and not self.supports_failure_goals and not is_header and os.environ.get("LEAN_SERVER_STOCK_FG_TWO_STEP") == "1":
            t0 = asyncio.get_running_loop().time()
            resp, elapsed, diag = await asyncio.wait_for(self._send_core(code=code, is_header=False, infotree=None, debug=debug, force_no_env=force_no_env), timeout=timeout)
            if isinstance(resp, dict) and "message" not in resp:
                has_err = any(isinstance(m, dict) and m.get("severity") == "error" for m in (resp.get("messages") or []))
                if has_err and (rem := timeout - (asyncio.get_running_loop().time() - t0)) > 0.02 and self.is_running and not self.retire_requested:
                    self.user_queries = max(0, self.user_queries - 1)
                    r2, e2, d2 = await asyncio.wait_for(self._send_core(code=code, is_header=False, infotree="original", debug=debug, force_no_env=force_no_env), timeout=rem)
                    if isinstance(r2, dict) and "message" not in r2:
                        r2["infotree"] = project_failure_goals_from_infotree(r2)  # type: ignore[typeddict-item]
                        return r2, round(elapsed + e2, 6), (d2 or diag)
                resp["infotree"] = []
            return resp, elapsed, diag
        return await asyncio.wait_for(self._send_core(code=code, is_header=is_header, infotree=infotree, debug=debug, force_no_env=force_no_env), timeout=timeout)

    async def _read_and_decode_frame(self, stdout: asyncio.StreamReader, expected_rid: str | None, start_time: float, loop: asyncio.AbstractEventLoop) -> tuple[CommandResponse | Error, float]:
        raw = await self._read_response(stdout)
        elapsed = loop.time() - start_time
        try:
            resp: CommandResponse | Error = loads_bytes(raw)
        except Exception as exc:
            self.protocol_violation = self.retire_requested = True
            logger.error("[{}] JSON decode error on frame ({} bytes)", self.uuid.hex[:8], len(raw))
            raise ReplError("JSON decode error") from exc
        if expected_rid is not None:
            got_rid = resp.get("rid") if isinstance(resp, dict) else None
            if got_rid != expected_rid:
                self.retire_requested = True
                if isinstance(got_rid, str) and got_rid in self._recent_rids:
                    raise StaleWorkerFrameError("Stale frame from prior cancelled request on worker")
                self.protocol_violation = True
                logger.error("[{}] REPL frame protocol violation: expected rid={}, got={}", self.uuid.hex[:8], expected_rid, got_rid)
                raise ReplError("REPL frame protocol violation: rid mismatch (forged or desynced stdout frame)")
            resp.pop("rid", None)
        return resp, elapsed

    async def _send_core(self, *, code: str, is_header: bool, infotree: Infotree | str | None, debug: bool, force_no_env: bool) -> tuple[CommandResponse | Error, float, Diagnostics | None]:
        if not self.is_running or self._stdin is None or self._stdout is None or self.pid is None:
            raise ReplError("REPL process not started or shut down")
        stdin, stdout, pid, loop = self._stdin, self._stdout, self.pid, asyncio.get_running_loop()
        ticks_before = _sample_proc_ticks_and_rss(pid)[0] if debug else 0
        input_cmd: dict[str, Any] = {"cmd": code}
        if not force_no_env and not is_header:
            if not self.base_initialized:
                raise ReplError("Attempted user query on uninitialized base environment")
            input_cmd["env"], input_cmd["ephemeral" if self.supports_ephemeral else "gc"] = self.base_env_id, True

        requested_fg = False
        if infotree:
            it_val = infotree.value if isinstance(infotree, Infotree) else str(infotree)
            requested_fg = it_val == "failure_goals"
            input_cmd["infotree"] = ("failure_goals" if self.supports_failure_goals else "original") if requested_fg else it_val

        expected_rid: str | None = None
        if self.supports_rid_echo:
            self._rid_seq += 1
            expected_rid = input_cmd["rid"] = f"{self._rid_salt}-{self._rid_seq}"
            self._recent_rids.append(expected_rid)

        start = loop.time()
        try:
            stdin.write(dumps_newline_frame(input_cmd, double_newline=True))
            await stdin.drain()
        except BrokenPipeError as exc:
            raise self._eof_error("Lean process broken pipe") from exc
        except Exception as exc:
            raise LeanError(f"Failed to write to REPL stdin: {exc}") from exc

        read_task = loop.create_task(self._read_and_decode_frame(stdout, expected_rid, start, loop))
        read_task.add_done_callback(lambda t: None if t.cancelled() else t.exception() and None)
        self._inflight_read_task, self._inflight_rid = read_task, expected_rid
        self._inflight_ephemeral_user = not is_header and not force_no_env and self.supports_ephemeral
        self._inflight_soft_safe = _SOFT_CANCEL_UNSAFE_RE.search(code) is None

        resp, elapsed = await asyncio.shield(read_task)
        self._clear_inflight()
        if isinstance(resp, dict) and (resp.get("cancelled") is True or resp.get("dirty") is True):
            self.retire_requested = True
            raise StaleWorkerFrameError("Unexpected cancelled or dirty frame on active request")
        if requested_fg and isinstance(resp, dict) and "message" not in resp:
            if self.supports_failure_goals:
                if not isinstance(resp.get("infotree"), list):
                    resp["infotree"] = []
            else:
                resp["infotree"] = project_failure_goals_from_infotree(resp)  # type: ignore[typeddict-item]
        if is_header and isinstance(resp, dict) and isinstance(resp.get("env"), int):
            self.base_env_id, self.base_initialized = resp["env"], True
        if not is_header:
            self.consecutive_soft_cancels = 0
            self.user_queries += 1
            self._maybe_sample_anon_rss(elapsed)

        diagnostics: Diagnostics | None = None
        if debug:
            ticks_after, rss_after = _sample_proc_ticks_and_rss(pid)
            cpu_delta = max(0.0, (ticks_after - ticks_before) / _CLK_TCK)
            diagnostics = {
                "repl_uuid": str(self.uuid), "cpu_max": round((cpu_delta / elapsed * 100.0) if elapsed > 1e-6 else 0.0, 2),
                "cpu_ms": round(cpu_delta * 1000.0, 3), "memory_max": rss_after,
                **({"heartbeats": resp["heartbeats"]} if (isinstance(resp, dict) and isinstance(resp.get("heartbeats"), int)) else {}),
            }  # type: ignore[assignment]
        return resp, round(elapsed, 6), diagnostics

    async def _read_response(self, stdout: asyncio.StreamReader) -> bytes:
        try:
            if self.protocol == "ndjson":
                while True:
                    if not (line := await stdout.readline()):
                        raise self._eof_error("Lean REPL EOF")
                    if stripped := line.strip():
                        if not line.endswith(b"\n") and not (stripped.startswith(b"{") and stripped.endswith(b"}")):
                            raise self._eof_error("Lean REPL terminated mid-response")
                        return stripped
            while True:
                if stripped := (await stdout.readuntil(b"\n\n")).strip():
                    return stripped
        except asyncio.IncompleteReadError as exc:
            if (stripped := exc.partial.strip()).startswith(b"{") and stripped.endswith(b"}"):
                return stripped
            raise self._eof_error("Lean REPL terminated mid-response") from exc
        except (asyncio.LimitOverrunError, ValueError) as exc:
            if isinstance(exc, asyncio.LimitOverrunError) or "exceed the limit" in str(exc):
                raise LeanError(f"Lean REPL output exceeded StreamReader limit ({self.stream_limit} bytes)") from exc
            raise LeanError(f"Failed to read from REPL stdout: {exc}") from exc
        except LeanError:
            raise
        except Exception as exc:
            raise LeanError(f"Failed to read from REPL stdout: {exc}") from exc

    async def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        if self._inflight_read_task is not None and not self._inflight_read_task.done():
            self._inflight_read_task.cancel()
        self._clear_inflight()
        safe_close_fds(self._cancel_w_fd)
        self._cancel_w_fd = None
        if self._stderr_task is not None:
            self._stderr_task.cancel()
            self._stderr_task = None
        if self._stdin is not None:
            try:
                self._stdin.close()
            except Exception:
                pass
        if self.pid is not None:
            for killer in (lambda p: os.killpg(p, signal.SIGKILL), lambda p: os.kill(p, signal.SIGKILL)):
                try:
                    killer(self.pid)
                    break
                except OSError:
                    continue
        if self.proc is not None:
            try:
                await self.proc.wait()
            except Exception:
                pass
