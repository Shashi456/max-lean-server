"""Byte-bounded content cache, refcounted singleflight coalescer, and batch trace summarizer."""

from __future__ import annotations

import asyncio
from collections import OrderedDict
from dataclasses import dataclass, field
from enum import Enum
import hashlib
import time
from types import SimpleNamespace
from typing import Any, Awaitable, Callable

from .header_parser import has_command_side_effects
from .settings import LeanExecTimeoutError, QueueTimeoutError, dumps_bytes, is_valid_env_id, loads_bytes

SEMANTICS_VERSION = 4
_VOLATILE_KEYS = ("id", "custom_id", "diagnostics", "repl_uuid", "time")
_SORRY_WARN_SNIPPETS = ("declaration uses 'sorry'", "declaration uses `sorry`", "declaration uses \u2018sorry\u2019", "using '#exit' to interrupt Lean", "using 'exit' to interrupt Lean")
_KNOWN_NON_ERROR_SEVERITIES = frozenset({"info", "information", "warning", "trace"})
_STAT_KEYS = ("hits", "misses", "singleflight_coalesced", "singleflight_cancelled", "bypassed", "ineligible", "oversized_skipped", "stale_gen_skipped", "stores", "evictions", "uncacheable_errors", "timeout_budget_rejected")


class FlightState(str, Enum):
    QUEUED, EXECUTING, COMPLETED, CANCELLING, ABORTED = "queued", "executing", "completed", "cancelling", "aborted"


def is_deterministic_for_cache(code: str) -> bool:
    return not has_command_side_effects(code)


def _extract_heartbeats(payload: Any, diag: dict[str, Any] | None = None) -> int | None:
    return next((int(src["heartbeats"]) for src in (payload, diag) if isinstance(src, dict) and isinstance(src.get("heartbeats"), int)), None)


def summarize_lean_payload(payload: dict[str, Any]) -> tuple[bool, int]:
    has_err = (not is_valid_env_id(payload.get("env"))) or ("message" in payload) or (payload.get("cancelled") is True) or (payload.get("dirty") is True)
    has_sorry_warn = False
    for m in payload.get("messages") or []:
        if not isinstance(m, dict):
            has_err = True
        else:
            if (sev := str(m.get("severity") or "").strip().lower()) == "error" or sev not in _KNOWN_NON_ERROR_SEVERITIES:
                has_err = True
            elif sev == "warning" and any(w in str(m.get("data") or "") for w in _SORRY_WARN_SNIPPETS):
                has_sorry_warn = True
    sorry_cnt = len(sorries) if isinstance(sorries := payload.get("sorries"), list) else 0
    return has_err, (1 if (sorry_cnt == 0 and has_sorry_warn) else sorry_cnt)


def build_batch_trace_event(*, endpoint: str, results: list[dict[str, Any]], cache_status: str, wall_ms: float, lean_exec_ms: float, timeout_s: float, infotree: Any | None, bypass_cache: bool, import_policy: str, lean_version: str, fingerprint: str) -> dict[str, Any]:
    err_cnt = sorry_cnt = promoted_cnt = 0
    for item in results:
        promoted_cnt += int(bool(item.get("header_promoted")))
        if item.get("error") is not None:
            err_cnt += 1
        elif "_trace_has_err" in item:
            err_cnt, sorry_cnt = err_cnt + int(bool(item.get("_trace_has_err"))), sorry_cnt + int(item.get("_trace_sorries") or 0)
        elif isinstance(resp := item.get("response"), dict):
            has_err, s_cnt = summarize_lean_payload(resp)
            err_cnt, sorry_cnt = err_cnt + int(has_err), sorry_cnt + s_cnt
    return {"ts": round(time.time(), 4), "endpoint": endpoint, "batch_size": len(results), "wall_ms": round(wall_ms, 3), "lean_exec_ms": round(lean_exec_ms, 3), "cache_status": cache_status, "bypass_cache": bypass_cache, "import_policy": import_policy, "promoted": promoted_cnt, "timeout_s": timeout_s, "infotree": getattr(infotree, "value", str(infotree)) if infotree is not None else None, "errors": err_cnt, "sorries": sorry_cnt, "lean_version": lean_version, "fingerprint": fingerprint}


def make_cache_key(workspace_fingerprint: str, canonical_header: str, body: str, infotree_type: str | None = None, all_tactics: bool = False, extra_options: str = "") -> bytes:
    h = hashlib.blake2b(digest_size=16)
    for part in (workspace_fingerprint, canonical_header, body, infotree_type or "", "1" if all_tactics else "0", extra_options):
        enc = part.encode("utf-8", errors="surrogatepass")
        h.update(len(enc).to_bytes(8, "little") + enc)
    return h.digest()


def apply_line_offset(payload: dict[str, Any], line_offset: int) -> dict[str, Any]:
    if line_offset == 0:
        return payload
    if payload.get("infotree") is not None:
        raise ValueError("Cannot post-shift line numbers when `infotree` is present; use `line_aligned_body`.")
    for list_key in ("messages", "sorries", "tactics"):
        for item in (payload.get(list_key) if isinstance(payload.get(list_key), list) else ()):
            if isinstance(item, dict):
                for pos_key in ("pos", "endPos"):
                    if isinstance(pos := item.get(pos_key), dict) and isinstance(pos.get("line"), int):
                        pos["line"] += line_offset
    return payload


@dataclass(frozen=True, slots=True)
class RawVerifyOutcome:
    payload: dict[str, Any]
    is_cacheable: bool
    exec_s: float = 0.0
    positions_shifted: bool = False
    diagnostics: dict[str, Any] | None = None


@dataclass(slots=True)
class FlightMeta:
    exec_s: float = 0.0
    positions_shifted: bool = False
    diagnostics: dict[str, Any] | None = None
    heartbeats: int | None = None


@dataclass(frozen=True, slots=True)
class CachedRawResult:
    raw_bytes: bytes
    has_err: bool
    sorry_cnt: int
    exec_s: float
    positions_shifted: bool
    heartbeats: int | None = None
    diagnostics: dict[str, Any] | None = None


_PrepTuple = tuple[dict[str, Any], bytes | None, bool, int, bool, float, bool, int | None, dict[str, Any] | None]


@dataclass(slots=True)
class InflightFlight:
    key: bytes
    generation: int
    task: asyncio.Task[_PrepTuple] | None = None
    state: FlightState = FlightState.QUEUED
    exec_started: asyncio.Event = field(default_factory=asyncio.Event)
    exec_started_at: float = 0.0
    meta: FlightMeta = field(default_factory=FlightMeta)
    active_waiters: int = 1
    total_waiters: int = 1
    cancelled: bool = False
    timed_out_waiters: int = 0
    shared: bool = False

    def mark_executing(self) -> None:
        if not self.exec_started.is_set():
            self.exec_started_at = time.monotonic()
            if self.state == FlightState.QUEUED:
                self.state = FlightState.EXECUTING
            self.exec_started.set()


class VerificationCacheSingleflight:
    def __init__(self, max_entries: int = 65536, max_bytes: int = 256 * 1024 * 1024, max_entry_bytes: int = 2 * 1024 * 1024, max_inflight_keys: int = 4096, max_waiters_per_key: int = 512, server_max_timeout: float = 300.0, enabled: bool = True, cache_enabled: bool | None = None, singleflight_enabled: bool | None = None) -> None:
        self.max_entries, self.max_bytes, self.max_entry_bytes = max_entries, max_bytes, max_entry_bytes
        self.max_inflight_keys, self.max_waiters_per_key, self.server_max_timeout = max_inflight_keys, max_waiters_per_key, server_max_timeout
        self.cache_enabled = enabled if cache_enabled is None else bool(cache_enabled)
        self.singleflight_enabled = enabled if singleflight_enabled is None else bool(singleflight_enabled)
        self._lru: OrderedDict[bytes, tuple[bytes, bool, int, float, bool, int | None]] = OrderedDict()
        self.current_bytes = self.generation = 0
        self._inflight: dict[bytes, InflightFlight] = {}
        self._cancelling_tasks: set[asyncio.Task[Any]] = set()
        self.stats: Any = SimpleNamespace(**dict.fromkeys(_STAT_KEYS, 0))

    @property
    def enabled(self) -> bool: return self.cache_enabled or self.singleflight_enabled
    @enabled.setter
    def enabled(self, val: bool) -> None: self.cache_enabled = self.singleflight_enabled = bool(val)

    def clear(self) -> None:
        self.generation, self.current_bytes = self.generation + 1, 0
        self._lru.clear()
        self._inflight.clear()

    async def close_and_join(self, timeout: float = 5.0) -> None:
        self.generation, self.current_bytes = self.generation + 1, 0
        self._lru.clear()
        tasks = []
        for flight in list(self._inflight.values()):
            flight.cancelled, flight.state = True, FlightState.ABORTED
            if flight.task is not None:
                tasks.append(flight.task)
        self._inflight.clear()
        uniq = list(dict.fromkeys([*tasks, *self._cancelling_tasks]))
        for t in uniq:
            if not t.done():
                t.cancel()
        if uniq:
            try:
                await asyncio.wait_for(asyncio.gather(*uniq, return_exceptions=True), timeout=max(0.1, timeout))
            except asyncio.TimeoutError:
                pass
        self._cancelling_tasks.clear()

    def get_stats(self) -> dict[str, int]:
        return {**vars(self.stats), "entries": len(self._lru), "bytes": self.current_bytes, "inflight_keys": len(self._inflight), "cancelling_tasks": len(self._cancelling_tasks), "generation": self.generation, "cache_enabled": int(self.cache_enabled), "singleflight_enabled": int(self.singleflight_enabled)}

    def _prepare_and_store(self, key: bytes, res: RawVerifyOutcome, can_store: bool) -> _PrepTuple:
        exec_s, pos_shifted, diag = max(0.0, float(res.exec_s)), bool(res.positions_shifted), res.diagnostics
        hb = _extract_heartbeats(res.payload, diag)
        if not res.is_cacheable:
            self.stats.uncacheable_errors += 1
            return res.payload, None, True, 0, False, exec_s, pos_shifted, hb, diag
        clean = res.payload if not any(k in res.payload for k in _VOLATILE_KEYS) else {k: v for k, v in res.payload.items() if k not in _VOLATILE_KEYS}
        has_err, sorry_cnt = summarize_lean_payload(clean)
        raw = dumps_bytes(clean)
        if self.cache_enabled:
            if not can_store:
                self.stats.stale_gen_skipped += 1
            elif self.max_entries > 0 and self.max_bytes > 0:
                if (sz := len(raw)) > self.max_entry_bytes or sz > self.max_bytes:
                    self.stats.oversized_skipped += 1
                else:
                    if (old := self._lru.pop(key, None)) is not None:
                        self.current_bytes -= len(old[0])
                    else:
                        self.stats.stores += 1
                    self._lru[key] = (raw, has_err, sorry_cnt, exec_s, pos_shifted, hb)
                    self.current_bytes += sz
                    while len(self._lru) > self.max_entries or self.current_bytes > self.max_bytes:
                        self.current_bytes -= len(self._lru.popitem(last=False)[1][0])
                        self.stats.evictions += 1
        return clean, raw, has_err, sorry_cnt, True, exec_s, pos_shifted, hb, diag

    async def execute(self, *, key: bytes, header_line_count: int = 0, timeout: float | None, bypass_cache: bool, eligible: bool = True, return_raw_bytes: bool = False, queue_timeout: float | None = None, wall_deadline: float | None = None, compute_fn: Callable[..., Awaitable[RawVerifyOutcome]], pass_flight: bool = False, out_meta: FlightMeta | None = None) -> tuple[Any, str]:
        eff_to, raw_ok = (min(timeout, self.server_max_timeout) if timeout is not None else self.server_max_timeout), (return_raw_bytes and header_line_count == 0)

        def _finish(clean: dict[str, Any] | None, raw: bytes | None, has_err: bool, sorry_cnt: int, cacheable: bool, exec_s: float, pos_shifted: bool, hb: int | None, diag: dict[str, Any] | None, status: str, *, clone: bool = False) -> tuple[Any, str]:
            if out_meta is not None:
                out_meta.exec_s, out_meta.positions_shifted, out_meta.heartbeats, out_meta.diagnostics = exec_s, pos_shifted, hb, diag
            if raw_ok and cacheable and raw is not None:
                return CachedRawResult(raw, has_err, sorry_cnt, exec_s, pos_shifted, hb, diag), status
            return apply_line_offset(loads_bytes(raw or dumps_bytes(clean)) if (clone or clean is None) else clean, header_line_count), status

        async def _call_direct() -> RawVerifyOutcome:
            if pass_flight:
                return await compute_fn(InflightFlight(key=key, generation=self.generation, shared=False))
            direct_to = eff_to
            if wall_deadline is not None:
                if (rem_d := wall_deadline - time.monotonic()) <= 0.0:
                    raise QueueTimeoutError("Request deadline expired before Lean execution")
                direct_to = min(direct_to, rem_d)
            return await asyncio.wait_for(compute_fn(), timeout=direct_to)

        def _finish_direct(res_d: RawVerifyOutcome) -> tuple[Any, str]:
            if raw_ok and res_d.is_cacheable:
                return _finish(*self._prepare_and_store(key, res_d, False), "BYPASS")
            return _finish(res_d.payload, None, False, 0, False, res_d.exec_s, res_d.positions_shifted, _extract_heartbeats(res_d.payload, res_d.diagnostics), res_d.diagnostics, "BYPASS")

        if bypass_cache or not self.enabled or not eligible:
            self.stats.bypassed += int(bypass_cache or not self.enabled)
            self.stats.ineligible += int(not (bypass_cache or not self.enabled))
            return _finish_direct(await _call_direct())

        if self.cache_enabled and (cached := self._lru.get(key)) is not None:
            raw_b, has_err, sorry_cnt, cached_exec_s, cached_shifted, cached_hb = cached
            if timeout is not None and cached_exec_s > timeout:
                self.stats.timeout_budget_rejected += 1
                raise LeanExecTimeoutError(f"Lean REPL command timed out in {timeout} seconds")
            self._lru.move_to_end(key)
            self.stats.hits += 1
            return _finish(None, raw_b, has_err, sorry_cnt, True, cached_exec_s, cached_shifted, cached_hb, None, "HIT")

        if not self.singleflight_enabled:
            self.stats.misses += 1
            miss_gen = self.generation
            return _finish(*self._prepare_and_store(key, await _call_direct(), self.generation == miss_gen), "MISS")

        flight = self._inflight.get(key)
        live = flight is not None and not flight.cancelled and flight.task is not None and not flight.task.done()
        if live and flight is not None and flight.generation == self.generation and flight.active_waiters < self.max_waiters_per_key:
            flight.active_waiters, flight.total_waiters, status = flight.active_waiters + 1, flight.total_waiters + 1, "COALESCE"
            self.stats.singleflight_coalesced += 1
        elif (flight is None and len(self._inflight) >= self.max_inflight_keys) or (live and flight is not None and flight.active_waiters >= self.max_waiters_per_key):
            self.stats.ineligible += 1
            return _finish_direct(await _call_direct())
        else:
            self.stats.misses += 1
            status, f_gen, holder = "MISS", self.generation, InflightFlight(key=key, generation=self.generation, shared=True)
            if not pass_flight:
                holder.mark_executing()

            async def _runner() -> _PrepTuple:
                try:
                    res = await (compute_fn(holder) if pass_flight else asyncio.wait_for(compute_fn(), timeout=self.server_max_timeout))
                    prep = self._prepare_and_store(key, res, (not holder.cancelled) and self.generation == f_gen and (self._inflight.get(key) is holder))
                    holder.meta, holder.state = FlightMeta(exec_s=prep[5], positions_shifted=prep[6], diagnostics=prep[8], heartbeats=prep[7]), FlightState.COMPLETED
                    return prep
                except BaseException:
                    holder.state = FlightState.ABORTED
                    raise
                finally:
                    if not holder.exec_started.is_set():
                        holder.exec_started.set()
                    if self._inflight.get(key) is holder:
                        del self._inflight[key]

            task = asyncio.create_task(_runner())
            task.add_done_callback(lambda t: (self._cancelling_tasks.discard(t), None if t.cancelled() else t.exception()))
            holder.task = task
            flight = self._inflight[key] = holder

        assert flight.task is not None
        try:
            if pass_flight and not flight.exec_started.is_set() and not flight.task.done():
                q_lim = queue_timeout
                if wall_deadline is not None:
                    if (rem_wall := wall_deadline - time.monotonic()) <= 0:
                        raise QueueTimeoutError("Request deadline expired while waiting in queue")
                    q_lim = rem_wall if q_lim is None else min(q_lim, rem_wall)
                wait_exec = asyncio.create_task(flight.exec_started.wait())
                try:
                    done, _ = await asyncio.wait({wait_exec, asyncio.shield(flight.task)}, timeout=q_lim, return_when=asyncio.FIRST_COMPLETED)
                finally:
                    if not wait_exec.done():
                        wait_exec.cancel()
                if not done:
                    raise QueueTimeoutError(f"Timed out after {round(q_lim or 0.0, 3)}s waiting in queue for Lean worker")
            if flight.task.done():
                prep_res = flight.task.result()
            else:
                rem_exec = ((timeout if timeout is not None else self.server_max_timeout) - max(0.0, time.monotonic() - flight.exec_started_at)) if (pass_flight and flight.exec_started_at > 0.0) else eff_to
                if wall_deadline is not None:
                    rem_exec = min(rem_exec, wall_deadline - time.monotonic())
                to_label = timeout if timeout is not None else eff_to
                if rem_exec <= 0.0:
                    flight.timed_out_waiters += 1
                    raise LeanExecTimeoutError(f"Lean REPL command timed out in {to_label} seconds")
                try:
                    prep_res = await asyncio.wait_for(asyncio.shield(flight.task), timeout=rem_exec)
                except asyncio.TimeoutError:
                    flight.timed_out_waiters += 1
                    raise LeanExecTimeoutError(f"Lean REPL command timed out in {to_label} seconds") from None
        finally:
            flight.active_waiters -= 1
            if flight.active_waiters <= 0 and not flight.task.done():
                flight.cancelled, flight.state = True, FlightState.CANCELLING
                if self._inflight.get(key) is flight:
                    del self._inflight[key]
                self._cancelling_tasks.add(flight.task)
                flight.task.cancel()
                self.stats.singleflight_cancelled += 1

        clean, raw, has_err, sorry_cnt, cacheable, exec_s, pos_shifted, hb, diag = prep_res
        if cacheable and timeout is not None and exec_s > timeout:
            self.stats.timeout_budget_rejected += 1
            raise LeanExecTimeoutError(f"Lean REPL command timed out in {timeout} seconds")
        return _finish(clean, raw, has_err, sorry_cnt, cacheable, exec_s, pos_shifted, hb, diag if status == "MISS" else None, status, clone=not (flight.total_waiters <= 1 and status == "MISS"))
