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
_SORRY_WARN_SNIPPETS = ("declaration uses 'sorry'", "declaration uses `sorry`", "using '#exit' to interrupt Lean", "using 'exit' to interrupt Lean")
_KNOWN_NON_ERROR_SEVERITIES = frozenset({"info", "information", "warning", "trace"})
_STAT_KEYS = (
    "hits", "misses", "singleflight_coalesced", "singleflight_cancelled", "bypassed",
    "ineligible", "oversized_skipped", "stale_gen_skipped", "stores", "evictions",
    "uncacheable_errors", "timeout_budget_rejected",
)


class FlightState(str, Enum):
    QUEUED = "queued"
    EXECUTING = "executing"
    COMPLETED = "completed"
    CANCELLING = "cancelling"
    ABORTED = "aborted"


def is_deterministic_for_cache(code: str) -> bool:
    return not has_command_side_effects(code)


def summarize_lean_payload(payload: dict[str, Any]) -> tuple[bool, int]:
    has_err = (not is_valid_env_id(payload.get("env"))) or ("message" in payload) or (payload.get("cancelled") is True) or (payload.get("dirty") is True)
    has_sorry_warn = False
    for m in payload.get("messages") or []:
        if not isinstance(m, dict):
            has_err = True
        else:
            if (sev := str(m.get("severity") or "").strip().lower()) == "error" or sev not in _KNOWN_NON_ERROR_SEVERITIES:
                has_err = True
            if any(w in str(m.get("data") or "") for w in _SORRY_WARN_SNIPPETS):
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
    return {
        "ts": round(time.time(), 4), "endpoint": endpoint, "batch_size": len(results), "wall_ms": round(wall_ms, 3), "lean_exec_ms": round(lean_exec_ms, 3),
        "cache_status": cache_status, "bypass_cache": bypass_cache, "import_policy": import_policy, "promoted": promoted_cnt, "timeout_s": timeout_s,
        "infotree": getattr(infotree, "value", str(infotree)) if infotree is not None else None, "errors": err_cnt, "sorries": sorry_cnt,
        "lean_version": lean_version, "fingerprint": fingerprint,
    }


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
    def enabled(self) -> bool:
        return self.cache_enabled or self.singleflight_enabled

    @enabled.setter
    def enabled(self, val: bool) -> None:
        self.cache_enabled = self.singleflight_enabled = bool(val)

    def clear(self) -> None:
        self.generation, self.current_bytes = self.generation + 1, 0
        self._lru.clear()
        self._inflight.clear()

    async def close_and_join(self, timeout: float = 5.0) -> None:
        self.generation, self.current_bytes = self.generation + 1, 0
        self._lru.clear()
        tasks: list[asyncio.Task[Any]] = []
        for flight in list(self._inflight.values()):
            flight.cancelled = True
            flight.state = FlightState.ABORTED
            if flight.task is not None:
                tasks.append(flight.task)
        self._inflight.clear()
        tasks.extend(self._cancelling_tasks)
        uniq = list(dict.fromkeys(tasks))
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
        return {
            **vars(self.stats),
            "entries": len(self._lru),
            "bytes": self.current_bytes,
            "inflight_keys": len(self._inflight),
            "cancelling_tasks": len(self._cancelling_tasks),
            "generation": self.generation,
            "cache_enabled": int(self.cache_enabled),
            "singleflight_enabled": int(self.singleflight_enabled),
        }

    def _prepare_and_store(self, key: bytes, res: RawVerifyOutcome, can_store: bool) -> _PrepTuple:
        exec_s = max(0.0, float(res.exec_s))
        pos_shifted = bool(res.positions_shifted)
        diag = res.diagnostics
        hb: int | None = None
        if isinstance(res.payload, dict) and isinstance(res.payload.get("heartbeats"), int):
            hb = int(res.payload["heartbeats"])
        elif isinstance(diag, dict) and isinstance(diag.get("heartbeats"), int):
            hb = int(diag["heartbeats"])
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

    async def execute(
        self,
        *,
        key: bytes,
        header_line_count: int = 0,
        timeout: float | None,
        bypass_cache: bool,
        eligible: bool = True,
        return_raw_bytes: bool = False,
        queue_timeout: float | None = None,
        wall_deadline: float | None = None,
        compute_fn: Callable[..., Awaitable[RawVerifyOutcome]],
        pass_flight: bool = False,
        out_meta: FlightMeta | None = None,
    ) -> tuple[Any, str]:
        eff_to = min(timeout, self.server_max_timeout) if timeout is not None else self.server_max_timeout
        raw_ok = return_raw_bytes and header_line_count == 0

        def _fill_meta(exec_s: float, pos_shifted: bool, hb: int | None, diag: dict[str, Any] | None) -> None:
            if out_meta is not None:
                out_meta.exec_s = exec_s
                out_meta.positions_shifted = pos_shifted
                out_meta.heartbeats = hb
                out_meta.diagnostics = diag

        async def _call_direct() -> RawVerifyOutcome:
            if pass_flight:
                detached = InflightFlight(key=key, generation=self.generation)
                return await compute_fn(detached)
            return await asyncio.wait_for(compute_fn(), timeout=eff_to)

        if bypass_cache or not self.enabled or not eligible:
            self.stats.bypassed += int(bypass_cache or not self.enabled)
            self.stats.ineligible += int(not (bypass_cache or not self.enabled))
            res_direct = await _call_direct()
            hb_dir = int(res_direct.payload["heartbeats"]) if (isinstance(res_direct.payload, dict) and isinstance(res_direct.payload.get("heartbeats"), int)) else None
            _fill_meta(res_direct.exec_s, res_direct.positions_shifted, hb_dir, res_direct.diagnostics)
            if raw_ok and res_direct.is_cacheable:
                clean_d, raw_d, he_d, sc_d, _, ex_d, ps_d, hb_d, dg_d = self._prepare_and_store(key, res_direct, False)
                if raw_d is not None:
                    return CachedRawResult(raw_d, he_d, sc_d, ex_d, ps_d, hb_d, dg_d), "BYPASS"
                return apply_line_offset(clean_d, header_line_count), "BYPASS"
            return apply_line_offset(res_direct.payload, header_line_count), "BYPASS"

        if self.cache_enabled and (cached := self._lru.get(key)) is not None:
            raw_b, has_err, sorry_cnt, cached_exec_s, cached_shifted, cached_hb = cached
            if timeout is not None and cached_exec_s > timeout:
                self.stats.timeout_budget_rejected += 1
                raise LeanExecTimeoutError(f"Lean REPL command timed out in {timeout} seconds")
            self._lru.move_to_end(key)
            self.stats.hits += 1
            _fill_meta(cached_exec_s, cached_shifted, cached_hb, None)
            if raw_ok:
                return CachedRawResult(raw_b, has_err, sorry_cnt, cached_exec_s, cached_shifted, cached_hb, None), "HIT"
            return apply_line_offset(loads_bytes(raw_b), header_line_count), "HIT"

        if not self.singleflight_enabled:
            self.stats.misses += 1
            miss_gen = self.generation
            res_miss = await _call_direct()
            clean, raw, has_err, sorry_cnt, cacheable, exec_s, pos_shifted, hb, diag = self._prepare_and_store(key, res_miss, self.generation == miss_gen)
            _fill_meta(exec_s, pos_shifted, hb, diag)
            if raw_ok and cacheable and raw is not None:
                return CachedRawResult(raw, has_err, sorry_cnt, exec_s, pos_shifted, hb, diag), "MISS"
            return apply_line_offset(clean, header_line_count), "MISS"

        flight = self._inflight.get(key)
        live = flight is not None and not flight.cancelled and flight.task is not None and not flight.task.done()
        if live and flight is not None and flight.generation == self.generation and flight.active_waiters < self.max_waiters_per_key:
            flight.active_waiters, flight.total_waiters = flight.active_waiters + 1, flight.total_waiters + 1
            self.stats.singleflight_coalesced += 1
            status = "COALESCE"
        elif (flight is None and len(self._inflight) >= self.max_inflight_keys) or (live and flight is not None and flight.active_waiters >= self.max_waiters_per_key):
            self.stats.ineligible += 1
            res_ov = await _call_direct()
            return apply_line_offset(res_ov.payload, header_line_count), "BYPASS"
        else:
            self.stats.misses += 1
            status, f_gen = "MISS", self.generation
            holder = InflightFlight(key=key, generation=f_gen)
            if not pass_flight:
                holder.mark_executing()

            async def _runner() -> _PrepTuple:
                try:
                    if pass_flight:
                        res = await compute_fn(holder)
                    else:
                        res = await asyncio.wait_for(compute_fn(), timeout=self.server_max_timeout)
                    can_store = (not holder.cancelled) and self.generation == f_gen and (self._inflight.get(key) is holder)
                    prep = self._prepare_and_store(key, res, can_store)
                    holder.meta = FlightMeta(exec_s=prep[5], positions_shifted=prep[6], diagnostics=prep[8], heartbeats=prep[7])
                    holder.state = FlightState.COMPLETED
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
                    rem_wall = wall_deadline - time.monotonic()
                    if rem_wall <= 0:
                        raise QueueTimeoutError("Request deadline expired while waiting in queue")
                    q_lim = rem_wall if q_lim is None else min(q_lim, rem_wall)
                wait_exec = asyncio.create_task(flight.exec_started.wait())
                wait_task = asyncio.shield(flight.task)
                try:
                    done, _ = await asyncio.wait({wait_exec, wait_task}, timeout=q_lim, return_when=asyncio.FIRST_COMPLETED)
                finally:
                    if not wait_exec.done():
                        wait_exec.cancel()
                if not done:
                    raise QueueTimeoutError(f"Timed out after {round(q_lim or 0.0, 3)}s waiting in queue for Lean worker")

            if flight.task.done():
                prep_res = flight.task.result()
            else:
                if pass_flight and flight.exec_started_at > 0.0:
                    exec_elapsed = max(0.0, time.monotonic() - flight.exec_started_at)
                    base_exec_budget = timeout if timeout is not None else self.server_max_timeout
                    rem_exec = base_exec_budget - exec_elapsed
                else:
                    rem_exec = eff_to
                if wall_deadline is not None:
                    rem_exec = min(rem_exec, wall_deadline - time.monotonic())
                if rem_exec <= 0.0:
                    flight.timed_out_waiters += 1
                    raise LeanExecTimeoutError(f"Lean REPL command timed out in {timeout if timeout is not None else eff_to} seconds")
                try:
                    prep_res = await asyncio.wait_for(asyncio.shield(flight.task), timeout=rem_exec)
                except asyncio.TimeoutError:
                    flight.timed_out_waiters += 1
                    raise LeanExecTimeoutError(f"Lean REPL command timed out in {timeout if timeout is not None else eff_to} seconds") from None
        finally:
            flight.active_waiters -= 1
            if flight.active_waiters <= 0 and not flight.task.done():
                flight.cancelled = True
                flight.state = FlightState.CANCELLING
                if self._inflight.get(key) is flight:
                    del self._inflight[key]
                self._cancelling_tasks.add(flight.task)
                flight.task.cancel()
                self.stats.singleflight_cancelled += 1

        clean, raw, has_err, sorry_cnt, cacheable, exec_s, pos_shifted, hb, diag = prep_res
        if cacheable and timeout is not None and exec_s > timeout:
            self.stats.timeout_budget_rejected += 1
            raise LeanExecTimeoutError(f"Lean REPL command timed out in {timeout} seconds")
        _fill_meta(exec_s, pos_shifted, hb, diag if status == "MISS" else None)
        if raw_ok and cacheable and raw is not None:
            return CachedRawResult(raw, has_err, sorry_cnt, exec_s, pos_shifted, hb, diag if status == "MISS" else None), status
        return apply_line_offset(clean if (flight.total_waiters <= 1 and status == "MISS") else loads_bytes(raw or dumps_bytes(clean)), header_line_count), status
