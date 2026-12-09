"""Byte-bounded content cache and refcounted singleflight coalescer."""

from __future__ import annotations

import asyncio
from collections import OrderedDict
from dataclasses import dataclass
import hashlib
import json
import math
from typing import Any, Awaitable, Callable, Dict, Optional, Set, Tuple

try:
    import orjson as _orjson
except ImportError:  # pragma: no cover - clean stdlib fallback locally
    _orjson = None  # type: ignore[assignment]


def _dumps_bytes(obj: Dict[str, Any]) -> bytes:
    if _orjson is not None:
        return _orjson.dumps(obj)
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def _loads_bytes(data: bytes) -> Dict[str, Any]:
    if _orjson is not None:
        return _orjson.loads(data)
    return json.loads(data.decode("utf-8"))


_VOLATILE_KEYS = ("id", "custom_id", "diagnostics", "repl_uuid", "time")


def sanitize_cacheable_payload(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Strip per-request volatile metadata (IDs, timings, worker UUIDs) before caching."""
    if not any(k in payload for k in _VOLATILE_KEYS):
        return payload
    return {k: v for k, v in payload.items() if k not in _VOLATILE_KEYS}


@dataclass(slots=True)
class CacheStats:
    hits: int = 0
    misses: int = 0
    singleflight_coalesced: int = 0
    singleflight_cancelled: int = 0
    bypassed: int = 0
    ineligible: int = 0
    oversized_skipped: int = 0
    stale_gen_skipped: int = 0
    stores: int = 0
    evictions: int = 0
    uncacheable_errors: int = 0

    def snapshot(
        self,
        current_entries: int,
        current_bytes: int,
        inflight_keys: int,
        cancelling_tasks: int,
        generation: int,
    ) -> Dict[str, int]:
        return {
            "hits": self.hits,
            "misses": self.misses,
            "singleflight_coalesced": self.singleflight_coalesced,
            "singleflight_cancelled": self.singleflight_cancelled,
            "bypassed": self.bypassed,
            "ineligible": self.ineligible,
            "oversized_skipped": self.oversized_skipped,
            "stale_gen_skipped": self.stale_gen_skipped,
            "stores": self.stores,
            "evictions": self.evictions,
            "uncacheable_errors": self.uncacheable_errors,
            "entries": current_entries,
            "bytes": current_bytes,
            "inflight_keys": inflight_keys,
            "cancelling_tasks": cancelling_tasks,
            "generation": generation,
        }


@dataclass(frozen=True, slots=True)
class RawVerifyOutcome:
    """Verification payload returned by `compute_fn`."""

    payload: Dict[str, Any]
    is_cacheable: bool  # False for timeouts, worker crashes, or transient errors


@dataclass(frozen=True, slots=True)
class _PreparedFlightResult:
    outcome: RawVerifyOutcome
    clean_payload: Dict[str, Any]
    raw_bytes: Optional[bytes]
    has_error: bool
    sorry_count: int


@dataclass(frozen=True, slots=True)
class _CachedBytesEntry:
    raw_bytes: bytes
    size_bytes: int
    has_error: bool = False
    sorry_count: int = 0


def _summarize_lean_payload(payload: Dict[str, Any]) -> Tuple[bool, int]:
    has_err = "message" in payload and "env" not in payload
    has_sorry_warn = False
    for m in payload.get("messages") or []:
        if not isinstance(m, dict):
            continue
        if m.get("severity") == "error":
            has_err = True
        data = str(m.get("data") or "")
        if (
            "declaration uses 'sorry'" in data
            or "declaration uses `sorry`" in data
            or "using '#exit' to interrupt Lean" in data
        ):
            has_sorry_warn = True
    sorries = payload.get("sorries")
    sorry_cnt = len(sorries) if isinstance(sorries, list) else 0
    if sorry_cnt == 0 and has_sorry_warn:
        sorry_cnt = 1
    return has_err, sorry_cnt


@dataclass(slots=True)
class InflightFlight:
    """Tracks an active Singleflight execution across coalesced waiters."""

    key: bytes
    generation: int
    task: asyncio.Task[_PreparedFlightResult]
    active_waiters: int
    max_waiter_timeout: float
    max_deadline: float
    total_waiters: int = 1
    cancelled: bool = False

    def register_waiter(self, now: float, timeout: Optional[float]) -> None:
        self.active_waiters += 1
        self.total_waiters += 1
        if timeout is None:
            self.max_waiter_timeout = math.inf
            self.max_deadline = math.inf
        else:
            if timeout > self.max_waiter_timeout:
                self.max_waiter_timeout = timeout
            deadline = now + timeout
            if deadline > self.max_deadline:
                self.max_deadline = deadline


def make_cache_key(
    workspace_fingerprint: str,
    canonical_header: str,
    body: str,
    infotree_type: Optional[str] = None,
    all_tactics: bool = False,
    extra_options: str = "",
) -> bytes:
    """Compute deterministic 16-byte BLAKE2b content key."""
    h = hashlib.blake2b(digest_size=16)
    for part in (
        workspace_fingerprint,
        canonical_header,
        body,
        infotree_type or "",
        "1" if all_tactics else "0",
        extra_options,
    ):
        encoded = part.encode("utf-8", errors="surrogatepass")
        h.update(len(encoded).to_bytes(8, "little"))
        h.update(encoded)
    return h.digest()


def apply_line_offset(payload: Dict[str, Any], line_offset: int) -> Dict[str, Any]:
    """Shift top-level diagnostic line numbers when `line_offset != 0` (disallowed with `infotree`)."""
    if line_offset == 0:
        return payload
    if payload.get("infotree") is not None:
        raise ValueError(
            "Cannot post-shift line numbers when `infotree` is present; use `line_aligned_body` (`line_offset=0`)."
        )

    for list_key in ("messages", "sorries", "tactics"):
        items = payload.get(list_key)
        if isinstance(items, list):
            for item in items:
                if not isinstance(item, dict):
                    continue
                for pos_key in ("pos", "endPos"):
                    pos_obj = item.get(pos_key)
                    if isinstance(pos_obj, dict) and isinstance(
                        pos_obj.get("line"), int
                    ):
                        pos_obj["line"] += line_offset
    return payload


class VerificationCacheSingleflight:
    """Byte-bounded L1 LRU cache + generation-guarded, refcounted Singleflight coalescer."""

    def __init__(
        self,
        max_entries: int = 65536,
        max_bytes: int = 256 * 1024 * 1024,  # 256 MiB total cache cap
        max_entry_bytes: int = 2 * 1024 * 1024,  # 2 MiB per-entry cap
        max_inflight_keys: int = 4096,
        max_waiters_per_key: int = 512,
        server_max_timeout: float = 300.0,
        enabled: bool = True,
        cache_enabled: Optional[bool] = None,
        singleflight_enabled: Optional[bool] = None,
        eligibility_fn: Optional[Callable[[], bool]] = None,
    ) -> None:
        self.max_entries = max_entries
        self.max_bytes = max_bytes
        self.max_entry_bytes = max_entry_bytes
        self.max_inflight_keys = max_inflight_keys
        self.max_waiters_per_key = max_waiters_per_key
        self.server_max_timeout = server_max_timeout
        self.cache_enabled: bool = enabled if cache_enabled is None else bool(cache_enabled)
        self.singleflight_enabled: bool = (
            enabled if singleflight_enabled is None else bool(singleflight_enabled)
        )
        self.eligibility_fn = eligibility_fn

        self._lru: OrderedDict[bytes, _CachedBytesEntry] = OrderedDict()
        self._current_bytes: int = 0
        self._generation: int = 0
        self._inflight: Dict[bytes, InflightFlight] = {}
        self._cancelling_tasks: Set[asyncio.Task[Any]] = set()
        self.stats = CacheStats()

    @property
    def enabled(self) -> bool:
        return self.cache_enabled or self.singleflight_enabled

    @enabled.setter
    def enabled(self, val: bool) -> None:
        b = bool(val)
        self.cache_enabled = b
        self.singleflight_enabled = b

    @property
    def current_bytes(self) -> int:
        return self._current_bytes

    @property
    def generation(self) -> int:
        return self._generation

    def clear(self) -> None:
        """Invalidate all cached entries & detach old flights so post-clear callers never join stale generation."""
        self._generation += 1
        self._lru.clear()
        self._inflight.clear()
        self._current_bytes = 0

    def get_stats(self) -> Dict[str, int]:
        snap = self.stats.snapshot(
            len(self._lru),
            self._current_bytes,
            len(self._inflight),
            len(self._cancelling_tasks),
            self._generation,
        )
        snap["cache_enabled"] = 1 if self.cache_enabled else 0
        snap["singleflight_enabled"] = 1 if self.singleflight_enabled else 0
        return snap

    def get_inflight_flight(self, key: bytes) -> Optional[InflightFlight]:
        return self._inflight.get(key)

    def _on_task_finalized(self, task: asyncio.Task[Any]) -> None:
        self._cancelling_tasks.discard(task)
        if not task.cancelled():
            try:
                task.exception()
            except Exception:
                pass

    def _put_lru_raw(
        self,
        key: bytes,
        raw: bytes,
        *,
        has_error: bool = False,
        sorry_count: int = 0,
    ) -> None:
        if self.max_entries <= 0 or self.max_bytes <= 0:
            return
        sz = len(raw)
        if sz > self.max_entry_bytes or sz > self.max_bytes:
            self.stats.oversized_skipped += 1
            return

        old = self._lru.pop(key, None)
        if old is not None:
            self._current_bytes -= old.size_bytes
        else:
            self.stats.stores += 1

        self._lru[key] = _CachedBytesEntry(
            raw_bytes=raw,
            size_bytes=sz,
            has_error=has_error,
            sorry_count=sorry_count,
        )
        self._current_bytes += sz

        while len(self._lru) > self.max_entries or self._current_bytes > self.max_bytes:
            _, evicted = self._lru.popitem(last=False)
            self._current_bytes -= evicted.size_bytes
            self.stats.evictions += 1

    def _put_lru_bytes(self, key: bytes, payload: Dict[str, Any]) -> None:
        clean = sanitize_cacheable_payload(payload)
        has_err, sorry_cnt = _summarize_lean_payload(clean)
        self._put_lru_raw(
            key, _dumps_bytes(clean), has_error=has_err, sorry_count=sorry_cnt
        )

    async def execute(
        self,
        *,
        key: bytes,
        header_line_count: int = 0,
        timeout: Optional[float],
        bypass_cache: bool,
        eligible: bool = True,
        return_raw_bytes: bool = False,
        compute_fn: Callable[[], Awaitable[RawVerifyOutcome]],
    ) -> Tuple[Any, str]:
        """Execute or retrieve a cached/coalesced verification outcome.

        When `return_raw_bytes=True` and `header_line_count == 0` on a cacheable response,
        returns `((raw_json_bytes, has_err, sorry_cnt), status)` for zero-copy splicing.
        """
        if bypass_cache or (not self.cache_enabled and not self.singleflight_enabled):
            self.stats.bypassed += 1
            eff_to = (
                min(timeout, self.server_max_timeout)
                if timeout is not None
                else self.server_max_timeout
            )
            outcome = await asyncio.wait_for(compute_fn(), timeout=eff_to)
            return apply_line_offset(outcome.payload, header_line_count), "BYPASS"

        if not eligible or (self.eligibility_fn is not None and not self.eligibility_fn()):
            self.stats.ineligible += 1
            eff_to = (
                min(timeout, self.server_max_timeout)
                if timeout is not None
                else self.server_max_timeout
            )
            outcome = await asyncio.wait_for(compute_fn(), timeout=eff_to)
            return apply_line_offset(outcome.payload, header_line_count), "BYPASS"

        if self.cache_enabled:
            cached_entry = self._lru.get(key)
            if cached_entry is not None:
                self._lru.move_to_end(key)
                self.stats.hits += 1
                if return_raw_bytes and header_line_count == 0:
                    return (
                        (
                            cached_entry.raw_bytes,
                            cached_entry.has_error,
                            cached_entry.sorry_count,
                        ),
                        "HIT",
                    )
                fresh = _loads_bytes(cached_entry.raw_bytes)
                return apply_line_offset(fresh, header_line_count), "HIT"

        if not self.singleflight_enabled:
            self.stats.misses += 1
            miss_gen = self._generation
            eff_to = (
                min(timeout, self.server_max_timeout)
                if timeout is not None
                else self.server_max_timeout
            )
            res = await asyncio.wait_for(compute_fn(), timeout=eff_to)
            if res.is_cacheable:
                clean = sanitize_cacheable_payload(res.payload)
                has_err, sorry_cnt = _summarize_lean_payload(clean)
                raw = _dumps_bytes(clean)
                if self.cache_enabled and self._generation == miss_gen:
                    self._put_lru_raw(
                        key, raw, has_error=has_err, sorry_count=sorry_cnt
                    )
                else:
                    self.stats.stale_gen_skipped += 1
                if return_raw_bytes and header_line_count == 0:
                    return (raw, has_err, sorry_cnt), "MISS"
                return apply_line_offset(clean, header_line_count), "MISS"
            self.stats.uncacheable_errors += 1
            return apply_line_offset(res.payload, header_line_count), "MISS"

        loop = asyncio.get_running_loop()
        now = loop.time()

        flight = self._inflight.get(key)
        if (
            flight is not None
            and flight.generation == self._generation
            and not flight.cancelled
            and not flight.task.done()
            and flight.active_waiters < self.max_waiters_per_key
        ):
            flight.register_waiter(now, timeout)
            self.stats.singleflight_coalesced += 1
            cache_status = "COALESCE"
        elif flight is None and len(self._inflight) >= self.max_inflight_keys:
            self.stats.ineligible += 1
            eff_to = (
                min(timeout, self.server_max_timeout)
                if timeout is not None
                else self.server_max_timeout
            )
            outcome = await asyncio.wait_for(compute_fn(), timeout=eff_to)
            return apply_line_offset(outcome.payload, header_line_count), "BYPASS"
        elif (
            flight is not None
            and not flight.cancelled
            and not flight.task.done()
            and flight.active_waiters >= self.max_waiters_per_key
        ):
            self.stats.ineligible += 1
            eff_to = (
                min(timeout, self.server_max_timeout)
                if timeout is not None
                else self.server_max_timeout
            )
            outcome = await asyncio.wait_for(compute_fn(), timeout=eff_to)
            return apply_line_offset(outcome.payload, header_line_count), "BYPASS"
        else:
            self.stats.misses += 1
            cache_status = "MISS"
            flight_gen = self._generation
            init_max_timeout = math.inf if timeout is None else timeout
            init_deadline = math.inf if timeout is None else (now + timeout)
            flight_holder: Optional[InflightFlight] = None

            async def _runner() -> _PreparedFlightResult:
                try:
                    res = await asyncio.wait_for(
                        compute_fn(), timeout=self.server_max_timeout
                    )
                    if res.is_cacheable:
                        clean = sanitize_cacheable_payload(res.payload)
                        has_err, sorry_cnt = _summarize_lean_payload(clean)
                        raw = _dumps_bytes(clean)
                        if self.cache_enabled:
                            if (
                                flight_holder is not None
                                and not flight_holder.cancelled
                                and self._generation == flight_gen
                                and self._inflight.get(key) is flight_holder
                            ):
                                self._put_lru_raw(
                                    key, raw, has_error=has_err, sorry_count=sorry_cnt
                                )
                            else:
                                self.stats.stale_gen_skipped += 1
                        return _PreparedFlightResult(
                            outcome=res,
                            clean_payload=clean,
                            raw_bytes=raw,
                            has_error=has_err,
                            sorry_count=sorry_cnt,
                        )
                    self.stats.uncacheable_errors += 1
                    return _PreparedFlightResult(
                        outcome=res,
                        clean_payload=res.payload,
                        raw_bytes=None,
                        has_error=True,
                        sorry_count=0,
                    )
                finally:
                    if (
                        flight_holder is not None
                        and self._inflight.get(key) is flight_holder
                    ):
                        del self._inflight[key]

            task = asyncio.create_task(_runner())
            task.add_done_callback(self._on_task_finalized)
            flight = InflightFlight(
                key=key,
                generation=flight_gen,
                task=task,
                active_waiters=1,
                max_waiter_timeout=init_max_timeout,
                max_deadline=init_deadline,
            )
            flight_holder = flight
            self._inflight[key] = flight

        waiter_to = (
            min(timeout, self.server_max_timeout)
            if timeout is not None
            else self.server_max_timeout
        )
        try:
            prep_res = await asyncio.wait_for(
                asyncio.shield(flight.task), timeout=waiter_to
            )
        finally:
            flight.active_waiters -= 1
            if flight.active_waiters <= 0 and not flight.task.done():
                flight.cancelled = True
                if self._inflight.get(key) is flight:
                    del self._inflight[key]
                self._cancelling_tasks.add(flight.task)
                flight.task.cancel()
                self.stats.singleflight_cancelled += 1

        if (
            return_raw_bytes
            and header_line_count == 0
            and prep_res.outcome.is_cacheable
            and prep_res.raw_bytes is not None
        ):
            return (
                (prep_res.raw_bytes, prep_res.has_error, prep_res.sorry_count),
                cache_status,
            )

        if flight.total_waiters <= 1 and cache_status == "MISS":
            return apply_line_offset(prep_res.clean_payload, header_line_count), cache_status

        if prep_res.raw_bytes is not None:
            fresh = _loads_bytes(prep_res.raw_bytes)
        else:
            fresh = _loads_bytes(_dumps_bytes(prep_res.clean_payload))
        return apply_line_offset(fresh, header_line_count), cache_status


_NON_DETERMINISTIC_HOST_IO_TOKENS = (
    "IO.FS.",
    "IO.Process.",
    "IO.monoMsNow",
    "IO.monoNanosNow",
    "IO.rand",
    "IO.getEnv",
)


def is_deterministic_for_cache(code: str) -> bool:
    """Reject caching/coalescing for snippets that explicitly invoke host IO, clocks, or RNG."""
    return not any(tok in code for tok in _NON_DETERMINISTIC_HOST_IO_TOKENS)
