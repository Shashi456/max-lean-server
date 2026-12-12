"""Byte-bounded content cache, refcounted singleflight coalescer, and batch trace summarizer."""

from __future__ import annotations

import asyncio
from collections import OrderedDict
from dataclasses import asdict, dataclass
import hashlib
import time
from typing import Any, Awaitable, Callable

from .settings import dumps_bytes, is_valid_env_id, loads_bytes

SEMANTICS_VERSION = 3
_VOLATILE_KEYS = ("id", "custom_id", "diagnostics", "repl_uuid", "time")
_NON_DET_IO_TOKENS = (
    "IO.FS.", "IO.Process.", "IO.monoMsNow", "IO.monoNanosNow", "IO.rand", "IO.getEnv",
    "IO.getRandomBytes", "IO.asTask", "open IO", "«IO»", "«IO.",
    "run_cmd", "run_elab", "run_meta", "run_tac", "by_elab", "initialize", "builtin_initialize",
    "inheritedTraceOptions", "getFileMap", "fileMap", "include_str", "System.FilePath",
    "lintersRef", "persistentEnvExtensionsRef", "declare_aesop_rule_sets", "simproc_decl", "dsimproc_decl",
)
_SORRY_WARN_SNIPPETS = ("declaration uses 'sorry'", "declaration uses `sorry`", "using '#exit' to interrupt Lean", "using 'exit' to interrupt Lean")
_KNOWN_NON_ERROR_SEVERITIES = frozenset({"info", "information", "warning", "trace"})


def sanitize_cacheable_payload(payload: dict[str, Any]) -> dict[str, Any]:
    return payload if not any(k in payload for k in _VOLATILE_KEYS) else {k: v for k, v in payload.items() if k not in _VOLATILE_KEYS}


def is_deterministic_for_cache(code: str) -> bool:
    return not any(tok in code for tok in _NON_DET_IO_TOKENS)


def summarize_lean_payload(payload: dict[str, Any]) -> tuple[bool, int]:
    has_err = (not is_valid_env_id(payload.get("env"))) or ("message" in payload) or (payload.get("cancelled") is True) or (payload.get("dirty") is True)
    has_sorry_warn = False
    for m in payload.get("messages") or []:
        if isinstance(m, dict):
            sev = str(m.get("severity") or "").strip().lower()
            if sev == "error" or sev not in _KNOWN_NON_ERROR_SEVERITIES:
                has_err = True
            if sev == "warning" and any(w in str(m.get("data") or "") for w in _SORRY_WARN_SNIPPETS):
                has_sorry_warn = True
        else:
            has_err = True
    sorry_cnt = len(sorries) if isinstance(sorries := payload.get("sorries"), list) else 0
    return has_err, (1 if (sorry_cnt == 0 and has_sorry_warn) else sorry_cnt)


def build_batch_trace_event(
    *, endpoint: str, results: list[dict[str, Any]], cache_status: str, wall_ms: float, lean_exec_ms: float,
    timeout_s: float, infotree: Any | None, bypass_cache: bool, import_policy: str, lean_version: str, fingerprint: str,
) -> dict[str, Any]:
    err_cnt = sorry_cnt = promoted_cnt = 0
    for item in results:
        promoted_cnt += int(bool(item.get("header_promoted")))
        if item.get("error") is not None:
            err_cnt += 1
        elif "_trace_has_err" in item:
            err_cnt += int(bool(item.get("_trace_has_err")))
            sorry_cnt += int(item.get("_trace_sorries") or 0)
        elif isinstance(resp := item.get("response"), dict):
            has_err, s_cnt = summarize_lean_payload(resp)
            err_cnt += int(has_err)
            sorry_cnt += s_cnt
    return {
        "ts": round(time.time(), 4), "endpoint": endpoint, "batch_size": len(results),
        "wall_ms": round(wall_ms, 3), "lean_exec_ms": round(lean_exec_ms, 3), "cache_status": cache_status,
        "bypass_cache": bypass_cache, "import_policy": import_policy, "promoted": promoted_cnt, "timeout_s": timeout_s,
        "infotree": getattr(infotree, "value", str(infotree)) if infotree is not None else None,
        "errors": err_cnt, "sorries": sorry_cnt, "lean_version": lean_version, "fingerprint": fingerprint,
    }


def make_cache_key(
    workspace_fingerprint: str, canonical_header: str, body: str,
    infotree_type: str | None = None, all_tactics: bool = False, extra_options: str = "",
) -> bytes:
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
        if isinstance(items := payload.get(list_key), list):
            for item in items:
                if isinstance(item, dict):
                    for pos_key in ("pos", "endPos"):
                        if isinstance(pos := item.get(pos_key), dict) and isinstance(pos.get("line"), int):
                            pos["line"] += line_offset
    return payload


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


@dataclass(frozen=True, slots=True)
class RawVerifyOutcome:
    payload: dict[str, Any]
    is_cacheable: bool
    exec_s: float | None = None


@dataclass(frozen=True, slots=True)
class _PreparedResult:
    outcome: RawVerifyOutcome
    clean_payload: dict[str, Any]
    raw_bytes: bytes | None
    has_error: bool
    sorry_count: int
    exec_s: float


@dataclass(slots=True)
class InflightFlight:
    key: bytes
    generation: int
    task: asyncio.Task[_PreparedResult]
    active_waiters: int = 1
    total_waiters: int = 1
    cancelled: bool = False


class VerificationCacheSingleflight:
    def __init__(
        self, max_entries: int = 65536, max_bytes: int = 256 * 1024 * 1024, max_entry_bytes: int = 2 * 1024 * 1024,
        max_inflight_keys: int = 4096, max_waiters_per_key: int = 512, server_max_timeout: float = 300.0,
        enabled: bool = True, cache_enabled: bool | None = None, singleflight_enabled: bool | None = None,
    ) -> None:
        self.max_entries, self.max_bytes, self.max_entry_bytes = max_entries, max_bytes, max_entry_bytes
        self.max_inflight_keys, self.max_waiters_per_key, self.server_max_timeout = max_inflight_keys, max_waiters_per_key, server_max_timeout
        self.cache_enabled = enabled if cache_enabled is None else bool(cache_enabled)
        self.singleflight_enabled = enabled if singleflight_enabled is None else bool(singleflight_enabled)
        self._lru: OrderedDict[bytes, tuple[bytes, bool, int, float]] = OrderedDict()
        self._current_bytes = self._generation = 0
        self._inflight: dict[bytes, InflightFlight] = {}
        self._cancelling_tasks: set[asyncio.Task[Any]] = set()
        self.stats = CacheStats()

    @property
    def enabled(self) -> bool: return self.cache_enabled or self.singleflight_enabled
    @enabled.setter
    def enabled(self, val: bool) -> None: self.cache_enabled = self.singleflight_enabled = bool(val)
    @property
    def current_bytes(self) -> int: return self._current_bytes
    @property
    def generation(self) -> int: return self._generation

    def clear(self) -> None:
        self._generation += 1
        self._lru.clear()
        self._inflight.clear()
        self._current_bytes = 0

    def get_stats(self) -> dict[str, int]:
        return {
            **asdict(self.stats), "entries": len(self._lru), "bytes": self._current_bytes,
            "inflight_keys": len(self._inflight), "cancelling_tasks": len(self._cancelling_tasks),
            "generation": self._generation, "cache_enabled": int(self.cache_enabled), "singleflight_enabled": int(self.singleflight_enabled),
        }

    def _on_task_finalized(self, task: asyncio.Task[Any]) -> None:
        self._cancelling_tasks.discard(task)
        if not task.cancelled():
            task.exception()

    def _put_lru_raw(self, key: bytes, raw: bytes, has_err: bool, sorry_cnt: int, exec_s: float = 0.0) -> None:
        if self.max_entries <= 0 or self.max_bytes <= 0:
            return
        if (sz := len(raw)) > self.max_entry_bytes or sz > self.max_bytes:
            self.stats.oversized_skipped += 1
            return
        if (old := self._lru.pop(key, None)) is not None:
            self._current_bytes -= len(old[0])
        else:
            self.stats.stores += 1
        self._lru[key] = (raw, has_err, sorry_cnt, max(0.0, float(exec_s)))
        self._current_bytes += sz
        while len(self._lru) > self.max_entries or self._current_bytes > self.max_bytes:
            self._current_bytes -= len(self._lru.popitem(last=False)[1][0])
            self.stats.evictions += 1

    def _prepare_and_store(self, key: bytes, res: RawVerifyOutcome, can_store: bool, measured_s: float = 0.0) -> _PreparedResult:
        exec_s = max(0.0, float(res.exec_s)) if res.exec_s is not None else max(0.0, float(measured_s))
        if not res.is_cacheable:
            self.stats.uncacheable_errors += 1
            return _PreparedResult(res, res.payload, None, True, 0, exec_s)
        clean = sanitize_cacheable_payload(res.payload)
        has_err, sorry_cnt = summarize_lean_payload(clean)
        raw = dumps_bytes(clean)
        if self.cache_enabled:
            if can_store:
                self._put_lru_raw(key, raw, has_err, sorry_cnt, exec_s)
            else:
                self.stats.stale_gen_skipped += 1
        return _PreparedResult(res, clean, raw, has_err, sorry_cnt, exec_s)

    async def execute(
        self, *, key: bytes, header_line_count: int = 0, timeout: float | None, bypass_cache: bool,
        eligible: bool = True, return_raw_bytes: bool = False, compute_fn: Callable[[], Awaitable[RawVerifyOutcome]],
    ) -> tuple[Any, str]:
        eff_to = min(timeout, self.server_max_timeout) if timeout is not None else self.server_max_timeout

        async def _run_bypass(ineligible: bool = False) -> tuple[Any, str]:
            if ineligible:
                self.stats.ineligible += 1
            else:
                self.stats.bypassed += 1
            return apply_line_offset((await asyncio.wait_for(compute_fn(), timeout=eff_to)).payload, header_line_count), "BYPASS"

        if bypass_cache or not self.enabled or not eligible:
            return await _run_bypass(ineligible=not (bypass_cache or not self.enabled))

        if self.cache_enabled and (cached := self._lru.get(key)) is not None:
            raw_b, has_err, sorry_cnt, cached_exec_s = cached
            if timeout is None or cached_exec_s <= eff_to:
                self._lru.move_to_end(key)
                self.stats.hits += 1
                return ((raw_b, has_err, sorry_cnt), "HIT") if (return_raw_bytes and header_line_count == 0) else (apply_line_offset(loads_bytes(raw_b), header_line_count), "HIT")

        if not self.singleflight_enabled:
            self.stats.misses += 1
            miss_gen = self._generation
            t_run = time.perf_counter()
            res = await asyncio.wait_for(compute_fn(), timeout=eff_to)
            prep = self._prepare_and_store(key, res, self._generation == miss_gen, measured_s=time.perf_counter() - t_run)
            if return_raw_bytes and header_line_count == 0 and prep.raw_bytes is not None:
                return (prep.raw_bytes, prep.has_error, prep.sorry_count), "MISS"
            return apply_line_offset(prep.clean_payload, header_line_count), "MISS"

        flight = self._inflight.get(key)
        live = flight is not None and not flight.cancelled and not flight.task.done()
        if live and flight is not None and flight.generation == self._generation and flight.active_waiters < self.max_waiters_per_key:
            flight.active_waiters += 1
            flight.total_waiters += 1
            self.stats.singleflight_coalesced += 1
            status = "COALESCE"
        elif (flight is None and len(self._inflight) >= self.max_inflight_keys) or (live and flight is not None and flight.active_waiters >= self.max_waiters_per_key):
            return await _run_bypass(ineligible=True)
        else:
            self.stats.misses += 1
            status, f_gen, holder = "MISS", self._generation, None

            async def _runner() -> _PreparedResult:
                try:
                    t_run = time.perf_counter()
                    res = await asyncio.wait_for(compute_fn(), timeout=self.server_max_timeout)
                    ok = holder is not None and not holder.cancelled and self._generation == f_gen and self._inflight.get(key) is holder
                    return self._prepare_and_store(key, res, ok, measured_s=time.perf_counter() - t_run)
                finally:
                    if holder is not None and self._inflight.get(key) is holder:
                        del self._inflight[key]

            task = asyncio.create_task(_runner())
            task.add_done_callback(self._on_task_finalized)
            flight = holder = self._inflight[key] = InflightFlight(key, f_gen, task)

        try:
            prep = await asyncio.wait_for(asyncio.shield(flight.task), timeout=eff_to)
        finally:
            flight.active_waiters -= 1
            if flight.active_waiters <= 0 and not flight.task.done():
                flight.cancelled = True
                if self._inflight.get(key) is flight:
                    del self._inflight[key]
                self._cancelling_tasks.add(flight.task)
                flight.task.cancel()
                self.stats.singleflight_cancelled += 1

        if status == "COALESCE" and timeout is not None and prep.outcome.is_cacheable and prep.exec_s > eff_to:
            raise asyncio.TimeoutError()

        if return_raw_bytes and header_line_count == 0 and prep.outcome.is_cacheable and prep.raw_bytes is not None:
            return (prep.raw_bytes, prep.has_error, prep.sorry_count), status
        if flight.total_waiters <= 1 and status == "MISS":
            return apply_line_offset(prep.clean_payload, header_line_count), status
        return apply_line_offset(loads_bytes(prep.raw_bytes or dumps_bytes(prep.clean_payload)), header_line_count), status
