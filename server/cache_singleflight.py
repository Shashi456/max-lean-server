"""Byte-bounded content cache, refcounted singleflight coalescer, and batch trace summarizer."""

from __future__ import annotations

import asyncio
from collections import OrderedDict
from dataclasses import dataclass
import hashlib
import re
import time
from types import SimpleNamespace
from typing import Any, Awaitable, Callable

from .settings import dumps_bytes, is_valid_env_id, loads_bytes

SEMANTICS_VERSION = 3
_VOLATILE_KEYS = ("id", "custom_id", "diagnostics", "repl_uuid", "time")
_COMMAND_EFFECT_RE = re.compile(
    r"(?:#eval\b"
    r"|\brun_(?:cmd|elab|meta|tac)\b|\bby_elab\b|\belab(?:_rules)?\b"
    r"|\bd?simproc_decl\b|\bdeclare_aesop_rule_sets\b|\bregister_(?:simp_attr|label_attr|option)\b"
    r"|\b(?:builtin_)?initialize\b|\bunsafe\b|\bextern\b|\bimplemented_by\b"
    r"|\bIO\.(?:FS|Process|monoMsNow|monoNanosNow|rand|getEnv|getRandomBytes|asTask|sleep|println)\b"
    r"|\bStd\.Time\.|\bTask\.spawn\b|\bSystem\.FilePath\b|\bopen\s+IO\b"
    r"|\b(?:inheritedTraceOptions|getFileMap|fileMap|include_str|lintersRef|persistentEnvExtensionsRef)\b"
    r"|«(?:IO|Lean|Elab|System|elab|run_|initialize))"
)
_SORRY_WARN_SNIPPETS = ("declaration uses 'sorry'", "declaration uses `sorry`", "using '#exit' to interrupt Lean", "using 'exit' to interrupt Lean")
_KNOWN_NON_ERROR_SEVERITIES = frozenset({"info", "information", "warning", "trace"})
_STAT_KEYS = ("hits", "misses", "singleflight_coalesced", "singleflight_cancelled", "bypassed", "ineligible", "oversized_skipped", "stale_gen_skipped", "stores", "evictions", "uncacheable_errors")
_PrepTuple = tuple[dict[str, Any], bytes | None, bool, int, bool]


def has_command_side_effects(code: str) -> bool:
    return _COMMAND_EFFECT_RE.search(code) is not None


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


@dataclass(slots=True)
class InflightFlight:
    key: bytes
    generation: int
    task: asyncio.Task[_PrepTuple]
    active_waiters: int = 1
    total_waiters: int = 1
    cancelled: bool = False


class VerificationCacheSingleflight:
    def __init__(self, max_entries: int = 65536, max_bytes: int = 256 * 1024 * 1024, max_entry_bytes: int = 2 * 1024 * 1024, max_inflight_keys: int = 4096, max_waiters_per_key: int = 512, server_max_timeout: float = 300.0, enabled: bool = True, cache_enabled: bool | None = None, singleflight_enabled: bool | None = None) -> None:
        self.max_entries, self.max_bytes, self.max_entry_bytes = max_entries, max_bytes, max_entry_bytes
        self.max_inflight_keys, self.max_waiters_per_key, self.server_max_timeout = max_inflight_keys, max_waiters_per_key, server_max_timeout
        self.cache_enabled = enabled if cache_enabled is None else bool(cache_enabled)
        self.singleflight_enabled = enabled if singleflight_enabled is None else bool(singleflight_enabled)
        self._lru: OrderedDict[bytes, tuple[bytes, bool, int]] = OrderedDict()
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

    def get_stats(self) -> dict[str, int]:
        return {**vars(self.stats), "entries": len(self._lru), "bytes": self.current_bytes, "inflight_keys": len(self._inflight), "cancelling_tasks": len(self._cancelling_tasks), "generation": self.generation, "cache_enabled": int(self.cache_enabled), "singleflight_enabled": int(self.singleflight_enabled)}

    def _prepare_and_store(self, key: bytes, res: RawVerifyOutcome, can_store: bool) -> _PrepTuple:
        if not res.is_cacheable:
            self.stats.uncacheable_errors += 1
            return res.payload, None, True, 0, False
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
                    self._lru[key] = (raw, has_err, sorry_cnt)
                    self.current_bytes += sz
                    while len(self._lru) > self.max_entries or self.current_bytes > self.max_bytes:
                        self.current_bytes -= len(self._lru.popitem(last=False)[1][0])
                        self.stats.evictions += 1
        return clean, raw, has_err, sorry_cnt, True

    async def execute(self, *, key: bytes, header_line_count: int = 0, timeout: float | None, bypass_cache: bool, eligible: bool = True, return_raw_bytes: bool = False, compute_fn: Callable[[], Awaitable[RawVerifyOutcome]]) -> tuple[Any, str]:
        eff_to = min(timeout, self.server_max_timeout) if timeout is not None else self.server_max_timeout
        raw_ok = return_raw_bytes and header_line_count == 0
        if bypass_cache or not self.enabled or not eligible:
            self.stats.bypassed += int(bypass_cache or not self.enabled)
            self.stats.ineligible += int(not (bypass_cache or not self.enabled))
            return apply_line_offset((await asyncio.wait_for(compute_fn(), timeout=eff_to)).payload, header_line_count), "BYPASS"

        if self.cache_enabled and (cached := self._lru.get(key)) is not None:
            self._lru.move_to_end(key)
            self.stats.hits += 1
            return (cached, "HIT") if raw_ok else (apply_line_offset(loads_bytes(cached[0]), header_line_count), "HIT")

        if not self.singleflight_enabled:
            self.stats.misses += 1
            miss_gen = self.generation
            clean, raw, has_err, sorry_cnt, _ = self._prepare_and_store(key, await asyncio.wait_for(compute_fn(), timeout=eff_to), self.generation == miss_gen)
            return ((raw, has_err, sorry_cnt), "MISS") if (raw_ok and raw is not None) else (apply_line_offset(clean, header_line_count), "MISS")

        flight = self._inflight.get(key)
        live = flight is not None and not flight.cancelled and not flight.task.done()
        if live and flight is not None and flight.generation == self.generation and flight.active_waiters < self.max_waiters_per_key:
            flight.active_waiters, flight.total_waiters = flight.active_waiters + 1, flight.total_waiters + 1
            self.stats.singleflight_coalesced += 1
            status = "COALESCE"
        elif (flight is None and len(self._inflight) >= self.max_inflight_keys) or (live and flight is not None and flight.active_waiters >= self.max_waiters_per_key):
            self.stats.ineligible += 1
            return apply_line_offset((await asyncio.wait_for(compute_fn(), timeout=eff_to)).payload, header_line_count), "BYPASS"
        else:
            self.stats.misses += 1
            status, f_gen, holder = "MISS", self.generation, None

            async def _runner() -> _PrepTuple:
                try:
                    res = await asyncio.wait_for(compute_fn(), timeout=self.server_max_timeout)
                    return self._prepare_and_store(key, res, holder is not None and not holder.cancelled and self.generation == f_gen and self._inflight.get(key) is holder)
                finally:
                    if holder is not None and self._inflight.get(key) is holder:
                        del self._inflight[key]

            task = asyncio.create_task(_runner())
            task.add_done_callback(lambda t: (self._cancelling_tasks.discard(t), None if t.cancelled() else t.exception()))
            flight = holder = self._inflight[key] = InflightFlight(key, f_gen, task)

        try:
            clean, raw, has_err, sorry_cnt, cacheable = await asyncio.wait_for(asyncio.shield(flight.task), timeout=eff_to)
        finally:
            flight.active_waiters -= 1
            if flight.active_waiters <= 0 and not flight.task.done():
                flight.cancelled = True
                if self._inflight.get(key) is flight:
                    del self._inflight[key]
                self._cancelling_tasks.add(flight.task)
                flight.task.cancel()
                self.stats.singleflight_cancelled += 1

        if raw_ok and cacheable and raw is not None:
            return (raw, has_err, sorry_cnt), status
        return apply_line_offset(clean if (flight.total_waiters <= 1 and status == "MISS") else loads_bytes(raw or dumps_bytes(clean)), header_line_count), status
