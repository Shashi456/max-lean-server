"""`/api/check` router with content cache, singleflight coalescing, and per-snippet isolation."""

from __future__ import annotations

import asyncio
import time
from typing import Any, Coroutine, TypeVar, cast

from fastapi import APIRouter, Depends, HTTPException, Request, Response
from kimina_client import CheckRequest, Infotree, Snippet
from kimina_client.models import CheckResponse
from loguru import logger

from ..auth import require_key
from ..cache_singleflight import (
    RawVerifyOutcome,
    VerificationCacheSingleflight,
    is_deterministic_for_cache,
    make_cache_key,
)
from ..db import db
from ..errors import NoAvailableReplError
from ..fast_json import (
    dumps_bytes,
    fast_json_response,
    wrap_raw_json_fragment,
)
from ..header_parser import (
    ParsedSnippet,
    RoutingMode,
    inject_options_into_aligned_body,
    inject_options_into_whole_file,
    parse_lean_snippet,
    validate_and_format_lean_options,
)
from ..manager import Manager, PrepFailure, estimate_snippet_cost
from ..prisma_client import prisma
from ..repl import Repl
from ..telemetry import SEMANTICS_VERSION, build_batch_trace_event

router = APIRouter()
T = TypeVar("T")


class OptCheckRequest(CheckRequest):
    bypass_cache: bool = False
    options: dict[str, bool | int | str] | None = None
    import_policy: str = "exact"


def get_manager(request: Request) -> Manager:
    return cast(Manager, request.app.state.manager)


def get_cache(request: Request) -> VerificationCacheSingleflight:
    return cast(VerificationCacheSingleflight, request.app.state.cache)


def get_workspace_fp(request: Request) -> str:
    return str(getattr(request.app.state, "workspace_fingerprint", "default"))


def is_bypass_cache_requested(raw_request: Request, body_flag: bool = False) -> bool:
    if body_flag:
        return True
    hdr = raw_request.headers.get("x-bypass-cache", "").strip().lower()
    if hdr in ("1", "true", "yes"):
        return True
    cc = raw_request.headers.get("cache-control", "").lower()
    if "no-cache" in cc or "no-store" in cc:
        return True
    return False


def summarize_batch_cache_status(statuses: list[str]) -> str:
    if not statuses:
        return "BYPASS"
    unique = set(statuses)
    if len(unique) == 1:
        return next(iter(unique))
    return "MIXED"


def _resolve_tier1_decision(
    parsed: ParsedSnippet, manager: Manager, import_policy: str
) -> tuple[bool, bool]:
    """Return `(route_to_tier1, header_promoted)`."""
    if parsed.is_canonical_mathlib:
        return True, False
    if import_policy == "promote_mathlib" and parsed.can_promote_to_mathlib(
        manager.mathlib_closure_modules
    ):
        return True, True
    if manager.header_alias_enabled and parsed.is_mathlib_closure_equivalent(
        manager.mathlib_closure_modules
    ):
        return True, False
    return False, False


def build_standard_response_headers(
    raw_request: Request,
    *,
    cache_status: str,
    wall_ms: float,
    lean_exec_ms: float,
) -> dict[str, str]:
    pins: dict[str, Any] = getattr(raw_request.app.state, "health_pins", {})
    headers: dict[str, str] = {
        "X-Cache-Status": cache_status,
        "Server-Timing": f"exec;dur={lean_exec_ms:.2f}, total;dur={wall_ms:.2f}",
    }
    fp = pins.get("fingerprint")
    if fp:
        headers["X-Leanpool-Fingerprint"] = str(fp)
    lv = pins.get("lean_version")
    if lv:
        headers["X-Lean-Version"] = str(lv)
    return headers


def record_request_telemetry(
    raw_request: Request,
    *,
    endpoint: str,
    results: list[dict[str, Any]],
    cache_status: str,
    wall_ms: float,
    lean_exec_ms: float,
    timeout_s: float,
    infotree: Any | None,
    bypass_cache: bool,
    import_policy: str,
) -> None:
    try:
        trace_ring = getattr(raw_request.app.state, "trace_ring", None)
        telem_sink = getattr(raw_request.app.state, "telemetry_sink", None)
        if trace_ring is None and telem_sink is None:
            return
        pins: dict[str, Any] = getattr(raw_request.app.state, "health_pins", {})
        ev = build_batch_trace_event(
            endpoint=endpoint,
            results=results,
            cache_status=cache_status,
            wall_ms=wall_ms,
            lean_exec_ms=lean_exec_ms,
            timeout_s=timeout_s,
            infotree=infotree,
            bypass_cache=bypass_cache,
            import_policy=import_policy,
            lean_version=str(pins.get("lean_version", "unknown")),
            fingerprint=str(pins.get("fingerprint", "")),
        )
        if trace_ring is not None:
            trace_ring.append(ev)
        if telem_sink is not None:
            telem_sink.enqueue_event(ev)
    except Exception as exc:
        logger.debug("Telemetry recording skipped: {}", exc)


async def _format_prep_failure(
    *,
    snippet: Snippet,
    parsed_raw_header: str,
    parsed_canonical_header: str,
    fail: PrepFailure,
    timeout: float,
    debug: bool,
    infotree: Infotree | None,
    manager: Manager,
) -> dict[str, Any]:
    if fail.error is not None:
        return {
            "id": snippet.id,
            "time": fail.elapsed,
            "error": fail.error,
            "diagnostics": fail.diagnostics or {"repl_uuid": fail.repl_uuid},
        }

    # Preserve leading blank lines when checking whether header diagnostics need whole-file replay.
    if parsed_raw_header.rstrip(" \n\r") != parsed_canonical_header:
        try:
            cmd_resp, elapsed, diag = await manager.run_whole_file_fresh(
                snippet_id=snippet.id,
                code=snippet.code,
                timeout=timeout,
                infotree=infotree,
                debug=debug,
            )
            item: dict[str, Any] = {
                "id": snippet.id,
                "time": elapsed,
                "response": cmd_resp,
            }
            if debug and diag:
                item["diagnostics"] = diag
            return item
        except TimeoutError:
            return {
                "id": snippet.id,
                "time": timeout,
                "error": f"Lean REPL header command timed out in {timeout} seconds",
                "diagnostics": {"repl_uuid": fail.repl_uuid},
            }

    out: dict[str, Any] = {
        "id": snippet.id,
        "time": fail.elapsed,
        "response": fail.response,
    }
    if debug and fail.diagnostics:
        out["diagnostics"] = fail.diagnostics
    return out


async def _execute_single_uncached(
    *,
    snippet: Snippet,
    parsed: ParsedSnippet,
    timeout: float,
    debug: bool,
    manager: Manager,
    reuse: bool,
    infotree: Infotree | None,
    effective_options: dict[str, Any] | None = None,
    import_policy: str = "exact",
) -> dict[str, Any]:
    if not reuse or parsed.routing_mode == RoutingMode.WHOLE_FILE_FRESH:
        wf_code, wf_shifted = inject_options_into_whole_file(
            snippet.code, parsed, effective_options
        )
        t_wf0 = time.perf_counter()
        try:
            cmd_resp, elapsed_time, diagnostics = await manager.run_whole_file_fresh(
                snippet_id=snippet.id,
                code=wf_code,
                timeout=timeout,
                infotree=infotree,
                debug=debug,
            )
            manager.record_snippet_latency(elapsed_time)
        except TimeoutError:
            manager.metrics.timeouts_total += 1
            return {
                "id": snippet.id,
                "time": timeout,
                "error": f"Lean REPL command timed out in {timeout} seconds",
            }
        except Exception as exc:
            logger.warning("Whole-file execution error ({}): {}", snippet.id, exc)
            return {
                "id": snippet.id,
                "time": round(time.perf_counter() - t_wf0, 6),
                "error": f"REPL execution error: {exc}",
            }

        item_wf: dict[str, Any] = {
            "id": snippet.id,
            "time": elapsed_time,
            "response": cmd_resp,
        }
        if debug and diagnostics:
            item_wf["diagnostics"] = diagnostics
        if wf_shifted:
            item_wf["positions_shifted"] = True
        return item_wf

    baked_opts = (
        manager.default_options
        if parsed.routing_mode == RoutingMode.EMPTY_HEADER
        else None
    )
    body_to_send, pos_shifted = inject_options_into_aligned_body(
        parsed, effective_options, baked_options=baked_opts
    )
    is_fast_lane, cost_offset = estimate_snippet_cost(parsed.body, timeout)
    is_tier1_mathlib, header_promoted = _resolve_tier1_decision(
        parsed, manager, import_policy
    )
    if header_promoted:
        manager.metrics.header_promotions_total += 1
    elif is_tier1_mathlib and not parsed.is_canonical_mathlib:
        manager.metrics.tier1_closure_hits_total += 1

    t_acq0 = time.perf_counter()
    repl: Repl | None = None
    fail: PrepFailure | None = None
    try:
        try:
            if parsed.routing_mode == RoutingMode.EMPTY_HEADER:
                repl, fail = await manager.acquire_init_repl(timeout=timeout, debug=debug)
            elif is_tier1_mathlib:
                repl, fail = await manager.acquire_mathlib_repl(
                    timeout=timeout,
                    debug=debug,
                    is_fast_lane=is_fast_lane,
                    cost_offset_sec=cost_offset,
                )
            else:
                repl, fail = await manager.acquire_fallback_repl(
                    canonical_header=parsed.canonical_header,
                    timeout=timeout,
                    debug=debug,
                )
        except Exception as exc:
            logger.warning("Failed to acquire/prep REPL ({}): {}", snippet.id, exc)
            return {
                "id": snippet.id,
                "time": round(time.perf_counter() - t_acq0, 6),
                "error": str(exc),
            }

        if fail is not None or repl is None:
            assert fail is not None
            return await _format_prep_failure(
                snippet=snippet,
                parsed_raw_header=parsed.raw_header,
                parsed_canonical_header=parsed.canonical_header,
                fail=fail,
                timeout=timeout,
                debug=debug,
                infotree=infotree,
                manager=manager,
            )

        try:
            cmd_resp, elapsed_time, diagnostics = await repl.send_raw_dict(
                snippet_id=snippet.id,
                code=body_to_send,
                timeout=timeout,
                is_header=False,
                infotree=infotree,
                debug=debug,
            )
            manager.record_snippet_latency(elapsed_time)
        except TimeoutError:
            error = f"Lean REPL command timed out in {timeout} seconds"
            uuid_str = str(repl.uuid)
            uuid_hex = repl.uuid.hex
            await manager.destroy_repl(repl, reason="timeout")
            repl = None
            if db.connected:
                try:
                    await prisma.proof.create(
                        data={
                            "id": snippet.id,
                            "code": parsed.body,
                            "time": timeout,
                            "error": error,
                            "repl": {"connect": {"uuid": uuid_hex}},
                        }  # type: ignore
                    )
                except Exception as db_exc:
                    logger.warning("Database proof log skipped ({}): {}", snippet.id, db_exc)
            return {
                "id": snippet.id,
                "time": timeout,
                "error": error,
                "diagnostics": {"repl_uuid": uuid_str},
            }
        except Exception as exc:
            logger.warning("Snippet execution error ({}): {}", snippet.id, exc)
            uuid_str = str(repl.uuid)
            await manager.destroy_repl(repl, reason="kill")
            repl = None
            return {
                "id": snippet.id,
                "time": round(time.perf_counter() - t_acq0, 6),
                "error": f"REPL execution error: {exc}",
                "diagnostics": {"repl_uuid": uuid_str},
            }
        else:
            repl_uuid_hex = repl.uuid.hex
            await manager.release_repl(repl)
            repl = None

            if db.connected:
                try:
                    await prisma.proof.create(
                        data={
                            "id": snippet.id,
                            "code": parsed.body,
                            "diagnostics": (
                                dumps_bytes(diagnostics).decode("utf-8")
                                if diagnostics
                                else "null"
                            ),
                            "response": (
                                dumps_bytes(cmd_resp).decode("utf-8")
                                if cmd_resp
                                else "null"
                            ),
                            "time": elapsed_time,
                            "error": None,
                            "repl": {"connect": {"uuid": repl_uuid_hex}},
                        }  # type: ignore
                    )
                except Exception as db_exc:
                    logger.warning("Database proof log skipped ({}): {}", snippet.id, db_exc)

            item: dict[str, Any] = {
                "id": snippet.id,
                "time": elapsed_time,
                "response": cmd_resp,
            }
            if debug and diagnostics:
                item["diagnostics"] = diagnostics
            if header_promoted:
                item["header_promoted"] = True
            if pos_shifted:
                item["positions_shifted"] = True
            return item
    except asyncio.CancelledError:
        if repl is not None:
            await manager.destroy_repl(repl, reason="cancelled")
        raise


def _is_response_cacheable(raw_item: dict[str, Any]) -> bool:
    """Only deterministic completed Lean evaluations (`env` int witness, no system/REPL error) are cached."""
    if raw_item.get("error") is not None:
        return False
    resp = raw_item.get("response")
    if not isinstance(resp, dict):
        return False
    if "message" in resp:
        return False
    return isinstance(resp.get("env"), int)


async def _execute_single_with_cache(
    *,
    snippet: Snippet,
    parsed: ParsedSnippet,
    timeout: float,
    debug: bool,
    manager: Manager,
    cache: VerificationCacheSingleflight,
    workspace_fp: str,
    reuse: bool,
    infotree: Infotree | None,
    bypass_cache: bool,
    effective_options: dict[str, Any] | None = None,
    opts_cmd_key: str = "",
    import_policy: str = "exact",
    allow_raw_fragment: bool = False,
) -> tuple[dict[str, Any], str]:
    effective_bypass = (
        bypass_cache
        or (not reuse)
        or (not cache.cache_enabled and not cache.singleflight_enabled)
    )
    if effective_bypass:
        cache.stats.bypassed += 1
        item = await _execute_single_uncached(
            snippet=snippet,
            parsed=parsed,
            timeout=timeout,
            debug=debug,
            manager=manager,
            reuse=reuse,
            infotree=infotree,
            effective_options=effective_options,
            import_policy=import_policy,
        )
        return item, "BYPASS"

    infotree_str = (
        infotree.value
        if isinstance(infotree, Infotree)
        else (str(infotree) if infotree else None)
    )
    is_t1, is_promoted = _resolve_tier1_decision(parsed, manager, import_policy)
    eff_canonical_hdr = "import Mathlib" if is_t1 else parsed.canonical_header
    header_namespace = f"{parsed.routing_mode.value}:{eff_canonical_hdr}"
    extra_key = f"sem={SEMANTICS_VERSION}|pol={import_policy}|opts={opts_cmd_key}"
    key = make_cache_key(
        workspace_fingerprint=workspace_fp,
        canonical_header=header_namespace,
        body=parsed.line_aligned_body,
        infotree_type=infotree_str,
        extra_options=extra_key,
    )
    deterministic = is_deterministic_for_cache(snippet.code)

    leader_elapsed_holder: list[float] = []
    leader_diag_holder: list[dict[str, Any] | None] = []
    leader_shifted_holder: list[bool] = []

    async def _compute_for_flight() -> RawVerifyOutcome:
        raw_item = await _execute_single_uncached(
            snippet=snippet,
            parsed=parsed,
            timeout=cache.server_max_timeout,
            debug=debug,
            manager=manager,
            reuse=True,
            infotree=infotree,
            effective_options=effective_options,
            import_policy=import_policy,
        )
        leader_elapsed_holder.append(float(raw_item.get("time", 0.0)))
        leader_diag_holder.append(raw_item.get("diagnostics"))
        leader_shifted_holder.append(bool(raw_item.get("positions_shifted", False)))
        if _is_response_cacheable(raw_item):
            return RawVerifyOutcome(
                payload=cast(dict[str, Any], raw_item["response"]),
                is_cacheable=True,
            )
        # Tag uncacheable outcomes (`error` or REPL `{"message": ...}`) so callers never double-wrap them.
        return RawVerifyOutcome(
            payload={
                "__uncacheable_item__": True,
                "time": raw_item.get("time"),
                "error": raw_item.get("error"),
                "response": raw_item.get("response"),
                "diagnostics": raw_item.get("diagnostics"),
            },
            is_cacheable=False,
        )

    t0 = time.perf_counter()
    try:
        cached_payload, status = await cache.execute(
            key=key,
            header_line_count=0,
            timeout=timeout,
            bypass_cache=False,
            eligible=deterministic,
            return_raw_bytes=allow_raw_fragment,
            compute_fn=_compute_for_flight,
        )
    except asyncio.TimeoutError:
        return (
            {
                "id": snippet.id,
                "time": timeout,
                "error": f"Lean REPL command timed out in {timeout} seconds",
            },
            "MISS",
        )

    wall_s = round(time.perf_counter() - t0, 6)

    if isinstance(cached_payload, tuple):
        raw_bytes, has_err, sorry_cnt = cached_payload
        rep_time = (
            leader_elapsed_holder[0]
            if (status == "MISS" and leader_elapsed_holder)
            else wall_s
        )
        frag_item: dict[str, Any] = {
            "id": snippet.id,
            "time": rep_time,
            "response": wrap_raw_json_fragment(raw_bytes),
            "_raw_response_bytes": raw_bytes,
            "_trace_has_err": has_err,
            "_trace_sorries": sorry_cnt,
        }
        if is_promoted:
            frag_item["header_promoted"] = True
        if leader_shifted_holder and leader_shifted_holder[0]:
            frag_item["positions_shifted"] = True
        if debug:
            if status == "MISS" and leader_diag_holder and leader_diag_holder[0]:
                frag_item["diagnostics"] = leader_diag_holder[0]
            else:
                frag_item["diagnostics"] = {
                    "repl_uuid": f"cache-{status.lower()}",
                    "cpu_max": 0.0,
                    "cpu_ms": 0.0,
                    "memory_max": 0,
                }
        return frag_item, status

    if cached_payload.get("__uncacheable_item__") is True:
        unc_out: dict[str, Any] = {
            "id": snippet.id,
            "time": float(cached_payload.get("time") or wall_s),
        }
        if cached_payload.get("error") is not None:
            unc_out["error"] = cached_payload["error"]
        if cached_payload.get("response") is not None:
            unc_out["response"] = cached_payload["response"]
        if debug and cached_payload.get("diagnostics"):
            unc_out["diagnostics"] = cached_payload["diagnostics"]
        return unc_out, status

    rep_time = (
        leader_elapsed_holder[0]
        if (status == "MISS" and leader_elapsed_holder)
        else wall_s
    )
    out_item: dict[str, Any] = {
        "id": snippet.id,
        "time": rep_time,
        "response": cached_payload,
    }
    if is_promoted:
        out_item["header_promoted"] = True
    if leader_shifted_holder and leader_shifted_holder[0]:
        out_item["positions_shifted"] = True
    elif effective_options and parsed.header_line_count == 0:
        out_item["positions_shifted"] = True

    if debug:
        if status == "MISS" and leader_diag_holder and leader_diag_holder[0]:
            out_item["diagnostics"] = leader_diag_holder[0]
        else:
            out_item["diagnostics"] = {
                "repl_uuid": f"cache-{status.lower()}",
                "cpu_max": 0.0,
                "cpu_ms": 0.0,
                "memory_max": 0,
            }
    return out_item, status


async def run_checks_dicts(
    snippets: list[Snippet],
    timeout: float,
    debug: bool,
    manager: Manager,
    cache: VerificationCacheSingleflight,
    workspace_fp: str,
    reuse: bool,
    infotree: Infotree | None = None,
    bypass_cache: bool = False,
    options: dict[str, Any] | None = None,
    import_policy: str = "exact",
    allow_raw_fragment: bool = False,
) -> tuple[list[dict[str, Any]], str]:
    if import_policy not in ("exact", "promote_mathlib"):
        raise HTTPException(422, f"Unsupported import_policy: {import_policy!r}")
    merged_options: dict[str, Any] = {**manager.default_options, **(options or {})}
    try:
        opts_cmd_key, _ = validate_and_format_lean_options(merged_options)
    except ValueError as exc:
        raise HTTPException(422, str(exc)) from exc

    n_snips = len(snippets)
    total_bytes = sum(len(s.code.encode("utf-8")) for s in snippets)
    try:
        manager.try_admit_batch(n_snips, total_bytes)
    except NoAvailableReplError:
        raise HTTPException(
            429, "Server admission queue saturated", headers={"Retry-After": "1"}
        ) from None

    try:
        parsed_list = [parse_lean_snippet(s.code) for s in snippets]

        def _dispatch_rank(idx: int) -> tuple[int, int]:
            p = parsed_list[idx]
            if p.routing_mode == RoutingMode.EMPTY_HEADER:
                return (0, idx)
            t1, _ = _resolve_tier1_decision(p, manager, import_policy)
            if t1:
                fast, _ = estimate_snippet_cost(p.body, timeout)
                return (1 if fast else 2, idx)
            if p.routing_mode == RoutingMode.CACHED_HEADER:
                return (3, idx)
            return (4, idx)

        ordered_indices = sorted(range(n_snips), key=_dispatch_rank)
        tasks_by_orig_idx: list[asyncio.Task[tuple[dict[str, Any], str]] | None] = [None] * n_snips
        for orig_idx in ordered_indices:
            tasks_by_orig_idx[orig_idx] = asyncio.create_task(
                _execute_single_with_cache(
                    snippet=snippets[orig_idx],
                    parsed=parsed_list[orig_idx],
                    timeout=timeout,
                    debug=debug,
                    manager=manager,
                    cache=cache,
                    workspace_fp=workspace_fp,
                    reuse=reuse,
                    infotree=infotree,
                    bypass_cache=bypass_cache,
                    effective_options=merged_options,
                    opts_cmd_key=opts_cmd_key,
                    import_policy=import_policy,
                    allow_raw_fragment=allow_raw_fragment,
                )
            )
        raw_results = await asyncio.gather(
            *(t for t in tasks_by_orig_idx if t is not None),
            return_exceptions=True,
        )
        items: list[dict[str, Any]] = []
        statuses: list[str] = []
        for idx, res in enumerate(raw_results):
            if isinstance(res, BaseException):
                if not isinstance(res, Exception):
                    for t in tasks_by_orig_idx:
                        if t is not None and not t.done():
                            t.cancel()
                    raise res
                logger.warning("Isolated snippet task error ({}): {}", snippets[idx].id, res)
                items.append(
                    {
                        "id": snippets[idx].id,
                        "time": 0.0,
                        "error": f"Internal verification error: {res}",
                    }
                )
                statuses.append("BYPASS")
            else:
                items.append(res[0])
                statuses.append(res[1])
        return items, summarize_batch_cache_status(statuses)
    finally:
        manager.release_admitted_batch(n_snips, total_bytes)


async def _await_with_zero_overhead_disconnect(
    raw_request: Request,
    coro: Coroutine[Any, Any, T],
) -> T:
    work_task = asyncio.create_task(coro)

    async def _watch_disconnect() -> None:
        while True:
            await asyncio.sleep(0.5)
            if await raw_request.is_disconnected():
                return

    watch_task = asyncio.create_task(_watch_disconnect())
    try:
        done, _ = await asyncio.wait(
            {work_task, watch_task},
            return_when=asyncio.FIRST_COMPLETED,
        )
        if work_task in done:
            return work_task.result()

        work_task.cancel()
        try:
            await work_task
        except (asyncio.CancelledError, Exception):
            pass
        raise HTTPException(499, "Client disconnected")
    finally:
        if not watch_task.done():
            watch_task.cancel()
        if not work_task.done():
            work_task.cancel()


@router.post(
    "/check",
    response_model=CheckResponse,
    response_model_exclude_none=True,
)
@router.post(
    "/check/",
    response_model=CheckResponse,
    response_model_exclude_none=True,
    include_in_schema=False,
)
async def check(
    request: OptCheckRequest,
    raw_request: Request,
    manager: Manager = Depends(get_manager),
    cache: VerificationCacheSingleflight = Depends(get_cache),
    workspace_fp: str = Depends(get_workspace_fp),
    _: str | None = Depends(require_key),
) -> Response:
    bypass = is_bypass_cache_requested(raw_request, request.bypass_cache)
    t0 = time.perf_counter()
    results, cache_status = await _await_with_zero_overhead_disconnect(
        raw_request,
        run_checks_dicts(
            request.snippets,
            float(request.timeout),
            request.debug,
            manager,
            cache,
            workspace_fp,
            request.reuse,
            request.infotree,
            bypass_cache=bypass,
            options=request.options,
            import_policy=request.import_policy,
            allow_raw_fragment=True,
        ),
    )
    wall_ms = (time.perf_counter() - t0) * 1000.0
    lean_exec_ms = sum(float(r.get("time") or 0.0) for r in results) * 1000.0
    record_request_telemetry(
        raw_request,
        endpoint="/api/check",
        results=results,
        cache_status=cache_status,
        wall_ms=wall_ms,
        lean_exec_ms=lean_exec_ms,
        timeout_s=float(request.timeout),
        infotree=request.infotree,
        bypass_cache=bypass,
        import_policy=request.import_policy,
    )
    for r in results:
        r.pop("_raw_response_bytes", None)
        r.pop("_trace_has_err", None)
        r.pop("_trace_sorries", None)
    return fast_json_response(
        {"results": results},
        headers=build_standard_response_headers(
            raw_request,
            cache_status=cache_status,
            wall_ms=wall_ms,
            lean_exec_ms=lean_exec_ms,
        ),
    )
