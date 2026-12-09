"""Unified `/api/check`, `/verify`, `/one_pass_verify_batch`, and `/api/groups/{group_id}/cancel` routers."""

from __future__ import annotations

import asyncio
import hashlib
import re
import time
from typing import Any, Coroutine, TypeVar, cast

from fastapi import APIRouter, Depends, HTTPException, Request, Response
from kimina_client import CheckRequest, Infotree, Snippet, VerifyRequestBody, VerifyResponse
from kimina_client.models import CheckResponse
from loguru import logger
from pydantic import BaseModel, Field

from ..cache_singleflight import SEMANTICS_VERSION, RawVerifyOutcome, VerificationCacheSingleflight, build_batch_trace_event, is_deterministic_for_cache, make_cache_key, summarize_lean_payload
from ..header_parser import ParsedSnippet, RoutingMode, inject_options_into_aligned_body, inject_options_into_whole_file, parse_lean_snippet, strip_lean_comments_and_strings, validate_and_format_lean_options
from ..manager import GroupFlightState, Manager, PrepFailure, estimate_snippet_cost, normalize_group_id
from ..repl import Repl
from ..settings import NoAvailableReplError, StaleWorkerFrameError, fast_json_response, require_key, splice_json_object_field, wrap_raw_json_fragment

router = APIRouter()
backward_router = APIRouter()
T = TypeVar("T")
VALID_INFOTREE_MODES = frozenset({"full", "tactics", "original", "substantive", "failure_goals"})
_DECL_KW_RE = re.compile(r"\b(?:theorem|lemma|example|def|abbrev|instance|structure|inductive|class|opaque)\b")
_GROUP_CHEAT_RE = re.compile(r"(?:#exit\b|\baxiom\b|\bnative_decide\b|\+native\b|\bskipKernelTC\b|\bsorryAx\b)")


class _OptBatchMixin(BaseModel):
    bypass_cache: bool = False
    options: dict[str, bool | int | str] | None = None
    import_policy: str = "exact"
    group_id: str | None = None
    stop_on_first_pass: bool = False
    stop_after_first_verified: bool | None = None
    group_join: bool = False

    @property
    def effective_stop_on_first(self) -> bool:
        return self.stop_after_first_verified if self.stop_after_first_verified is not None else self.stop_on_first_pass


class OptCheckRequest(CheckRequest, _OptBatchMixin):
    timeout: float = Field(30.0, gt=0, allow_inf_nan=False)
    infotree: Infotree | str | None = None


class OptVerifyRequestBody(VerifyRequestBody, _OptBatchMixin):
    timeout: float = Field(300.0, gt=0, allow_inf_nan=False)
    infotree_type: Infotree | str | None = None


class GroupCancelRequest(BaseModel):
    winner_id: str = "client"


def _normalize_infotree(mode: Infotree | str | None) -> str | None:
    if mode is None or not (val := (mode.value if isinstance(mode, Infotree) else str(mode).strip())):
        return None
    if val not in VALID_INFOTREE_MODES:
        raise HTTPException(422, f"Unsupported infotree mode {val!r}; expected one of {sorted(VALID_INFOTREE_MODES)}")
    return val


def _tenant_scope(req: Request) -> str:
    auth = req.headers.get("authorization", "").strip()
    tag = req.headers.get("x-tenant-id", "").strip() or req.headers.get("x-client-id", "").strip()
    return "local" if (not auth and not tag) else hashlib.blake2b(f"{auth}|{tag}".encode("utf-8"), digest_size=8).hexdigest()


def _is_clean_verified_pass(item: dict[str, Any], parsed: ParsedSnippet) -> bool:
    if item.get("error") is not None or item.get("cancelled") or item.get("header_promoted"):
        return False
    stripped = strip_lean_comments_and_strings(parsed.body).strip()
    if not stripped or _GROUP_CHEAT_RE.search(stripped) is not None or _DECL_KW_RE.search(stripped) is None:
        return False
    if any(tok in parsed.body for tok in ('r"', "r#", "«", "'\"")) and _GROUP_CHEAT_RE.search(parsed.body) is not None:
        return False
    if "_trace_has_err" in item:
        return (not bool(item.get("_trace_has_err"))) and int(item.get("_trace_sorries") or 0) == 0
    resp = item.get("response")
    if not isinstance(resp, dict) or "message" in resp or not isinstance(resp.get("env"), int) or resp.get("cancelled") is True or resp.get("dirty") is True:
        return False
    has_err, sorry_cnt = summarize_lean_payload(resp)
    return (not has_err) and sorry_cnt == 0


def _bypass_requested(req: Request, body_flag: bool) -> bool:
    return body_flag or req.headers.get("x-bypass-cache", "").strip().lower() in ("1", "true", "yes") or any(tok in req.headers.get("cache-control", "").lower() for tok in ("no-cache", "no-store"))


def _resolve_tier1(parsed: ParsedSnippet, manager: Manager, import_policy: str) -> tuple[bool, bool]:
    if parsed.is_canonical_mathlib:
        return True, False
    if import_policy == "promote_mathlib" and parsed.can_promote_to_mathlib(manager.mathlib_closure_modules):
        return True, True
    return (True, False) if (manager.header_alias_enabled and parsed.is_mathlib_closure_equivalent(manager.mathlib_closure_modules)) else (False, False)


_cancelled_item = lambda sid, wid, dt=0.0: {"id": sid, "time": dt, "verdict": "cancelled", "cancelled": True, "cancelled_by": wid, "error": f"Cancelled after sibling '{wid}' verified"}
_err_item = lambda sid, dt, msg, uid=None: {"id": sid, "time": dt, "error": msg, **({"diagnostics": {"repl_uuid": uid}} if uid else {})}


async def _format_prep_failure(snippet: Snippet, parsed: ParsedSnippet, fail: PrepFailure, timeout: float, debug: bool, infotree: Infotree | str | None, manager: Manager) -> dict[str, Any]:
    if fail.error is not None:
        return {"id": snippet.id, "time": fail.elapsed, "error": fail.error, "diagnostics": fail.diagnostics or {"repl_uuid": fail.repl_uuid}}
    if parsed.raw_header.rstrip(" \n\r") != parsed.canonical_header:
        try:
            cmd_resp, elapsed, diag = await manager.run_whole_file_fresh(snippet_id=snippet.id, code=snippet.code, timeout=timeout, infotree=infotree, debug=debug)
            return {"id": snippet.id, "time": elapsed, "response": cmd_resp, **({"diagnostics": diag} if (debug and diag) else {})}
        except TimeoutError:
            return _err_item(snippet.id, timeout, f"Lean REPL header command timed out in {timeout} seconds", fail.repl_uuid)
    return {"id": snippet.id, "time": fail.elapsed, "response": fail.response, **({"diagnostics": fail.diagnostics} if (debug and fail.diagnostics) else {})}


async def _execute_single_uncached(
    *, snippet: Snippet, parsed: ParsedSnippet, timeout: float, debug: bool, manager: Manager,
    reuse: bool, infotree: Infotree | str | None, effective_options: dict[str, Any] | None = None, import_policy: str = "exact",
) -> dict[str, Any]:
    if not reuse or parsed.routing_mode == RoutingMode.WHOLE_FILE_FRESH:
        wf_code, wf_shifted = inject_options_into_whole_file(snippet.code, parsed, effective_options)
        t_wf0 = time.perf_counter()
        try:
            cmd_resp, elapsed_time, diag = await manager.run_whole_file_fresh(snippet_id=snippet.id, code=wf_code, timeout=timeout, infotree=infotree, debug=debug)
            manager.record_snippet_latency(elapsed_time)
        except TimeoutError:
            manager.metrics.timeouts_total += 1
            manager.record_snippet_latency(timeout, is_tier1=False)
            return _err_item(snippet.id, timeout, f"Lean REPL command timed out in {timeout} seconds")
        except Exception as exc:
            return _err_item(snippet.id, round(time.perf_counter() - t_wf0, 6), f"REPL execution error: {exc}")
        return {"id": snippet.id, "time": elapsed_time, "response": cmd_resp, **({"diagnostics": diag} if (debug and diag) else {}), **({"positions_shifted": True} if wf_shifted else {})}

    baked_opts = manager.default_options if parsed.routing_mode == RoutingMode.EMPTY_HEADER else None
    body_to_send, pos_shifted = inject_options_into_aligned_body(parsed, effective_options, baked_options=baked_opts)
    is_fast_lane, cost_offset = estimate_snippet_cost(parsed.body, timeout)
    is_tier1, header_promoted = _resolve_tier1(parsed, manager, import_policy)
    if header_promoted:
        manager.metrics.header_promotions_total += 1
    elif is_tier1 and not parsed.is_canonical_mathlib:
        manager.metrics.tier1_closure_hits_total += 1

    t_acq0, repl, eff_infotree, force_empty_fg = time.perf_counter(), None, infotree, False
    try:
        for attempt in range(2):
            repl = None
            try:
                if parsed.routing_mode == RoutingMode.EMPTY_HEADER:
                    repl, fail = await manager.acquire_init_repl(timeout=timeout, debug=debug)
                elif is_tier1:
                    repl, fail = await manager.acquire_mathlib_repl(timeout=timeout, debug=debug, is_fast_lane=is_fast_lane, cost_offset_sec=cost_offset)
                else:
                    repl, fail = await manager.acquire_fallback_repl(canonical_header=parsed.canonical_header, timeout=timeout, debug=debug)
            except Exception as exc:
                return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), str(exc))
            if fail is not None or repl is None:
                assert fail is not None
                return await _format_prep_failure(snippet, parsed, fail, timeout, debug, infotree, manager)
            try:
                cmd_resp, elapsed_time, diag = await repl.send_raw_dict(snippet.id, body_to_send, timeout, infotree=eff_infotree, debug=debug)
                if force_empty_fg and isinstance(cmd_resp, dict) and "message" not in cmd_resp:
                    cmd_resp["infotree"] = []  # type: ignore[typeddict-item]
                manager.record_snippet_latency(elapsed_time, is_tier1=is_tier1)
            except StaleWorkerFrameError as stale_exc:
                uid, stale_repl, repl = str(repl.uuid), repl, None
                await asyncio.shield(manager.destroy_repl(stale_repl, reason="recycle"))
                if attempt == 0:
                    continue
                return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), f"REPL execution error: {stale_exc}", uid)
            except TimeoutError:
                uid, aborted_repl, repl = str(repl.uuid), repl, None
                manager.record_snippet_latency(timeout, is_tier1=is_tier1)
                await asyncio.shield(manager.abort_inflight_repl(aborted_repl, reason="timeout"))
                return _err_item(snippet.id, timeout, f"Lean REPL command timed out in {timeout} seconds", uid)
            except Exception as exc:
                if attempt == 0 and eff_infotree == "failure_goals" and not repl.supports_failure_goals and "exceeded StreamReader limit" in str(exc):
                    overrun_repl, repl = repl, None
                    await asyncio.shield(manager.destroy_repl(overrun_repl, reason="recycle"))
                    eff_infotree, force_empty_fg = None, True
                    continue
                uid, dead_repl, repl = str(repl.uuid), repl, None
                await asyncio.shield(manager.destroy_repl(dead_repl, reason="kill"))
                return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), f"REPL execution error: {exc}", uid)
            else:
                released_repl, repl = repl, None
                await asyncio.shield(manager.release_repl(released_repl))
                return {"id": snippet.id, "time": elapsed_time, "response": cmd_resp, **({"diagnostics": diag} if (debug and diag) else {}), **({"header_promoted": True} if header_promoted else {}), **({"positions_shifted": True} if pos_shifted else {})}
        return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), "REPL retry budget exhausted")
    except asyncio.CancelledError:
        if repl is not None:
            cancel_repl, repl = repl, None
            await asyncio.shield(manager.abort_inflight_repl(cancel_repl, reason="cancelled"))
        raise


def _is_response_cacheable(raw_item: dict[str, Any]) -> bool:
    if raw_item.get("error") is not None or not isinstance(resp := raw_item.get("response"), dict):
        return False
    return ("message" not in resp) and (resp.get("cancelled") is not True) and (resp.get("dirty") is not True) and isinstance(resp.get("env"), int)


async def _execute_single_with_cache(
    *, snippet: Snippet, parsed: ParsedSnippet, timeout: float, debug: bool, manager: Manager,
    cache: VerificationCacheSingleflight, workspace_fp: str, reuse: bool, infotree: Infotree | str | None,
    bypass_cache: bool, effective_options: dict[str, Any] | None = None, opts_cmd_key: str = "",
    import_policy: str = "exact", allow_raw_fragment: bool = False,
) -> tuple[dict[str, Any], str]:
    if bypass_cache or (not reuse) or not cache.enabled:
        cache.stats.bypassed += 1
        return await _execute_single_uncached(snippet=snippet, parsed=parsed, timeout=timeout, debug=debug, manager=manager, reuse=reuse, infotree=infotree, effective_options=effective_options, import_policy=import_policy), "BYPASS"

    infotree_str = infotree.value if isinstance(infotree, Infotree) else (str(infotree) if infotree else None)
    is_t1, is_promoted = _resolve_tier1(parsed, manager, import_policy)
    eff_hdr = "import Mathlib" if is_t1 else parsed.canonical_header
    fg_tag = f"|fg={'native' if getattr(getattr(manager.launch_spec, 'capabilities', None), 'failure_goals', False) else 'py'}" if infotree_str == "failure_goals" else ""
    key = make_cache_key(workspace_fp, f"{parsed.routing_mode.value}:{eff_hdr}", parsed.line_aligned_body, infotree_str, extra_options=f"sem={SEMANTICS_VERSION}|pol={import_policy}|opts={opts_cmd_key}{fg_tag}")
    leader_meta: dict[str, Any] = {}

    async def _compute_for_flight() -> RawVerifyOutcome:
        raw_item = await _execute_single_uncached(snippet=snippet, parsed=parsed, timeout=cache.server_max_timeout, debug=debug, manager=manager, reuse=True, infotree=infotree, effective_options=effective_options, import_policy=import_policy)
        leader_meta.update(time=float(raw_item.get("time", 0.0)), diag=raw_item.get("diagnostics"), shifted=bool(raw_item.get("positions_shifted", False)))
        if _is_response_cacheable(raw_item):
            return RawVerifyOutcome(payload=cast(dict[str, Any], raw_item["response"]), is_cacheable=True)
        return RawVerifyOutcome(payload={"__uncacheable_item__": True, **{k: raw_item.get(k) for k in ("time", "error", "response", "diagnostics")}}, is_cacheable=False)

    t0 = time.perf_counter()
    try:
        cached_payload, status = await cache.execute(key=key, header_line_count=0, timeout=timeout, bypass_cache=False, eligible=is_deterministic_for_cache(snippet.code), return_raw_bytes=allow_raw_fragment, compute_fn=_compute_for_flight)
    except asyncio.TimeoutError:
        return _err_item(snippet.id, timeout, f"Lean REPL command timed out in {timeout} seconds"), "MISS"

    wall_s = round(time.perf_counter() - t0, 6)
    rep_time = float(leader_meta["time"]) if "time" in leader_meta else wall_s
    if isinstance(cached_payload, tuple):
        raw_bytes, has_err, sorry_cnt = cached_payload
        out_item: dict[str, Any] = {"id": snippet.id, "time": rep_time, "response": wrap_raw_json_fragment(raw_bytes), "_raw_response_bytes": raw_bytes, "_trace_has_err": has_err, "_trace_sorries": sorry_cnt}
    elif cached_payload.get("__uncacheable_item__") is True:
        unc_out = {"id": snippet.id, "time": float(cached_payload.get("time") or wall_s), **{k: cached_payload[k] for k in ("error", "response") if cached_payload.get(k) is not None}}
        if debug and cached_payload.get("diagnostics"):
            unc_out["diagnostics"] = cached_payload["diagnostics"]
        return unc_out, status
    else:
        out_item = {"id": snippet.id, "time": rep_time, "response": cached_payload}

    baked = manager.default_options if parsed.routing_mode == RoutingMode.EMPTY_HEADER else {}
    if is_promoted:
        out_item["header_promoted"] = True
    if leader_meta.get("shifted") or (parsed.header_line_count == 0 and any(baked.get(k) != v for k, v in (effective_options or {}).items())):
        out_item["positions_shifted"] = True
    if debug:
        out_item["diagnostics"] = leader_meta.get("diag") or {"repl_uuid": f"cache-{status.lower()}", "cpu_max": 0.0, "cpu_ms": 0.0, "memory_max": 0}
    return out_item, status


async def run_checks_dicts(
    snippets: list[Snippet], timeout: float, debug: bool, manager: Manager, cache: VerificationCacheSingleflight,
    workspace_fp: str, reuse: bool, infotree: Infotree | str | None = None, bypass_cache: bool = False,
    options: dict[str, Any] | None = None, import_policy: str = "exact", allow_raw_fragment: bool = False,
    group_id: str | None = None, stop_on_first_pass: bool = False, group_join: bool = False, tenant_scope: str = "local",
) -> tuple[list[dict[str, Any]], str]:
    if import_policy not in ("exact", "promote_mathlib"):
        raise HTTPException(422, f"Unsupported import_policy: {import_policy!r}")
    infotree_norm = _normalize_infotree(infotree)
    merged_options: dict[str, Any] = {**manager.default_options, **(options or {})}
    try:
        opts_cmd_key, _ = validate_and_format_lean_options(merged_options)
    except ValueError as exc:
        raise HTTPException(422, str(exc)) from exc

    norm_group = normalize_group_id(group_id)
    has_group, auto_stop, allow_hist = bool(norm_group), bool(norm_group and stop_on_first_pass), bool(group_join and not bypass_cache)
    group_key = (tenant_scope, norm_group)
    if has_group and (prior_winner := manager.get_recent_group_winner(group_key, allow_historical=allow_hist)) is not None and all(s.id != prior_winner for s in snippets):
        manager.metrics.group_siblings_cancelled_total += len(snippets)
        return [_cancelled_item(s.id, prior_winner) for s in snippets], "BYPASS"

    n_snips, total_bytes = len(snippets), sum(len(s.code.encode("utf-8")) for s in snippets)
    try:
        manager.try_admit_batch(n_snips, total_bytes)
    except NoAvailableReplError:
        raise HTTPException(429, "Server admission queue saturated", headers={"Retry-After": "1"}) from None

    group_state: GroupFlightState | None = manager.enter_group_batch(group_key) if has_group else None
    spawned_tasks: list[asyncio.Task[tuple[dict[str, Any], str]]] = []

    async def _run_grouped_item(orig_idx: int) -> tuple[dict[str, Any], str]:
        snip = snippets[orig_idx]
        active_winner = group_state.winner_id if (group_state is not None and group_state.winner_id is not None) else (manager.get_recent_group_winner(group_key, allow_historical=allow_hist) if group_state is not None else None)
        if active_winner is not None and snip.id != active_winner:
            manager.metrics.group_siblings_cancelled_total += 1
            return _cancelled_item(snip.id, active_winner), "BYPASS"
        t_start = time.perf_counter()
        try:
            item, st = await _execute_single_with_cache(
                snippet=snip, parsed=parsed_list[orig_idx], timeout=timeout, debug=debug, manager=manager,
                cache=cache, workspace_fp=workspace_fp, reuse=reuse, infotree=infotree_norm, bypass_cache=bypass_cache,
                effective_options=merged_options, opts_cmd_key=opts_cmd_key, import_policy=import_policy, allow_raw_fragment=allow_raw_fragment,
            )
            if auto_stop and group_state is not None and _is_clean_verified_pass(item, parsed_list[orig_idx]):
                manager.notify_group_verified_winner(group_state, snip.id, asyncio.current_task())
            return item, st
        except asyncio.CancelledError:
            if group_state is not None and group_state.winner_id is not None:
                manager.metrics.group_siblings_cancelled_total += 1
                return _cancelled_item(snip.id, group_state.winner_id, round(time.perf_counter() - t_start, 6)), "BYPASS"
            raise

    try:
        parsed_list = [parse_lean_snippet(s.code) for s in snippets]
        rank_fn = lambda i: (0, i) if parsed_list[i].routing_mode == RoutingMode.EMPTY_HEADER else ((1 if estimate_snippet_cost(parsed_list[i].body, timeout)[0] else 2, i) if _resolve_tier1(parsed_list[i], manager, import_policy)[0] else (3 if parsed_list[i].routing_mode == RoutingMode.CACHED_HEADER else 4, i))
        tasks_by_orig_idx: list[asyncio.Task[tuple[dict[str, Any], str]] | None] = [None] * n_snips
        for orig_idx in sorted(range(n_snips), key=rank_fn):
            task = asyncio.create_task(_run_grouped_item(orig_idx))
            tasks_by_orig_idx[orig_idx] = task
            spawned_tasks.append(task)
            if group_state is not None:
                group_state.tasks.add(task)

        raw_results = await asyncio.gather(*(t for t in tasks_by_orig_idx if t is not None), return_exceptions=True)
        items, statuses = [], []
        for idx, res in enumerate(raw_results):
            if isinstance(res, BaseException):
                if isinstance(res, asyncio.CancelledError) and ((cur_t := asyncio.current_task()) is None or getattr(cur_t, "cancelling", lambda: 0)() == 0):
                    items.append({"id": snippets[idx].id, "time": 0.0, "verdict": "cancelled", "cancelled": True, "error": "Snippet verification task was cancelled"})
                    statuses.append("BYPASS")
                    continue
                if isinstance(res, asyncio.CancelledError) or not isinstance(res, Exception):
                    for t in tasks_by_orig_idx:
                        if t is not None and not t.done():
                            t.cancel()
                    raise res
                items.append(_err_item(snippets[idx].id, 0.0, f"Internal verification error: {res}"))
                statuses.append("BYPASS")
            else:
                items.append(res[0])
                statuses.append(res[1])
        unique_st = set(statuses)
        return items, ("BYPASS" if not unique_st else (next(iter(unique_st)) if len(unique_st) == 1 else "MIXED"))
    finally:
        if group_state is not None:
            manager.exit_group_batch(group_state, spawned_tasks)
        manager.release_admitted_batch(n_snips, total_bytes)


async def _await_with_disconnect(raw_request: Request, coro: Coroutine[Any, Any, T]) -> T:
    work_task = asyncio.create_task(coro)

    async def _watch() -> None:
        while True:
            await asyncio.sleep(0.5)
            try:
                if await raw_request.is_disconnected():
                    return
            except Exception:
                pass

    watch_task = asyncio.create_task(_watch())
    try:
        done, _ = await asyncio.wait({work_task, watch_task}, return_when=asyncio.FIRST_COMPLETED)
        if work_task in done:
            return work_task.result()
        work_task.cancel()
        try:
            await work_task
        except (asyncio.CancelledError, Exception):
            pass
        raise HTTPException(499, "Client disconnected")
    finally:
        for t in (watch_task, work_task):
            if not t.done():
                t.cancel()


async def _run_http_batch(raw_request: Request, *, endpoint: str, snippets: list[Snippet], timeout: float, debug: bool, reuse: bool, infotree: Infotree | str | None, opts: _OptBatchMixin) -> tuple[list[dict[str, Any]], dict[str, str]]:
    st, bypass, t0 = raw_request.app.state, _bypass_requested(raw_request, opts.bypass_cache), time.perf_counter()
    results, cache_status = await _await_with_disconnect(
        raw_request,
        run_checks_dicts(
            snippets, timeout, debug, st.manager, st.cache, str(getattr(st, "workspace_fingerprint", "default")),
            reuse, infotree, bypass_cache=bypass, options=opts.options, import_policy=opts.import_policy,
            allow_raw_fragment=True, group_id=opts.group_id, stop_on_first_pass=opts.effective_stop_on_first,
            group_join=opts.group_join, tenant_scope=_tenant_scope(raw_request),
        ),
    )
    wall_ms, lean_exec_ms = (time.perf_counter() - t0) * 1000.0, sum(float(r.get("time") or 0.0) for r in results) * 1000.0
    pins: dict[str, Any] = getattr(st, "health_pins", {})
    try:
        trace_ring, telem_sink = getattr(st, "trace_ring", None), getattr(st, "telemetry_sink", None)
        if trace_ring is not None or telem_sink is not None:
            ev = build_batch_trace_event(
                endpoint=endpoint, results=results, cache_status=cache_status, wall_ms=wall_ms, lean_exec_ms=lean_exec_ms,
                timeout_s=timeout, infotree=infotree, bypass_cache=bypass, import_policy=opts.import_policy,
                lean_version=str(pins.get("lean_version", "unknown")), fingerprint=str(pins.get("fingerprint", "")),
            )
            if trace_ring is not None:
                trace_ring.append(ev)
            if telem_sink is not None:
                telem_sink.enqueue_event(ev)
    except Exception as exc:
        logger.debug("Telemetry recording skipped: {}", exc)
    headers = {
        "X-Cache-Status": cache_status, "Server-Timing": f"exec;dur={lean_exec_ms:.2f}, total;dur={wall_ms:.2f}",
        **({"X-Leanpool-Fingerprint": str(pins["fingerprint"])} if pins.get("fingerprint") else {}),
        **({"X-Lean-Version": str(pins["lean_version"])} if pins.get("lean_version") else {}),
    }
    return results, headers


@router.post("/check", response_model=CheckResponse, response_model_exclude_none=True)
@router.post("/check/", response_model=CheckResponse, response_model_exclude_none=True, include_in_schema=False)
async def check(request: OptCheckRequest, raw_request: Request, _: str | None = Depends(require_key)) -> Response:
    results, headers = await _run_http_batch(raw_request, endpoint="/api/check", snippets=request.snippets, timeout=float(request.timeout), debug=request.debug, reuse=request.reuse, infotree=request.infotree, opts=request)
    for r in results:
        for k in ("_raw_response_bytes", "_trace_has_err", "_trace_sorries"):
            r.pop(k, None)
    return fast_json_response({"results": results}, headers=headers)


@backward_router.post("/one_pass_verify_batch", response_model=VerifyResponse, response_model_exclude_none=True)
@backward_router.post("/verify", response_model=VerifyResponse, response_model_exclude_none=True)
async def one_pass_verify_batch(body: OptVerifyRequestBody, raw_request: Request, _: str | None = Depends(require_key)) -> Response:
    snippets = [Snippet(id=str(c.custom_id), code=str(c.proof if c.proof is not None else (c.code or ""))) for c in body.codes]
    check_dicts, headers = await _run_http_batch(raw_request, endpoint=str(raw_request.url.path), snippets=snippets, timeout=float(body.timeout), debug=False, reuse=not body.disable_cache, infotree=body.infotree_type, opts=body)
    results: list[dict[str, Any]] = []
    for item in check_dicts:
        raw_resp_bytes = item.pop("_raw_response_bytes", None)
        item.pop("_trace_has_err", None)
        item.pop("_trace_sorries", None)
        resp_obj, err_obj, time_val = item.get("response"), item.get("error"), item.get("time")
        ext_resp = splice_json_object_field(raw_resp_bytes, "time", time_val) if isinstance(raw_resp_bytes, bytes) else ({**resp_obj, "time": time_val} if isinstance(resp_obj, dict) else None)
        entry: dict[str, Any] = {"custom_id": item["id"], **({"error": err_obj} if err_obj is not None else {}), **({"response": ext_resp} if ext_resp is not None else {})}
        if item.get("cancelled"):
            entry.update(verdict="cancelled", cancelled=True, **({"cancelled_by": item["cancelled_by"]} if item.get("cancelled_by") else {}))
            if ext_resp is None:
                entry["response"] = {"messages": [{"severity": "error", "data": str(err_obj or "Verification cancelled")}], "time": float(time_val or 0.0)}
        if item.get("header_promoted"):
            entry["header_promoted"] = True
        results.append(entry)
    return fast_json_response({"results": results}, headers=headers)


@router.post("/groups/{group_id}/cancel")
async def cancel_group_endpoint(group_id: str, raw_request: Request, body: GroupCancelRequest | None = None, _: str | None = Depends(require_key)) -> Response:
    if not (norm_group := normalize_group_id(group_id)):
        raise HTTPException(422, "group_id must be non-empty")
    winner_id = (body.winner_id if body is not None else "client").strip() or "client"
    cancelled_cnt = raw_request.app.state.manager.cancel_group((_tenant_scope(raw_request), norm_group), winner_id=winner_id)
    return fast_json_response({"group_id": group_id, "winner_id": winner_id, "cancelled_inflight": cancelled_cnt})
