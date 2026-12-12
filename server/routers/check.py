"""Unified `/api/check`, `/verify`, `/one_pass_verify_batch`, and `/api/groups/{group_id}/cancel` routers."""

from __future__ import annotations

import asyncio
import hashlib
import os
import re
import time
from typing import Any, Coroutine, TypeVar, cast

from fastapi import APIRouter, Depends, HTTPException, Request, Response
from kimina_client import CheckRequest, Infotree, Snippet, VerifyRequestBody, VerifyResponse
from kimina_client.models import CheckResponse
from loguru import logger
from pydantic import BaseModel, Field, StrictBool, StrictInt, StrictStr, field_validator

from ..cache_singleflight import SEMANTICS_VERSION, RawVerifyOutcome, VerificationCacheSingleflight, build_batch_trace_event, has_command_side_effects, is_deterministic_for_cache, make_cache_key, summarize_lean_payload
from ..header_parser import ParsedSnippet, RoutingMode, inject_options_into_aligned_body, inject_options_into_whole_file, option_values_equal, parse_lean_snippet, strip_lean_comments_and_strings, validate_and_format_lean_options
from ..manager import GroupFlightState, Manager, cost_offset_from_prediction, extract_prefix_hashes, normalize_group_id, predict_snippet_cost
from ..settings import NoAvailableReplError, StaleWorkerFrameError, fast_json_response, get_env, is_valid_env_id, require_key, splice_json_object_field, wrap_raw_json_fragment

router = APIRouter()
backward_router = APIRouter()
T = TypeVar("T")
VALID_INFOTREE_MODES = frozenset({"full", "tactics", "original", "substantive", "failure_goals"})
_DECL_KW_RE = re.compile(r"\b(?:theorem|lemma|example|def|abbrev|instance|structure|inductive|class|opaque)\b")
_GROUP_CHEAT_RE = re.compile(r"(?:#exit\b|#guard_msgs\b|#eval\b|\baxiom\b|\bsorry\b|\badmit\b|\bsorryAx\b|\bnative_decide\b|\+native\b|\bnative\s*:=|\bbv_decide\b|\bofReduceBool\b|\bofReduceNat\b|\breduceBool\b|\breduceNat\b|\bskipKernelTC\b|\bbyAsSorry\b|\bproofAsSorry\b|\bdebug\.|\bwarn\.sorry\b|\blinter\.sorry\b|(?:\bapply|\bexact|\brw|\bsimp)\?(?![A-Za-z0-9_'])|\bunsafe\b|\bimplemented_by\b|\bextern\b|\bcsimp\b|\btrustCompiler\b|\baddDecl\b|\baddDeclWithoutChecking\b|\bdoCheck\b|\brun_cmd\b|\brun_elab\b|\brun_meta\b|\brun_tac\b|\bby_elab\b)")
_cancelled_item = lambda sid, wid, dt=0.0: {"id": sid, "time": dt, "verdict": "cancelled", "cancelled": True, "cancelled_by": wid, "error": f"Cancelled after sibling '{wid}' verified"}
_err_item = lambda sid, dt, msg, uid=None: {"id": sid, "time": dt, "error": msg, **({"diagnostics": {"repl_uuid": uid}} if uid else {})}


def _pop_trace_meta(item: dict[str, Any]) -> bytes | None:
    raw_b = item.pop("_raw_response_bytes", None)
    item.pop("_trace_has_err", None)
    item.pop("_trace_sorries", None)
    item.pop("_header_error", None)
    return raw_b if isinstance(raw_b, bytes) else None


def _strip_infotree(v: Any) -> Any:
    return (v.strip() or None) if isinstance(v, str) else v


def _reject_bool_timeout(v: Any) -> Any:
    if isinstance(v, bool):
        raise ValueError("timeout must be a number, not a boolean")
    return v


class _OptBatchMixin(BaseModel):
    bypass_cache: StrictBool = False
    options: dict[str, StrictBool | StrictInt | StrictStr] | None = None
    import_policy: StrictStr = "exact"
    group_id: StrictStr | None = None
    stop_on_first_pass: StrictBool = False
    stop_after_first_verified: StrictBool | None = None
    group_join: StrictBool = False

    @field_validator("group_id")
    @classmethod
    def _validate_group_id(cls, v: str | None) -> str | None:
        if v is not None and not v.strip():
            raise ValueError("group_id cannot be empty or whitespace-only")
        return v

    @property
    def effective_stop_on_first(self) -> bool:
        return self.stop_after_first_verified if self.stop_after_first_verified is not None else self.stop_on_first_pass


class OptCheckRequest(CheckRequest, _OptBatchMixin):
    timeout: float = Field(30.0, gt=0, allow_inf_nan=False)
    debug: StrictBool = False
    reuse: StrictBool = True
    infotree: Infotree | StrictStr | None = None

    @field_validator("timeout", mode="before")
    @classmethod
    def _check_timeout(cls, v: Any) -> Any:
        return _reject_bool_timeout(v)

    @field_validator("infotree", mode="before")
    @classmethod
    def _check_infotree(cls, v: Any) -> Any:
        return _strip_infotree(v)


class OptVerifyRequestBody(VerifyRequestBody, _OptBatchMixin):
    timeout: float = Field(300.0, gt=0, allow_inf_nan=False)
    disable_cache: StrictBool = False
    infotree_type: Infotree | StrictStr | None = None

    @field_validator("timeout", mode="before")
    @classmethod
    def _check_timeout(cls, v: Any) -> Any:
        return _reject_bool_timeout(v)

    @field_validator("infotree_type", mode="before")
    @classmethod
    def _check_infotree_type(cls, v: Any) -> Any:
        return _strip_infotree(v)


class GroupCancelRequest(BaseModel):
    winner_id: str = "client"


def _tenant_scope(req: Request) -> str:
    auth, tag = req.headers.get("authorization", "").strip(), (req.headers.get("x-tenant-id", "").strip() or req.headers.get("x-client-id", "").strip())
    return "local" if (not auth and not tag) else hashlib.blake2b(f"{auth}|{tag}".encode("utf-8"), digest_size=8).hexdigest()


def _is_clean_verified_pass(item: dict[str, Any], parsed: ParsedSnippet, opts_cmd_key: str = "") -> bool:
    if item.get("error") is not None or item.get("cancelled") or item.get("header_promoted") or (opts_cmd_key and _GROUP_CHEAT_RE.search(opts_cmd_key) is not None):
        return False
    stripped = strip_lean_comments_and_strings(parsed.body).strip()
    if not stripped or _GROUP_CHEAT_RE.search(stripped) is not None or _DECL_KW_RE.search(stripped) is None:
        return False
    if any(tok in parsed.body for tok in ('r"', "r#", "«", "'\"", '!"')) and _GROUP_CHEAT_RE.search(parsed.body) is not None:
        return False
    if "_trace_has_err" in item:
        return (not bool(item.get("_trace_has_err"))) and int(item.get("_trace_sorries") or 0) == 0
    resp = item.get("response")
    if not isinstance(resp, dict) or "message" in resp or not is_valid_env_id(resp.get("env")) or resp.get("cancelled") is True or resp.get("dirty") is True:
        return False
    has_err, sorry_cnt = summarize_lean_payload(resp)
    return (not has_err) and sorry_cnt == 0


def _resolve_tier1(parsed: ParsedSnippet, manager: Manager, import_policy: str) -> tuple[bool, bool]:
    if parsed.is_canonical_mathlib:
        return True, False
    if import_policy == "promote_mathlib" and parsed.can_promote_to_mathlib(manager.mathlib_closure_modules):
        return True, True
    return (True, False) if (manager.header_alias_enabled and parsed.is_mathlib_closure_equivalent(manager.mathlib_closure_modules)) else (False, False)


def _normalize_repl_command_response(cmd_resp: Any) -> tuple[dict[str, Any] | None, str | None]:
    if not isinstance(cmd_resp, dict):
        return None, "Malformed REPL response: non-object payload"
    if cmd_resp.get("cancelled") is True or cmd_resp.get("dirty") is True:
        return None, "REPL returned cancelled or dirty frame"
    has_env, raw_msg = is_valid_env_id(cmd_resp.get("env")), cmd_resp.get("message")
    has_msg = isinstance(raw_msg, str) and bool(raw_msg.strip())
    if raw_msg is not None and not has_msg:
        return None, "Malformed REPL response: invalid message field"
    if not has_env and not has_msg:
        return None, "Malformed REPL response: missing env"
    if has_msg:
        if has_env:
            return None, f"Malformed REPL response: scalar error alongside env ({raw_msg})"
        msgs = cmd_resp.get("messages")
        has_err_msg = isinstance(msgs, list) and any(
            isinstance(m, dict) and str(m.get("severity") or "").strip().lower() == "error"
            for m in msgs
        )
        if not has_err_msg:
            base_msgs = list(msgs) if isinstance(msgs, list) else []
            base_msgs.append({"severity": "error", "data": str(raw_msg)})
            cmd_resp = {**cmd_resp, "messages": base_msgs}
    return cmd_resp, None


async def _run_fresh_whole_file(snippet: Snippet, parsed: ParsedSnippet, effective_options: dict[str, Any] | None, timeout: float, infotree: Infotree | str | None, debug: bool, manager: Manager, *, is_header_fallback: bool = False, repl_uuid: str | None = None) -> dict[str, Any]:
    wf_code, wf_shifted = inject_options_into_whole_file(snippet.code, parsed, effective_options)
    t0 = time.perf_counter()
    try:
        cmd_resp, elapsed, diag = await manager.run_whole_file_fresh(snippet_id=snippet.id, code=wf_code, timeout=timeout, infotree=infotree, debug=debug)
        if not is_header_fallback:
            manager.record_snippet_latency(elapsed)
    except TimeoutError:
        if not is_header_fallback:
            manager.metrics.timeouts_total += 1
            manager.record_snippet_latency(timeout, is_tier1=False)
        kind = "header command" if is_header_fallback else "command"
        return _err_item(snippet.id, timeout, f"Lean REPL {kind} timed out in {timeout} seconds", repl_uuid)
    except Exception as exc:
        return _err_item(snippet.id, round(time.perf_counter() - t0, 6), f"REPL execution error: {exc}", repl_uuid)
    norm_resp, proto_err = _normalize_repl_command_response(cmd_resp)
    if proto_err is not None or norm_resp is None:
        return _err_item(snippet.id, elapsed, proto_err or "Malformed REPL response", repl_uuid)
    return {"id": snippet.id, "time": elapsed, "response": norm_resp, **({"diagnostics": diag} if (debug and diag) else {}), **({"positions_shifted": True} if wf_shifted else {})}


async def _execute_single_uncached(*, snippet: Snippet, parsed: ParsedSnippet, timeout: float, debug: bool, manager: Manager, reuse: bool, infotree: Infotree | str | None, effective_options: dict[str, Any] | None = None, opts_cmd_key: str = "", import_policy: str = "exact", pre_tier1: tuple[bool, bool] | None = None, pre_cost: tuple[bool, bool, float] | None = None, pre_prefix: tuple[int, int, float, float] | None = None) -> dict[str, Any]:
    if not reuse or parsed.routing_mode == RoutingMode.WHOLE_FILE_FRESH:
        return await _run_fresh_whole_file(snippet, parsed, effective_options, timeout, infotree, debug, manager)

    baked_opts = manager.default_options if parsed.routing_mode == RoutingMode.EMPTY_HEADER else None
    body_to_send, pos_shifted = inject_options_into_aligned_body(parsed, effective_options, baked_options=baked_opts)
    is_fast_lane, cost_offset = cost_offset_from_prediction(pre_cost or predict_snippet_cost(parsed.body, timeout), timeout)
    is_tier1, header_promoted = pre_tier1 if pre_tier1 is not None else _resolve_tier1(parsed, manager, import_policy)
    if header_promoted:
        manager.metrics.header_promotions_total += 1
    elif is_tier1 and not parsed.is_canonical_mathlib:
        manager.metrics.tier1_closure_hits_total += 1

    p_anchor, p_full, pre_ms, leaf_ms = pre_prefix if pre_prefix is not None else (extract_prefix_hashes("import Mathlib", opts_cmd_key, parsed.body) if (is_tier1 and manager.prefix_affinity_active) else (0, 0, 0.0, 0.0))
    is_tainted = has_command_side_effects(parsed.body)
    t_acq0, repl, eff_infotree, force_empty_fg = time.perf_counter(), None, infotree, False
    try:
        for attempt in range(2):
            repl = None
            try:
                if parsed.routing_mode == RoutingMode.EMPTY_HEADER:
                    repl, fail = await manager.acquire_init_repl(timeout=timeout, debug=debug)
                elif is_tier1:
                    repl, fail = await manager.acquire_mathlib_repl(timeout=timeout, debug=debug, is_fast_lane=is_fast_lane, cost_offset_sec=cost_offset, prefix_anchor=p_anchor, full_prefix=p_full, preamble_ms=pre_ms, leaf_ms=leaf_ms)
                else:
                    repl, fail = await manager.acquire_fallback_repl(canonical_header=parsed.canonical_header, timeout=timeout, debug=debug)
            except Exception as exc:
                return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), str(exc))
            if fail is not None or repl is None:
                assert fail is not None
                if fail.error is not None:
                    return {"id": snippet.id, "time": fail.elapsed, "error": fail.error, "diagnostics": fail.diagnostics or {"repl_uuid": fail.repl_uuid}, "_header_error": True}
                if parsed.raw_header.rstrip(" \n\r") != parsed.canonical_header:
                    fb = await _run_fresh_whole_file(snippet, parsed, effective_options, timeout, infotree, debug, manager, is_header_fallback=True, repl_uuid=fail.repl_uuid)
                    fb["_header_error"] = True
                    return fb
                norm_fail, proto_err = _normalize_repl_command_response(fail.response)
                if proto_err is not None or norm_fail is None:
                    return _err_item(snippet.id, fail.elapsed, proto_err or "Malformed REPL header response", fail.repl_uuid)
                return {"id": snippet.id, "time": fail.elapsed, "response": norm_fail, "_header_error": True, **({"diagnostics": fail.diagnostics} if (debug and fail.diagnostics) else {})}
            try:
                if is_tainted:
                    repl.request_retire("taint")
                cmd_resp, elapsed_time, diag = await repl.send_raw_dict(snippet.id, body_to_send, timeout, infotree=eff_infotree, debug=debug)
                if force_empty_fg and isinstance(cmd_resp, dict) and "message" not in cmd_resp:
                    cmd_resp["infotree"] = []  # type: ignore[typeddict-item]
                manager.record_snippet_latency(elapsed_time, is_tier1=is_tier1)
                if not is_tainted and is_tier1 and p_anchor:
                    manager.record_worker_prefix(repl, p_anchor, p_full)
            except StaleWorkerFrameError as stale_exc:
                cur_repl, repl = repl, None
                await asyncio.shield(manager.destroy_repl(cur_repl, reason="recycle"))
                if attempt == 0:
                    continue
                return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), f"REPL execution error: {stale_exc}", str(cur_repl.uuid))
            except TimeoutError:
                cur_repl, repl = repl, None
                manager.record_snippet_latency(timeout, is_tier1=is_tier1)
                await asyncio.shield(manager.abort_inflight_repl(cur_repl, reason="timeout"))
                return _err_item(snippet.id, timeout, f"Lean REPL command timed out in {timeout} seconds", str(cur_repl.uuid))
            except Exception as exc:
                cur_repl, repl = repl, None
                retry_fg = attempt == 0 and eff_infotree == "failure_goals" and not cur_repl.supports_failure_goals and "exceeded StreamReader limit" in str(exc)
                await asyncio.shield(manager.destroy_repl(cur_repl, reason="recycle" if retry_fg else "kill"))
                if retry_fg:
                    eff_infotree, force_empty_fg = None, True
                    continue
                return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), f"REPL execution error: {exc}", str(cur_repl.uuid))
            else:
                cur_repl, repl = repl, None
                norm_resp, proto_err = _normalize_repl_command_response(cmd_resp)
                if proto_err is not None or norm_resp is None:
                    cur_repl.protocol_violation = True
                    cur_repl.request_retire("protocol")
                    manager.metrics.protocol_violations_total += 1
                    await asyncio.shield(manager.destroy_repl(cur_repl, reason="kill"))
                    return _err_item(snippet.id, elapsed_time, proto_err or "Malformed REPL response", str(cur_repl.uuid))
                await asyncio.shield(manager.release_repl(cur_repl))
                return {"id": snippet.id, "time": elapsed_time, "response": norm_resp, **({"diagnostics": diag} if (debug and diag) else {}), **({"header_promoted": True} if header_promoted else {}), **({"positions_shifted": True} if pos_shifted else {})}
        return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), "REPL retry budget exhausted")
    except asyncio.CancelledError:
        if repl is not None:
            cur_repl, repl = repl, None
            await asyncio.shield(manager.abort_inflight_repl(cur_repl, reason="cancelled"))
        raise


async def _execute_single_with_cache(*, snippet: Snippet, parsed: ParsedSnippet, timeout: float, debug: bool, manager: Manager, cache: VerificationCacheSingleflight, workspace_fp: str, reuse: bool, infotree: Infotree | str | None, bypass_cache: bool, effective_options: dict[str, Any] | None = None, opts_cmd_key: str = "", import_policy: str = "exact", allow_raw_fragment: bool = False, pre_tier1: tuple[bool, bool] | None = None, pre_cost: tuple[bool, bool, float] | None = None, pre_prefix: tuple[int, int, float, float] | None = None) -> tuple[dict[str, Any], str]:
    is_t1, is_promoted = pre_tier1 if pre_tier1 is not None else _resolve_tier1(parsed, manager, import_policy)
    run_uncached = lambda to, use_reuse: _execute_single_uncached(snippet=snippet, parsed=parsed, timeout=to, debug=debug, manager=manager, reuse=use_reuse, infotree=infotree, effective_options=effective_options, opts_cmd_key=opts_cmd_key, import_policy=import_policy, pre_tier1=(is_t1, is_promoted), pre_cost=pre_cost, pre_prefix=pre_prefix)
    if bypass_cache or (not reuse) or not cache.enabled:
        cache.stats.bypassed += 1
        return await run_uncached(timeout, reuse), "BYPASS"

    infotree_str = infotree.value if isinstance(infotree, Infotree) else (str(infotree) if infotree else None)
    eff_hdr = "import Mathlib" if is_t1 else parsed.canonical_header
    fg_mode = "native" if getattr(getattr(manager.launch_spec, "capabilities", None), "failure_goals", False) else "py"
    fg_tag = f"|fg={fg_mode}" if infotree_str == "failure_goals" else ""
    key = make_cache_key(workspace_fp, f"{parsed.routing_mode.value}:{eff_hdr}", parsed.line_aligned_body, infotree_str, extra_options=f"sem={SEMANTICS_VERSION}|pol={import_policy}|opts={opts_cmd_key}{fg_tag}")
    leader_meta: dict[str, Any] = {}

    async def _compute_for_flight() -> RawVerifyOutcome:
        raw_item = await run_uncached(max(timeout, cache.server_max_timeout), True)
        leader_meta.update(time=float(raw_item.get("time", 0.0)), diag=raw_item.get("diagnostics"), shifted=bool(raw_item.get("positions_shifted", False)))
        if not raw_item.get("_header_error") and raw_item.get("error") is None and isinstance(resp := raw_item.get("response"), dict) and ("message" not in resp) and (resp.get("cancelled") is not True) and (resp.get("dirty") is not True) and is_valid_env_id(resp.get("env")):
            return RawVerifyOutcome(payload=cast(dict[str, Any], resp), is_cacheable=True)
        return RawVerifyOutcome(payload={"__uncacheable_item__": True, "_header_error": bool(raw_item.get("_header_error")), **{k: raw_item.get(k) for k in ("time", "error", "response", "diagnostics")}}, is_cacheable=False)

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
        if status == "COALESCE" and cached_payload.get("_header_error"):
            return await run_uncached(timeout, reuse), "BYPASS"
        unc_out = {"id": snippet.id, "time": float(cached_payload.get("time") or wall_s), **{k: cached_payload[k] for k in ("error", "response") if cached_payload.get(k) is not None}}
        if debug and cached_payload.get("diagnostics"):
            unc_out["diagnostics"] = cached_payload["diagnostics"]
        return unc_out, status
    else:
        out_item = {"id": snippet.id, "time": rep_time, "response": cached_payload}

    baked = manager.default_options if parsed.routing_mode == RoutingMode.EMPTY_HEADER else {}
    if is_promoted:
        out_item["header_promoted"] = True
    if leader_meta.get("shifted") or (parsed.header_line_count == 0 and any(not (k in baked and option_values_equal(baked[k], v)) for k, v in (effective_options or {}).items())):
        out_item["positions_shifted"] = True
    if debug:
        out_item["diagnostics"] = leader_meta.get("diag") or {"repl_uuid": f"cache-{status.lower()}", "cpu_max": 0.0, "cpu_ms": 0.0, "memory_max": 0}
    return out_item, status


def _task_exc_item(sid: str, exc: BaseException) -> dict[str, Any] | None:
    if isinstance(exc, asyncio.CancelledError) and ((cur_t := asyncio.current_task()) is None or getattr(cur_t, "cancelling", lambda: 0)() == 0):
        return {"id": sid, "time": 0.0, "verdict": "cancelled", "cancelled": True, "error": "Snippet verification task was cancelled"}
    return None if (isinstance(exc, asyncio.CancelledError) or not isinstance(exc, Exception)) else _err_item(sid, 0.0, f"Internal verification error: {exc}")


async def run_checks_dicts(snippets: list[Snippet], timeout: float, debug: bool, manager: Manager, cache: VerificationCacheSingleflight, workspace_fp: str, reuse: bool, infotree: Infotree | str | None = None, bypass_cache: bool = False, options: dict[str, Any] | None = None, import_policy: str = "exact", allow_raw_fragment: bool = False, group_id: str | None = None, stop_on_first_pass: bool = False, group_join: bool = False, tenant_scope: str = "local") -> tuple[list[dict[str, Any]], str]:
    if import_policy not in ("exact", "promote_mathlib"):
        raise HTTPException(422, f"Unsupported import_policy: {import_policy!r}")
    if infotree is None or not (infotree_norm := (infotree.value if isinstance(infotree, Infotree) else str(infotree).strip())):
        infotree_norm = None
    elif infotree_norm not in VALID_INFOTREE_MODES:
        raise HTTPException(422, f"Unsupported infotree mode {infotree_norm!r}; expected one of {sorted(VALID_INFOTREE_MODES)}")
    merged_options: dict[str, Any] = {**manager.default_options, **(options or {})}
    try:
        opts_cmd_key, _ = validate_and_format_lean_options(merged_options)
    except ValueError as exc:
        raise HTTPException(422, str(exc)) from exc

    if group_id is not None and not group_id.strip():
        raise HTTPException(422, "group_id cannot be empty or whitespace-only")
    norm_group = normalize_group_id(group_id)
    has_group, auto_stop, allow_hist = bool(norm_group), bool(norm_group and stop_on_first_pass), bool(group_join and not bypass_cache)
    group_key = (tenant_scope, norm_group)
    if has_group:
        prior_winner, prior_code, prior_active = manager.get_recent_group_winner_info(group_key, allow_historical=allow_hist)
        if prior_winner is not None and not any((not prior_active) and prior_code is not None and s.id == prior_winner and s.code == prior_code for s in snippets):
            manager.metrics.group_siblings_cancelled_total += len(snippets)
            return [_cancelled_item(s.id, prior_winner) for s in snippets], "BYPASS"

    n_snips, total_bytes = len(snippets), sum(len(s.code.encode("utf-8")) for s in snippets)
    try:
        manager.try_admit_batch(n_snips, total_bytes)
    except NoAvailableReplError:
        raise HTTPException(429, "Server admission queue saturated", headers={"Retry-After": "1"}) from None

    group_state: GroupFlightState | None = None
    spawned_tasks: list[asyncio.Task[tuple[dict[str, Any], str]]] = []
    try:
        if n_snips == 1 and not has_group:
            try:
                it0, st0 = await _execute_single_with_cache(snippet=snippets[0], parsed=parse_lean_snippet(snippets[0].code), timeout=timeout, debug=debug, manager=manager, cache=cache, workspace_fp=workspace_fp, reuse=reuse, infotree=infotree_norm, bypass_cache=bypass_cache, effective_options=merged_options, opts_cmd_key=opts_cmd_key, import_policy=import_policy, allow_raw_fragment=allow_raw_fragment)
                return [it0], (st0 or "BYPASS")
            except BaseException as exc:
                if (mapped := _task_exc_item(snippets[0].id, exc)) is not None:
                    return [mapped], "BYPASS"
                raise

        group_state = manager.enter_group_batch(group_key) if has_group else None
        batch_seq = manager.next_group_batch_seq() if has_group else 0
        parsed_list = [parse_lean_snippet(s.code) for s in snippets]
        t1_pairs = [_resolve_tier1(p, manager, import_policy) for p in parsed_list]
        costs = [predict_snippet_cost(p.body, timeout) for p in parsed_list]
        use_prefix_batch = reuse and manager.prefix_affinity_active
        prefixes = [extract_prefix_hashes("import Mathlib", opts_cmd_key, parsed_list[i].body) if (use_prefix_batch and t1_pairs[i][0]) else (0, 0, 0.0, 0.0) for i in range(n_snips)]
        prefix_sems: dict[int, asyncio.Semaphore] = {}
        if use_prefix_batch and n_snips >= 4:
            cohort_k = max(1, int(get_env("LEAN_SERVER_PREFIX_BATCH_K", "4") or "4"))
            anchor_counts: dict[int, int] = {}
            for pa, _, _, _ in prefixes:
                if pa != 0:
                    anchor_counts[pa] = anchor_counts.get(pa, 0) + 1
            prefix_sems = {pa: asyncio.Semaphore(cohort_k) for pa, cnt in anchor_counts.items() if cnt >= 4 and cnt > cohort_k}

        async def _run_grouped_item(orig_idx: int) -> tuple[dict[str, Any], str]:
            snip, item_uid = snippets[orig_idx], (batch_seq, orig_idx)

            def _other_winner() -> str | None:
                if group_state is None:
                    return None
                if group_state.winner_id is not None:
                    return None if group_state.winner_uid == item_uid else group_state.winner_id
                w_id, w_code, w_act = manager.get_recent_group_winner_info(group_key, allow_historical=allow_hist)
                return None if (w_id is None or ((not w_act) and w_code is not None and snip.id == w_id and snip.code == w_code)) else w_id

            if (active_winner := _other_winner()) is not None:
                manager.metrics.group_siblings_cancelled_total += 1
                return _cancelled_item(snip.id, active_winner), "BYPASS"
            t_start, p_info = time.perf_counter(), prefixes[orig_idx]
            p_sem = prefix_sems.get(p_info[0]) if p_info[0] != 0 else None
            exec_fn = lambda: _execute_single_with_cache(snippet=snip, parsed=parsed_list[orig_idx], timeout=timeout, debug=debug, manager=manager, cache=cache, workspace_fp=workspace_fp, reuse=reuse, infotree=infotree_norm, bypass_cache=bypass_cache, effective_options=merged_options, opts_cmd_key=opts_cmd_key, import_policy=import_policy, allow_raw_fragment=allow_raw_fragment, pre_tier1=t1_pairs[orig_idx], pre_cost=costs[orig_idx], pre_prefix=p_info)
            try:
                if p_sem is not None:
                    async with p_sem:
                        if (active_w2 := _other_winner()) is not None:
                            manager.metrics.group_siblings_cancelled_total += 1
                            return _cancelled_item(snip.id, active_w2), "BYPASS"
                        item, st = await exec_fn()
                else:
                    item, st = await exec_fn()
                if auto_stop and group_state is not None and _is_clean_verified_pass(item, parsed_list[orig_idx], opts_cmd_key):
                    manager.notify_group_verified_winner(group_state, snip.id, asyncio.current_task(), item_uid, snip.code)
                return item, st
            except asyncio.CancelledError:
                if group_state is not None and group_state.winner_id is not None:
                    manager.metrics.group_siblings_cancelled_total += 1
                    return _cancelled_item(snip.id, group_state.winner_id, round(time.perf_counter() - t_start, 6)), "BYPASS"
                raise

        def _dispatch_key(i: int) -> tuple[int, float, int]:
            is_unb, _, pred_ms = costs[i]
            mode, is_t1 = parsed_list[i].routing_mode, t1_pairs[i][0]
            if auto_stop:
                return (0, pred_ms, i) if mode == RoutingMode.EMPTY_HEADER else (((3 if is_unb else 1), pred_ms, i) if is_t1 else ((2 if mode == RoutingMode.CACHED_HEADER else 4), pred_ms, i))
            if mode == RoutingMode.EMPTY_HEADER or (mode == RoutingMode.CACHED_HEADER and not is_t1):
                return (0, -pred_ms, i)
            return (1, -pred_ms, i) if (is_t1 and not is_unb) else ((2, -pred_ms, i) if mode == RoutingMode.WHOLE_FILE_FRESH else (3, pred_ms, i))

        tasks_by_orig_idx: list[asyncio.Task[tuple[dict[str, Any], str]] | None] = [None] * n_snips
        for orig_idx in sorted(range(n_snips), key=_dispatch_key):
            task = asyncio.create_task(_run_grouped_item(orig_idx))
            tasks_by_orig_idx[orig_idx] = task
            spawned_tasks.append(task)
            if group_state is not None:
                group_state.tasks.add(task)

        raw_results = await asyncio.gather(*(t for t in tasks_by_orig_idx if t is not None), return_exceptions=True)
        items, statuses = [], []
        for idx, res in enumerate(raw_results):
            if isinstance(res, BaseException):
                if (mapped := _task_exc_item(snippets[idx].id, res)) is None:
                    for t in tasks_by_orig_idx:
                        if t is not None and not t.done():
                            t.cancel()
                    raise res
                items.append(mapped)
                statuses.append("BYPASS")
            else:
                items.append(res[0])
                statuses.append(res[1])
        unique_st = set(statuses)
        return items, ("BYPASS" if not unique_st else (next(iter(unique_st)) if len(unique_st) == 1 else "MIXED"))
    finally:
        for t in spawned_tasks:
            if not t.done():
                t.cancel()
        if group_state is not None:
            manager.exit_group_batch(group_state, spawned_tasks)
        manager.release_admitted_batch(n_snips, total_bytes)


async def _await_with_disconnect(raw_request: Request, coro: Coroutine[Any, Any, T]) -> T:
    loop, cur_task, disconnected, watch_task = asyncio.get_running_loop(), asyncio.current_task(), False, None

    async def _poll_disconnect() -> None:
        nonlocal disconnected
        while True:
            try:
                if await raw_request.is_disconnected():
                    disconnected = True
                    if cur_task is not None and not cur_task.done():
                        cur_task.cancel()
                    return
            except Exception:
                pass
            await asyncio.sleep(0.5)

    def _arm_watcher() -> None:
        nonlocal watch_task
        if cur_task is not None and not cur_task.done():
            watch_task = loop.create_task(_poll_disconnect())

    timer = loop.call_later(0.5, _arm_watcher)
    try:
        return await coro
    except asyncio.CancelledError:
        if disconnected:
            if cur_task is not None and hasattr(cur_task, "uncancel"):
                cur_task.uncancel()
            raise HTTPException(499, "Client disconnected") from None
        raise
    finally:
        timer.cancel()
        if watch_task is not None and not watch_task.done():
            watch_task.cancel()


async def _run_http_batch(raw_request: Request, *, endpoint: str, snippets: list[Snippet], timeout: float, debug: bool, reuse: bool, infotree: Infotree | str | None, opts: _OptBatchMixin) -> tuple[list[dict[str, Any]], dict[str, str]]:
    bypass = opts.bypass_cache or raw_request.headers.get("x-bypass-cache", "").strip().lower() in ("1", "true", "yes") or any(tok in raw_request.headers.get("cache-control", "").lower() for tok in ("no-cache", "no-store"))
    st, t0 = raw_request.app.state, time.perf_counter()
    results, cache_status = await _await_with_disconnect(raw_request, run_checks_dicts(snippets, timeout, debug, st.manager, st.cache, str(getattr(st, "workspace_fingerprint", "default")), reuse, infotree, bypass_cache=bypass, options=opts.options, import_policy=opts.import_policy, allow_raw_fragment=True, group_id=opts.group_id, stop_on_first_pass=opts.effective_stop_on_first, group_join=opts.group_join, tenant_scope=_tenant_scope(raw_request)))
    wall_ms, lean_exec_ms = (time.perf_counter() - t0) * 1000.0, sum(float(r.get("time") or 0.0) for r in results) * 1000.0
    pins: dict[str, Any] = getattr(st, "health_pins", {})
    try:
        trace_ring, telem_sink = getattr(st, "trace_ring", None), getattr(st, "telemetry_sink", None)
        if trace_ring is not None or telem_sink is not None:
            ev = build_batch_trace_event(endpoint=endpoint, results=results, cache_status=cache_status, wall_ms=wall_ms, lean_exec_ms=lean_exec_ms, timeout_s=timeout, infotree=infotree, bypass_cache=bypass, import_policy=opts.import_policy, lean_version=str(pins.get("lean_version", "unknown")), fingerprint=str(pins.get("fingerprint", "")))
            if trace_ring is not None:
                trace_ring.append(ev)
            if telem_sink is not None:
                telem_sink.enqueue_event(ev)
    except Exception as exc:
        logger.debug("Telemetry recording skipped: {}", exc)
    headers = {"X-Cache-Status": cache_status, "Server-Timing": f"exec;dur={lean_exec_ms:.2f}, total;dur={wall_ms:.2f}", **({"X-Leanpool-Fingerprint": str(pins["fingerprint"])} if pins.get("fingerprint") else {}), **({"X-Lean-Version": str(pins["lean_version"])} if pins.get("lean_version") else {})}
    return results, headers


@router.post("/check", response_model=CheckResponse, response_model_exclude_none=True)
@router.post("/check/", response_model=CheckResponse, response_model_exclude_none=True, include_in_schema=False)
async def check(request: OptCheckRequest, raw_request: Request, _: str | None = Depends(require_key)) -> Response:
    results, headers = await _run_http_batch(raw_request, endpoint="/api/check", snippets=request.snippets, timeout=float(request.timeout), debug=request.debug, reuse=request.reuse, infotree=request.infotree, opts=request)
    for r in results:
        _pop_trace_meta(r)
    return fast_json_response({"results": results}, headers=headers)


@backward_router.post("/one_pass_verify_batch", response_model=VerifyResponse, response_model_exclude_none=True)
@backward_router.post("/verify", response_model=VerifyResponse, response_model_exclude_none=True)
async def one_pass_verify_batch(body: OptVerifyRequestBody, raw_request: Request, _: str | None = Depends(require_key)) -> Response:
    if not body.codes:
        raise HTTPException(422, "'codes' must contain at least one item")
    try:
        snippets = [Snippet(id=str(c.custom_id), code=c.get_proof_content()) for c in body.codes]
    except ValueError as exc:
        raise HTTPException(422, str(exc)) from exc
    check_dicts, headers = await _run_http_batch(raw_request, endpoint=str(raw_request.url.path), snippets=snippets, timeout=float(body.timeout), debug=False, reuse=not body.disable_cache, infotree=body.infotree_type, opts=body)
    results: list[dict[str, Any]] = []
    for item in check_dicts:
        raw_resp_bytes = _pop_trace_meta(item)
        resp_obj, err_obj, time_val = item.get("response"), item.get("error"), item.get("time")
        ext_resp = splice_json_object_field(raw_resp_bytes, "time", time_val) if raw_resp_bytes is not None else ({**resp_obj, "time": time_val} if isinstance(resp_obj, dict) else None)
        entry: dict[str, Any] = {"custom_id": item["id"], **({"error": err_obj} if err_obj is not None else {}), **({"response": ext_resp} if ext_resp is not None else {})}
        if item.get("cancelled"):
            entry.update(verdict="cancelled", cancelled=True, **({"cancelled_by": item["cancelled_by"]} if item.get("cancelled_by") else {}))
            if ext_resp is None:
                entry["response"] = {"messages": [{"severity": "error", "data": str(err_obj or "Verification cancelled")}], "time": float(time_val or 0.0)}
        for flag in ("header_promoted", "positions_shifted"):
            if item.get(flag):
                entry[flag] = True
        results.append(entry)
    return fast_json_response({"results": results}, headers=headers)


@router.post("/groups/{group_id}/cancel")
async def cancel_group_endpoint(group_id: str, raw_request: Request, body: GroupCancelRequest | None = None, _: str | None = Depends(require_key)) -> Response:
    if not (norm_group := normalize_group_id(group_id)):
        raise HTTPException(422, "group_id must be non-empty")
    winner_id = (body.winner_id if body is not None else "client").strip() or "client"
    cancelled_cnt = raw_request.app.state.manager.cancel_group((_tenant_scope(raw_request), norm_group), winner_id=winner_id)
    return fast_json_response({"group_id": group_id, "winner_id": winner_id, "cancelled_inflight": cancelled_cnt})
