"""Unified `/api/check`, `/verify`, `/one_pass_verify_batch`, and `/api/groups/{group_id}/cancel` routers."""

from __future__ import annotations

import asyncio
from collections import Counter
from dataclasses import dataclass
import hashlib
import math
import re
import time
from typing import Any, Callable, Coroutine, TypeVar

from fastapi import APIRouter, Depends, HTTPException, Request, Response
from kimina_client import CheckRequest, CheckResponse, Infotree, Snippet, VerifyRequestBody, VerifyResponse
from loguru import logger
from pydantic import BaseModel, Field, StrictBool, StrictInt, StrictStr, field_validator

from ..cache_singleflight import SEMANTICS_VERSION, CachedRawResult, FlightMeta, InflightFlight, RawVerifyOutcome, VerificationCacheSingleflight, build_batch_trace_event, has_command_side_effects, is_deterministic_for_cache, make_cache_key, summarize_lean_payload
from ..header_parser import ParsedSnippet, RoutingMode, inject_options_into_aligned_body, inject_options_into_whole_file, option_values_equal, parse_lean_snippet, strip_lean_comments_and_strings, validate_and_format_lean_options
from ..manager import Manager, cost_offset_from_prediction, extract_prefix_hashes, normalize_group_id, predict_snippet_cost
from ..settings import LeanExecTimeoutError, NoAvailableReplError, QueueTimeoutError, ReplError, ServerDrainingError, StaleWorkerFrameError, fast_json_response, get_env, is_valid_env_id, loads_bytes, require_key, splice_json_object_field, wrap_raw_json_fragment

router, backward_router = APIRouter(), APIRouter()
T = TypeVar("T")
VALID_INFOTREE_MODES = frozenset({"full", "tactics", "original", "substantive", "failure_goals"})
DEFAULT_ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_DECL_KW_RE = re.compile(r"\b(?:theorem|lemma|example)\b")
_GROUP_CHEAT_RE = re.compile(
    r"(?:#exit\b|#guard_msgs\b|#eval\b|\baxiom\b|\bsorry\b|\badmit\b|\bsorryAx\b"
    r"|\bnative_decide\b|\+native\b|\bnative\s*:=|\bbv_decide\b|\bofReduceBool\b|\bofReduceNat\b"
    r"|\breduceBool\b|\breduceNat\b|\bskipKernelTC\b|\bbyAsSorry\b|\bproofAsSorry\b"
    r"|\bdebug\.|\bwarn\.sorry\b|\blinter\.sorry\b|(?:\bapply|\bexact|\brw|\bsimp)\?(?![A-Za-z0-9_'])"
    r"|\bunsafe\b|\bimplemented_by\b|\bextern\b|\bcsimp\b|\btrustCompiler\b"
    r"|\baddDecl\b|\baddDeclWithoutChecking\b|\bdoCheck\b|\brun_cmd\b|\brun_elab\b|\brun_meta\b|\brun_tac\b|\bby_elab\b)"
)
_BLOCKED_INLINE_RE = re.compile(r"\bskipKernelTC\b")
_HEARTBEAT_ERR_NEEDLES = ("(deterministic) timeout", "deterministic timeout", "maximum number of heartbeats")
_HEARTBEAT_ERR_NEEDLES_B = tuple(tok.encode("ascii") for tok in _HEARTBEAT_ERR_NEEDLES)
_RETRYABLE_OUTCOMES = frozenset({"queue_timeout", "overloaded", "worker_crash", "protocol_error", "shutting_down"})
_TRACE_META_KEYS = ("_trace_has_err", "_trace_sorries", "_header_error", "_uncacheable")


@dataclass(frozen=True, slots=True)
class _ExecCtx:
    manager: Manager
    cache: VerificationCacheSingleflight
    workspace_fp: str
    timeout: float
    debug: bool
    reuse: bool
    infotree: str | None
    bypass_cache: bool
    effective_options: dict[str, Any]
    opts_cmd_key: str
    import_policy: str
    allow_raw_fragment: bool
    need_decls: bool
    max_heartbeats: int | None
    wall_deadline: float | None


def _is_hb_limit(text: str) -> bool:
    low = text.lower()
    return any(tok in low for tok in _HEARTBEAT_ERR_NEEDLES)


def _rem_deadline(wall_deadline: float | None) -> float | None:
    return (wall_deadline - time.monotonic()) if wall_deadline is not None else None


def _cancelled_item(sid: str, wid: str, dt: float = 0.0) -> dict[str, Any]:
    return {"id": sid, "time": dt, "verdict": "cancelled", "cancelled": True, "cancelled_by": wid, "error": f"Cancelled after sibling '{wid}' verified", "outcome_kind": "cancelled", "retryable": False}


def _err_item(sid: str, dt: float, msg: str, uid: str | None = None, *, outcome_kind: str = "worker_crash", retryable: bool | None = None) -> dict[str, Any]:
    is_ret = (outcome_kind in _RETRYABLE_OUTCOMES) if retryable is None else bool(retryable)
    return {"id": sid, "time": dt, "error": msg, "outcome_kind": outcome_kind, "retryable": is_ret, **({"diagnostics": {"repl_uuid": uid}} if uid else {})}


def _classify_lean_payload_outcome(resp: dict[str, Any]) -> tuple[str, bool]:
    if resp.get("cancelled") is True:
        return "cancelled", False
    if resp.get("dirty") is True:
        return "protocol_error", True
    if "message" in resp and not is_valid_env_id(resp.get("env")):
        return ("heartbeat_limit", False) if _is_hb_limit(str(resp.get("message") or "")) else ("protocol_error", True)
    if not is_valid_env_id(resp.get("env")):
        return "protocol_error", True
    has_err, sorry_cnt = summarize_lean_payload(resp)
    if has_err:
        if any(isinstance(m, dict) and str(m.get("severity") or "").strip().lower() == "error" and _is_hb_limit(str(m.get("data") or "")) for m in (resp.get("messages") or [])):
            return "heartbeat_limit", False
        return "lean_error", False
    return ("sorry", False) if sorry_cnt > 0 else ("valid", False)


def _classify_raw_cached_outcome(raw_bytes: bytes, has_err: bool, sorry_cnt: int) -> tuple[str, bool]:
    if not has_err:
        return ("sorry", False) if sorry_cnt > 0 else ("valid", False)
    low_b = raw_bytes.lower()
    if b"\\u" not in low_b and not any(tok in low_b for tok in _HEARTBEAT_ERR_NEEDLES_B):
        return "lean_error", False
    try:
        decoded = loads_bytes(raw_bytes)
    except Exception:
        return "lean_error", False
    return _classify_lean_payload_outcome(decoded) if isinstance(decoded, dict) else ("lean_error", False)


def _blocked_inline_item(sid: str, parsed: ParsedSnippet) -> dict[str, Any] | None:
    if _BLOCKED_INLINE_RE.search(strip_lean_comments_and_strings(parsed.body)) is not None:
        return _err_item(sid, 0.0, "Blocked unsafe Lean option/directive: skipKernelTC", outcome_kind="lean_error", retryable=False)
    return None


def _pop_trace_meta(item: dict[str, Any]) -> bytes | None:
    raw_b = item.pop("_raw_response_bytes", None)
    for k in _TRACE_META_KEYS:
        item.pop(k, None)
    return raw_b if isinstance(raw_b, bytes) else None


class _OptBatchMixin(BaseModel):
    bypass_cache: StrictBool = False
    options: dict[str, StrictBool | StrictInt | StrictStr] | None = None
    import_policy: StrictStr = "exact"
    group_id: StrictStr | None = None
    stop_on_first_pass: StrictBool = False
    stop_after_first_verified: StrictBool | None = None
    group_join: StrictBool = False
    include_decls: StrictBool = False
    target_name: StrictStr | None = None
    allowed_axioms: list[StrictStr] | None = None
    max_heartbeats: StrictInt | None = Field(default=None, gt=0)
    expected_fingerprint: StrictStr | None = None
    wall_timeout: float | None = Field(default=None, gt=0, allow_inf_nan=False)

    @field_validator("timeout", "wall_timeout", mode="before", check_fields=False)
    @classmethod
    def _reject_bool_timeouts(cls, v: Any, info: Any) -> Any:
        if isinstance(v, bool):
            raise ValueError(f"{info.field_name} must be a number, not a boolean")
        return v

    @field_validator("infotree", "infotree_type", mode="before", check_fields=False)
    @classmethod
    def _strip_infotree_field(cls, v: Any) -> Any:
        return (v.strip() or None) if isinstance(v, str) else v

    @field_validator("group_id", "target_name")
    @classmethod
    def _check_nonempty_opt_str(cls, v: str | None, info: Any) -> str | None:
        if v is not None and not v.strip():
            raise ValueError(f"{info.field_name} cannot be empty or whitespace-only")
        return v.strip() if (v is not None and info.field_name == "target_name") else v

    @property
    def effective_stop_on_first(self) -> bool:
        return self.stop_after_first_verified if self.stop_after_first_verified is not None else self.stop_on_first_pass


class OptCheckRequest(_OptBatchMixin, CheckRequest):
    timeout: float = Field(30.0, gt=0, allow_inf_nan=False)
    debug: StrictBool = False
    reuse: StrictBool = True
    infotree: Infotree | StrictStr | None = None


class OptVerifyRequestBody(_OptBatchMixin, VerifyRequestBody):
    timeout: float = Field(300.0, gt=0, allow_inf_nan=False)
    disable_cache: StrictBool = False
    infotree_type: Infotree | StrictStr | None = None


class GroupCancelRequest(BaseModel):
    winner_id: str = "client"


def _tenant_scope(req: Request) -> str:
    auth, tag = req.headers.get("authorization", "").strip(), (req.headers.get("x-tenant-id", "").strip() or req.headers.get("x-client-id", "").strip())
    return "local" if (not auth and not tag) else hashlib.blake2b(f"{auth}|{tag}".encode("utf-8"), digest_size=8).hexdigest()


def _parse_if_match_fingerprint(raw: str | None) -> str | None:
    if not (s := (raw or "").strip()) or s == "*":
        return None
    if s.startswith(("W/", "w/")):
        s = s[2:].strip()
    return (s[1:-1].strip() if len(s) >= 2 and s[0] == '"' and s[-1] == '"' else s) or None


def _validate_native_declarations(decls: list[Any], parsed: ParsedSnippet, *, target_name: str | None = None, allowed_axioms: list[str] | None = None) -> bool:
    eff_allowed = frozenset(allowed_axioms) if allowed_axioms is not None else DEFAULT_ALLOWED_AXIOMS
    has_real = has_proof = matched_target = False
    for d in decls:
        if not isinstance(d, dict) or d.get("hasSorryInType") is True or d.get("hasSorryInValue") is True or d.get("isUnsafe") is True or d.get("isPartial") is True:
            return False
        if d.get("isAux"):
            continue
        has_real = True
        if d.get("kind") == "axiom" or (isinstance(axs := d.get("axioms"), list) and any(str(ax) not in eff_allowed for ax in axs)):
            return False
        if str(d.get("kind") or "") in ("thm", "theorem", "lemma", "example"):
            has_proof = True
            if target_name is not None and str(d.get("name") or "") == target_name:
                matched_target = True
    if target_name is not None:
        return matched_target
    if has_real:
        return has_proof
    stripped = strip_lean_comments_and_strings(parsed.body).strip()
    return bool(stripped and re.search(r"\bexample\b", stripped) and _GROUP_CHEAT_RE.search(stripped) is None)


def _is_clean_verified_pass(item: dict[str, Any], parsed: ParsedSnippet, opts_cmd_key: str = "", *, target_name: str | None = None, allowed_axioms: list[str] | None = None) -> bool:
    if item.get("error") is not None or item.get("cancelled") or item.get("header_promoted") or item.get("outcome_kind") not in (None, "valid") or (opts_cmd_key and _GROUP_CHEAT_RE.search(opts_cmd_key) is not None):
        return False
    resp: Any = item.get("response")
    if not isinstance(resp, dict) and isinstance(raw_b := item.get("_raw_response_bytes"), bytes):
        try:
            resp = loads_bytes(raw_b)
        except Exception:
            return False
    if isinstance(resp, dict):
        if resp.get("tainted") is True or "message" in resp or not is_valid_env_id(resp.get("env")) or resp.get("cancelled") is True or resp.get("dirty") is True:
            return False
        has_err, sorry_cnt = summarize_lean_payload(resp)
        if has_err or sorry_cnt > 0:
            return False
        if isinstance(decls := resp.get("declarations"), list):
            return _validate_native_declarations(decls, parsed, target_name=target_name, allowed_axioms=allowed_axioms)
    elif "_trace_has_err" not in item or bool(item.get("_trace_has_err")) or int(item.get("_trace_sorries") or 0) > 0:
        return False
    if allowed_axioms is not None:
        return False
    stripped = strip_lean_comments_and_strings(parsed.body).strip()
    if not stripped or _GROUP_CHEAT_RE.search(stripped) is not None or _DECL_KW_RE.search(stripped) is None:
        return False
    return target_name is None or re.search(rf"\b(?:theorem|lemma)\s+{re.escape(target_name)}\b", stripped) is not None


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
        if not (isinstance(msgs, list) and any(isinstance(m, dict) and str(m.get("severity") or "").strip().lower() == "error" for m in msgs)):
            cmd_resp = {**cmd_resp, "messages": [*(msgs if isinstance(msgs, list) else ()), {"severity": "error", "data": str(raw_msg)}]}
    return cmd_resp, None


def _classify_acquire_exception(exc: Exception) -> tuple[str, bool]:
    if isinstance(exc, ServerDrainingError):
        return "shutting_down", True
    if isinstance(exc, QueueTimeoutError):
        return "queue_timeout", True
    if isinstance(exc, NoAvailableReplError):
        low = str(exc).lower()
        return ("queue_timeout", True) if ("timed out" in low or "waiting for" in low) else ("overloaded", True)
    return ("protocol_error", True) if isinstance(exc, ReplError) else ("worker_crash", True)


async def _fail_protocol(manager: Manager, cur_repl: Any, sid: str, dt: float, msg: str) -> dict[str, Any]:
    cur_repl.protocol_violation = True
    cur_repl.request_retire("protocol")
    manager.metrics.protocol_violations_total += 1
    await asyncio.shield(manager.destroy_repl(cur_repl, reason="kill"))
    return _err_item(sid, dt, msg, str(cur_repl.uuid), outcome_kind="protocol_error", retryable=True)


async def _run_fresh_whole_file(ctx: _ExecCtx, snippet: Snippet, parsed: ParsedSnippet, *, timeout: float, wall_deadline: float | None, is_header_fallback: bool = False, repl_uuid: str | None = None, on_exec_start: Callable[[], None] | None = None) -> dict[str, Any]:
    wf_code, wf_shifted = inject_options_into_whole_file(snippet.code, parsed, ctx.effective_options)
    t0, q_to, eff_to = time.perf_counter(), None, float(timeout)
    if (rem := _rem_deadline(wall_deadline)) is not None:
        if rem <= 0.0:
            return _err_item(snippet.id, 0.0, "Request deadline expired before Lean execution", repl_uuid, outcome_kind="queue_timeout", retryable=True)
        q_to, eff_to = rem, min(eff_to, rem)
    try:
        cmd_resp, elapsed, diag = await ctx.manager.run_whole_file_fresh(snippet_id=snippet.id, code=wf_code, timeout=eff_to, infotree=ctx.infotree, debug=ctx.debug, include_decls=ctx.need_decls, max_heartbeats=ctx.max_heartbeats, queue_timeout=q_to, wall_deadline=wall_deadline, on_exec_start=on_exec_start)
        if not is_header_fallback:
            ctx.manager.record_snippet_latency(elapsed)
    except (TimeoutError, LeanExecTimeoutError):
        if not is_header_fallback:
            ctx.manager.metrics.timeouts_total += 1
            ctx.manager.record_snippet_latency(eff_to, is_tier1=False)
        return _err_item(snippet.id, eff_to, f"Lean REPL {'header command' if is_header_fallback else 'command'} timed out in {eff_to} seconds", repl_uuid, outcome_kind="lean_timeout", retryable=False)
    except Exception as exc:
        okind, ret = _classify_acquire_exception(exc)
        return _err_item(snippet.id, round(time.perf_counter() - t0, 6), f"REPL execution error: {exc}", repl_uuid, outcome_kind=okind, retryable=ret)
    norm_resp, proto_err = _normalize_repl_command_response(cmd_resp)
    if proto_err is not None or norm_resp is None:
        return _err_item(snippet.id, elapsed, proto_err or "Malformed REPL response", repl_uuid, outcome_kind="protocol_error", retryable=True)
    okind, ret = _classify_lean_payload_outcome(norm_resp)
    return {"id": snippet.id, "time": elapsed, "response": norm_resp, "outcome_kind": okind, "retryable": ret, **({"diagnostics": diag} if (ctx.debug and diag) else {}), **({"positions_shifted": True} if wf_shifted else {})}


async def _execute_single_uncached(
    ctx: _ExecCtx, snippet: Snippet, parsed: ParsedSnippet, *, timeout: float, reuse: bool, wall_deadline: float | None,
    pre_tier1: tuple[bool, bool] | None = None, pre_cost: tuple[bool, bool, float] | None = None,
    pre_prefix: tuple[int, int, float, float] | None = None, on_exec_start: Callable[[], None] | None = None, cancel_reason_fn: Callable[[], str] | None = None,
) -> dict[str, Any]:
    if (blocked := _blocked_inline_item(snippet.id, parsed)) is not None:
        return blocked
    if not reuse or parsed.routing_mode == RoutingMode.WHOLE_FILE_FRESH:
        return await _run_fresh_whole_file(ctx, snippet, parsed, timeout=timeout, wall_deadline=wall_deadline, on_exec_start=on_exec_start)
    mgr = ctx.manager
    body_to_send, pos_shifted = inject_options_into_aligned_body(parsed, ctx.effective_options, baked_options=mgr.default_options if parsed.routing_mode == RoutingMode.EMPTY_HEADER else None)
    is_fast_lane, cost_offset = cost_offset_from_prediction(pre_cost or predict_snippet_cost(parsed.body, timeout), timeout)
    is_tier1, header_promoted = pre_tier1 if pre_tier1 is not None else _resolve_tier1(parsed, mgr, ctx.import_policy)
    if header_promoted:
        mgr.metrics.header_promotions_total += 1
    elif is_tier1 and not parsed.is_canonical_mathlib:
        mgr.metrics.tier1_closure_hits_total += 1
    p_anchor, p_full, pre_ms, leaf_ms = pre_prefix if pre_prefix is not None else (extract_prefix_hashes("import Mathlib", ctx.opts_cmd_key, parsed.body) if (is_tier1 and mgr.prefix_affinity_active) else (0, 0, 0.0, 0.0))
    is_tainted = has_command_side_effects(parsed.body)
    t_acq0, repl, eff_infotree, force_empty_fg = time.perf_counter(), None, ctx.infotree, False
    try:
        for attempt in range(2):
            repl, q_to = None, None
            if (rem_q := _rem_deadline(wall_deadline)) is not None:
                if rem_q <= 0.0:
                    return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), "Request deadline expired while waiting in queue", outcome_kind="queue_timeout", retryable=True)
                q_to = min(max(mgr.max_wait, float(timeout)), rem_q)
            try:
                if parsed.routing_mode == RoutingMode.EMPTY_HEADER:
                    repl, fail = await mgr.acquire_init_repl(timeout=timeout, debug=ctx.debug, queue_timeout=q_to)
                elif is_tier1:
                    repl, fail = await mgr.acquire_mathlib_repl(timeout=timeout, debug=ctx.debug, is_fast_lane=is_fast_lane, cost_offset_sec=cost_offset, prefix_anchor=p_anchor, full_prefix=p_full, preamble_ms=pre_ms, leaf_ms=leaf_ms, queue_timeout=q_to)
                else:
                    repl, fail = await mgr.acquire_fallback_repl(canonical_header=parsed.canonical_header, timeout=timeout, debug=ctx.debug, queue_timeout=q_to)
            except Exception as exc:
                okind, ret = _classify_acquire_exception(exc)
                return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), str(exc), outcome_kind=okind, retryable=ret)
            if fail is not None or repl is None:
                assert fail is not None
                if fail.error is not None:
                    is_hdr_to = "timed out" in fail.error.lower()
                    return {"id": snippet.id, "time": fail.elapsed, "error": fail.error, "outcome_kind": "lean_timeout" if is_hdr_to else "worker_crash", "retryable": not is_hdr_to, "diagnostics": fail.diagnostics or {"repl_uuid": fail.repl_uuid}, "_header_error": True}
                if parsed.raw_header.rstrip(" \n\r") != parsed.canonical_header:
                    return {**(await _run_fresh_whole_file(ctx, snippet, parsed, timeout=timeout, wall_deadline=wall_deadline, is_header_fallback=True, repl_uuid=fail.repl_uuid, on_exec_start=on_exec_start)), "_header_error": True}
                norm_fail, proto_err = _normalize_repl_command_response(fail.response)
                if proto_err is not None or norm_fail is None:
                    return _err_item(snippet.id, fail.elapsed, proto_err or "Malformed REPL header response", fail.repl_uuid, outcome_kind="protocol_error", retryable=True)
                okind_f, ret_f = _classify_lean_payload_outcome(norm_fail)
                return {"id": snippet.id, "time": fail.elapsed, "response": norm_fail, "outcome_kind": okind_f, "retryable": ret_f, "_header_error": True, **({"diagnostics": fail.diagnostics} if (ctx.debug and fail.diagnostics) else {})}

            eff_exec_to = float(timeout)
            if (rem_e := _rem_deadline(wall_deadline)) is not None:
                if rem_e <= 0.0:
                    cur_repl, repl = repl, None
                    await asyncio.shield(mgr.release_repl(cur_repl))
                    return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), "Request deadline expired before Lean execution", str(cur_repl.uuid), outcome_kind="queue_timeout", retryable=True)
                eff_exec_to = min(eff_exec_to, rem_e)
            if on_exec_start is not None:
                on_exec_start()
            try:
                cmd_resp, elapsed_time, diag = await repl.send_raw_dict(snippet.id, body_to_send, eff_exec_to, infotree=eff_infotree, debug=ctx.debug, include_decls=ctx.need_decls, max_heartbeats=ctx.max_heartbeats)
                if force_empty_fg and isinstance(cmd_resp, dict) and "message" not in cmd_resp:
                    cmd_resp["infotree"] = []  # type: ignore[typeddict-item]
                mgr.record_snippet_latency(elapsed_time, is_tier1=is_tier1)
                if not is_tainted and is_tier1 and p_anchor:
                    mgr.record_worker_prefix(repl, p_anchor, p_full)
            except StaleWorkerFrameError as stale_exc:
                cur_repl, repl = repl, None
                await asyncio.shield(mgr.destroy_repl(cur_repl, reason="recycle"))
                if attempt == 0:
                    continue
                return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), f"REPL execution error: {stale_exc}", str(cur_repl.uuid), outcome_kind="protocol_error", retryable=True)
            except (TimeoutError, LeanExecTimeoutError):
                cur_repl, repl = repl, None
                mgr.record_snippet_latency(eff_exec_to, is_tier1=is_tier1)
                await asyncio.shield(mgr.abort_inflight_repl(cur_repl, reason="timeout"))
                return _err_item(snippet.id, eff_exec_to, f"Lean REPL command timed out in {eff_exec_to} seconds", str(cur_repl.uuid), outcome_kind="lean_timeout", retryable=False)
            except Exception as exc:
                cur_repl, repl = repl, None
                retry_fg = attempt == 0 and eff_infotree == "failure_goals" and not cur_repl.supports_failure_goals and "exceeded StreamReader limit" in str(exc)
                await asyncio.shield(mgr.destroy_repl(cur_repl, reason="recycle" if retry_fg else "kill"))
                if retry_fg:
                    eff_infotree, force_empty_fg = None, True
                    continue
                return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), f"REPL execution error: {exc}", str(cur_repl.uuid), outcome_kind="protocol_error" if isinstance(exc, ReplError) else "worker_crash", retryable=True)
            else:
                cur_repl, repl = repl, None
                if is_tainted:
                    cur_repl.request_retire("taint")
                if cur_repl.has_unread_stdout_bytes():
                    return await _fail_protocol(mgr, cur_repl, snippet.id, elapsed_time, "REPL frame protocol violation: unexpected trailing stdout bytes")
                norm_resp, proto_err = _normalize_repl_command_response(cmd_resp)
                if proto_err is not None or norm_resp is None:
                    return await _fail_protocol(mgr, cur_repl, snippet.id, elapsed_time, proto_err or "Malformed REPL response")
                await asyncio.shield(mgr.release_repl(cur_repl))
                okind_ok, ret_ok = _classify_lean_payload_outcome(norm_resp)
                if ctx.debug and force_empty_fg:
                    diag = {**(diag or {"repl_uuid": str(cur_repl.uuid)}), "failure_goals_status": "truncated_overrun"}
                return {
                    "id": snippet.id, "time": elapsed_time, "response": norm_resp, "outcome_kind": okind_ok, "retryable": ret_ok,
                    **({"diagnostics": diag} if (ctx.debug and diag) else {}), **({"header_promoted": True} if header_promoted else {}),
                    **({"positions_shifted": True} if pos_shifted else {}), **({"_uncacheable": True} if force_empty_fg else {}),
                }
        return _err_item(snippet.id, round(time.perf_counter() - t_acq0, 6), "REPL retry budget exhausted", outcome_kind="worker_crash", retryable=True)
    except asyncio.CancelledError:
        if repl is not None:
            cur_repl, repl = repl, None
            await asyncio.shield(mgr.abort_inflight_repl(cur_repl, reason=cancel_reason_fn() if cancel_reason_fn is not None else "cancelled"))
        raise


def _strip_internal_decls_if_unrequested(item: dict[str, Any], user_wants_decls: bool) -> None:
    if not user_wants_decls and isinstance(resp := item.get("response"), dict) and "declarations" in resp:
        item["response"] = {k: v for k, v in resp.items() if k != "declarations"}
        item.pop("_raw_response_bytes", None)


async def _execute_single_with_cache(
    ctx: _ExecCtx, snippet: Snippet, parsed: ParsedSnippet, *,
    pre_tier1: tuple[bool, bool] | None = None, pre_cost: tuple[bool, bool, float] | None = None, pre_prefix: tuple[int, int, float, float] | None = None,
) -> tuple[dict[str, Any], str]:
    if (blocked := _blocked_inline_item(snippet.id, parsed)) is not None:
        return blocked, "BYPASS"
    mgr, cache = ctx.manager, ctx.cache
    is_t1, is_promoted = pre_tier1 if pre_tier1 is not None else _resolve_tier1(parsed, mgr, ctx.import_policy)

    def _run_uncached(to: float, use_reuse: bool, *, on_exec_start: Callable[[], None] | None = None, cancel_reason_fn: Callable[[], str] | None = None, use_wall: float | None = ctx.wall_deadline) -> Coroutine[Any, Any, dict[str, Any]]:
        return _execute_single_uncached(ctx, snippet, parsed, timeout=to, reuse=use_reuse, wall_deadline=use_wall, pre_tier1=(is_t1, is_promoted), pre_cost=pre_cost, pre_prefix=pre_prefix, on_exec_start=on_exec_start, cancel_reason_fn=cancel_reason_fn)

    if ctx.bypass_cache or (not ctx.reuse) or not cache.enabled:
        cache.stats.bypassed += 1
        return await _run_uncached(ctx.timeout, ctx.reuse), "BYPASS"

    eff_hdr = "import Mathlib" if is_t1 else parsed.canonical_header
    fg_tag = f"|fg={'native' if getattr(getattr(mgr.launch_spec, 'capabilities', None), 'failure_goals', False) else 'py'}" if ctx.infotree == "failure_goals" else ""
    rh_tag = f"|rh={hashlib.blake2b(parsed.raw_header.encode('utf-8', errors='surrogatepass'), digest_size=8).hexdigest()}" if (parsed.raw_header and parsed.raw_header != parsed.canonical_header) else ""
    key = make_cache_key(ctx.workspace_fp, f"{parsed.routing_mode.value}:{eff_hdr}", parsed.line_aligned_body, ctx.infotree, extra_options=f"sem={SEMANTICS_VERSION}|pol={ctx.import_policy}|opts={ctx.opts_cmd_key}{fg_tag}{rh_tag}{'|decls=1' if ctx.need_decls else ''}{f'|hb={int(ctx.max_heartbeats)}' if ctx.max_heartbeats is not None else ''}")
    eligible = is_deterministic_for_cache(snippet.code)
    use_shared_sf = cache.singleflight_enabled and eligible

    async def _compute_for_flight(flight: InflightFlight) -> RawVerifyOutcome:
        is_shared = use_shared_sf and flight.shared
        raw_item = await _run_uncached(max(ctx.timeout, cache.server_max_timeout) if is_shared else ctx.timeout, True, on_exec_start=flight.mark_executing, cancel_reason_fn=lambda: "timeout" if flight.timed_out_waiters > 0 else "cancelled", use_wall=None if is_shared else ctx.wall_deadline)
        exec_s, diag, shifted = float(raw_item.get("time", 0.0)), raw_item.get("diagnostics"), bool(raw_item.get("positions_shifted", False))
        if not raw_item.get("_header_error") and not raw_item.get("_uncacheable") and raw_item.get("error") is None and isinstance(resp := raw_item.get("response"), dict) and "message" not in resp and resp.get("cancelled") is not True and resp.get("dirty") is not True and resp.get("tainted") is not True and is_valid_env_id(resp.get("env")):
            return RawVerifyOutcome(payload=resp, is_cacheable=True, exec_s=exec_s, positions_shifted=shifted, diagnostics=diag)
        unc = {"__uncacheable_item__": True, "_header_error": bool(raw_item.get("_header_error")), **{k: raw_item.get(k) for k in ("time", "error", "response", "diagnostics", "outcome_kind", "retryable", "positions_shifted")}}
        return RawVerifyOutcome(payload=unc, is_cacheable=False, exec_s=exec_s, positions_shifted=shifted, diagnostics=diag)

    out_meta, t0 = FlightMeta(), time.perf_counter()
    try:
        cached_payload, status = await cache.execute(key=key, header_line_count=0, timeout=ctx.timeout, bypass_cache=False, eligible=eligible, return_raw_bytes=ctx.allow_raw_fragment, queue_timeout=max(mgr.max_wait, float(ctx.timeout)), wall_deadline=ctx.wall_deadline, compute_fn=_compute_for_flight, pass_flight=True, out_meta=out_meta)
    except (LeanExecTimeoutError, asyncio.TimeoutError):
        return _err_item(snippet.id, ctx.timeout, f"Lean REPL command timed out in {ctx.timeout} seconds", outcome_kind="lean_timeout", retryable=False), "MISS"
    except (QueueTimeoutError, ServerDrainingError) as exc:
        return _err_item(snippet.id, round(time.perf_counter() - t0, 6), str(exc), outcome_kind="shutting_down" if isinstance(exc, ServerDrainingError) else "queue_timeout", retryable=True), "MISS"

    wall_s = round(time.perf_counter() - t0, 6)
    rep_time = float(out_meta.exec_s) if out_meta.exec_s > 0.0 else wall_s
    if isinstance(cached_payload, CachedRawResult):
        okind, ret = _classify_raw_cached_outcome(cached_payload.raw_bytes, cached_payload.has_err, cached_payload.sorry_cnt)
        out_item: dict[str, Any] = {"id": snippet.id, "time": rep_time, "response": wrap_raw_json_fragment(cached_payload.raw_bytes), "outcome_kind": okind, "retryable": ret, "_raw_response_bytes": cached_payload.raw_bytes, "_trace_has_err": cached_payload.has_err, "_trace_sorries": cached_payload.sorry_cnt}
    elif isinstance(cached_payload, dict) and cached_payload.get("__uncacheable_item__") is True:
        if status == "COALESCE" and cached_payload.get("_header_error"):
            return await _run_uncached(ctx.timeout, ctx.reuse), "BYPASS"
        return {
            "id": snippet.id, "time": float(cached_payload.get("time") or wall_s),
            "outcome_kind": str(cached_payload.get("outcome_kind") or "worker_crash"), "retryable": bool(cached_payload.get("retryable", False)),
            **{k: cached_payload[k] for k in ("error", "response") if cached_payload.get(k) is not None},
            **({"positions_shifted": True} if cached_payload.get("positions_shifted") else {}),
            **({"diagnostics": cached_payload["diagnostics"]} if (ctx.debug and cached_payload.get("diagnostics")) else {}),
        }, status
    else:
        okind, ret = _classify_lean_payload_outcome(cached_payload) if isinstance(cached_payload, dict) else ("protocol_error", True)
        out_item = {"id": snippet.id, "time": rep_time, "response": cached_payload, "outcome_kind": okind, "retryable": ret}

    baked = mgr.default_options if parsed.routing_mode == RoutingMode.EMPTY_HEADER else {}
    if is_promoted:
        out_item["header_promoted"] = True
    if out_meta.positions_shifted or (parsed.header_line_count == 0 and any(not (k in baked and option_values_equal(baked[k], v)) for k, v in ctx.effective_options.items())):
        out_item["positions_shifted"] = True
    if ctx.debug:
        out_item["diagnostics"] = out_meta.diagnostics or {"repl_uuid": f"cache-{status.lower()}", "cpu_max": 0.0, "cpu_ms": 0.0, "memory_max": 0, **({"heartbeats": out_meta.heartbeats} if out_meta.heartbeats is not None else {})}
    return out_item, status


def _task_exc_item(sid: str, exc: BaseException) -> dict[str, Any] | None:
    if isinstance(exc, asyncio.CancelledError) and ((cur_t := asyncio.current_task()) is None or getattr(cur_t, "cancelling", lambda: 0)() == 0):
        return {"id": sid, "time": 0.0, "verdict": "cancelled", "cancelled": True, "error": "Snippet verification task was cancelled", "outcome_kind": "cancelled", "retryable": False}
    return None if (isinstance(exc, asyncio.CancelledError) or not isinstance(exc, Exception)) else _err_item(sid, 0.0, f"Internal verification error: {exc}", outcome_kind="worker_crash", retryable=True)


async def run_checks_dicts(
    snippets: list[Snippet], timeout: float, debug: bool, manager: Manager, cache: VerificationCacheSingleflight,
    workspace_fp: str, reuse: bool, infotree: Infotree | str | None = None, bypass_cache: bool = False,
    options: dict[str, Any] | None = None, import_policy: str = "exact", allow_raw_fragment: bool = False,
    group_id: str | None = None, stop_on_first_pass: bool = False, group_join: bool = False,
    tenant_scope: str = "local", include_decls: bool = False, target_name: str | None = None,
    allowed_axioms: list[str] | None = None, max_heartbeats: int | None = None, wall_deadline: float | None = None,
) -> tuple[list[dict[str, Any]], str]:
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
    if max_heartbeats is not None and not getattr(getattr(manager.launch_spec, "capabilities", None), "max_heartbeats", False):
        raise HTTPException(422, "Active REPL does not support per-request max_heartbeats")

    norm_group = normalize_group_id(group_id)
    has_group, auto_stop, allow_hist = bool(norm_group), bool(norm_group and stop_on_first_pass), bool(group_join and not bypass_cache)
    need_decls = bool(include_decls or ((auto_stop or target_name is not None or allowed_axioms is not None) and getattr(getattr(manager.launch_spec, "capabilities", None), "declarations", False)))
    group_key = (tenant_scope, norm_group)
    if has_group:
        prior_winner, prior_code, prior_active = manager.get_recent_group_winner_info(group_key, allow_historical=allow_hist)
        if prior_winner is not None and not any((not prior_active) and prior_code is not None and s.id == prior_winner and s.code == prior_code for s in snippets):
            manager.metrics.group_siblings_cancelled_total += len(snippets)
            return [_cancelled_item(s.id, prior_winner) for s in snippets], "BYPASS"

    n_snips, total_bytes = len(snippets), sum(len(s.code.encode("utf-8")) for s in snippets)
    try:
        manager.try_admit_batch(n_snips, total_bytes)
    except ServerDrainingError:
        raise HTTPException(503, "Server is draining", headers={"Retry-After": "5"}) from None
    except NoAvailableReplError:
        raise HTTPException(429, "Server admission queue saturated", headers={"Retry-After": "1"}) from None

    ctx = _ExecCtx(manager, cache, workspace_fp, timeout, debug, reuse, infotree_norm, bypass_cache, merged_options, opts_cmd_key, import_policy, allow_raw_fragment and (not need_decls or include_decls), need_decls, max_heartbeats, wall_deadline)
    group_state, spawned_tasks = None, []
    try:
        if n_snips == 1 and not has_group:
            try:
                it0, st0 = await _execute_single_with_cache(ctx, snippets[0], parse_lean_snippet(snippets[0].code))
                _strip_internal_decls_if_unrequested(it0, include_decls)
                return [it0], (st0 or "BYPASS")
            except BaseException as exc:
                if (mapped := _task_exc_item(snippets[0].id, exc)) is not None:
                    return [mapped], "BYPASS"
                raise

        group_state, batch_seq = (manager.enter_group_batch(group_key), manager.next_group_batch_seq()) if has_group else (None, 0)
        parsed_list = [parse_lean_snippet(s.code) for s in snippets]
        t1_pairs = [_resolve_tier1(p, manager, import_policy) for p in parsed_list]
        costs = [predict_snippet_cost(p.body, timeout) for p in parsed_list]
        use_prefix_batch = reuse and manager.prefix_affinity_active
        prefixes = [extract_prefix_hashes("import Mathlib", opts_cmd_key, parsed_list[i].body) if (use_prefix_batch and t1_pairs[i][0]) else (0, 0, 0.0, 0.0) for i in range(n_snips)]
        prefix_sems: dict[int, asyncio.Semaphore] = {}
        if use_prefix_batch and n_snips >= 4:
            cohort_k = max(1, int(get_env("LEAN_SERVER_PREFIX_BATCH_K", "4") or "4"))
            prefix_sems = {pa: asyncio.Semaphore(cohort_k) for pa, cnt in Counter(p[0] for p in prefixes if p[0]).items() if cnt >= 4 and cnt > cohort_k}

        async def _run_grouped_item(orig_idx: int) -> tuple[dict[str, Any], str]:
            snip, item_uid = snippets[orig_idx], (batch_seq, orig_idx)

            def _other_winner() -> str | None:
                if group_state is None:
                    return None
                if group_state.winner_id is not None:
                    return None if group_state.winner_uid == item_uid else group_state.winner_id
                w_id, w_code, w_act = manager.get_recent_group_winner_info(group_key, allow_historical=allow_hist)
                return None if (w_id is None or ((not w_act) and w_code is not None and snip.id == w_id and snip.code == w_code)) else w_id

            def _cancel_for(wid: str, dt: float = 0.0) -> tuple[dict[str, Any], str]:
                manager.metrics.group_siblings_cancelled_total += 1
                return _cancelled_item(snip.id, wid, dt), "BYPASS"

            if (active_winner := _other_winner()) is not None:
                return _cancel_for(active_winner)
            t_start, p_info = time.perf_counter(), prefixes[orig_idx]
            p_sem = prefix_sems.get(p_info[0]) if p_info[0] else None
            try:
                if p_sem is not None:
                    if (rem_p := _rem_deadline(wall_deadline)) is not None:
                        try:
                            if rem_p <= 0.0:
                                raise asyncio.TimeoutError()
                            await asyncio.wait_for(p_sem.acquire(), timeout=rem_p)
                        except asyncio.TimeoutError:
                            return _err_item(snip.id, round(time.perf_counter() - t_start, 6), "Request deadline expired while waiting for prefix cohort", outcome_kind="queue_timeout", retryable=True), "BYPASS"
                    else:
                        await p_sem.acquire()
                try:
                    if p_sem is not None and (active_w2 := _other_winner()) is not None:
                        return _cancel_for(active_w2)
                    item, st = await _execute_single_with_cache(ctx, snip, parsed_list[orig_idx], pre_tier1=t1_pairs[orig_idx], pre_cost=costs[orig_idx], pre_prefix=p_info)
                finally:
                    if p_sem is not None:
                        p_sem.release()
                if auto_stop and group_state is not None and _is_clean_verified_pass(item, parsed_list[orig_idx], opts_cmd_key, target_name=target_name, allowed_axioms=allowed_axioms):
                    manager.notify_group_verified_winner(group_state, snip.id, asyncio.current_task(), item_uid, snip.code)
                _strip_internal_decls_if_unrequested(item, include_decls)
                return item, st
            except asyncio.CancelledError:
                if group_state is not None and group_state.winner_id is not None:
                    return _cancel_for(group_state.winner_id, round(time.perf_counter() - t_start, 6))
                raise

        def _dispatch_key(i: int) -> tuple[int, float, int]:
            is_unb, _, pred_ms = costs[i]
            mode, is_t1 = parsed_list[i].routing_mode, t1_pairs[i][0]
            if auto_stop:
                return (0, pred_ms, i) if mode == RoutingMode.EMPTY_HEADER else (((3 if is_unb else 1), pred_ms, i) if is_t1 else ((2 if mode == RoutingMode.CACHED_HEADER else 4), pred_ms, i))
            if mode == RoutingMode.EMPTY_HEADER or (mode == RoutingMode.CACHED_HEADER and not is_t1):
                return (0, -pred_ms, i)
            return (1, -pred_ms, i) if (is_t1 and not is_unb) else ((2, -pred_ms, i) if mode == RoutingMode.WHOLE_FILE_FRESH else (3, pred_ms, i))

        tasks_by_idx: list[asyncio.Task[tuple[dict[str, Any], str]] | None] = [None] * n_snips
        for orig_idx in sorted(range(n_snips), key=_dispatch_key):
            task = asyncio.create_task(_run_grouped_item(orig_idx))
            tasks_by_idx[orig_idx] = task
            spawned_tasks.append(task)
            if group_state is not None:
                group_state.tasks.add(task)

        items, statuses = [], []
        for idx, res in enumerate(await asyncio.gather(*(t for t in tasks_by_idx if t is not None), return_exceptions=True)):
            if isinstance(res, BaseException):
                if (mapped := _task_exc_item(snippets[idx].id, res)) is None:
                    for t in tasks_by_idx:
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

    async def _poll() -> None:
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

    def _arm() -> None:
        nonlocal watch_task
        if cur_task is not None and not cur_task.done():
            watch_task = loop.create_task(_poll())

    timer = loop.call_later(0.5, _arm)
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
    st, t0 = raw_request.app.state, time.perf_counter()
    pins: dict[str, Any] = getattr(st, "health_pins", {})
    server_fp = str(pins.get("fingerprint", ""))

    exp_fp = (opts.expected_fingerprint or "").strip() or _parse_if_match_fingerprint(raw_request.headers.get("if-match"))
    if exp_fp and server_fp and exp_fp != server_fp:
        raise HTTPException(409, detail={"error": f"Expected fingerprint {exp_fp!r} does not match server fingerprint {server_fp!r}", "expected_fingerprint": exp_fp, "actual_fingerprint": server_fp, "outcome_kind": "protocol_error", "retryable": False}, headers={"X-Leanpool-Fingerprint": server_fp})

    wall_s: float | None = float(opts.wall_timeout) if opts.wall_timeout is not None else None
    if raw_dl_hdr := raw_request.headers.get("x-request-deadline-ms", "").strip():
        try:
            dl_ms = float(raw_dl_hdr)
        except ValueError:
            raise HTTPException(422, f"Invalid X-Request-Deadline-Ms header: {raw_dl_hdr!r}") from None
        if not math.isfinite(dl_ms) or dl_ms <= 0.0:
            raise HTTPException(422, f"X-Request-Deadline-Ms must be positive: {raw_dl_hdr!r}")
        wall_s = (dl_ms / 1000.0) if wall_s is None else min(wall_s, dl_ms / 1000.0)
    wall_deadline = (time.monotonic() + wall_s) if wall_s is not None else None

    bypass = opts.bypass_cache or raw_request.headers.get("x-bypass-cache", "").strip().lower() in ("1", "true", "yes") or any(tok in raw_request.headers.get("cache-control", "").lower() for tok in ("no-cache", "no-store"))
    results, cache_status = await _await_with_disconnect(
        raw_request,
        run_checks_dicts(
            snippets, timeout, debug, st.manager, st.cache, str(getattr(st, "workspace_fingerprint", "default")), reuse, infotree,
            bypass_cache=bypass, options=opts.options, import_policy=opts.import_policy, allow_raw_fragment=True,
            group_id=opts.group_id, stop_on_first_pass=opts.effective_stop_on_first, group_join=opts.group_join,
            tenant_scope=_tenant_scope(raw_request), include_decls=opts.include_decls, target_name=opts.target_name,
            allowed_axioms=opts.allowed_axioms, max_heartbeats=opts.max_heartbeats, wall_deadline=wall_deadline,
        ),
    )
    wall_ms, lean_exec_ms = (time.perf_counter() - t0) * 1000.0, sum(float(r.get("time") or 0.0) for r in results) * 1000.0
    try:
        trace_ring, telem_sink = getattr(st, "trace_ring", None), getattr(st, "telemetry_sink", None)
        if trace_ring is not None or telem_sink is not None:
            ev = build_batch_trace_event(endpoint=endpoint, results=results, cache_status=cache_status, wall_ms=wall_ms, lean_exec_ms=lean_exec_ms, timeout_s=timeout, infotree=infotree, bypass_cache=bypass, import_policy=opts.import_policy, lean_version=str(pins.get("lean_version", "unknown")), fingerprint=server_fp)
            if trace_ring is not None:
                trace_ring.append(ev)
            if telem_sink is not None:
                telem_sink.enqueue_event(ev)
    except Exception as exc:
        logger.debug("Telemetry recording skipped: {}", exc)
    headers = {"X-Cache-Status": cache_status, "Server-Timing": f"exec;dur={lean_exec_ms:.2f}, total;dur={wall_ms:.2f}", **({"X-Leanpool-Fingerprint": server_fp} if server_fp else {}), **({"X-Lean-Version": str(pins["lean_version"])} if pins.get("lean_version") else {})}
    return results, headers


def _format_verify_item(item: dict[str, Any]) -> dict[str, Any]:
    raw_resp_bytes = _pop_trace_meta(item)
    resp_obj, err_obj, time_val = item.get("response"), item.get("error"), item.get("time")
    ext_resp = splice_json_object_field(raw_resp_bytes, "time", time_val) if raw_resp_bytes is not None else ({**resp_obj, "time": time_val} if isinstance(resp_obj, dict) else None)
    entry: dict[str, Any] = {
        "custom_id": item["id"], "outcome_kind": str(item.get("outcome_kind") or "worker_crash"), "retryable": bool(item.get("retryable", False)),
        **({"error": err_obj} if err_obj is not None else {}), **({"response": ext_resp} if ext_resp is not None else {}),
        **{k: True for k in ("header_promoted", "positions_shifted") if item.get(k)},
    }
    if item.get("cancelled"):
        entry.update(verdict="cancelled", cancelled=True, **({"cancelled_by": item["cancelled_by"]} if item.get("cancelled_by") else {}))
        if ext_resp is None:
            entry["response"] = {"messages": [{"severity": "error", "data": str(err_obj or "Verification cancelled")}], "time": float(time_val or 0.0)}
    return entry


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
    return fast_json_response({"results": [_format_verify_item(it) for it in check_dicts]}, headers=headers)


@router.post("/groups/{group_id}/cancel")
async def cancel_group_endpoint(group_id: str, raw_request: Request, body: GroupCancelRequest | None = None, _: str | None = Depends(require_key)) -> Response:
    if not (norm_group := normalize_group_id(group_id)):
        raise HTTPException(422, "group_id must be non-empty")
    winner_id = (body.winner_id if body is not None else "client").strip() or "client"
    cancelled_cnt = raw_request.app.state.manager.cancel_group((_tenant_scope(raw_request), norm_group), winner_id=winner_id)
    return fast_json_response({"group_id": group_id, "winner_id": winner_id, "cancelled_inflight": cancelled_cnt})
