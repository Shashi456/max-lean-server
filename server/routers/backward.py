"""Legacy `/verify` and `/one_pass_verify_batch` endpoints."""

from __future__ import annotations

import time
from typing import Any

from fastapi import APIRouter, Depends, Request, Response
from kimina_client import Infotree, Snippet, VerifyRequestBody, VerifyResponse
from pydantic import Field

from ..auth import require_key
from ..cache_singleflight import VerificationCacheSingleflight
from ..fast_json import fast_json_response, splice_json_object_field
from ..manager import Manager
from .check import (
    _await_with_zero_overhead_disconnect,
    build_standard_response_headers,
    get_cache,
    get_manager,
    get_workspace_fp,
    is_bypass_cache_requested,
    record_request_telemetry,
    resolve_tenant_scope,
    run_checks_dicts,
)

router = APIRouter()


class OptVerifyRequestBody(VerifyRequestBody):
    timeout: float = Field(300.0, gt=0, allow_inf_nan=False)
    infotree_type: Infotree | str | None = None
    bypass_cache: bool = False
    options: dict[str, bool | int | str] | None = None
    import_policy: str = "exact"
    group_id: str | None = None
    stop_on_first_pass: bool = False
    stop_after_first_verified: bool | None = None
    group_join: bool = False


@router.post(
    "/one_pass_verify_batch",
    response_model=VerifyResponse,
    response_model_exclude_none=True,
)
@router.post(
    "/verify",
    response_model=VerifyResponse,
    response_model_exclude_none=True,
)
async def one_pass_verify_batch(
    body: OptVerifyRequestBody,
    raw_request: Request,
    manager: Manager = Depends(get_manager),
    cache: VerificationCacheSingleflight = Depends(get_cache),
    workspace_fp: str = Depends(get_workspace_fp),
    _: str | None = Depends(require_key),
) -> Response:
    snippets = [
        Snippet(id=str(code.custom_id), code=str(code.get_proof_content() or ""))
        for code in body.codes
    ]
    bypass = is_bypass_cache_requested(raw_request, body.bypass_cache)
    eff_stop = (
        body.stop_after_first_verified
        if body.stop_after_first_verified is not None
        else body.stop_on_first_pass
    )
    tenant = resolve_tenant_scope(raw_request)
    t0 = time.perf_counter()

    check_dicts, cache_status = await _await_with_zero_overhead_disconnect(
        raw_request,
        run_checks_dicts(
            snippets,
            float(body.timeout),
            False,
            manager,
            cache,
            workspace_fp,
            not body.disable_cache,
            body.infotree_type,
            bypass_cache=bypass,
            options=body.options,
            import_policy=body.import_policy,
            allow_raw_fragment=True,
            group_id=body.group_id,
            stop_on_first_pass=eff_stop,
            group_join=body.group_join,
            tenant_scope=tenant,
        ),
    )
    wall_ms = (time.perf_counter() - t0) * 1000.0
    lean_exec_ms = sum(float(r.get("time") or 0.0) for r in check_dicts) * 1000.0
    record_request_telemetry(
        raw_request,
        endpoint=str(raw_request.url.path),
        results=check_dicts,
        cache_status=cache_status,
        wall_ms=wall_ms,
        lean_exec_ms=lean_exec_ms,
        timeout_s=float(body.timeout),
        infotree=body.infotree_type,
        bypass_cache=bypass,
        import_policy=body.import_policy,
    )

    results: list[dict[str, Any]] = []
    for item in check_dicts:
        raw_resp_bytes = item.pop("_raw_response_bytes", None)
        item.pop("_trace_has_err", None)
        item.pop("_trace_sorries", None)

        resp_obj = item.get("response")
        err_obj = item.get("error")
        time_val = item.get("time")

        extended_resp: Any | None = None
        if isinstance(raw_resp_bytes, bytes):
            extended_resp = splice_json_object_field(raw_resp_bytes, "time", time_val)
        elif isinstance(resp_obj, dict):
            extended_resp = {**resp_obj, "time": time_val}

        entry: dict[str, Any] = {"custom_id": item["id"]}
        if err_obj is not None:
            entry["error"] = err_obj
        if extended_resp is not None:
            entry["response"] = extended_resp
        if item.get("cancelled"):
            entry["verdict"] = "cancelled"
            entry["cancelled"] = True
            if item.get("cancelled_by"):
                entry["cancelled_by"] = item["cancelled_by"]
            if extended_resp is None:
                entry["response"] = {
                    "messages": [
                        {
                            "severity": "error",
                            "data": str(err_obj or "Verification cancelled"),
                        }
                    ],
                    "time": float(time_val or 0.0),
                }
        if item.get("header_promoted"):
            entry["header_promoted"] = True
        results.append(entry)

    return fast_json_response(
        {"results": results},
        headers=build_standard_response_headers(
            raw_request,
            cache_status=cache_status,
            wall_ms=wall_ms,
            lean_exec_ms=lean_exec_ms,
        ),
    )
