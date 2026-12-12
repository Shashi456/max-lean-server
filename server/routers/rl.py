"""`/rl/register`, `/rl/check`, and `/rl/targets` endpoints."""

from __future__ import annotations

import asyncio
import time
from typing import Any, cast

from fastapi import APIRouter, Depends, HTTPException, Request, Response

from ..rl_models import RLCheckRequest, RLCheckResponse, RLRegisterRequest, RLRegisterResponse
from ..rl_workers import (
    RLBackpressureError,
    RLCheckerService,
    RLConflictError,
    RLServiceDrainingError,
    RLWorkerError,
)
from ..settings import fast_json_response, require_key, require_rl_admin_key
from .check import await_with_disconnect

router = APIRouter()


def get_rl_service(request: Request) -> RLCheckerService:
    svc = getattr(request.app.state, "rl_service", None)
    if svc is None or not svc.enabled:
        raise HTTPException(503, "RL checker service unavailable", headers={"Retry-After": "2"})
    return cast(RLCheckerService, svc)


def _pin_headers(request: Request, svc: RLCheckerService | None = None, extra: dict[str, str] | None = None) -> dict[str, str] | None:
    pins: dict[str, Any] = getattr(request.app.state, "health_pins", {})
    fp = str(pins.get("fingerprint") or (svc.env_id if svc is not None else "") or "")
    lv = str(pins.get("lean_version") or (svc.lean_version if svc is not None else "") or "")
    env_id = str((svc.env_id if svc is not None else "") or pins.get("rl_env_id") or "")
    hdrs = {
        **({"X-Leanpool-Fingerprint": fp} if fp else {}),
        **({"X-Lean-Version": lv} if lv else {}),
        **({"X-Lean-RL-Env-Id": env_id} if env_id else {}),
        **(extra or {}),
    }
    return hdrs or None


@router.post("/register", response_model=RLRegisterResponse)
async def rl_register(
    req: RLRegisterRequest,
    raw_request: Request,
    svc: RLCheckerService = Depends(get_rl_service),
    _: str | None = Depends(require_rl_admin_key),
) -> Response:
    try:
        prob = await svc.register_problem(req)
    except RLConflictError as exc:
        raise HTTPException(409, str(exc)) from exc
    except ValueError as exc:
        raise HTTPException(422, str(exc)) from exc
    except RLServiceDrainingError as exc:
        raise HTTPException(503, str(exc), headers={"Retry-After": "2"}) from exc
    except (RuntimeError, RLWorkerError, asyncio.TimeoutError) as exc:
        raise HTTPException(503, str(exc), headers={"Retry-After": "2"}) from exc
    return fast_json_response(prob.to_summary(), headers=_pin_headers(raw_request, svc))


@router.get("/targets")
async def rl_list_targets(
    raw_request: Request,
    svc: RLCheckerService = Depends(get_rl_service),
    _: str | None = Depends(require_key),
) -> Response:
    return fast_json_response({"targets": svc.registry.list_summaries()}, headers=_pin_headers(raw_request, svc))


@router.get("/targets/{problem_id}")
async def rl_get_target(
    problem_id: str,
    raw_request: Request,
    svc: RLCheckerService = Depends(get_rl_service),
    _: str | None = Depends(require_key),
) -> Response:
    if (prob := await svc.get_or_hydrate_problem(problem_id)) is None:
        raise HTTPException(404, f"Unknown problem_id: {problem_id}")
    return fast_json_response(prob.to_summary(), headers=_pin_headers(raw_request, svc))


@router.delete("/targets/{problem_id}")
async def rl_delete_target(
    problem_id: str,
    raw_request: Request,
    svc: RLCheckerService = Depends(get_rl_service),
    _: str | None = Depends(require_rl_admin_key),
) -> Response:
    try:
        deleted = await svc.delete_problem(problem_id)
    except RLServiceDrainingError as exc:
        raise HTTPException(503, str(exc), headers={"Retry-After": "2"}) from exc
    if not deleted:
        raise HTTPException(404, f"Unknown problem_id: {problem_id}")
    return fast_json_response({"deleted": True, "problem_id": problem_id}, headers=_pin_headers(raw_request, svc))


@router.post("/check", response_model=RLCheckResponse)
async def rl_check(
    req: RLCheckRequest,
    raw_request: Request,
    svc: RLCheckerService = Depends(get_rl_service),
    _: str | None = Depends(require_key),
) -> Response:
    t0 = time.perf_counter()
    idem_key = (raw_request.headers.get("x-idempotency-key") or "").strip()
    try:
        if idem_key:
            payload, replayed = await await_with_disconnect(
                raw_request, svc.check_batch_idempotent(req, idem_key), poll_s=0.25
            )
        else:
            replayed = False
            prob, results = await await_with_disconnect(raw_request, svc.check_batch(req), poll_s=0.25)
            payload = {
                "problem_id": prob.problem_id,
                "spec_digest": prob.spec_digest,
                "env_id": prob.env_id or svc.env_id,
                "results": [r.model_dump() for r in results],
            }
    except KeyError as exc:
        raise HTTPException(404, str(exc)) from exc
    except ValueError as exc:
        raise HTTPException(422, str(exc)) from exc
    except RLConflictError as exc:
        raise HTTPException(409, str(exc)) from exc
    except RLBackpressureError as exc:
        raise HTTPException(429, str(exc), headers={"Retry-After": str(exc.retry_after_s)}) from exc
    except RLServiceDrainingError as exc:
        raise HTTPException(503, str(exc), headers={"Retry-After": "2"}) from exc
    except RuntimeError as exc:
        raise HTTPException(503, str(exc), headers={"Retry-After": "2"}) from exc
    wall_ms = (time.perf_counter() - t0) * 1000.0
    extra_hdrs = {
        "Server-Timing": f"total;dur={wall_ms:.2f}",
        **({"X-Idempotency-Replayed": "true"} if replayed else {}),
    }
    return fast_json_response(payload, headers=_pin_headers(raw_request, svc, extra_hdrs))
