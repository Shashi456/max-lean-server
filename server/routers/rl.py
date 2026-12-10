"""`/rl/register`, `/rl/check`, and `/rl/targets` endpoints."""

from __future__ import annotations

import asyncio
import time
from typing import Any, cast

from fastapi import APIRouter, Depends, HTTPException, Request, Response

from ..rl_models import RLCheckRequest, RLCheckResponse, RLRegisterRequest, RLRegisterResponse
from ..rl_workers import RLCheckerService, RLConflictError, RLWorkerError
from ..settings import fast_json_response, require_key, require_rl_admin_key
from .check import await_with_disconnect

router = APIRouter()


def get_rl_service(request: Request) -> RLCheckerService:
    svc = getattr(request.app.state, "rl_service", None)
    if svc is None or not svc.enabled:
        raise HTTPException(503, "RL checker service unavailable")
    return cast(RLCheckerService, svc)


def _pin_headers(request: Request, extra: dict[str, str] | None = None) -> dict[str, str] | None:
    pins: dict[str, Any] = getattr(request.app.state, "health_pins", {})
    hdrs = {
        **({"X-Leanpool-Fingerprint": str(pins["fingerprint"])} if pins.get("fingerprint") else {}),
        **({"X-Lean-Version": str(pins["lean_version"])} if pins.get("lean_version") else {}),
        **(extra or {}),
    }
    return hdrs or None


@router.post("/register", response_model=RLRegisterResponse)
async def rl_register(
    req: RLRegisterRequest, raw_request: Request, svc: RLCheckerService = Depends(get_rl_service), _: str | None = Depends(require_rl_admin_key)
) -> Response:
    try:
        prob = await svc.register_problem(req)
    except RLConflictError as exc:
        raise HTTPException(409, str(exc)) from exc
    except ValueError as exc:
        raise HTTPException(422, str(exc)) from exc
    except (RuntimeError, RLWorkerError, asyncio.TimeoutError) as exc:
        raise HTTPException(503, str(exc)) from exc
    return fast_json_response(prob.to_summary(), headers=_pin_headers(raw_request))


@router.get("/targets")
async def rl_list_targets(raw_request: Request, svc: RLCheckerService = Depends(get_rl_service), _: str | None = Depends(require_key)) -> Response:
    return fast_json_response({"targets": svc.registry.list_summaries()}, headers=_pin_headers(raw_request))


@router.get("/targets/{problem_id}")
async def rl_get_target(problem_id: str, raw_request: Request, svc: RLCheckerService = Depends(get_rl_service), _: str | None = Depends(require_key)) -> Response:
    if (prob := svc.registry.get(problem_id)) is None:
        raise HTTPException(404, f"Unknown problem_id: {problem_id}")
    return fast_json_response(prob.to_summary(), headers=_pin_headers(raw_request))


@router.delete("/targets/{problem_id}")
async def rl_delete_target(problem_id: str, raw_request: Request, svc: RLCheckerService = Depends(get_rl_service), _: str | None = Depends(require_rl_admin_key)) -> Response:
    if not await svc.delete_problem(problem_id):
        raise HTTPException(404, f"Unknown problem_id: {problem_id}")
    return fast_json_response({"deleted": True, "problem_id": problem_id}, headers=_pin_headers(raw_request))


@router.post("/check", response_model=RLCheckResponse)
async def rl_check(
    req: RLCheckRequest, raw_request: Request, svc: RLCheckerService = Depends(get_rl_service), _: str | None = Depends(require_key)
) -> Response:
    t0 = time.perf_counter()
    try:
        prob, results = await await_with_disconnect(raw_request, svc.check_batch(req), poll_s=0.25)
    except KeyError as exc:
        raise HTTPException(404, str(exc)) from exc
    except RLConflictError as exc:
        raise HTTPException(409, str(exc)) from exc
    except RuntimeError as exc:
        raise HTTPException(503, str(exc)) from exc
    wall_ms = (time.perf_counter() - t0) * 1000.0
    payload = {"problem_id": prob.problem_id, "spec_digest": prob.spec_digest, "results": [r.model_dump() for r in results]}
    return fast_json_response(payload, headers=_pin_headers(raw_request, {"Server-Timing": f"total;dur={wall_ms:.2f}"}))
