"""`/rl/register`, `/rl/check`, and `/rl/targets` endpoints."""

from __future__ import annotations

import asyncio
import time
from typing import Any, cast

from fastapi import APIRouter, Depends, HTTPException, Request, Response

from ..auth import require_key, require_rl_admin_key
from ..fast_json import fast_json_response
from ..rl_models import (
    RLCheckRequest,
    RLCheckResponse,
    RLRegisterRequest,
    RLRegisterResponse,
)
from ..rl_workers import RLCheckerService, RLConflictError, RLWorkerError

router = APIRouter()


def get_rl_service(request: Request) -> RLCheckerService:
    svc = getattr(request.app.state, "rl_service", None)
    if svc is None or not svc.enabled:
        raise HTTPException(503, "RL checker service unavailable")
    return cast(RLCheckerService, svc)


@router.post("/register", response_model=RLRegisterResponse)
async def rl_register(
    req: RLRegisterRequest,
    svc: RLCheckerService = Depends(get_rl_service),
    _: str | None = Depends(require_rl_admin_key),
) -> Response:
    try:
        prob = await svc.register_problem(req)
    except RLConflictError as exc:
        raise HTTPException(409, str(exc)) from exc
    except ValueError as exc:
        raise HTTPException(422, str(exc)) from exc
    except (RuntimeError, RLWorkerError, asyncio.TimeoutError) as exc:
        raise HTTPException(503, str(exc)) from exc
    return fast_json_response(prob.to_summary())


@router.get("/targets")
async def rl_list_targets(
    svc: RLCheckerService = Depends(get_rl_service),
    _: str | None = Depends(require_key),
) -> Response:
    return fast_json_response({"targets": svc.registry.list_summaries()})


@router.get("/targets/{problem_id}")
async def rl_get_target(
    problem_id: str,
    svc: RLCheckerService = Depends(get_rl_service),
    _: str | None = Depends(require_key),
) -> Response:
    prob = svc.registry.get(problem_id)
    if prob is None:
        raise HTTPException(404, f"Unknown problem_id: {problem_id}")
    return fast_json_response(prob.to_summary())


@router.delete("/targets/{problem_id}")
async def rl_delete_target(
    problem_id: str,
    svc: RLCheckerService = Depends(get_rl_service),
    _: str | None = Depends(require_rl_admin_key),
) -> Response:
    if not await svc.delete_problem(problem_id):
        raise HTTPException(404, f"Unknown problem_id: {problem_id}")
    return fast_json_response({"deleted": True, "problem_id": problem_id})


@router.post("/check", response_model=RLCheckResponse)
async def rl_check(
    req: RLCheckRequest,
    raw_request: Request,
    svc: RLCheckerService = Depends(get_rl_service),
    _: str | None = Depends(require_key),
) -> Response:
    t0 = time.perf_counter()
    work_task = asyncio.create_task(svc.check_batch(req))

    async def _watch_disconnect() -> bool:
        while True:
            await asyncio.sleep(0.25)
            try:
                if await raw_request.is_disconnected():
                    return True
            except Exception:
                return False

    watch_task = asyncio.create_task(_watch_disconnect())
    try:
        done, _ = await asyncio.wait(
            {work_task, watch_task},
            return_when=asyncio.FIRST_COMPLETED,
        )
        if work_task in done:
            try:
                prob, results = work_task.result()
            except KeyError as exc:
                raise HTTPException(404, str(exc)) from exc
            except RLConflictError as exc:
                raise HTTPException(409, str(exc)) from exc
            except RuntimeError as exc:
                raise HTTPException(503, str(exc)) from exc
        else:
            disconnected = False
            if not watch_task.cancelled() and watch_task.exception() is None:
                disconnected = bool(watch_task.result())
            if disconnected:
                work_task.cancel()
                try:
                    await work_task
                except (asyncio.CancelledError, Exception):
                    pass
                raise HTTPException(499, "Client disconnected")
            try:
                prob, results = await work_task
            except KeyError as exc:
                raise HTTPException(404, str(exc)) from exc
            except RLConflictError as exc:
                raise HTTPException(409, str(exc)) from exc
            except RuntimeError as exc:
                raise HTTPException(503, str(exc)) from exc
    finally:
        for t in (watch_task, work_task):
            if not t.done():
                t.cancel()
                try:
                    await t
                except (asyncio.CancelledError, Exception):
                    pass

    wall_ms = (time.perf_counter() - t0) * 1000.0
    payload: dict[str, Any] = {
        "problem_id": prob.problem_id,
        "spec_digest": prob.spec_digest,
        "results": [r.model_dump() for r in results],
    }
    return fast_json_response(
        payload,
        headers={"Server-Timing": f"total;dur={wall_ms:.2f}"},
    )
