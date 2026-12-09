"""Health, pin info, Prometheus/JSON metrics, and bounded debug endpoints."""

from __future__ import annotations

import time
from typing import Any

from fastapi import APIRouter, Depends, Request, Response

from ..__version__ import __version__
from ..auth import require_key
from ..fast_json import fast_json_response

router = APIRouter()


def _prom_escape(val: str) -> str:
    return val.replace("\\", "\\\\").replace('"', '\\"').replace("\n", " ")


def _compute_lifecycle_state(manager: Any | None) -> tuple[str, str, int, list[str]]:
    """Return `(http_status_label, state, http_code, degraded_reasons)`."""
    if manager is None:
        return "ok", "ready", 200, []
    if getattr(manager, "_shutting_down", False):
        return "draining", "draining", 503, []

    pool_ready = bool(manager.pool_ready)
    bg_warming = (
        getattr(manager, "_tier1_bg_inflight", 0)
        + getattr(manager, "_standby_warming", 0)
        + getattr(manager, "_tier2a_warming", 0)
    )
    if not pool_ready and bg_warming > 0:
        return "starting", "starting", 503, []
    if not pool_ready and (
        getattr(manager, "prewarm_configured", False)
        or getattr(manager.metrics, "warmup_failures_total", 0) > 0
        or len(getattr(manager, "_tier1_free_ranks", ())) == 0
    ):
        return "unhealthy", "unhealthy", 503, ["tier1_unavailable"]

    degraded: list[str] = []
    if manager.standby_target > 0 and len(manager._standby_free) == 0 and manager.wave2_settled:
        degraded.append("standby_empty")
    if manager._queued_snippets >= int(manager.max_queued_snippets * 0.9):
        degraded.append("queue_saturated")

    if not manager.wave2_settled:
        return "ok", "warming", 200, degraded
    if degraded:
        return "ok", "degraded", 200, degraded
    return "ok", "ready", 200, []


@router.get("/health/live")
async def get_health_live() -> Response:
    return fast_json_response({"status": "ok", "live": True})


@router.get("/health/ready")
async def get_health_ready(request: Request) -> Response:
    manager = getattr(request.app.state, "manager", None)
    status_str, state, code, reasons = _compute_lifecycle_state(manager)
    headers = {"Retry-After": "1"} if code == 503 else None
    return fast_json_response(
        {"status": status_str, "state": state, "degraded_reasons": reasons},
        status_code=code,
        headers=headers,
    )


@router.get("/api/info")
@router.get("/api/version", include_in_schema=False)
async def get_api_info(request: Request) -> Response:
    pins_meta: dict[str, Any] = getattr(request.app.state, "health_pins", {})
    fp = str(pins_meta.get("fingerprint", ""))
    headers = {"ETag": f'"{fp}"'} if fp else None
    return fast_json_response(
        {
            "schema": "leanpool.info/1",
            "pins": pins_meta.get("pins", {}),
            "capabilities": pins_meta.get("capabilities", {}),
        },
        headers=headers,
    )


@router.get("/health")
@router.get("/health/", include_in_schema=False)
@router.get("/", include_in_schema=False)
async def get_health(request: Request) -> Response:
    started_at = getattr(request.app.state, "started_at", time.monotonic())
    pins: dict[str, Any] = getattr(request.app.state, "health_pins", {})
    manager = getattr(request.app.state, "manager", None)

    status_str, state, http_code, degraded_reasons = _compute_lifecycle_state(manager)
    pool_ready = bool(manager.pool_ready) if manager is not None else True
    wave2_settled = bool(manager.wave2_settled) if manager is not None else True
    warm_headers = manager.warm_headers_list() if manager is not None else []
    closure_cnt = len(manager.mathlib_closure_modules) if manager is not None else 0

    capacity: dict[str, Any] = {}
    if manager is not None:
        capacity = {
            "workers": {
                "tier1": {
                    "ready": len(manager._tier1_free_heap),
                    "busy": len(manager._tier1_busy),
                    "target": manager.tier1_max,
                },
                "standby": {
                    "ready": len(manager._standby_free),
                    "target": manager.standby_target,
                },
                "init": {
                    "ready": len(manager._tier2a_free),
                    "busy": len(manager._tier2a_busy),
                },
                "fallback": {
                    "ready": len(manager._tier2b_idle_lru),
                    "busy": len(manager._tier2b_busy),
                    "max": manager.tier2b_max,
                },
            },
            "queue_depth": manager._queued_snippets,
            "warm_headers": warm_headers,
        }

    rl_service = getattr(request.app.state, "rl_service", None)
    rl_snap = rl_service.stats_snapshot() if rl_service is not None else {"enabled": False}

    # Spread `**pins` first so live lifecycle fields (`status`, `state`) always take precedence.
    payload: dict[str, Any] = {
        **pins,
        "status": status_str,
        "state": state,
        "profile": getattr(manager, "profile", pins.get("profile", "throughput")),
        "smt_enabled": bool(getattr(manager, "smt_cpus", ())) if manager is not None else False,
        "degraded_reasons": degraded_reasons,
        "pool_ready": pool_ready,
        "wave2_settled": wave2_settled,
        "uptime_s": round(max(0.0, time.monotonic() - started_at), 3),
        "warm_headers": warm_headers,
        "tier1_closure_modules_count": closure_cnt,
        "capacity": capacity,
        "rl": rl_snap,
    }
    headers: dict[str, str] = {}
    if http_code == 503:
        headers["Retry-After"] = "1"
    if pins.get("fingerprint"):
        headers["X-Leanpool-Fingerprint"] = str(pins["fingerprint"])
    return fast_json_response(payload, status_code=http_code, headers=headers or None)


def _render_prometheus(snap: dict[str, Any], pins: dict[str, Any]) -> str:
    lines: list[str] = []

    def emit(name: str, val: int | float, help_txt: str = "", mtype: str = "gauge") -> None:
        if help_txt:
            lines.append(f"# HELP {name} {help_txt}")
            lines.append(f"# TYPE {name} {mtype}")
        lines.append(f"{name} {val}")

    lines.append("# HELP kimina_build_info Static Lean/Mathlib/verifier pin metadata")
    lines.append("# TYPE kimina_build_info gauge")
    lines.append(
        'kimina_build_info{{lean_version="{}",lean_toolchain="{}",mathlib_rev="{}",'
        'verifier_version="{}",fingerprint="{}",protocol="{}",profile="{}"}} 1'.format(
            _prom_escape(str(pins.get("lean_version", "unknown"))),
            _prom_escape(str(pins.get("lean_toolchain", "unknown"))),
            _prom_escape(str(pins.get("mathlib_rev", "unknown"))),
            _prom_escape(str(pins.get("verifier_version", __version__))),
            _prom_escape(str(pins.get("fingerprint", "unknown"))),
            _prom_escape(str(snap.get("protocol", "unknown"))),
            _prom_escape(str(snap.get("profile", "throughput"))),
        )
    )

    emit("kimina_uptime_seconds", snap["uptime_s"], "Server uptime in seconds")
    emit("kimina_pool_ready", 1 if snap["pool_ready"] else 0, "1 when warm worker pool is ready")
    emit(
        "kimina_profile_repro",
        1 if snap.get("profile") == "repro" else 0,
        "1 when LEAN_SERVER_PROFILE=repro (physical cores only, SMT off)",
    )
    emit("kimina_cache_enabled", 1 if snap.get("cache_enabled") else 0)
    emit("kimina_singleflight_enabled", 1 if snap.get("singleflight_enabled") else 0)
    emit(
        "kimina_tier1_closure_modules_count",
        snap["tier1_closure_modules_count"],
        "Number of verified modules in Mathlib transitive closure",
    )

    t1 = snap["pool"]["tier1_mathlib"]
    emit("kimina_tier1_mathlib_max", t1["max"])
    emit("kimina_tier1_mathlib_free", t1["free"])
    emit("kimina_tier1_mathlib_busy", t1["busy"])
    emit("kimina_tier1_mathlib_waiters", t1["waiters"])
    sb = snap["pool"]["standby_mathlib"]
    emit("kimina_standby_ready", sb["ready"])
    emit("kimina_standby_burst_busy", sb["burst_busy"])
    t2a = snap["pool"]["tier2a_init"]
    emit("kimina_tier2a_init_free", t2a["free"])
    emit("kimina_tier2a_init_busy", t2a["busy"])
    t2b = snap["pool"]["tier2b_fallback"]
    emit("kimina_tier2b_fallback_idle", t2b["idle"])
    emit("kimina_tier2b_fallback_busy", t2b["busy"])

    adm = snap["pool"]["admission"]
    emit("kimina_admission_queued_snippets", adm["queued_snippets"])
    emit("kimina_admission_queued_bytes", adm["queued_bytes"])

    cnt = snap["pool"]["counters"]
    for k, v in cnt.items():
        emit(f"kimina_pool_{k}", v, mtype="counter")

    mem = snap["pool"]["memory"]
    emit("kimina_tracked_anon_rss_mb", mem["tracked_anon_rss_mb"])

    hist = snap["pool"].get("latency_histogram")
    if isinstance(hist, dict):
        lines.append("# HELP kimina_snippet_duration_seconds Lean worker roundtrip duration histogram")
        lines.append("# TYPE kimina_snippet_duration_seconds histogram")
        for le_str, cum_val in hist.get("buckets", []):
            lines.append(f'kimina_snippet_duration_seconds_bucket{{le="{le_str}"}} {cum_val}')
        lines.append(f'kimina_snippet_duration_seconds_sum {hist.get("sum_seconds", 0.0)}')
        lines.append(f'kimina_snippet_duration_seconds_count {hist.get("count", 0)}')

    lat = snap["pool"]["latency_ms"]
    emit("kimina_snippet_latency_p50_ms", lat["p50_ms"])
    emit("kimina_snippet_latency_p95_ms", lat["p95_ms"])
    emit("kimina_snippet_latency_p99_ms", lat["p99_ms"])

    cs = snap["cache"]
    for k, v in cs.items():
        if isinstance(v, (int, float)):
            emit(f"kimina_cache_{k}", v)

    tsink = snap.get("telemetry_sink")
    if isinstance(tsink, dict) and tsink.get("enabled"):
        emit("kimina_telemetry_enqueued_total", tsink.get("enqueued", 0), mtype="counter")
        emit("kimina_telemetry_flushed_total", tsink.get("flushed", 0), mtype="counter")
        emit("kimina_telemetry_dropped_total", tsink.get("dropped", 0), mtype="counter")

    rl = snap.get("rl")
    if isinstance(rl, dict):
        emit(
            "tier1_accepted_tier2_rejected_total",
            rl.get("tier1_accepted_tier2_rejected_total", 0),
            "Reward-hacking alarm: Tier-1 passes rejected by Tier-2 kernel checker",
            mtype="counter",
        )
        emit("kimina_rl_enabled", 1 if rl.get("enabled") else 0)
        emit("kimina_rl_registered_targets", rl.get("registered_targets", 0))
        emit("kimina_rl_tier1_ready", rl.get("tier1_ready", 0))
        emit("kimina_rl_tier2_ready", rl.get("tier2_ready", 0))
        emit("kimina_rl_tier1_fast_rejects_total", rl.get("tier1_fast_rejects_total", 0), mtype="counter")
        emit("kimina_rl_tier2_checks_total", rl.get("tier2_checks_total", 0), mtype="counter")
        emit("kimina_rl_tier2_respawns_total", rl.get("tier2_respawns_total", 0), mtype="counter")
        emit("kimina_rl_protocol_violations_total", rl.get("protocol_violations_total", 0), mtype="counter")
        outcomes = rl.get("outcomes") or {}
        if outcomes:
            lines.append("# HELP kimina_rl_checks_total RL verification outcomes by status")
            lines.append("# TYPE kimina_rl_checks_total counter")
            for st_key, st_val in outcomes.items():
                lines.append(f'kimina_rl_checks_total{{status="{_prom_escape(str(st_key))}"}} {st_val}')

    return "\n".join(lines) + "\n"


@router.get("/metrics")
@router.get("/api/metrics", include_in_schema=False)
async def get_metrics(request: Request, format: str | None = None) -> Response:
    started_at = getattr(request.app.state, "started_at", time.monotonic())
    manager = getattr(request.app.state, "manager", None)
    cache = getattr(request.app.state, "cache", None)
    launch_spec = getattr(request.app.state, "launch_spec", None)
    pins: dict[str, Any] = getattr(request.app.state, "health_pins", {})
    telem_sink = getattr(request.app.state, "telemetry_sink", None)
    trace_ring = getattr(request.app.state, "trace_ring", None)
    rl_service = getattr(request.app.state, "rl_service", None)
    rl_snap = rl_service.stats_snapshot() if rl_service is not None else {"enabled": False}

    snapshot: dict[str, Any] = {
        "status": "ok" if manager is not None else "starting",
        "version": __version__,
        "profile": getattr(manager, "profile", "throughput"),
        "smt_enabled": bool(getattr(manager, "smt_cpus", ())),
        "uptime_s": round(max(0.0, time.monotonic() - started_at), 3),
        "pool_ready": bool(manager.pool_ready) if manager is not None else False,
        "wave2_settled": bool(manager.wave2_settled) if manager is not None else False,
        "fingerprint": pins.get("fingerprint", ""),
        "workspace_fingerprint": getattr(request.app.state, "workspace_fingerprint", ""),
        "protocol": getattr(launch_spec, "protocol", "pretty_double_newline"),
        "lean_version": pins.get("lean_version", "unknown"),
        "lean_toolchain": pins.get(
            "lean_toolchain", getattr(launch_spec, "lean_toolchain", "unknown")
        ),
        "mathlib_rev": pins.get("mathlib_rev", "unknown"),
        "tier1_closure_modules_count": len(manager.mathlib_closure_modules) if manager is not None else 0,
        "cache_enabled": bool(cache.cache_enabled) if cache is not None else False,
        "singleflight_enabled": bool(cache.singleflight_enabled) if cache is not None else False,
        "trace_ring_entries": len(trace_ring) if trace_ring is not None else 0,
        "pool": manager.stats_snapshot() if manager is not None else {},
        "cache": cache.get_stats() if cache is not None else {},
        "telemetry_sink": telem_sink.stats() if telem_sink is not None else {"enabled": False},
        "rl": rl_snap,
        "tier1_accepted_tier2_rejected_total": rl_snap.get("tier1_accepted_tier2_rejected_total", 0),
    }

    accept = request.headers.get("accept", "")
    if (format == "prometheus" or ("text/plain" in accept and format != "json")) and manager is not None:
        return Response(
            content=_render_prometheus(snapshot, pins),
            media_type="text/plain; version=0.0.4; charset=utf-8",
        )
    return fast_json_response(snapshot)


@router.get("/debug/workers")
async def get_debug_workers(
    request: Request, _: str | None = Depends(require_key)
) -> Response:
    manager = getattr(request.app.state, "manager", None)
    workers = manager.active_workers_debug() if manager is not None else []
    return fast_json_response({"workers": workers})


@router.get("/debug/requests")
async def get_debug_requests(
    request: Request,
    limit: int = 50,
    slow_ms: float | None = None,
    errors_only: bool = False,
    _: str | None = Depends(require_key),
) -> Response:
    trace_ring = getattr(request.app.state, "trace_ring", None)
    entries = (
        trace_ring.query(limit=limit, slow_ms=slow_ms, errors_only=errors_only)
        if trace_ring is not None
        else []
    )
    return fast_json_response({"requests": entries})
