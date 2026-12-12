"""ASGI application factory, lifecycle hooks, static pin discovery, and observability routes."""

from __future__ import annotations

import asyncio
from collections import deque
from contextlib import asynccontextmanager
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import sys
import time
from typing import Any, AsyncGenerator

from fastapi import APIRouter, Depends, FastAPI, Request, Response
from pydantic.json_schema import GenerateJsonSchema

from .cache_singleflight import SEMANTICS_VERSION, VerificationCacheSingleflight
from .header_parser import parse_lakefile_lean_options
from .lean_env import (
    DEFAULT_MIMALLOC_ENV,
    CpuPlan,
    build_cpu_plan,
    capture_initial_allowed_cpus,
    get_repl_launch_spec,
    is_repro_profile,
    parse_cpu_list,
    read_manifest_mathlib_rev,
)
from .manager import Manager
from .rl_workers import RLCheckerService
from .routers.check import backward_router, router as check_router
from .routers.rl import router as rl_router
from .settings import BASE_DIR, ENV_OFF_TOKENS, HAS_ORJSON, Settings, __version__, dumps_bytes, fast_json_response, get_env, logger, require_key, settings

setattr(GenerateJsonSchema, "sort", lambda self, value, parent_key=None: value)
health_router = APIRouter()


def setup_logging() -> None:
    logger.remove()
    logger.add(sys.stderr, level=settings.log_level.upper(), colorize=False, backtrace=False, diagnose=False, format="{time:YYYY-MM-DD HH:mm:ss.SSS} | {level:<7} | {message}")


def _read_git_head_sha(repo_hint: Path) -> str:
    cur = repo_hint if repo_hint.is_dir() else repo_hint.parent
    git_dir: Path | None = None
    for cand in (cur, *list(cur.parents)[:4]):
        dot = cand / ".git"
        if dot.is_dir():
            git_dir = dot
            break
        if dot.is_file():
            try:
                txt = dot.read_text(encoding="utf-8").strip()
                if txt.startswith("gitdir:") and (res := (cand / txt.split(":", 1)[1].strip()).resolve()).is_dir():
                    git_dir = res
                    break
            except OSError:
                pass
    if git_dir is None or not (git_dir / "HEAD").is_file():
        return "unknown"
    try:
        head = (git_dir / "HEAD").read_text(encoding="utf-8").strip()
    except OSError:
        return "unknown"
    if not head.startswith("ref:"):
        return head[:40] if head else "unknown"
    ref_rel = head.split(":", 1)[1].strip()
    if (git_dir / ref_rel).is_file():
        try:
            return (git_dir / ref_rel).read_text(encoding="utf-8").strip()[:40]
        except OSError:
            pass
    if (git_dir / "packed-refs").is_file():
        try:
            for line in (git_dir / "packed-refs").read_text(encoding="utf-8", errors="replace").splitlines():
                if line and not line.startswith(("#", "^")) and len(parts := line.split()) >= 2 and parts[1] == ref_rel:
                    return parts[0][:40]
        except OSError:
            pass
    return "unknown"


def resolve_static_health_pins(
    *, project_dir: Path, repl_path: Path, configured_lean_version: str, workspace_fingerprint: str,
    launch_spec: Any | None, server_version: str, default_options: dict[str, Any] | None = None,
    header_alias_mode: str = "mathlib-first-closure", profile: str = "throughput",
    cache_enabled: bool = True, singleflight_enabled: bool = True, rl_env_id: str | None = None,
) -> dict[str, Any]:
    lean_toolchain = configured_lean_version or "unknown"
    if (tc_file := project_dir / "lean-toolchain").is_file():
        try:
            lean_toolchain = tc_file.read_text(encoding="utf-8").strip()
        except OSError:
            pass
    elif launch_spec is not None and getattr(launch_spec, "lean_toolchain", None):
        lean_toolchain = str(launch_spec.lean_toolchain)
    tc_clean = lean_toolchain.strip()
    lean_version = (tc_clean.rsplit(":", 1)[1].strip() if ":" in tc_clean else tc_clean) or "unknown"
    project_git_sha = _read_git_head_sha(project_dir)
    mathlib_rev = read_manifest_mathlib_rev(str(project_dir)) or (
        project_git_sha if ((project_dir / "Mathlib.lean").is_file() or project_dir.name.lower().startswith("mathlib")) else "unknown"
    )
    repl_git_sha = _read_git_head_sha(repl_path)
    if repl_git_sha == "unknown" and (sibling_repl := project_dir.parent / "repl").is_dir():
        repl_git_sha = _read_git_head_sha(sibling_repl)
    lake_opts = parse_lakefile_lean_options(project_dir)
    norm_profile = "repro" if str(profile).strip().lower() in ("repro", "reproducible", "physical") else "throughput"

    caps = getattr(launch_spec, "capabilities", None) if launch_spec is not None else None
    bf = lambda attr: bool(getattr(caps, attr, False))
    ndjson, ephemeral, leak_env = bf("ndjson"), bf("ephemeral"), bf("leak_env")
    rid_echo, heartbeats, fg_native, cancel_fd = bf("rid_echo") or bf("rid"), bf("heartbeats"), bf("failure_goals"), bf("cancel_fd")
    native_tactics = bool(bf("native_tactics") and norm_profile != "repro")
    native_tactics_sha = str(getattr(caps, "native_tactics_sha", "") or "") if native_tactics else ""
    zygote, native_snaps = bf("zygote_available"), bf("native_header_snapshots")
    hugetext_active = bool((getattr(launch_spec, "extra", None) or {}).get("hugetext_active", False) and norm_profile != "repro")
    protocol = str(getattr(launch_spec, "protocol", "pretty_double_newline"))

    cap_tags = [n for n, on in (("ndjson", ndjson), ("ephemeral", ephemeral), ("leak_env", leak_env), ("rid_echo", rid_echo), ("heartbeats", heartbeats), ("failure_goals", fg_native), ("cancel_fd", cancel_fd), ("native_tactics", native_tactics), ("zygote", zygote)) if on]
    repl_mode = "+".join(cap_tags) if cap_tags else "stock"
    repl_version = f"{repl_git_sha[:12]} ({repl_mode})" if repl_git_sha != "unknown" else repl_mode
    verifier_version = f"kimina-opt-{server_version}"
    pins_core: dict[str, Any] = {
        "semantics_version": SEMANTICS_VERSION,
        "server": {"name": "leanpool", "version": server_version, "verifier_version": verifier_version, "api": ["kimina-v2", "kimina-v1-verify"]},
        "lean": {"version": lean_version, "toolchain": lean_toolchain},
        "project": {"name": project_dir.name or "workspace", "kind": "mathlib" if (project_dir / "Mathlib.lean").is_file() else "lake-project", "git_sha": project_git_sha, "mathlib_rev": mathlib_rev, "workspace_fingerprint": workspace_fingerprint, "lake_lean_options": lake_opts},
        "repl": {"kind": "patched-repl" if cap_tags else "stock-repl", "git_sha": repl_git_sha, "protocol": protocol, "native_tactics_sha": native_tactics_sha},
        "defaults": {"profile": norm_profile, "options": dict(default_options or {}), "import_policy": "exact", "header_alias": header_alias_mode, "strict_imports": True},
        **({"rl_env_id": rl_env_id} if rl_env_id else {}),
    }
    fingerprint = f"b2b128:{hashlib.blake2b(json.dumps(pins_core, sort_keys=True).encode('utf-8'), digest_size=16).hexdigest()}"
    return {
        "schema": "leanpool.health/1", "verifier_version": verifier_version, "server_version": server_version,
        "lean_version": lean_version, "lean_toolchain": lean_toolchain, "mathlib_rev": mathlib_rev,
        "project_dir": str(project_dir), "project_git_sha": project_git_sha, "repl_bin": str(repl_path),
        "repl_version": repl_version, "workspace_fingerprint": workspace_fingerprint, "fingerprint": fingerprint,
        **({"rl_env_id": rl_env_id} if rl_env_id else {}),
        "profile": norm_profile, "cache_enabled": cache_enabled, "singleflight_enabled": singleflight_enabled,
        "lake_lean_options": lake_opts, "protocol": protocol, "pins": {"fingerprint": fingerprint, **pins_core},
        "capabilities": {
            "ndjson": ndjson, "ephemeral": ephemeral, "leak_env": leak_env, "rid_echo": rid_echo, "heartbeats": heartbeats,
            "failure_goals": True, "failure_goals_native": fg_native, "cancel_fd": cancel_fd, "native_tactics": native_tactics,
            "zygote_available": zygote, "native_header_snapshots": native_snaps,
            "tmpfs_active": bool(getattr(launch_spec, "tmpfs_active", False)), "hugetext_active": hugetext_active,
            "sync_elab": bf("sync_elab"), "deferred_drop": bf("deferred_drop"), "prefix_cache": bf("prefix_cache"),
            "orjson": HAS_ORJSON, "cache_enabled": cache_enabled, "singleflight_enabled": singleflight_enabled,
            "per_request_options": True, "group_cancel": True, "elastic_pool": True, "lpt_batch_scheduling": True,
            "import_policy": ["exact", "promote_mathlib"], "infotree": ["full", "tactics", "original", "substantive", "failure_goals"],
        },
    }


class RequestTraceRing:
    def __init__(self, maxlen: int = 16384) -> None:
        self._ring: deque[dict[str, Any]] = deque(maxlen=maxlen)

    def append(self, entry: dict[str, Any]) -> None:
        self._ring.append(entry)

    def query(self, *, limit: int = 50, slow_ms: float | None = None, errors_only: bool = False) -> list[dict[str, Any]]:
        out, cap = [], max(1, min(limit, 500))
        for rec in reversed(self._ring):
            if not ((errors_only and rec.get("errors", 0) == 0) or (slow_ms is not None and float(rec.get("wall_ms", 0.0)) < slow_ms)):
                out.append(rec)
                if len(out) >= cap:
                    break
        return out

    def __len__(self) -> int:
        return len(self._ring)


class AsyncJsonlTelemetrySink:
    def __init__(self, log_path: str | Path, *, max_queue: int = 16384) -> None:
        self.path, self.max_queue = Path(log_path), max_queue
        self._queue: deque[bytes] = deque()
        self._wake, self._closed, self._task = asyncio.Event(), False, None
        self.enqueued_total = self.flushed_total = self.dropped_total = 0

    def start(self) -> None:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        if self._task is None:
            self._task = asyncio.create_task(self._flush_loop())

    def enqueue_event(self, event: dict[str, Any]) -> None:
        if self._closed:
            return
        if len(self._queue) >= self.max_queue:
            self.dropped_total += 1
            return
        try:
            self._queue.append(dumps_bytes(event) + b"\n")
            self.enqueued_total += 1
            self._wake.set()
        except Exception:
            pass

    def _append_bytes(self, payload: bytes) -> None:
        with self.path.open("ab") as fh:
            fh.write(payload)

    async def _flush_once(self) -> None:
        if chunks := [self._queue.popleft() for _ in range(min(512, len(self._queue)))]:
            payload = b"".join(chunks)
            try:
                await asyncio.get_running_loop().run_in_executor(None, self._append_bytes, payload)
                self.flushed_total += len(chunks)
            except Exception as exc:
                logger.warning("Async telemetry flush failed ({}): {}", self.path, exc)

    async def _flush_loop(self) -> None:
        try:
            while not self._closed:
                await self._wake.wait()
                self._wake.clear()
                await asyncio.sleep(0.025)
                while self._queue:
                    await self._flush_once()
        except asyncio.CancelledError:
            pass

    async def aclose(self) -> None:
        self._closed = True
        self._wake.set()
        if self._task is not None:
            self._task.cancel()
            try:
                await self._task
            except asyncio.CancelledError:
                pass
            self._task = None
        while self._queue:
            await self._flush_once()

    def stats(self) -> dict[str, Any]:
        return {"enabled": True, "path": str(self.path), "enqueued": self.enqueued_total, "flushed": self.flushed_total, "dropped": self.dropped_total, "queue_len": len(self._queue)}


def _compute_sandbox_active(rl_svc: Any | None = None) -> bool:
    if rl_svc is not None and getattr(rl_svc, "enabled", False):
        return bool(getattr(rl_svc, "sandbox_active", False))
    use_bwrap = (get_env("LEAN_SERVER_USE_BWRAP", "0") or "0").strip().lower() in ("1", "true", "yes", "on")
    return bool(use_bwrap and shutil.which("bwrap") is not None)


def _compute_lifecycle_state(mgr: Any | None, rl_svc: Any | None = None) -> tuple[str, str, int, list[str]]:
    rl_only = bool(
        mgr is not None
        and not getattr(mgr, "repl_available", True)
        and rl_svc is not None
        and getattr(rl_svc, "enabled", False)
    )
    if mgr is None or rl_only:
        if mgr is not None and (getattr(mgr, "_shutting_down", False) or getattr(mgr, "_draining", False)):
            return "draining", "draining", 503, []
        st, state, code, reasons = "ok", "ready", 200, []
    elif getattr(mgr, "_shutting_down", False) or getattr(mgr, "_draining", False):
        return "draining", "draining", 503, []
    else:
        pool_ready = bool(mgr.pool_ready)
        if not pool_ready:
            if (mgr._tier1_bg_inflight + mgr._tier1_fg_inflight + mgr._standby_warming + mgr._tier2a_warming) > 0:
                st, state, code, reasons = "starting", "starting", 503, []
            else:
                st, state, code, reasons = "unhealthy", "unhealthy", 503, ["tier1_unavailable"]
        else:
            degraded = [
                *(["standby_empty"] if (mgr.standby_target > 0 and not mgr._standby_free and mgr.wave2_settled) else []),
                *(["queue_saturated"] if mgr._queued_snippets >= int(mgr.max_queued_snippets * 0.9) else []),
            ]
            if not mgr.wave2_settled:
                st, state, code, reasons = "ok", "warming", 200, degraded
            elif degraded:
                st, state, code, reasons = "ok", "degraded", 200, degraded
            else:
                st, state, code, reasons = "ok", "ready", 200, []

    if rl_svc is not None and getattr(rl_svc, "enabled", False):
        rl_ready, rl_state, rl_reasons = rl_svc.readiness_state()
        if not rl_ready:
            merged_reasons = [*reasons, *rl_reasons]
            if rl_state == "draining":
                return "draining", "draining", 503, merged_reasons
            if rl_state == "starting":
                return ("unhealthy", "unhealthy", 503, merged_reasons) if state == "unhealthy" else ("starting", "starting", 503, merged_reasons)
            return "unhealthy", "unhealthy", 503, merged_reasons
    return st, state, code, reasons


@health_router.get("/health/live")
async def get_health_live() -> Response:
    return fast_json_response({"status": "ok", "live": True})


@health_router.get("/health/ready")
async def get_health_ready(request: Request) -> Response:
    mgr = getattr(request.app.state, "manager", None)
    rl_svc = getattr(request.app.state, "rl_service", None)
    st, state, code, reasons = _compute_lifecycle_state(mgr, rl_svc)
    rl_ready = rl_svc.readiness_state()[0] if (rl_svc is not None and getattr(rl_svc, "enabled", False)) else None
    payload: dict[str, Any] = {
        "status": st,
        "state": state,
        "degraded_reasons": reasons,
        "sandbox_active": _compute_sandbox_active(rl_svc),
    }
    if rl_ready is not None:
        payload["rl_ready"] = rl_ready
    return fast_json_response(payload, status_code=code, headers={"Retry-After": "1"} if code == 503 else None)


@health_router.get("/api/info")
@health_router.get("/api/version", include_in_schema=False)
async def get_api_info(request: Request) -> Response:
    pins_meta: dict[str, Any] = getattr(request.app.state, "health_pins", {})
    fp = str(pins_meta.get("fingerprint", ""))
    return fast_json_response({"schema": "leanpool.info/1", "pins": pins_meta.get("pins", {}), "capabilities": pins_meta.get("capabilities", {})}, headers={"ETag": f'"{fp}"'} if fp else None)


@health_router.get("/health")
@health_router.get("/health/", include_in_schema=False)
@health_router.get("/", include_in_schema=False)
async def get_health(request: Request) -> Response:
    st = request.app.state
    pins: dict[str, Any] = getattr(st, "health_pins", {})
    mgr, rl_svc = getattr(st, "manager", None), getattr(st, "rl_service", None)
    status_str, state, code, degraded = _compute_lifecycle_state(mgr, rl_svc)
    warm_headers = mgr.warm_headers_list() if mgr is not None else []
    capacity = (
        {
            "workers": {
                "tier1": {"ready": len(mgr._tier1_free_heap), "busy": len(mgr._tier1_busy), "min": mgr.tier1_min, "target": mgr.tier1_max},
                "standby": {"ready": len(mgr._standby_free), "target": mgr.standby_target},
                "init": {"ready": len(mgr._tier2a_free), "busy": len(mgr._tier2a_busy)},
                "fallback": {"ready": len(mgr._tier2b_idle_lru), "busy": len(mgr._tier2b_busy), "max": mgr.tier2b_max},
            },
            "queue_depth": mgr._queued_snippets, "warm_headers": warm_headers,
        }
        if mgr is not None else {}
    )
    payload = {
        **pins, "status": status_str, "state": state,
        "profile": getattr(mgr, "profile", pins.get("profile", "throughput")),
        "smt_enabled": bool(getattr(mgr, "smt_cpus", ())) if mgr is not None else False,
        "sandbox_active": _compute_sandbox_active(rl_svc),
        "degraded_reasons": degraded, "pool_ready": bool(mgr.pool_ready) if mgr is not None else True,
        "wave2_settled": bool(mgr.wave2_settled) if mgr is not None else True,
        "uptime_s": round(max(0.0, time.monotonic() - getattr(st, "started_at", time.monotonic())), 3),
        "warm_headers": warm_headers, "tier1_closure_modules_count": len(mgr.mathlib_closure_modules) if mgr is not None else 0,
        "capacity": capacity, "rl": rl_svc.stats_snapshot() if rl_svc is not None else {"enabled": False},
    }
    hdrs = {**({"Retry-After": "1"} if code == 503 else {}), **({"X-Leanpool-Fingerprint": str(pins["fingerprint"])} if pins.get("fingerprint") else {})}
    return fast_json_response(payload, status_code=code, headers=hdrs or None)


def _render_prometheus(snap: dict[str, Any], pins: dict[str, Any]) -> str:
    esc = lambda v: str(v).replace("\\", "\\\\").replace('"', '\\"').replace("\n", " ")
    lines = [
        "# HELP kimina_build_info Static Lean/Mathlib/verifier pin metadata", "# TYPE kimina_build_info gauge",
        f'kimina_build_info{{lean_version="{esc(pins.get("lean_version", "unknown"))}",lean_toolchain="{esc(pins.get("lean_toolchain", "unknown"))}",mathlib_rev="{esc(pins.get("mathlib_rev", "unknown"))}",verifier_version="{esc(pins.get("verifier_version", __version__))}",fingerprint="{esc(pins.get("fingerprint", "unknown"))}",protocol="{esc(snap.get("protocol", "unknown"))}",profile="{esc(snap.get("profile", "throughput"))}"}} 1',
    ]

    def emit(name: str, val: int | float, mtype: str = "gauge", help_text: str = "") -> None:
        if help_text:
            lines.append(f"# HELP {name} {help_text}")
        if mtype:
            lines.append(f"# TYPE {name} {mtype}")
        lines.append(f"{name} {val}")

    for name, val in (("kimina_uptime_seconds", snap["uptime_s"]), ("kimina_pool_ready", int(bool(snap["pool_ready"]))), ("kimina_profile_repro", int(snap.get("profile") == "repro")), ("kimina_cache_enabled", int(bool(snap.get("cache_enabled")))), ("kimina_singleflight_enabled", int(bool(snap.get("singleflight_enabled")))), ("kimina_tier1_closure_modules_count", snap["tier1_closure_modules_count"])):
        emit(name, val)
    pool = snap["pool"]
    t1, sb, t2a, t2b, adm = pool["tier1_mathlib"], pool["standby_mathlib"], pool["tier2a_init"], pool["tier2b_fallback"], pool["admission"]
    for k in ("min", "max", "free", "busy", "waiters"):
        if k in t1:
            emit(f"kimina_tier1_mathlib_{k}", t1[k])
    for name, val in (("kimina_standby_ready", sb["ready"]), ("kimina_standby_burst_busy", sb["burst_busy"]), ("kimina_tier2a_init_free", t2a["free"]), ("kimina_tier2a_init_busy", t2a["busy"]), ("kimina_tier2b_fallback_idle", t2b["idle"]), ("kimina_tier2b_fallback_busy", t2b["busy"]), ("kimina_admission_queued_snippets", adm["queued_snippets"]), ("kimina_admission_queued_bytes", adm["queued_bytes"]), ("kimina_tracked_anon_rss_mb", pool["memory"]["tracked_anon_rss_mb"])):
        emit(name, val)
    for k, v in pool["counters"].items():
        emit(f"kimina_pool_{k}", v, "counter")
    if isinstance(hist := pool.get("latency_histogram"), dict):
        lines.extend(("# HELP kimina_snippet_duration_seconds Lean worker roundtrip duration histogram", "# TYPE kimina_snippet_duration_seconds histogram"))
        lines.extend(f'kimina_snippet_duration_seconds_bucket{{le="{le_str}"}} {cum_val}' for le_str, cum_val in hist.get("buckets", []))
        lines.extend((f'kimina_snippet_duration_seconds_sum {hist.get("sum_seconds", 0.0)}', f'kimina_snippet_duration_seconds_count {hist.get("count", 0)}'))
    for p in ("p50", "p95", "p99"):
        emit(f"kimina_snippet_latency_{p}_ms", pool["latency_ms"][f"{p}_ms"])
    for k, v in snap["cache"].items():
        if isinstance(v, (int, float)):
            emit(f"kimina_cache_{k}", v)
    if isinstance(tsink := snap.get("telemetry_sink"), dict) and tsink.get("enabled"):
        for k in ("enqueued", "flushed", "dropped"):
            emit(f"kimina_telemetry_{k}_total", tsink.get(k, 0), "counter")
    if isinstance(rl := snap.get("rl"), dict):
        emit("tier1_accepted_tier2_rejected_total", rl.get("tier1_accepted_tier2_rejected_total", 0), "counter", "Reward-hacking alarm: Tier-1 passes rejected by Tier-2 kernel checker")
        for g_name, g_val in (
            ("kimina_rl_enabled", int(bool(rl.get("enabled")))),
            ("kimina_rl_sandbox_active", int(bool(rl.get("sandbox_active")))),
            ("kimina_rl_registered_targets", rl.get("registered_targets", 0)),
            ("kimina_rl_tier1_ready", rl.get("tier1_ready", 0)),
            ("kimina_rl_tier2_ready", rl.get("tier2_ready", 0)),
            ("kimina_rl_queued_candidates", rl.get("queued_candidates", 0)),
        ):
            emit(g_name, g_val)
        for c_key in (
            "tier1_fast_rejects_total",
            "tier2_checks_total",
            "tier2_policy_rejects_total",
            "tier1_tier2_soundness_disagreements_total",
            "tier2_respawns_total",
            "protocol_violations_total",
            "backpressure_rejects_total",
            "quarantined_total",
        ):
            emit(f"kimina_rl_{c_key}", rl.get(c_key, 0), "counter")
        if outcomes := rl.get("outcomes"):
            lines.extend(("# HELP kimina_rl_checks_total RL verification outcomes by status", "# TYPE kimina_rl_checks_total counter"))
            lines.extend(f'kimina_rl_checks_total{{status="{esc(st_key)}"}} {st_val}' for st_key, st_val in outcomes.items())
    return "\n".join(lines) + "\n"


@health_router.get("/metrics")
@health_router.get("/api/metrics", include_in_schema=False)
async def get_metrics(request: Request, format: str | None = None) -> Response:
    st = request.app.state
    mgr, cache, spec = getattr(st, "manager", None), getattr(st, "cache", None), getattr(st, "launch_spec", None)
    pins: dict[str, Any] = getattr(st, "health_pins", {})
    telem_sink, trace_ring, rl_svc = getattr(st, "telemetry_sink", None), getattr(st, "trace_ring", None), getattr(st, "rl_service", None)
    rl_snap = rl_svc.stats_snapshot() if rl_svc is not None else {"enabled": False}
    snapshot: dict[str, Any] = {
        "status": "ok" if mgr is not None else "starting", "version": __version__,
        "profile": getattr(mgr, "profile", "throughput"), "smt_enabled": bool(getattr(mgr, "smt_cpus", ())),
        "uptime_s": round(max(0.0, time.monotonic() - getattr(st, "started_at", time.monotonic())), 3),
        "pool_ready": bool(mgr.pool_ready) if mgr is not None else False, "wave2_settled": bool(mgr.wave2_settled) if mgr is not None else False,
        "fingerprint": pins.get("fingerprint", ""), "workspace_fingerprint": getattr(st, "workspace_fingerprint", ""),
        "protocol": getattr(spec, "protocol", "pretty_double_newline"), "lean_version": pins.get("lean_version", "unknown"),
        "lean_toolchain": pins.get("lean_toolchain", getattr(spec, "lean_toolchain", "unknown")), "mathlib_rev": pins.get("mathlib_rev", "unknown"),
        "tier1_closure_modules_count": len(mgr.mathlib_closure_modules) if mgr is not None else 0,
        "cache_enabled": bool(cache.cache_enabled) if cache is not None else False,
        "singleflight_enabled": bool(cache.singleflight_enabled) if cache is not None else False,
        "trace_ring_entries": len(trace_ring) if trace_ring is not None else 0,
        "pool": mgr.stats_snapshot() if mgr is not None else {}, "cache": cache.get_stats() if cache is not None else {},
        "telemetry_sink": telem_sink.stats() if telem_sink is not None else {"enabled": False},
        "rl": rl_snap, "tier1_accepted_tier2_rejected_total": rl_snap.get("tier1_accepted_tier2_rejected_total", 0),
    }
    if (format == "prometheus" or ("text/plain" in request.headers.get("accept", "") and format != "json")) and mgr is not None:
        return Response(content=_render_prometheus(snapshot, pins), media_type="text/plain; version=0.0.4; charset=utf-8")
    return fast_json_response(snapshot)


@health_router.get("/debug/workers")
async def get_debug_workers(request: Request, _: str | None = Depends(require_key)) -> Response:
    mgr = getattr(request.app.state, "manager", None)
    return fast_json_response({"workers": mgr.active_workers_debug() if mgr is not None else []})


@health_router.get("/debug/requests")
async def get_debug_requests(request: Request, limit: int = 50, slow_ms: float | None = None, errors_only: bool = False, _: str | None = Depends(require_key)) -> Response:
    ring = getattr(request.app.state, "trace_ring", None)
    return fast_json_response({"requests": ring.query(limit=limit, slow_ms=slow_ms, errors_only=errors_only) if ring is not None else []})


def _apply_cpu_affinity(launch_spec: Any | None, cpu_plan: CpuPlan | None = None) -> None:
    if not hasattr(os, "sched_setaffinity"):
        return
    if spec := (get_env("LEAN_SERVER_CPU_LIST", "") or "").strip():
        try:
            if cpus := set(parse_cpu_list(spec)):
                os.sched_setaffinity(0, cpus)
        except (ValueError, OSError) as exc:
            logger.warning("Failed to apply LEAN_SERVER_CPU_LIST={}: {}", spec, exc)
    pin_orch = (get_env("LEAN_SERVER_PIN_ORCHESTRATOR", "1") or "1").strip() != "0"
    if not pin_orch:
        return
    if cpu_plan is not None:
        if len(cpu_plan.physical_worker_cpus) >= 4 and isinstance(cpu_plan.orchestrator_cpu, int):
            try:
                os.sched_setaffinity(0, {cpu_plan.orchestrator_cpu})
            except OSError:
                pass
        return
    topo = getattr(launch_spec, "topology", None) if launch_spec is not None else None
    if topo is not None and len(getattr(topo, "physical_worker_cpus", ())) >= 4 and isinstance(orch_cpu := getattr(topo, "orchestrator_cpu", None), int):
        try:
            os.sched_setaffinity(0, {orch_cpu})
        except OSError:
            pass


def _build_launch_spec(cfg: Settings, *, allowed_cpus: set[int] | None = None) -> Any | None:
    if (get_env("LEAN_SERVER_SKIP_LAUNCH_SPEC") or "") == "1" or not cfg.project_dir.exists() or not cfg.repl_path.exists():
        return None
    mimalloc_env = {**DEFAULT_MIMALLOC_ENV, **{k: v for k, v in os.environ.items() if k.startswith("MIMALLOC_")}}
    if preload := (get_env("LEAN_WORKER_LD_PRELOAD") or get_env("KIMINA_MIMALLOC_PRELOAD")):
        mimalloc_env["LD_PRELOAD"] = preload
    raw_nt, raw_iw = get_env("LEAN_NUM_THREADS", "1") or "1", get_env("LEAN_IMPORT_WORKERS", "") or ""
    try:
        return get_repl_launch_spec(
            project_dir=str(cfg.project_dir), repl_bin=str(cfg.repl_path),
            lean_num_threads=int(raw_nt) if raw_nt.lstrip("-").isdigit() else 1,
            lean_import_workers=int(raw_iw) if raw_iw.isdigit() else None, mimalloc_env=mimalloc_env,
            allowed_cpus=allowed_cpus,
        )
    except Exception as exc:
        logger.warning("Launch spec resolution skipped: {}", exc)
        return None


def create_app(cfg: Settings, launch_spec_override: Any | None = None, rl_service_override: Any | None = None) -> FastAPI:
    @asynccontextmanager
    async def lifespan(app: FastAPI) -> AsyncGenerator[None, None]:
        try:
            soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
            if soft < (desired := min(65536, hard) if hard != resource.RLIM_INFINITY else 65536):
                resource.setrlimit(resource.RLIMIT_NOFILE, (desired, hard))
        except (ValueError, OSError):
            pass
        started_at = time.monotonic()
        # Capture immutable deployment allowed_cpus BEFORE _apply_cpu_affinity narrows pid 0 to {orchestrator_cpu}.
        cpu_list_spec = (get_env("LEAN_SERVER_CPU_LIST", "") or "").strip()
        has_affinity_api = hasattr(os, "sched_getaffinity")
        allowed_cpus = capture_initial_allowed_cpus(cpu_list_spec) if (has_affinity_api or cpu_list_spec) else ()
        if cpu_list_spec and hasattr(os, "sched_setaffinity") and allowed_cpus:
            try:
                os.sched_setaffinity(0, set(allowed_cpus))
            except OSError as exc:
                logger.warning("Failed to apply LEAN_SERVER_CPU_LIST={}: {}", cpu_list_spec, exc)
        launch_spec = (
            launch_spec_override
            if launch_spec_override is not None
            else _build_launch_spec(cfg, allowed_cpus=set(allowed_cpus) if allowed_cpus else None)
        )
        profile_raw = get_env("LEAN_SERVER_PROFILE", "throughput") or "throughput"
        cpu_plan = build_cpu_plan(allowed_cpus or None, launch_spec, profile=profile_raw)
        _apply_cpu_affinity(launch_spec, cpu_plan)

        base_ws_fp = str(getattr(launch_spec, "workspace_fingerprint", None) or cfg.lean_version)
        caps = getattr(launch_spec, "capabilities", None)
        nt_sha = str(getattr(caps, "native_tactics_sha", "") or "") if (bool(getattr(caps, "native_tactics", False)) and not is_repro_profile(profile_raw)) else ""
        workspace_fp = f"{base_ws_fp}|nt={nt_sha}" if nt_sha else base_ws_fp
        cache = VerificationCacheSingleflight(
            max_entries=int(get_env("LEAN_SERVER_CACHE_MAX_ENTRIES", "65536") or "65536"),
            max_bytes=int(get_env("LEAN_SERVER_CACHE_MAX_MB", "256") or "256") * 1024 * 1024,
            server_max_timeout=float(get_env("LEAN_SERVER_HARD_MAX_TIMEOUT", "300") or "300"),
            cache_enabled=(get_env("LEAN_SERVER_CACHE_ENABLED", "1") or "1").strip().lower() not in ENV_OFF_TOKENS,
            singleflight_enabled=(get_env("LEAN_SERVER_SINGLEFLIGHT", "1") or "1").strip().lower() not in ENV_OFF_TOKENS,
        )
        manager = Manager(
            max_repls=cfg.max_repls, max_repl_uses=cfg.max_repl_uses, max_repl_mem=cfg.max_repl_mem,
            init_repls=cfg.init_repls, max_wait=cfg.max_wait, launch_spec=launch_spec,
            cpu_plan=cpu_plan, worker_cpus=cpu_plan.worker_cpus,
        )
        rl_enabled = (get_env("LEAN_RL_ENABLED", "1") or "1").strip().lower() not in ENV_OFF_TOKENS
        if rl_service_override is not None:
            rl_service: RLCheckerService | None = rl_service_override
            if hasattr(rl_service, "apply_cpu_plan") and not getattr(rl_service, "_cpu_plan_explicit", False):
                rl_service.apply_cpu_plan(cpu_plan)
        elif rl_enabled:
            rl_service = RLCheckerService(
                repo_root=BASE_DIR, project_dir=cfg.project_dir, lean_version=cfg.lean_version,
                launch_spec=launch_spec, mathlib_closure_modules=manager.mathlib_closure_modules,
                closure_provider=lambda: manager.mathlib_closure_modules,
                cpu_plan=cpu_plan, worker_cpus=cpu_plan.worker_cpus,
            )
        else:
            rl_service = None

        def _refresh_health_pins() -> dict[str, Any]:
            pins = resolve_static_health_pins(
                project_dir=cfg.project_dir, repl_path=cfg.repl_path, configured_lean_version=cfg.lean_version,
                workspace_fingerprint=workspace_fp, launch_spec=launch_spec, server_version=__version__,
                default_options=manager.default_options, header_alias_mode=manager.header_alias_mode,
                profile=manager.profile, cache_enabled=cache.cache_enabled, singleflight_enabled=cache.singleflight_enabled,
                rl_env_id=(rl_service.env_id if (rl_service is not None and rl_service.enabled) else None),
            )
            app.state.health_pins = pins
            return pins

        health_pins = _refresh_health_pins()
        telemetry_sink: AsyncJsonlTelemetrySink | None = None
        try:
            if telem_path := (get_env("LEAN_SERVER_TELEMETRY_LOG", "") or "").strip():
                telemetry_sink = AsyncJsonlTelemetrySink(telem_path)
                telemetry_sink.start()
            app.state.manager, app.state.rl_service, app.state.cache = manager, rl_service, cache
            app.state.cpu_plan = cpu_plan
            app.state.workspace_fingerprint, app.state.launch_spec = workspace_fp, launch_spec
            app.state.started_at, app.state.health_pins = started_at, health_pins
            app.state.trace_ring, app.state.telemetry_sink, app.state.api_key = RequestTraceRing(maxlen=16384), telemetry_sink, cfg.api_key
            await manager.initialize_repls()
            if rl_service is not None and rl_service.enabled:
                rl_service.mathlib_closure_modules = frozenset(manager.mathlib_closure_modules)
                await rl_service.start(on_tcb_verified=_refresh_health_pins)
                _refresh_health_pins()
            yield
        finally:
            if rl_service is not None:
                await rl_service.begin_drain()
                await rl_service.close()
            if telemetry_sink is not None:
                await telemetry_sink.aclose()
            await manager.cleanup()
            cache.clear()

    app = FastAPI(lifespan=lifespan, title="Kimina Lean Server API", description="Check Lean 4 snippets at scale via REPL", version=__version__, openapi_url="/api/openapi.json", docs_url="/docs", redoc_url="/redoc")
    app.include_router(check_router, prefix="/api", tags=["check"])
    app.include_router(rl_router, prefix="/rl", tags=["rl"])
    app.include_router(health_router, tags=["health"])
    app.include_router(backward_router, tags=["backward"])
    return app


setup_logging()
app = create_app(settings)
