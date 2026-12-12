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
from loguru import logger
from pydantic.json_schema import GenerateJsonSchema

from .cache_singleflight import SEMANTICS_VERSION, VerificationCacheSingleflight
from .header_parser import parse_lakefile_lean_options
from .lean_env import DEFAULT_MIMALLOC_ENV, ENV_OFF_TOKENS, get_repl_launch_spec, is_bwrap_requested, is_repro_profile, parse_cpu_list, read_git_head_sha, read_manifest_mathlib_rev
from .manager import Manager, PoolLifecycle
from .routers.check import backward_router, router as check_router
from .settings import HAS_ORJSON, Settings, __version__, dumps_bytes, fast_json_response, get_env, load_dotenv_cached, require_key, settings

setattr(GenerateJsonSchema, "sort", lambda self, value, parent_key=None: value)
health_router = APIRouter()
_CAP_TAG_ORDER = ("ndjson", "ephemeral", "leak_env", "rid_echo", "heartbeats", "failure_goals_native", "cancel_fd", "declarations", "native_tactics", "zygote_available")
_CAP_TAG_ALIAS = {"failure_goals_native": "failure_goals", "zygote_available": "zygote"}


def _append_bytes(path: Path, data: bytes, max_bytes: int = 0) -> None:
    if max_bytes > 0:
        try:
            if path.is_file() and path.stat().st_size + len(data) > max_bytes:
                os.replace(path, Path(f"{path}.1"))
        except OSError:
            pass
    with path.open("ab") as fh:
        fh.write(data)


def resolve_static_health_pins(*, project_dir: Path, repl_path: Path, configured_lean_version: str, workspace_fingerprint: str, launch_spec: Any | None, server_version: str, default_options: dict[str, Any] | None = None, header_alias_mode: str = "mathlib-first-closure", profile: str = "throughput", cache_enabled: bool = True, singleflight_enabled: bool = True) -> dict[str, Any]:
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
    project_git_sha = read_git_head_sha(project_dir) or "unknown"
    is_mathlib_proj = (project_dir / "Mathlib.lean").is_file() or project_dir.name.lower().startswith("mathlib")
    mathlib_rev = read_manifest_mathlib_rev(str(project_dir)) or (project_git_sha if is_mathlib_proj else "unknown")
    repl_git_sha = read_git_head_sha(repl_path) or (read_git_head_sha(sibling) if (sibling := project_dir.parent / "repl").is_dir() else None) or "unknown"
    lake_opts, norm_profile = parse_lakefile_lean_options(project_dir), ("repro" if is_repro_profile(str(profile)) else "throughput")

    caps = getattr(launch_spec, "capabilities", None) if launch_spec is not None else None
    bf = lambda attr: bool(getattr(caps, attr, False))
    spec_extra = getattr(launch_spec, "extra", None) or {}
    native_tactics = bool(bf("native_tactics") and norm_profile != "repro")
    native_tactics_sha = str(getattr(caps, "native_tactics_sha", "") or "") if native_tactics else ""
    patch_id, lean_githash = str(getattr(caps, "patch_id", "") or ""), str(getattr(caps, "lean_githash", "") or "")
    exec_b2b, protocol = str(spec_extra.get("exec_b2b", "") or ""), str(getattr(launch_spec, "protocol", "pretty_double_newline"))

    capabilities = {
        "ndjson": bf("ndjson"), "ephemeral": bf("ephemeral"), "leak_env": bf("leak_env"), "rid_echo": bf("rid_echo") or bf("rid"),
        "heartbeats": bf("heartbeats"), "failure_goals": True, "failure_goals_native": bf("failure_goals"), "cancel_fd": bf("cancel_fd"),
        "declarations": bf("declarations"), "max_heartbeats": bf("max_heartbeats"), "result_fd": bf("result_fd"),
        "native_tactics": native_tactics, "zygote_available": bf("zygote_available"), "native_header_snapshots": bf("native_header_snapshots"),
        "tmpfs_active": bool(getattr(launch_spec, "tmpfs_active", False)), "hugetext_active": bool(spec_extra.get("hugetext_active", False) and norm_profile != "repro"),
        "sync_elab": bf("sync_elab"), "deferred_drop": bf("deferred_drop"), "prefix_cache": bf("prefix_cache"), "orjson": HAS_ORJSON,
        "cache_enabled": cache_enabled, "singleflight_enabled": singleflight_enabled, "per_request_options": True, "group_cancel": True,
        "elastic_pool": True, "lpt_batch_scheduling": True, "import_policy": ["exact", "promote_mathlib"], "infotree": ["full", "tactics", "original", "substantive", "failure_goals"],
    }
    cap_tags = [_CAP_TAG_ALIAS.get(k, k) for k in _CAP_TAG_ORDER if capabilities[k]]
    repl_mode = "+".join(cap_tags) if cap_tags else "stock"
    repl_version = f"{repl_git_sha[:12]} ({repl_mode})" if repl_git_sha != "unknown" else repl_mode
    verifier_version = f"kimina-opt-{server_version}"
    pins_core: dict[str, Any] = {
        "semantics_version": SEMANTICS_VERSION,
        "server": {"name": "leanpool", "version": server_version, "verifier_version": verifier_version, "api": ["kimina-v2", "kimina-v1-verify"]},
        "lean": {"version": lean_version, "toolchain": lean_toolchain, **({"githash": lean_githash} if lean_githash else {})},
        "project": {"name": project_dir.name or "workspace", "kind": "mathlib" if (project_dir / "Mathlib.lean").is_file() else "lake-project", "git_sha": project_git_sha, "mathlib_rev": mathlib_rev, "workspace_fingerprint": workspace_fingerprint, "lake_lean_options": lake_opts},
        "repl": {"kind": "patched-repl" if cap_tags else "stock-repl", "git_sha": repl_git_sha, "protocol": protocol, "native_tactics_sha": native_tactics_sha, **({"patch_id": patch_id} if patch_id else {}), **({"exec_b2b": exec_b2b} if exec_b2b else {})},
        "defaults": {"profile": norm_profile, "options": dict(default_options or {}), "import_policy": "exact", "header_alias": header_alias_mode, "strict_imports": True},
    }
    fingerprint = f"b2b128:{hashlib.blake2b(json.dumps(pins_core, sort_keys=True).encode('utf-8'), digest_size=16).hexdigest()}"
    return {
        "schema": "leanpool.health/1", "verifier_version": verifier_version, "server_version": server_version, "lean_version": lean_version,
        "lean_toolchain": lean_toolchain, "mathlib_rev": mathlib_rev, "project_dir": str(project_dir), "project_git_sha": project_git_sha,
        "repl_bin": str(repl_path), "repl_version": repl_version, "workspace_fingerprint": workspace_fingerprint, "fingerprint": fingerprint,
        "profile": norm_profile, "cache_enabled": cache_enabled, "singleflight_enabled": singleflight_enabled, "lake_lean_options": lake_opts,
        "protocol": protocol, "pins": {"fingerprint": fingerprint, **pins_core}, "capabilities": capabilities,
    }


class RequestTraceRing:
    def __init__(self, maxlen: int = 16384) -> None: self._ring: deque[dict[str, Any]] = deque(maxlen=maxlen)
    def append(self, entry: dict[str, Any]) -> None: self._ring.append(entry)
    def __len__(self) -> int: return len(self._ring)

    def query(self, *, limit: int = 50, slow_ms: float | None = None, errors_only: bool = False) -> list[dict[str, Any]]:
        out, cap = [], max(1, min(limit, 500))
        for rec in reversed(self._ring):
            if not ((errors_only and rec.get("errors", 0) == 0) or (slow_ms is not None and float(rec.get("wall_ms", 0.0)) < slow_ms)):
                out.append(rec)
                if len(out) >= cap:
                    break
        return out


class AsyncJsonlTelemetrySink:
    def __init__(self, log_path: str | Path, *, max_queue: int = 16384, max_bytes: int | None = None) -> None:
        self.path, self.max_queue = Path(log_path), max_queue
        raw_mb = (get_env("LEAN_SERVER_TELEMETRY_MAX_MB", "256") or "256").strip()
        self.max_bytes = max(0, int(max_bytes)) if max_bytes is not None else ((int(raw_mb) if raw_mb.isdigit() else 256) * 1024 * 1024)
        self._queue: deque[bytes] = deque()
        self._wake, self._closed, self._task = asyncio.Event(), False, None
        self.enqueued_total = self.flushed_total = self.dropped_total = self.write_errors_total = 0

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
            self.dropped_total += 1

    async def _flush_once(self) -> None:
        if chunks := [self._queue.popleft() for _ in range(min(512, len(self._queue)))]:
            try:
                await asyncio.get_running_loop().run_in_executor(None, _append_bytes, self.path, b"".join(chunks), self.max_bytes)
                self.flushed_total += len(chunks)
            except Exception as exc:
                self.write_errors_total += 1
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
        return {"enabled": True, "path": str(self.path), "enqueued": self.enqueued_total, "flushed": self.flushed_total, "dropped": self.dropped_total, "write_errors": self.write_errors_total, "queue_len": len(self._queue)}


def _compute_lifecycle_state(mgr: Any | None) -> tuple[str, str, int, list[str]]:
    if mgr is None:
        return "ok", PoolLifecycle.READY.value, 200, []
    if getattr(mgr, "_shutting_down", False):
        mgr.lifecycle = PoolLifecycle.STOPPED
        return "stopped", PoolLifecycle.STOPPED.value, 503, ["shutting_down"]
    if getattr(mgr, "_draining", False):
        mgr.lifecycle = PoolLifecycle.DRAINING
        return "draining", PoolLifecycle.DRAINING.value, 503, ["draining"]
    init_only = bool(mgr.init_repls) and "import Mathlib" not in {k.strip() for k in mgr.init_repls}
    warming_req = mgr._tier1_bg_inflight + mgr._tier1_fg_inflight + mgr._standby_warming + (mgr._tier2a_warming if (mgr.tier1_min == 0 or init_only) else 0)
    if not bool(mgr.pool_ready):
        mgr.lifecycle = PoolLifecycle.STARTING if warming_req > 0 else PoolLifecycle.DEGRADED
        return ("starting", PoolLifecycle.STARTING.value, 503, []) if warming_req > 0 else ("unhealthy", "unhealthy", 503, ["tier1_unavailable"])
    degraded = [*(["standby_empty"] if (mgr.standby_target > 0 and not mgr._standby_free and mgr.wave2_settled) else []), *(["queue_saturated"] if mgr._queued_snippets >= int(mgr.max_queued_snippets * 0.9) else [])]
    lc = PoolLifecycle.WARMING if not mgr.wave2_settled else (PoolLifecycle.DEGRADED if degraded else PoolLifecycle.READY)
    mgr.lifecycle = lc
    return "ok", lc.value, 200, degraded


def _retry_after_headers(state: str, code: int) -> dict[str, str]:
    return {"Retry-After": "5" if state in (PoolLifecycle.DRAINING.value, PoolLifecycle.STOPPED.value) else "1"} if code == 503 else {}


def _runtime_meta(st: Any, mgr: Any | None, *, default_ready: bool, default_profile: str = "throughput") -> dict[str, Any]:
    return {"profile": getattr(mgr, "profile", default_profile), "smt_enabled": bool(getattr(mgr, "smt_cpus", ())) if mgr is not None else False, "pool_ready": bool(mgr.pool_ready) if mgr is not None else default_ready, "wave2_settled": bool(mgr.wave2_settled) if mgr is not None else default_ready, "uptime_s": round(max(0.0, time.monotonic() - getattr(st, "started_at", time.monotonic())), 3), "tier1_closure_modules_count": len(mgr.mathlib_closure_modules) if mgr is not None else 0}


@health_router.get("/health/live")
async def get_health_live() -> Response:
    return fast_json_response({"status": "ok", "live": True})


@health_router.get("/health/ready")
async def get_health_ready(request: Request) -> Response:
    st, state, code, reasons = _compute_lifecycle_state(getattr(request.app.state, "manager", None))
    return fast_json_response({"status": st, "state": state, "degraded_reasons": reasons}, status_code=code, headers=_retry_after_headers(state, code) or None)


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
    pins, mgr = getattr(st, "health_pins", {}), getattr(st, "manager", None)
    status_str, state, code, degraded = _compute_lifecycle_state(mgr)
    warm_headers = mgr.warm_headers_list() if mgr is not None else []
    capacity = ({"workers": {"tier1": {"ready": len(mgr._tier1_free_heap), "busy": len(mgr._tier1_busy), "min": mgr.tier1_min, "target": mgr.tier1_max}, "standby": {"ready": len(mgr._standby_free), "target": mgr.standby_target}, "init": {"ready": len(mgr._tier2a_free), "busy": len(mgr._tier2a_busy)}, "fallback": {"ready": len(mgr._tier2b_idle_lru), "busy": len(mgr._tier2b_busy), "max": mgr.tier2b_max}}, "queue_depth": mgr._queued_snippets, "warm_headers": warm_headers} if mgr is not None else {})
    payload = {**pins, **_runtime_meta(st, mgr, default_ready=True, default_profile=pins.get("profile", "throughput")), "status": status_str, "state": state, "degraded_reasons": degraded, "warm_headers": warm_headers, "capacity": capacity}
    hdrs = {**_retry_after_headers(state, code), **({"X-Leanpool-Fingerprint": str(pins["fingerprint"])} if pins.get("fingerprint") else {})}
    return fast_json_response(payload, status_code=code, headers=hdrs or None)


@health_router.get("/metrics")
@health_router.get("/api/metrics", include_in_schema=False)
async def get_metrics(request: Request, format: str | None = None) -> Response:
    st = request.app.state
    mgr, cache, spec, pins = getattr(st, "manager", None), getattr(st, "cache", None), getattr(st, "launch_spec", None), getattr(st, "health_pins", {})
    telem_sink, trace_ring = getattr(st, "telemetry_sink", None), getattr(st, "trace_ring", None)
    snap: dict[str, Any] = {
        "status": "ok" if mgr is not None else "starting", "version": __version__, **_runtime_meta(st, mgr, default_ready=False),
        "fingerprint": pins.get("fingerprint", ""), "workspace_fingerprint": getattr(st, "workspace_fingerprint", ""),
        "protocol": getattr(spec, "protocol", "pretty_double_newline"), "lean_version": pins.get("lean_version", "unknown"),
        "lean_toolchain": pins.get("lean_toolchain", getattr(spec, "lean_toolchain", "unknown")), "mathlib_rev": pins.get("mathlib_rev", "unknown"),
        "cache_enabled": bool(cache.cache_enabled) if cache is not None else False, "singleflight_enabled": bool(cache.singleflight_enabled) if cache is not None else False,
        "trace_ring_entries": len(trace_ring) if trace_ring is not None else 0, "pool": mgr.stats_snapshot() if mgr is not None else {},
        "cache": cache.get_stats() if cache is not None else {}, "telemetry_sink": telem_sink.stats() if telem_sink is not None else {"enabled": False},
    }
    if not ((format == "prometheus" or ("text/plain" in request.headers.get("accept", "") and format != "json")) and mgr is not None):
        return fast_json_response(snap)
    esc = lambda v: str(v).replace("\\", "\\\\").replace('"', '\\"').replace("\n", " ")
    lbls = ",".join(f'{k}="{esc(v)}"' for k, v in (("lean_version", pins.get("lean_version", "unknown")), ("lean_toolchain", pins.get("lean_toolchain", "unknown")), ("mathlib_rev", pins.get("mathlib_rev", "unknown")), ("verifier_version", pins.get("verifier_version", __version__)), ("fingerprint", pins.get("fingerprint", "unknown")), ("protocol", snap.get("protocol", "unknown")), ("profile", snap.get("profile", "throughput"))))
    lines = ["# HELP kimina_build_info Static Lean/Mathlib/verifier pin metadata", "# TYPE kimina_build_info gauge", f"kimina_build_info{{{lbls}}} 1"]
    emit = lambda name, val, mtype="gauge": lines.extend((f"# TYPE {name} {mtype}", f"{name} {val}"))
    pool = snap["pool"]
    t1, sb, t2a, t2b, adm = pool["tier1_mathlib"], pool["standby_mathlib"], pool["tier2a_init"], pool["tier2b_fallback"], pool["admission"]
    for name, val in (
        ("kimina_uptime_seconds", snap["uptime_s"]), ("kimina_pool_ready", int(bool(snap["pool_ready"]))), ("kimina_pool_draining", int(bool(pool.get("draining")))),
        ("kimina_pool_cleanup_tasks", int(pool.get("cleanup_tasks", 0))), ("kimina_profile_repro", int(snap.get("profile") == "repro")),
        ("kimina_cache_enabled", int(bool(snap.get("cache_enabled")))), ("kimina_singleflight_enabled", int(bool(snap.get("singleflight_enabled")))),
        ("kimina_tier1_closure_modules_count", snap["tier1_closure_modules_count"]),
        *((f"kimina_tier1_mathlib_{k}", t1[k]) for k in ("min", "max", "free", "busy", "waiters") if k in t1),
        ("kimina_standby_ready", sb["ready"]), ("kimina_standby_burst_busy", sb["burst_busy"]), ("kimina_tier2a_init_free", t2a["free"]),
        ("kimina_tier2a_init_busy", t2a["busy"]), ("kimina_tier2b_fallback_idle", t2b["idle"]), ("kimina_tier2b_fallback_busy", t2b["busy"]),
        ("kimina_admission_queued_snippets", adm["queued_snippets"]), ("kimina_admission_queued_bytes", adm["queued_bytes"]), ("kimina_tracked_anon_rss_mb", pool["memory"]["tracked_anon_rss_mb"]),
    ):
        emit(name, val)
    for k, v in pool["counters"].items():
        emit(f"kimina_pool_{k}", v, "counter")
    if isinstance(hist := pool.get("latency_histogram"), dict):
        lines.extend(("# HELP kimina_snippet_duration_seconds Lean worker roundtrip duration histogram", "# TYPE kimina_snippet_duration_seconds histogram", *(f'kimina_snippet_duration_seconds_bucket{{le="{le_str}"}} {cum_val}' for le_str, cum_val in hist.get("buckets", [])), f"kimina_snippet_duration_seconds_sum {hist.get('sum_seconds', 0.0)}", f"kimina_snippet_duration_seconds_count {hist.get('count', 0)}"))
    for p in ("p50", "p95", "p99"):
        emit(f"kimina_snippet_latency_{p}_ms", pool["latency_ms"][f"{p}_ms"])
    for k, v in snap["cache"].items():
        if isinstance(v, (int, float)):
            emit(f"kimina_cache_{k}", v)
    if isinstance(tsink := snap.get("telemetry_sink"), dict) and tsink.get("enabled"):
        for k in ("enqueued", "flushed", "dropped"):
            emit(f"kimina_telemetry_{k}_total", tsink.get(k, 0), "counter")
    return Response(content="\n".join(lines) + "\n", media_type="text/plain; version=0.0.4; charset=utf-8")


@health_router.get("/debug/workers")
async def get_debug_workers(request: Request, _: str | None = Depends(require_key)) -> Response:
    return fast_json_response({"workers": mgr.active_workers_debug() if (mgr := getattr(request.app.state, "manager", None)) is not None else []})


@health_router.get("/debug/requests")
async def get_debug_requests(request: Request, limit: int = 50, slow_ms: float | None = None, errors_only: bool = False, _: str | None = Depends(require_key)) -> Response:
    return fast_json_response({"requests": ring.query(limit=limit, slow_ms=slow_ms, errors_only=errors_only) if (ring := getattr(request.app.state, "trace_ring", None)) is not None else []})


def _apply_cpu_affinity(launch_spec: Any | None) -> None:
    if not hasattr(os, "sched_setaffinity"):
        return
    if spec := (get_env("LEAN_SERVER_CPU_LIST", "") or "").strip():
        try:
            if cpus := set(parse_cpu_list(spec)):
                os.sched_setaffinity(0, cpus)
        except (ValueError, OSError) as exc:
            logger.warning("Failed to apply LEAN_SERVER_CPU_LIST={}: {}", spec, exc)
    topo = getattr(launch_spec, "topology", None) if (launch_spec is not None and get_env("LEAN_SERVER_PIN_ORCHESTRATOR", "1") != "0") else None
    if topo is not None and len(getattr(topo, "physical_worker_cpus", ())) >= 4 and isinstance(orch_cpu := getattr(topo, "orchestrator_cpu", None), int):
        try:
            os.sched_setaffinity(0, {orch_cpu})
        except OSError:
            pass


def create_app(cfg: Settings, launch_spec_override: Any | None = None) -> FastAPI:
    @asynccontextmanager
    async def lifespan(app: FastAPI) -> AsyncGenerator[None, None]:
        try:
            soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
            if soft < (desired := min(65536, hard) if hard != resource.RLIM_INFINITY else 65536):
                resource.setrlimit(resource.RLIMIT_NOFILE, (desired, hard))
        except (ValueError, OSError):
            pass
        started_at = time.monotonic()
        if (get_env("LEAN_SERVER_CPU_LIST", "") or "").strip():
            _apply_cpu_affinity(None)
        if launch_spec_override is not None:
            launch_spec = launch_spec_override
        elif get_env("LEAN_SERVER_SKIP_LAUNCH_SPEC") == "1" or not cfg.project_dir.exists() or not cfg.repl_path.exists():
            launch_spec = None
        else:
            mimalloc_env = {**DEFAULT_MIMALLOC_ENV, **{k: v for k, v in load_dotenv_cached().items() if k.startswith("MIMALLOC_")}, **{k: v for k, v in os.environ.items() if k.startswith("MIMALLOC_")}}
            if preload := (get_env("LEAN_WORKER_LD_PRELOAD") or get_env("KIMINA_MIMALLOC_PRELOAD")):
                mimalloc_env["LD_PRELOAD"] = preload
            raw_nt, raw_iw = (get_env("LEAN_NUM_THREADS", "1") or "1"), (get_env("LEAN_IMPORT_WORKERS", "") or "")
            try:
                launch_spec = get_repl_launch_spec(project_dir=str(cfg.project_dir), repl_bin=str(cfg.repl_path), lean_num_threads=int(raw_nt) if raw_nt.lstrip("-").isdigit() else 1, lean_import_workers=int(raw_iw) if raw_iw.isdigit() else None, mimalloc_env=mimalloc_env)
            except Exception as exc:
                if is_bwrap_requested():
                    raise RuntimeError(f"bwrap sandbox requested, but launch_spec resolution failed: {exc}") from exc
                logger.warning("Launch spec resolution skipped: {}", exc)
                launch_spec = None
        if is_bwrap_requested():
            if launch_spec is None:
                raise RuntimeError("bwrap sandbox requested, but launch_spec is missing")
            if not shutil.which("bwrap"):
                raise RuntimeError("bwrap sandbox requested, but 'bwrap' binary is unavailable")
        _apply_cpu_affinity(launch_spec)

        base_ws_fp = str(getattr(launch_spec, "workspace_fingerprint", None) or cfg.lean_version)
        caps = getattr(launch_spec, "capabilities", None)
        nt_sha = str(getattr(caps, "native_tactics_sha", "") or "") if (bool(getattr(caps, "native_tactics", False)) and not is_repro_profile()) else ""
        workspace_fp = f"{base_ws_fp}|nt={nt_sha}" if nt_sha else base_ws_fp
        cache = VerificationCacheSingleflight(
            max_entries=int(get_env("LEAN_SERVER_CACHE_MAX_ENTRIES", "65536") or "65536"), max_bytes=int(get_env("LEAN_SERVER_CACHE_MAX_MB", "256") or "256") * 1024 * 1024,
            server_max_timeout=float(get_env("LEAN_SERVER_HARD_MAX_TIMEOUT", "300") or "300"),
            cache_enabled=(get_env("LEAN_SERVER_CACHE_ENABLED", "1") or "1").strip().lower() not in ENV_OFF_TOKENS,
            singleflight_enabled=(get_env("LEAN_SERVER_SINGLEFLIGHT", "1") or "1").strip().lower() not in ENV_OFF_TOKENS,
        )
        manager = Manager(max_repls=cfg.max_repls, max_repl_uses=cfg.max_repl_uses, max_repl_mem=cfg.max_repl_mem, init_repls=cfg.init_repls, max_wait=cfg.max_wait, launch_spec=launch_spec)
        health_pins = resolve_static_health_pins(project_dir=cfg.project_dir, repl_path=cfg.repl_path, configured_lean_version=cfg.lean_version, workspace_fingerprint=workspace_fp, launch_spec=launch_spec, server_version=__version__, default_options=manager.default_options, header_alias_mode=manager.header_alias_mode, profile=manager.profile, cache_enabled=cache.cache_enabled, singleflight_enabled=cache.singleflight_enabled)
        telemetry_sink: AsyncJsonlTelemetrySink | None = None
        try:
            if telem_path := ((get_env("LEAN_SERVER_TELEMETRY_LOG", "") or "").strip() or (get_env("LEAN_SERVER_TELEMETRY_JSONL_PATH", "") or "").strip()):
                telemetry_sink = AsyncJsonlTelemetrySink(telem_path)
                telemetry_sink.start()
            app.state.manager, app.state.cache, app.state.workspace_fingerprint = manager, cache, workspace_fp
            app.state.launch_spec, app.state.started_at, app.state.health_pins = launch_spec, started_at, health_pins
            app.state.trace_ring, app.state.telemetry_sink, app.state.api_key = RequestTraceRing(maxlen=16384), telemetry_sink, cfg.api_key
            await manager.initialize_repls()
            yield
        finally:
            manager.begin_drain()
            await manager.wait_for_drain(timeout_s=5.0)
            await cache.close_and_join()
            await manager.cleanup()
            if telemetry_sink is not None:
                await telemetry_sink.aclose()

    app = FastAPI(lifespan=lifespan, title="Kimina Lean Server API", description="Check Lean 4 snippets at scale via REPL", version=__version__, openapi_url="/api/openapi.json", docs_url="/docs", redoc_url="/redoc")
    app.include_router(check_router, prefix="/api", tags=["check"])
    app.include_router(health_router, tags=["health"])
    app.include_router(backward_router, tags=["backward"])
    return app


logger.remove()
logger.add(sys.stderr, level=settings.log_level.upper(), colorize=False, backtrace=False, diagnose=False, format="{time:YYYY-MM-DD HH:mm:ss.SSS} | {level:<7} | {message}")
app = create_app(settings)
