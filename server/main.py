"""ASGI application factory and lifecycle hooks."""

from __future__ import annotations

from contextlib import asynccontextmanager
import os
from pathlib import Path
import resource
import sys
import time
from typing import Any, AsyncGenerator

from fastapi import FastAPI
from loguru import logger
from pydantic.json_schema import GenerateJsonSchema

from .__version__ import __version__
from .cache_singleflight import VerificationCacheSingleflight
from .db import db
from .fast_json import HAS_ORJSON
from .logger import setup_logging
from .manager import Manager
from .rl_workers import RLCheckerService
from .routers.backward import router as backward_router
from .routers.check import router as check_router
from .routers.health import router as health_router
from .routers.rl import router as rl_router
from .settings import BASE_DIR, Settings
from .telemetry import (
    AsyncJsonlTelemetrySink,
    RequestTraceRing,
    resolve_static_health_pins,
)


def no_sort(self: GenerateJsonSchema, value: Any, parent_key: Any = None) -> Any:
    return value


setattr(GenerateJsonSchema, "sort", no_sort)


def _raise_nofile_limit(target: int = 65536) -> None:
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        desired = min(target, hard) if hard != resource.RLIM_INFINITY else target
        if soft < desired:
            resource.setrlimit(resource.RLIMIT_NOFILE, (desired, hard))
    except (ValueError, OSError):
        pass


def _apply_optional_cpu_slice() -> None:
    """Apply `LEAN_SERVER_CPU_LIST` (e.g. '0-23,48-71') before topology discovery for multi-toolchain co-hosting."""
    spec = os.environ.get("LEAN_SERVER_CPU_LIST", "").strip()
    if not spec or not hasattr(os, "sched_setaffinity"):
        return
    cpus: set[int] = set()
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part:
            lo_s, hi_s = part.split("-", 1)
            if lo_s.strip().isdigit() and hi_s.strip().isdigit():
                cpus.update(range(int(lo_s), int(hi_s) + 1))
        elif part.isdigit():
            cpus.add(int(part))
    if cpus:
        try:
            os.sched_setaffinity(0, cpus)
            logger.info("Restricted server process CPU slice to LEAN_SERVER_CPU_LIST={}", spec)
        except OSError as exc:
            logger.warning("Failed to apply LEAN_SERVER_CPU_LIST={}: {}", spec, exc)


def _maybe_pin_orchestrator(launch_spec: Any | None) -> None:
    if launch_spec is None or not hasattr(os, "sched_setaffinity"):
        return
    if os.environ.get("LEAN_SERVER_PIN_ORCHESTRATOR", "1") == "0":
        return
    topo = getattr(launch_spec, "topology", None)
    if topo is None:
        return
    phys = getattr(topo, "physical_worker_cpus", ())
    if len(phys) < 4:
        return
    orch_cpu = getattr(topo, "orchestrator_cpu", None)
    if isinstance(orch_cpu, int):
        try:
            os.sched_setaffinity(0, {orch_cpu})
            logger.info("Pinned FastAPI/uvloop orchestrator PID {} to CPU {}", os.getpid(), orch_cpu)
        except OSError:
            pass


def _collect_worker_mimalloc_env() -> dict[str, str]:
    out: dict[str, str] = {
        "MIMALLOC_ALLOW_THP": os.environ.get("MIMALLOC_ALLOW_THP", "1"),
        "MIMALLOC_ALLOW_LARGE_OS_PAGES": os.environ.get("MIMALLOC_ALLOW_LARGE_OS_PAGES", "0"),
        "MIMALLOC_PURGE_DECOMMITS": os.environ.get("MIMALLOC_PURGE_DECOMMITS", "1"),
        "MIMALLOC_PURGE_DELAY": os.environ.get("MIMALLOC_PURGE_DELAY", "1000"),
    }
    for k, v in os.environ.items():
        if k.startswith("MIMALLOC_"):
            out[k] = v
    preload = os.environ.get("LEAN_WORKER_LD_PRELOAD") or os.environ.get("KIMINA_MIMALLOC_PRELOAD")
    if preload:
        out["LD_PRELOAD"] = preload
    return out


def _resolve_portable_launch_spec(cfg: Settings) -> Any | None:
    if os.environ.get("LEAN_SERVER_SKIP_LAUNCH_SPEC") == "1":
        return None

    le_mod = None
    for mod_name in ("server.lean_env", "lean_env", "runtime.lean_env"):
        try:
            mod = __import__(mod_name, fromlist=["get_repl_launch_spec"])
            if getattr(mod, "get_repl_launch_spec", None) is not None:
                le_mod = mod
                break
        except ImportError:
            continue

    if le_mod is None:
        here = Path(__file__).resolve().parent
        for cand in (here, here.parent, here.parent.parent / "runtime"):
            if (cand / "lean_env.py").is_file():
                cand_str = str(cand)
                if cand_str not in sys.path:
                    sys.path.insert(0, cand_str)
                try:
                    import lean_env as _le  # type: ignore

                    if getattr(_le, "get_repl_launch_spec", None) is not None:
                        le_mod = _le
                        break
                except ImportError:
                    pass

    if le_mod is None or not cfg.project_dir.exists() or not cfg.repl_path.exists():
        return None

    get_cached = getattr(le_mod, "get_cached_launch_spec", None)
    get_spec = getattr(le_mod, "get_repl_launch_spec", None)
    env_tmpfs = os.environ.get("LEAN_SERVER_TMPFS_ROOT") or os.environ.get("KIMINA_TMPFS_ROOT")
    env_zygote = os.environ.get("LEAN_SERVER_ZYGOTE_SOCKET")
    env_mimalloc = _collect_worker_mimalloc_env()

    spec = None
    if get_cached is not None:
        try:
            spec = get_cached(cfg)
        except Exception as exc:
            logger.warning("get_cached_launch_spec warning: {}", exc)

    need_refresh = spec is None
    if spec is not None:
        caps = getattr(spec, "capabilities", None)
        if env_zygote and getattr(caps, "zygote_socket", None) != env_zygote:
            need_refresh = True
        if env_tmpfs and not getattr(spec, "tmpfs_active", False):
            need_refresh = True
        if env_mimalloc and any(spec.env.get(k) != v for k, v in env_mimalloc.items()):
            need_refresh = True

    if not need_refresh:
        return spec

    try:
        num_threads = int(os.environ.get("LEAN_NUM_THREADS", "1"))
    except ValueError:
        num_threads = 1

    imp_workers_raw = os.environ.get("LEAN_IMPORT_WORKERS")
    imp_workers = int(imp_workers_raw) if imp_workers_raw and imp_workers_raw.isdigit() else None

    merged_mimalloc = dict(env_mimalloc or {})
    if spec is not None:
        for k, v in getattr(spec, "env", {}).items():
            if (k == "LD_PRELOAD" or k.startswith("MIMALLOC_")) and k not in merged_mimalloc:
                merged_mimalloc[k] = v

    try:
        return get_spec(
            project_dir=str(cfg.project_dir),
            repl_bin=str(cfg.repl_path),
            lean_num_threads=num_threads,
            lean_import_workers=imp_workers,
            mimalloc_env=merged_mimalloc or None,
            tmpfs_root=env_tmpfs,
            zygote_socket=env_zygote,
        )
    except Exception as exc:
        logger.warning("Fallback from get_repl_launch_spec: {}", exc)
        return spec


def create_app(
    cfg: Settings,
    launch_spec_override: Any | None = None,
    zygote_spawner_override: Any | None = None,
    rl_service_override: Any | None = None,
) -> FastAPI:
    @asynccontextmanager
    async def lifespan(app: FastAPI) -> AsyncGenerator[None, None]:
        _raise_nofile_limit(65536)
        _apply_optional_cpu_slice()
        started_at = time.monotonic()
        launch_spec = (
            launch_spec_override
            if launch_spec_override is not None
            else _resolve_portable_launch_spec(cfg)
        )
        _maybe_pin_orchestrator(launch_spec)

        workspace_fp = str(
            getattr(launch_spec, "workspace_fingerprint", None) or cfg.lean_version
        )
        cache_enabled = os.environ.get("LEAN_SERVER_CACHE_ENABLED", "1").strip().lower() not in (
            "0",
            "false",
            "no",
            "off",
        )
        singleflight_enabled = os.environ.get(
            "LEAN_SERVER_SINGLEFLIGHT", "1"
        ).strip().lower() not in (
            "0",
            "false",
            "no",
            "off",
        )
        cache_max_mb = int(os.environ.get("LEAN_SERVER_CACHE_MAX_MB", "256"))
        cache_max_entries = int(os.environ.get("LEAN_SERVER_CACHE_MAX_ENTRIES", "65536"))
        server_max_to = float(os.environ.get("LEAN_SERVER_HARD_MAX_TIMEOUT", "300"))

        cache = VerificationCacheSingleflight(
            max_entries=cache_max_entries,
            max_bytes=cache_max_mb * 1024 * 1024,
            server_max_timeout=server_max_to,
            cache_enabled=cache_enabled,
            singleflight_enabled=singleflight_enabled,
        )

        caps = getattr(launch_spec, "capabilities", None)
        rid_active = bool(getattr(caps, "rid_echo", False) or getattr(caps, "rid", False))
        hb_active = bool(getattr(caps, "heartbeats", False))
        logger.info(
            "Starting Kimina Lean Server v{} Step 7 (lean={}, fp={}, cache={}, singleflight={}, max_mb={}, orjson={}, protocol={}, ndjson={}, ephemeral={}, leak_env={}, rid_echo={}, heartbeats={}, zygote={}, tmpfs={})",
            __version__,
            cfg.lean_version,
            workspace_fp[:12],
            cache_enabled,
            singleflight_enabled,
            cache_max_mb,
            HAS_ORJSON,
            getattr(launch_spec, "protocol", "pretty_double_newline"),
            getattr(caps, "ndjson", False),
            getattr(caps, "ephemeral", False),
            getattr(caps, "leak_env", False),
            rid_active,
            hb_active,
            getattr(caps, "zygote_available", False),
            getattr(launch_spec, "tmpfs_active", False),
        )

        if cfg.database_url:
            try:
                await db.connect()
            except Exception as exc:
                logger.exception("Failed to connect to database: {}", exc)

        manager = Manager(
            max_repls=cfg.max_repls,
            max_repl_uses=cfg.max_repl_uses,
            max_repl_mem=cfg.max_repl_mem,
            init_repls=cfg.init_repls,
            max_wait=cfg.max_wait,
            launch_spec=launch_spec,
            zygote_spawner_override=zygote_spawner_override,
        )
        health_pins = resolve_static_health_pins(
            project_dir=cfg.project_dir,
            repl_path=cfg.repl_path,
            configured_lean_version=cfg.lean_version,
            workspace_fingerprint=workspace_fp,
            launch_spec=launch_spec,
            server_version=__version__,
            default_options=manager.default_options,
            header_alias_mode=manager.header_alias_mode,
            profile=manager.profile,
            cache_enabled=cache.cache_enabled,
            singleflight_enabled=cache.singleflight_enabled,
        )
        trace_ring = RequestTraceRing(maxlen=16384)
        telem_path = os.environ.get("LEAN_SERVER_TELEMETRY_LOG", "").strip()
        telemetry_sink: AsyncJsonlTelemetrySink | None = None
        if telem_path:
            telemetry_sink = AsyncJsonlTelemetrySink(telem_path)
            telemetry_sink.start()
            logger.info("Async JSONL request telemetry sink enabled -> {}", telem_path)

        rl_enabled_env = os.environ.get("LEAN_RL_ENABLED", "1").strip().lower() not in (
            "0",
            "false",
            "no",
            "off",
        )
        rl_service: RLCheckerService | None
        if rl_service_override is not None:
            rl_service = rl_service_override
        elif rl_enabled_env:
            rl_service = RLCheckerService(
                repo_root=BASE_DIR,
                project_dir=cfg.project_dir,
                lean_version=cfg.lean_version,
                launch_spec=launch_spec,
                mathlib_closure_modules=manager.mathlib_closure_modules,
            )
        else:
            rl_service = None

        app.state.manager = manager
        app.state.rl_service = rl_service
        app.state.cache = cache
        app.state.workspace_fingerprint = workspace_fp
        app.state.launch_spec = launch_spec
        app.state.started_at = started_at
        app.state.health_pins = health_pins
        app.state.trace_ring = trace_ring
        app.state.telemetry_sink = telemetry_sink
        app.state.api_key = cfg.api_key
        await manager.initialize_repls()
        if rl_service is not None and rl_service.enabled:
            rl_service.mathlib_closure_modules = frozenset(manager.mathlib_closure_modules)
            await rl_service.start()

        yield

        if rl_service is not None:
            await rl_service.close()
        if telemetry_sink is not None:
            await telemetry_sink.aclose()
        await manager.cleanup()
        cache.clear()
        if db.connected:
            await db.disconnect()

    app = FastAPI(
        lifespan=lifespan,
        title="Kimina Lean Server API",
        description="Check Lean 4 snippets at scale via REPL",
        version=__version__,
        openapi_url="/api/openapi.json",
        docs_url="/docs",
        redoc_url="/redoc",
    )

    app.include_router(check_router, prefix="/api", tags=["check"])
    app.include_router(rl_router, prefix="/rl", tags=["rl"])
    app.include_router(health_router, tags=["health"])
    app.include_router(backward_router, tags=["backward"])
    return app


settings = Settings()
setup_logging()
app = create_app(settings)
