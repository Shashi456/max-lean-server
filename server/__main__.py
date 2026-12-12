"""Single-process Uvicorn entrypoint preferring uvloop, httptools, and graceful SIGTERM drain."""

from __future__ import annotations

import importlib.util
import math
from typing import Any

import uvicorn
from loguru import logger

from .main import app
from .settings import get_env, settings


def _resolve_drain_timeouts() -> tuple[float, int]:
    raw = (get_env("LEAN_SERVER_DRAIN_TIMEOUT_S", "90") or "90").strip()
    try:
        drain_s = max(1.0, float(raw))
    except ValueError:
        drain_s = 90.0
    graceful_s = max(5, int(math.ceil(drain_s)) + 5)
    return drain_s, graceful_s


class _GracefulDrainServer(uvicorn.Server):
    def __init__(self, config: uvicorn.Config, drain_timeout_s: float) -> None:
        super().__init__(config)
        self._drain_timeout_s = drain_timeout_s

    def handle_exit(self, sig: int, frame: Any) -> None:
        mgr = getattr(app.state, "manager", None)
        if mgr is not None and hasattr(mgr, "begin_drain"):
            logger.info("Signal {} received; transitioning server to DRAINING (timeout={}s)", sig, self._drain_timeout_s)
            mgr.begin_drain(self._drain_timeout_s)
        super().handle_exit(sig, frame)


if __name__ == "__main__":
    loop_impl = "uvloop" if importlib.util.find_spec("uvloop") else "auto"
    http_impl = "httptools" if importlib.util.find_spec("httptools") else "auto"
    drain_timeout_s, graceful_shutdown_s = _resolve_drain_timeouts()
    logger.info(
        "Launching Uvicorn on {}:{} (loop={}, http={}, graceful_shutdown={}s)",
        settings.host, settings.port, loop_impl, http_impl, graceful_shutdown_s,
    )
    config = uvicorn.Config(
        app,
        host=settings.host,
        port=settings.port,
        workers=1,
        loop=loop_impl,  # type: ignore[arg-type]
        http=http_impl,  # type: ignore[arg-type]
        backlog=4096,
        timeout_keep_alive=75,
        timeout_graceful_shutdown=graceful_shutdown_s,
        access_log=False,
        use_colors=False,
        log_config=None,
    )
    _GracefulDrainServer(config, drain_timeout_s=drain_timeout_s).run()
