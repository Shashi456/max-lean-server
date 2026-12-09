"""Single-process `uvloop` + `httptools` Uvicorn entrypoint."""

from __future__ import annotations

import uvicorn
from loguru import logger

from .main import app
from .settings import settings


def _select_loop() -> str:
    try:
        import uvloop  # noqa: F401

        return "uvloop"
    except ImportError:
        return "auto"


def _select_http() -> str:
    try:
        import httptools  # noqa: F401

        return "httptools"
    except ImportError:
        return "auto"


if __name__ == "__main__":
    loop_impl = _select_loop()
    http_impl = _select_http()
    logger.info(
        "Launching Uvicorn on {}:{} (workers=1, loop={}, http={}, access_log=False)",
        settings.host,
        settings.port,
        loop_impl,
        http_impl,
    )
    uvicorn.run(
        app,
        host=settings.host,
        port=settings.port,
        workers=1,
        loop=loop_impl,  # type: ignore[arg-type]
        http=http_impl,  # type: ignore[arg-type]
        backlog=4096,
        timeout_keep_alive=75,
        access_log=False,
        use_colors=False,
        log_config=None,
    )
