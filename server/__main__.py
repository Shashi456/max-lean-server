"""Single-process `uvloop` + `httptools` Uvicorn entrypoint."""

from __future__ import annotations

import importlib.util

import uvicorn
from loguru import logger

from .main import app
from .settings import settings

if __name__ == "__main__":
    loop_impl = "uvloop" if importlib.util.find_spec("uvloop") else "auto"
    http_impl = "httptools" if importlib.util.find_spec("httptools") else "auto"
    logger.info("Launching Uvicorn on {}:{} (loop={}, http={})", settings.host, settings.port, loop_impl, http_impl)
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
