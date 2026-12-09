"""Plain stderr logger setup."""

from __future__ import annotations

import sys

from loguru import logger

from .settings import settings

console = None


def setup_logging() -> None:
    logger.remove()
    logger.add(
        sys.stderr,
        level=settings.log_level.upper(),
        colorize=False,
        backtrace=False,
        diagnose=False,
        format="{time:YYYY-MM-DD HH:mm:ss.SSS} | {level:<7} | {message}",
    )
