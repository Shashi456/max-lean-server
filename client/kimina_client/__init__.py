"""Kimina Lean Server Python client models and sync/async HTTP clients."""

from __future__ import annotations

import logging
import sys

from .async_client import AsyncKiminaClient
from .models import (
    BackwardResponse,
    CheckRequest,
    CheckResponse,
    Code,
    Command,
    CommandResponse,
    Diagnostics,
    Error,
    ExtendedCommandResponse,
    ExtendedError,
    Infotree,
    Message,
    ReplRequest,
    ReplResponse,
    Snippet,
    SnippetAnalysis,
    SnippetStatus,
    VerifyRequestBody,
    VerifyResponse,
)
from .sync_client import KiminaClient

__all__ = [
    "AsyncKiminaClient",
    "BackwardResponse",
    "CheckRequest",
    "CheckResponse",
    "Code",
    "Command",
    "CommandResponse",
    "Diagnostics",
    "Error",
    "ExtendedCommandResponse",
    "ExtendedError",
    "Infotree",
    "KiminaClient",
    "Message",
    "ReplRequest",
    "ReplResponse",
    "Snippet",
    "SnippetAnalysis",
    "SnippetStatus",
    "VerifyRequestBody",
    "VerifyResponse",
]

logger = logging.getLogger("kimina-client")
if not logger.handlers:
    handler = logging.StreamHandler(sys.stdout)
    handler.setFormatter(logging.Formatter("%(message)s"))
    logger.addHandler(handler)
    logger.setLevel(logging.INFO)
