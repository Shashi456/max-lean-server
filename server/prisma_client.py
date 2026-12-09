"""Lazy Prisma wrapper — zero import/allocation overhead when `DATABASE_URL` is unset."""

from __future__ import annotations

from typing import Any


class _LazyPrisma:
    def __init__(self) -> None:
        self._client: Any | None = None

    def _ensure(self) -> Any:
        if self._client is None:
            from prisma import Prisma  # type: ignore

            self._client = Prisma()
        return self._client

    def __getattr__(self, name: str) -> Any:
        return getattr(self._ensure(), name)


prisma: Any = _LazyPrisma()
