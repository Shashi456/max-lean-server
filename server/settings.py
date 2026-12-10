"""Server configuration, authentication, custom exceptions, and fast JSON serialization."""

from __future__ import annotations

from enum import Enum
import hmac
import json
import os
from pathlib import Path
import re
from typing import Any, Mapping

from fastapi import Depends, HTTPException, Request, Response
from fastapi.security import APIKeyHeader
from pydantic import field_validator
from pydantic_settings import BaseSettings, SettingsConfigDict

try:
    import orjson as _orjson
except ImportError:  # pragma: no cover
    _orjson = None  # type: ignore[assignment]

__version__ = "2.0.0"
BASE_DIR = Path(__file__).resolve().parent.parent
HAS_ORJSON: bool = _orjson is not None
HAS_ORJSON_FRAGMENT: bool = _orjson is not None and hasattr(_orjson, "Fragment")
_auth_header = APIKeyHeader(name="Authorization", auto_error=False)


def is_valid_env_id(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool) and val >= 0


class LeanError(Exception): pass
class ReplError(Exception): pass
class NoAvailableReplError(Exception): pass
class StaleWorkerFrameError(ReplError): pass


class Environment(str, Enum):
    dev, prod = "dev", "prod"


class Settings(BaseSettings):
    host: str = "127.0.0.1"
    port: int = 8000
    log_level: str = "INFO"
    api_key: str | None = None
    environment: Environment = Environment.dev
    lean_version: str = "v4.34.0-rc1"
    repl_path: Path = BASE_DIR / "repl/.lake/build/bin/repl"
    project_dir: Path = BASE_DIR / "mathlib4"
    max_repls: int = max((os.cpu_count() or 1) - 1, 1)
    max_repl_uses: int = -1
    max_repl_mem: int = 12
    max_wait: int = 60
    init_repls: dict[str, int] = {}
    model_config = SettingsConfigDict(env_file=".env", env_file_encoding="utf-8", env_prefix="LEAN_SERVER_", extra="ignore")

    @field_validator("max_repl_mem", mode="before")
    @classmethod
    def _parse_max_mem(cls, v: int | str) -> int:
        if isinstance(v, int):
            return v * 1024
        if not (m := re.fullmatch(r"(\d+)([MmGg])", str(v))):
            raise ValueError("max_repl_mem must be an int or '<number>[M|G]'")
        return int(m.group(1)) if m.group(2).lower() == "m" else int(m.group(1)) * 1024

    @field_validator("max_repls", mode="before")
    @classmethod
    def _parse_max_repls(cls, v: int | str) -> int:
        return (os.cpu_count() or 1) if (isinstance(v, str) and not v.strip()) else int(v)


settings = Settings()


async def require_key(request: Request, auth: str | None = Depends(_auth_header)) -> str | None:
    if (expected := getattr(request.app.state, "api_key", settings.api_key)) is None:
        return None
    token = (auth[7:].strip() if auth.lower().startswith("bearer ") else auth.strip()) if auth else ""
    if not token or not hmac.compare_digest(token.encode("utf-8", errors="surrogatepass"), str(expected).encode("utf-8", errors="surrogatepass")):
        raise HTTPException(status_code=401, detail="Invalid or missing API key")
    return token


def dumps_bytes(obj: Any) -> bytes:
    return _orjson.dumps(obj) if _orjson is not None else json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")

def dumps_newline_frame(obj: Any, double_newline: bool = True) -> bytes:
    return dumps_bytes(obj) + (b"\n\n" if double_newline else b"\n")

def loads_bytes(data: bytes | bytearray | memoryview | str) -> Any:
    raw = data.tobytes() if isinstance(data, memoryview) else data
    return _orjson.loads(raw) if _orjson is not None else json.loads(raw.decode("utf-8") if isinstance(raw, (bytes, bytearray)) else raw)

def wrap_raw_json_fragment(raw_bytes: bytes) -> Any:
    return _orjson.Fragment(raw_bytes) if (HAS_ORJSON_FRAGMENT and _orjson is not None) else loads_bytes(raw_bytes)


def splice_json_object_field(raw_bytes: bytes, key: str, value: Any) -> Any:
    trimmed = raw_bytes.strip()
    if len(trimmed) >= 2 and trimmed[0] == 0x7B and trimmed[-1] == 0x7D:
        inner, field_b = trimmed[1:-1].strip(), dumps_bytes(key) + b":" + dumps_bytes(value)
        return wrap_raw_json_fragment((b"{" + inner + b"," + field_b + b"}") if inner else (b"{" + field_b + b"}"))
    try:
        return {**parsed, key: value} if isinstance(parsed := loads_bytes(raw_bytes), dict) else parsed
    except Exception:
        return {key: value}


def fast_json_response(payload: Any, status_code: int = 200, headers: Mapping[str, str] | None = None) -> Response:
    return Response(content=dumps_bytes(payload), status_code=status_code, media_type="application/json", headers=headers)
