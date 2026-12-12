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
_DOTENV_CACHE: tuple[str, int, int, dict[str, str]] | None = None


def parse_dotenv_text(text: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("export ") and "=" in line[7:]:
            line = line[7:].lstrip()
        if "=" not in line:
            continue
        key, raw_val = line.split("=", 1)
        key = key.strip()
        if not key:
            continue
        val = raw_val.strip()
        if len(val) >= 2 and val[0] == val[-1] and val[0] in ("'", '"'):
            q, inner = val[0], val[1:-1]
            val = inner.replace("\\n", "\n").replace('\\"', '"').replace("\\\\", "\\") if q == '"' else inner
        elif val.startswith("#"):
            val = ""
        else:
            for idx in range(1, len(val)):
                if val[idx] == "#" and val[idx - 1].isspace():
                    val = val[:idx].rstrip()
                    break
        out[key] = val
    return out


def load_dotenv_cached(env_file: str | Path = ".env") -> dict[str, str]:
    global _DOTENV_CACHE
    p = Path(env_file)
    try:
        st = p.stat()
        rp = str(p.resolve())
    except OSError:
        return {}
    if _DOTENV_CACHE is not None and _DOTENV_CACHE[0] == rp and _DOTENV_CACHE[1] == st.st_mtime_ns and _DOTENV_CACHE[2] == st.st_size:
        return _DOTENV_CACHE[3]
    try:
        parsed = parse_dotenv_text(p.read_text(encoding="utf-8", errors="replace"))
    except OSError:
        return {}
    _DOTENV_CACHE = (rp, st.st_mtime_ns, st.st_size, parsed)
    return parsed


def get_env(key: str, default: str | None = None) -> str | None:
    if (val := os.environ.get(key)) is not None:
        return val
    if (val := load_dotenv_cached().get(key)) is not None:
        return val
    return default


def is_valid_env_id(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool) and val >= 0


class LeanError(Exception):
    pass


class ReplError(Exception):
    pass


class NoAvailableReplError(Exception):
    pass


class QueueTimeoutError(NoAvailableReplError):
    pass


class ServerDrainingError(NoAvailableReplError):
    pass


class LeanExecTimeoutError(TimeoutError):
    pass


class StaleWorkerFrameError(ReplError):
    pass


class Environment(str, Enum):
    dev, prod = "dev", "prod"


class Settings(BaseSettings):
    host: str = "127.0.0.1"
    port: int = 8000
    log_level: str = "INFO"
    api_key: str | None = None
    environment: Environment = Environment.prod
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
        if isinstance(v, bool):
            raise ValueError("max_repl_mem must be an int or '<number>[M|G]'")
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


_STRICT_REPL_KEYS = frozenset({"rid", "env", "cancelled", "dirty", "message", "declarations", "tainted"})
_STRICT_KEY_NEEDLES = (b'"rid"', b'"env"', b'"cancelled"', b'"dirty"', b'"message"', b'"declarations"', b'"tainted"')


def _strict_repl_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out and k in _STRICT_REPL_KEYS:
            raise ValueError(f"Duplicate protocol JSON key: {k!r}")
        out[k] = v
    return out


def loads_bytes_strict_repl(data: bytes | bytearray | memoryview | str) -> Any:
    if isinstance(data, memoryview):
        raw_bytes = data.tobytes()
    elif isinstance(data, str):
        raw_bytes = data.encode("utf-8")
    else:
        raw_bytes = bytes(data)
    if b"\\u" in raw_bytes or any(raw_bytes.count(tok) > 1 for tok in _STRICT_KEY_NEEDLES):
        return json.loads(raw_bytes.decode("utf-8"), object_pairs_hook=_strict_repl_pairs_hook)
    return loads_bytes(raw_bytes)


def splice_json_object_field(raw_bytes: bytes, key: str, value: Any) -> Any:
    trimmed = raw_bytes.strip()
    key_prefix = dumps_bytes(key) + b":"
    if len(trimmed) >= 2 and trimmed[0] == 0x7B and trimmed[-1] == 0x7D and key_prefix not in trimmed:
        inner, field_b = trimmed[1:-1].strip(), key_prefix + dumps_bytes(value)
        return wrap_raw_json_fragment((b"{" + inner + b"," + field_b + b"}") if inner else (b"{" + field_b + b"}"))
    try:
        return {**parsed, key: value} if isinstance(parsed := loads_bytes(raw_bytes), dict) else parsed
    except Exception:
        return {key: value}


def fast_json_response(payload: Any, status_code: int = 200, headers: Mapping[str, str] | None = None) -> Response:
    return Response(content=dumps_bytes(payload), status_code=status_code, media_type="application/json", headers=headers)
