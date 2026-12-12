"""Server configuration, authentication, custom exceptions, logging, and fast JSON serialization."""

from __future__ import annotations

from enum import Enum
import hmac
import json
import logging
import os
from pathlib import Path
import re
import sys
from typing import Any, Mapping

from fastapi import Depends, HTTPException, Request, Response
from fastapi.security import APIKeyHeader
from pydantic import BaseModel, ConfigDict, field_validator, model_validator

try:
    import orjson as _orjson
except ImportError:  # pragma: no cover
    _orjson = None  # type: ignore[assignment]

try:
    from loguru import logger as logger
except ImportError:  # pragma: no cover
    class _StdlibLogger:
        def __init__(self) -> None:
            self._log = logging.getLogger("max-lean-server")
            if not self._log.handlers:
                self._log.addHandler(logging.StreamHandler(sys.stderr))
            self._log.setLevel(logging.INFO)

        def remove(self, *_: Any, **__: Any) -> None: self._log.handlers.clear()

        def add(self, sink: Any = sys.stderr, *, level: str = "INFO", **__: Any) -> int:
            if hasattr(sink, "write"):
                self._log.addHandler(logging.StreamHandler(sink))
            self._log.setLevel(getattr(logging, str(level).upper(), logging.INFO))
            return 0

        def _emit(self, lvl: int, msg: Any, *args: Any, exc_info: bool = False) -> None:
            if self._log.isEnabledFor(lvl):
                self._log.log(lvl, str(msg).format(*args) if args else str(msg), exc_info=exc_info)

        def debug(self, m: Any, *a: Any, **__: Any) -> None: self._emit(logging.DEBUG, m, *a)
        def info(self, m: Any, *a: Any, **__: Any) -> None: self._emit(logging.INFO, m, *a)
        def warning(self, m: Any, *a: Any, **__: Any) -> None: self._emit(logging.WARNING, m, *a)
        def error(self, m: Any, *a: Any, **__: Any) -> None: self._emit(logging.ERROR, m, *a)
        def exception(self, m: Any, *a: Any, **__: Any) -> None: self._emit(logging.ERROR, m, *a, exc_info=True)

    logger = _StdlibLogger()  # type: ignore[assignment]

try:
    from pydantic_settings import BaseSettings as _BaseSettings, SettingsConfigDict as _SettingsConfigDict
    _HAS_PYDANTIC_SETTINGS = True
except ImportError:  # pragma: no cover
    _BaseSettings = BaseModel  # type: ignore[misc,assignment]
    _SettingsConfigDict = lambda **_: ConfigDict(extra="ignore")  # type: ignore[assignment]
    _HAS_PYDANTIC_SETTINGS = False

__version__ = "2.0.0"
BASE_DIR = Path(__file__).resolve().parent.parent
HAS_ORJSON: bool = _orjson is not None
HAS_ORJSON_FRAGMENT: bool = _orjson is not None and hasattr(_orjson, "Fragment")
ENV_OFF_TOKENS = frozenset({"", "0", "off", "false", "no", "none"})
_auth_header = APIKeyHeader(name="Authorization", auto_error=False)
_admin_header = APIKeyHeader(name="X-RL-Admin-Key", auto_error=False)
_DOTENV_CACHE: dict[str, tuple[int, int, dict[str, str]]] = {}


def _parse_dotenv_file(path: Path) -> dict[str, str]:
    try:
        real_key = os.path.realpath(path)
        st = os.stat(real_key)
        if (cached := _DOTENV_CACHE.get(real_key)) is not None and cached[:2] == (st.st_mtime_ns, st.st_size):
            return cached[2]
        raw_txt = Path(real_key).read_text(encoding="utf-8")
    except OSError:
        return {}
    parsed: dict[str, str] = {}
    for raw_ln in raw_txt.splitlines():
        if not (ln := raw_ln.strip()) or ln.startswith("#"):
            continue
        if ln.startswith("export ") and "=" in ln[7:]:
            ln = ln[7:].strip()
        if "=" not in ln:
            continue
        k, v = (p.strip() for p in ln.split("=", 1))
        if not k:
            continue
        v = v[1:-1] if (len(v) >= 2 and v[0] == v[-1] and v[0] in ("'", '"')) else (v.split(" #", 1)[0].rstrip() if " #" in v else v)
        parsed[k] = v
    _DOTENV_CACHE[real_key] = (st.st_mtime_ns, st.st_size, parsed)
    return parsed


def get_env(key: str, default: str | None = None) -> str | None:
    if (val := os.environ.get(key)) is not None:
        return val
    for cand in (Path(".env"), BASE_DIR / ".env"):
        if cand.is_file() and (val := _parse_dotenv_file(cand).get(key)) is not None:
            return val
    return default


def env_str(key: str, default: str = "") -> str: return (get_env(key) or default).strip()
def env_bool(key: str, default: bool = False) -> bool: return default if not (raw := (get_env(key) or "").strip().lower()) else (raw not in ENV_OFF_TOKENS)
def env_int(key: str, default: int) -> int: return int(raw) if (raw := (get_env(key) or "").strip()) else default
def env_float(key: str, default: float) -> float: return float(raw) if (raw := (get_env(key) or "").strip()) else default
def opt_int(val: Any) -> int | None: return val if isinstance(val, int) and not isinstance(val, bool) else None
def is_valid_env_id(val: Any) -> bool: return isinstance(val, int) and not isinstance(val, bool) and val >= 0


class LeanError(Exception): pass
class ReplError(Exception): pass
class NoAvailableReplError(Exception): pass
class StaleWorkerFrameError(ReplError): pass


class Environment(str, Enum):
    dev = "dev"
    prod = "prod"


class Settings(_BaseSettings):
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

    model_config = _SettingsConfigDict(env_file=".env", env_file_encoding="utf-8", env_prefix="LEAN_SERVER_", extra="ignore")

    @model_validator(mode="before")
    @classmethod
    def _load_env_fallback(cls, data: Any) -> Any:
        if _HAS_PYDANTIC_SETTINGS or not isinstance(data, Mapping):
            return data
        merged = dict(data)
        for name in cls.model_fields:
            if name not in merged and (ev := os.environ.get(f"LEAN_SERVER_{name.upper()}")) is not None:
                merged[name] = json.loads(ev) if (name == "init_repls" and ev.strip().startswith("{")) else ev
        return merged

    @field_validator("max_repl_mem", mode="before")
    @classmethod
    def _parse_max_mem(cls, v: int | str) -> int:
        if isinstance(v, int):
            return v * 1024
        if not (m := re.fullmatch(r"(\d+)([MmGg])", str(v))):
            raise ValueError("max_repl_mem must be an int or '<number>[M|G]'")
        return int(m.group(1)) * (1 if m.group(2).lower() == "m" else 1024)

    @field_validator("max_repls", mode="before")
    @classmethod
    def _parse_max_repls(cls, v: int | str) -> int:
        return (os.cpu_count() or 1) if (isinstance(v, str) and not v.strip()) else int(v)


settings = Settings()


def _verify_token(provided: str | None, expected: str, label: str) -> str:
    if not provided:
        raise HTTPException(status_code=401, detail=f"Missing {label}")
    token = provided[7:].strip() if provided.lower().startswith("bearer ") else provided.strip()
    if not token or not hmac.compare_digest(token.encode("utf-8", errors="surrogatepass"), expected.encode("utf-8", errors="surrogatepass")):
        raise HTTPException(status_code=401, detail=f"Invalid {label}")
    return token


async def require_key(request: Request, auth: str | None = Depends(_auth_header)) -> str | None:
    expected = getattr(request.app.state, "api_key", settings.api_key)
    return None if expected is None else _verify_token(auth, str(expected), "API key")


async def require_rl_admin_key(
    request: Request, auth: str | None = Depends(_auth_header), admin_hdr: str | None = Depends(_admin_header)
) -> str | None:
    if admin_expected := getattr(request.app.state, "rl_admin_key", get_env("LEAN_RL_ADMIN_KEY")):
        return _verify_token(admin_hdr or auth, str(admin_expected), "RL admin key")
    return await require_key(request, auth)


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
        inner, field_bytes = trimmed[1:-1].strip(), dumps_bytes(key) + b":" + dumps_bytes(value)
        return wrap_raw_json_fragment((b"{" + inner + b"," + field_bytes + b"}") if inner else (b"{" + field_bytes + b"}"))
    try:
        if isinstance(parsed := loads_bytes(raw_bytes), dict):
            parsed[key] = value
        return parsed
    except Exception:
        return {key: value}


def fast_json_response(payload: Any, status_code: int = 200, headers: Mapping[str, str] | None = None) -> Response:
    return Response(content=dumps_bytes(payload), status_code=status_code, media_type="application/json", headers=headers)
