"""JSON serialization wrapper (`orjson` with stdlib `json` fallback and `Fragment` splicing)."""

from __future__ import annotations

import json
from typing import Any, Mapping

from fastapi import Response

try:
    import orjson as _orjson
except ImportError:  # pragma: no cover
    _orjson = None  # type: ignore[assignment]

HAS_ORJSON: bool = _orjson is not None
HAS_ORJSON_FRAGMENT: bool = _orjson is not None and hasattr(_orjson, "Fragment")


def dumps_bytes(obj: Any) -> bytes:
    if _orjson is not None:
        return _orjson.dumps(obj)
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def dumps_newline_frame(obj: Any, double_newline: bool = True) -> bytes:
    raw = dumps_bytes(obj)
    return raw + (b"\n\n" if double_newline else b"\n")


def loads_bytes(data: bytes | bytearray | memoryview | str) -> Any:
    if _orjson is not None:
        if isinstance(data, memoryview):
            data = bytes(data)
        return _orjson.loads(data)
    if isinstance(data, memoryview):
        data = data.tobytes().decode("utf-8")
    elif isinstance(data, (bytes, bytearray)):
        data = data.decode("utf-8")
    return json.loads(data)


def wrap_raw_json_fragment(raw_bytes: bytes) -> Any:
    if HAS_ORJSON_FRAGMENT and _orjson is not None:
        return _orjson.Fragment(raw_bytes)
    return loads_bytes(raw_bytes)


def splice_json_object_field(raw_bytes: bytes, key: str, value: Any) -> Any:
    """Append `"<key>":<value>` into a pre-serialized JSON object without re-parsing it."""
    trimmed = raw_bytes.strip()
    if len(trimmed) >= 2 and trimmed[0] == 0x7B and trimmed[-1] == 0x7D:
        inner = trimmed[1:-1].strip()
        field_bytes = dumps_bytes(key) + b":" + dumps_bytes(value)
        spliced = (
            (b"{" + inner + b"," + field_bytes + b"}")
            if inner
            else (b"{" + field_bytes + b"}")
        )
        return wrap_raw_json_fragment(spliced)
    try:
        parsed = loads_bytes(raw_bytes)
        if isinstance(parsed, dict):
            parsed[key] = value
        return parsed
    except Exception:
        return {key: value}


def fast_json_response(
    payload: Any,
    status_code: int = 200,
    headers: Mapping[str, str] | None = None,
) -> Response:
    return Response(
        content=dumps_bytes(payload),
        status_code=status_code,
        media_type="application/json",
        headers=headers,
    )
