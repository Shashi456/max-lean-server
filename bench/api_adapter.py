#!/usr/bin/env python3
"""Zero-dependency HTTP/1.1 client adapter and strict response classifier for Kimina Lean Server."""

from __future__ import annotations

import http.client
import json
import os
import socket
import threading
import time
import urllib.parse
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Tuple

OUTCOME_VALID, OUTCOME_SORRY, OUTCOME_INVALID, OUTCOME_TIMEOUT, OUTCOME_SERVER_ERROR = (
    "valid", "sorry", "invalid", "timeout", "server_error",
)


@dataclass
class ProofSnippet:
    snippet_id: str
    code: str
    expected_outcome: str = OUTCOME_VALID
    tier: str = "tier_a_fast"
    template_name: str = ""
    timeout_s: float = 30.0


@dataclass
class VerificationResult:
    snippet_id: str
    expected_outcome: str
    actual_outcome: str
    matched: bool
    http_status: int
    latency_ms: float
    server_time_ms: Optional[float] = None
    error_detail: Optional[str] = None
    has_sorry: bool = False
    error_messages: List[str] = field(default_factory=list)
    raw_item: Optional[Dict[str, Any]] = None


@dataclass
class BatchCallResult:
    results: List[VerificationResult]
    http_status: int
    wall_latency_ms: float
    http_error: Optional[str] = None
    cache_header: Optional[str] = None


@dataclass
class AdapterConfig:
    base_url: str = "http://127.0.0.1:8000"
    api_mode: str = "auto"
    endpoint: str = "auto"
    auth_token: Optional[str] = None
    default_timeout_s: float = 30.0
    http_timeout_buffer_s: float = 15.0
    reuse: Optional[bool] = True
    infotree_type: Optional[str] = None
    send_bypass_header: bool = True
    send_bypass_body_field: bool = False
    bypass_body_field_name: str = "bypass_cache"


class _ThreadLocalConnPool:
    """Thread-local persistent HTTP/1.1 connection pool."""

    def __init__(self, base_url: str) -> None:
        parsed = urllib.parse.urlparse(base_url)
        if parsed.scheme not in ("http", "https"):
            raise ValueError(f"Unsupported URL scheme in {base_url!r}")
        self.scheme, self.host = parsed.scheme, parsed.hostname or "127.0.0.1"
        self.port = parsed.port or (443 if self.scheme == "https" else 80)
        self.base_path = parsed.path.rstrip("/")
        self._local = threading.local()

    def get_conn(self, timeout_s: float) -> http.client.HTTPConnection:
        conn: Optional[http.client.HTTPConnection] = getattr(self._local, "conn", None)
        if conn is not None:
            conn.timeout = timeout_s
            if conn.sock is None:
                return conn
            try:
                conn.sock.settimeout(timeout_s)
                return conn
            except OSError:
                self.reset_conn()
        cls = http.client.HTTPSConnection if self.scheme == "https" else http.client.HTTPConnection
        self._local.conn = cls(self.host, self.port, timeout=timeout_s)
        return self._local.conn

    def reset_conn(self) -> None:
        if (conn := getattr(self._local, "conn", None)) is not None:
            try:
                conn.close()
            except Exception:
                pass
            self._local.conn = None

    def request_json(
        self, method: str, path: str, payload: Optional[Dict[str, Any]], headers: Dict[str, str], timeout_s: float
    ) -> Tuple[int, Dict[str, str], Any, float, Optional[str]]:
        full_path = f"{self.base_path}{path}" if not path.startswith(self.base_path) else path
        body = json.dumps(payload).encode("utf-8") if payload is not None else None
        req_hdrs = {"Connection": "keep-alive", **headers}
        if body is not None:
            req_hdrs.setdefault("Content-Type", "application/json")
            req_hdrs["Content-Length"] = str(len(body))
        t0, last_err = time.perf_counter(), "Unknown HTTP error"
        for attempt in range(2):
            try:
                conn = self.get_conn(timeout_s)
                conn.request(method, full_path, body=body, headers=req_hdrs)
                resp = conn.getresponse()
                raw = resp.read()
                ms = (time.perf_counter() - t0) * 1000.0
                hdrs = {k.lower(): v for k, v in resp.getheaders()}
                if hdrs.get("connection", "").lower() == "close":
                    self.reset_conn()
                if not raw:
                    return resp.status, hdrs, None, ms, None
                try:
                    return resp.status, hdrs, json.loads(raw.decode("utf-8", errors="replace")), ms, None
                except json.JSONDecodeError as exc:
                    return resp.status, hdrs, {"_raw_text": raw[:500].decode("utf-8", errors="replace")}, ms, f"Invalid JSON response: {exc}"
            except (http.client.RemoteDisconnected, http.client.BadStatusLine, ConnectionResetError, BrokenPipeError) as exc:
                self.reset_conn()
                last_err = f"{type(exc).__name__}: {exc}"
                if attempt == 0:
                    continue
            except (socket.timeout, TimeoutError) as exc:
                self.reset_conn()
                return 0, {}, None, (time.perf_counter() - t0) * 1000.0, f"HTTP client timeout after {timeout_s:.1f}s: {exc}"
            except Exception as exc:
                self.reset_conn()
                return 0, {}, None, (time.perf_counter() - t0) * 1000.0, f"{type(exc).__name__}: {exc}"
        return 0, {}, None, (time.perf_counter() - t0) * 1000.0, last_err


_NON_ERROR_SEVERITIES = frozenset({"info", "information", "warning", "trace"})
_SORRY_WARN_SNIPPETS = (
    "declaration uses 'sorry'",
    "declaration uses `sorry`",
    "using '#exit' to interrupt Lean",
    "using 'exit' to interrupt Lean",
)
_SERVER_OUTCOME_KINDS = frozenset({
    "queue_timeout",
    "overloaded",
    "worker_crash",
    "protocol_error",
    "shutting_down",
    "cancelled",
})


def classify_response_item(
    item: Optional[Dict[str, Any]], http_status: int, http_error: Optional[str] = None
) -> Tuple[str, bool, List[str], Optional[float], Optional[str]]:
    """Classify one Kimina v1/v2 item -> (outcome, has_sorry, error_messages, server_time_ms, detail)."""
    if http_error:
        is_to = "timeout" in http_error.lower() or "timed out" in http_error.lower()
        return (OUTCOME_TIMEOUT if is_to else OUTCOME_SERVER_ERROR), False, [], None, http_error
    if http_status in (408, 504):
        return OUTCOME_TIMEOUT, False, [], None, f"HTTP {http_status}"
    if not (200 <= http_status < 300):
        return OUTCOME_SERVER_ERROR, False, [], None, f"HTTP {http_status}"
    if not isinstance(item, dict):
        return OUTCOME_SERVER_ERROR, False, [], None, f"Missing or non-dict result item: {item!r}"

    srv_ms = next((float(item[k]) * 1000.0 for k in ("time", "elapsed_s", "duration_s") if isinstance(item.get(k), (int, float)) and not isinstance(item.get(k), bool)), None)
    if srv_ms is None and isinstance(item.get("time_ms"), (int, float)) and not isinstance(item.get("time_ms"), bool):
        srv_ms = float(item["time_ms"])

    raw_kind = item.get("outcome_kind")
    outcome_kind = str(raw_kind).strip().lower() if isinstance(raw_kind, str) and raw_kind.strip() else None

    if item.get("cancelled") is True or outcome_kind == "cancelled":
        err_detail = str(item.get("error") or "Verification cancelled")
        return OUTCOME_SERVER_ERROR, False, [err_detail], srv_ms, err_detail

    if outcome_kind in _SERVER_OUTCOME_KINDS:
        err_detail = str(item.get("error") or f"Server outcome: {outcome_kind}")
        return OUTCOME_SERVER_ERROR, False, [err_detail], srv_ms, err_detail

    if outcome_kind == "lean_timeout":
        err_detail = str(item.get("error") or "Lean execution timed out")
        return OUTCOME_TIMEOUT, False, [err_detail], srv_ms, err_detail

    if (top_err := item.get("error")) is not None and str(top_err).strip():
        err_s, low = str(top_err), str(top_err).lower()
        if any(t in low for t in ("waiting for", "queue", "draining", "saturated", "overloaded", "shutting down")):
            return OUTCOME_SERVER_ERROR, False, [err_s], srv_ms, err_s
        if any(t in low for t in ("timeout", "timed out", "time out", "deadline")):
            return OUTCOME_TIMEOUT, False, [err_s], srv_ms, err_s
        return OUTCOME_SERVER_ERROR, False, [err_s], srv_ms, err_s

    resp_obj = item.get("response")
    if resp_obj is None and any(k in item for k in ("messages", "sorries", "env")):
        resp_obj = item
    if resp_obj is None:
        return OUTCOME_SERVER_ERROR, False, [], srv_ms, "Null response object with no error"
    if not isinstance(resp_obj, dict):
        return OUTCOME_SERVER_ERROR, False, [], srv_ms, f"Non-dict response payload: {type(resp_obj).__name__}"
    if srv_ms is None and isinstance(resp_obj.get("time"), (int, float)) and not isinstance(resp_obj.get("time"), bool):
        srv_ms = float(resp_obj["time"]) * 1000.0
    if not resp_obj:
        return OUTCOME_SERVER_ERROR, False, [], srv_ms, "Empty response dict `{}` missing REPL witness"
    if resp_obj.get("dirty") is True or resp_obj.get("cancelled") is True:
        return OUTCOME_SERVER_ERROR, False, ["dirty or cancelled REPL frame"], srv_ms, "dirty or cancelled REPL frame"

    if "message" in resp_obj:
        raw_msg = resp_obj.get("message")
        msg = str(raw_msg) if isinstance(raw_msg, str) and raw_msg.strip() else f"Malformed scalar message: {raw_msg!r}"
        return OUTCOME_SERVER_ERROR, False, [msg], srv_ms, msg

    has_env = "env" in resp_obj and isinstance(resp_obj["env"], int) and not isinstance(resp_obj["env"], bool) and resp_obj["env"] >= 0
    if not has_env:
        return OUTCOME_SERVER_ERROR, False, [], srv_ms, f"Invalid or missing non-negative integer 'env': {resp_obj.get('env')!r}"

    error_msgs: List[str] = []
    has_sorry = bool(resp_obj.get("sorries"))
    raw_msgs = resp_obj.get("messages")
    if raw_msgs is not None and not isinstance(raw_msgs, list):
        return OUTCOME_SERVER_ERROR, False, [], srv_ms, f"Malformed 'messages' field: {type(raw_msgs).__name__}"
    for m in raw_msgs or ():
        if not isinstance(m, dict):
            return OUTCOME_SERVER_ERROR, False, [], srv_ms, f"Malformed message entry: {m!r}"
        sev, data = str(m.get("severity", "")).strip().lower(), str(m.get("data", ""))
        if sev == "error":
            error_msgs.append(data)
        elif sev not in _NON_ERROR_SEVERITIES:
            return OUTCOME_SERVER_ERROR, False, [data], srv_ms, f"Unknown message severity: {sev!r}"
        elif sev == "warning" and ("sorry" in data.lower() or any(w in data for w in _SORRY_WARN_SNIPPETS)):
            has_sorry = True
    if error_msgs or outcome_kind in ("lean_error", "heartbeat_limit"):
        detail = error_msgs[0] if error_msgs else str(outcome_kind)
        return OUTCOME_INVALID, has_sorry, error_msgs or [detail], srv_ms, detail
    if item.get("success") is False or resp_obj.get("success") is False:
        return OUTCOME_INVALID, has_sorry, ["success=false"], srv_ms, "success=false"
    if has_sorry or outcome_kind == "sorry":
        return OUTCOME_SORRY, True, [], srv_ms, "declaration uses 'sorry'"
    return OUTCOME_VALID, False, [], srv_ms, None


class KiminaClient:
    """Thread-safe Kimina Lean Server benchmark client with schema auto-detection."""

    def __init__(self, config: AdapterConfig) -> None:
        self.config = config
        self.pool = _ThreadLocalConnPool(config.base_url)
        self.api_mode, self.endpoint = config.api_mode, config.endpoint
        self.supports_bypass_body_field = config.send_bypass_body_field

    def _headers(self, bypass_cache: bool) -> Dict[str, str]:
        hdrs = {"Accept": "application/json"}
        if token := (self.config.auth_token or os.environ.get("KIMINA_API_KEY")):
            hdrs["Authorization"] = f"Bearer {token}"
        if bypass_cache and self.config.send_bypass_header:
            hdrs["X-Bypass-Cache"] = "1"
            hdrs["Cache-Control"] = "no-cache"
        return hdrs

    def check_health(self, timeout_s: float = 5.0) -> Tuple[bool, int, Any, float, Optional[str]]:
        for path in ("/health", "/api/health", "/"):
            st, _, data, ms, err = self.pool.request_json("GET", path, None, self._headers(False), timeout_s)
            if err is None and 200 <= st < 300:
                return True, st, data, ms, None
        return False, 0, None, 0.0, "All health endpoints (/health, /api/health, /) failed"

    def detect_schema(self, timeout_s: float = 10.0) -> Dict[str, Any]:
        if self.api_mode != "auto" and self.endpoint != "auto":
            return {"api_mode": self.api_mode, "endpoint": self.endpoint, "detected_from": "explicit_config", "supports_bypass_body_field": self.supports_bypass_body_field}
        st, _, spec, _, err = self.pool.request_json("GET", "/openapi.json", None, self._headers(False), timeout_s)
        if err is None and st == 200 and isinstance(spec, dict) and "paths" in spec:
            paths, schemas = spec.get("paths", {}), (spec.get("components") or {}).get("schemas") or {}
            chosen = self.endpoint if self.endpoint != "auto" else next((ep for ep in ("/api/check", "/verify", "/one_pass_verify_batch") if ep in paths and "post" in paths[ep]), None)
            if chosen:
                self.endpoint = chosen
                raw = paths[chosen].get("post", {}).get("requestBody", {}).get("content", {}).get("application/json", {}).get("schema", {})
                if "$ref" in raw:
                    raw = schemas.get(raw["$ref"].rsplit("/", 1)[-1], {})
                props = raw.get("properties", {}) if isinstance(raw, dict) else {}
                if self.api_mode == "auto":
                    self.api_mode = "kimina_v2" if ("snippets" in props or ("codes" not in props and chosen == "/api/check")) else "kimina_v1"
                self.supports_bypass_body_field = self.supports_bypass_body_field or (self.config.bypass_body_field_name in props)
                return {"api_mode": self.api_mode, "endpoint": self.endpoint, "detected_from": "openapi.json", "request_properties": sorted(props), "supports_bypass_body_field": self.supports_bypass_body_field}

        probe = ProofSnippet("probe_0", "example : True := trivial", OUTCOME_VALID, "probe", "probe", timeout_s)
        for ep, mode in (("/api/check", "kimina_v2"), ("/verify", "kimina_v2"), ("/verify", "kimina_v1")):
            if (self.endpoint != "auto" and ep != self.endpoint) or (self.api_mode != "auto" and mode != self.api_mode):
                continue
            st, _, data, _, req_err = self.pool.request_json("POST", ep, self._build_payload([probe], mode, timeout_s, True), self._headers(True), timeout_s + 5.0)
            if req_err is None and 200 <= st < 300 and isinstance(data, dict) and "results" in data:
                self.endpoint, self.api_mode = ep, mode
                return {"api_mode": mode, "endpoint": ep, "detected_from": "live_probe", "supports_bypass_body_field": self.supports_bypass_body_field}
        self.endpoint = "/api/check" if self.endpoint == "auto" else self.endpoint
        self.api_mode = "kimina_v2" if self.api_mode == "auto" else self.api_mode
        return {"api_mode": self.api_mode, "endpoint": self.endpoint, "detected_from": "default_fallback", "supports_bypass_body_field": self.supports_bypass_body_field}

    def _build_payload(self, snippets: Sequence[ProofSnippet], mode: str, timeout_s: float, bypass_cache: bool) -> Dict[str, Any]:
        t_int = int(max(1, round(timeout_s)))
        if mode == "kimina_v1":
            payload: Dict[str, Any] = {"codes": [{"custom_id": s.snippet_id, "proof": s.code} for s in snippets], "timeout": t_int}
            if self.config.infotree_type is not None:
                payload["infotree_type"] = self.config.infotree_type
            if self.config.reuse is False:
                payload["disable_cache"] = True
        else:
            payload = {"snippets": [{"id": s.snippet_id, "code": s.code} for s in snippets], "timeout": t_int, "debug": False}
            if self.config.reuse is not None:
                payload["reuse"] = self.config.reuse
            if self.config.infotree_type is not None:
                payload["infotree"] = self.config.infotree_type
        if bypass_cache and self.supports_bypass_body_field:
            payload[self.config.bypass_body_field_name] = True
        return payload

    def verify_batch(self, snippets: Sequence[ProofSnippet], timeout_s: Optional[float] = None, bypass_cache: bool = True) -> BatchCallResult:
        if not snippets:
            return BatchCallResult([], 200, 0.0)
        eff_to = timeout_s if timeout_s is not None else max(s.timeout_s for s in snippets)
        mode = self.api_mode if self.api_mode != "auto" else "kimina_v2"
        ep = self.endpoint if self.endpoint != "auto" else "/api/check"
        st, hdrs, data, ms, err = self.pool.request_json("POST", ep, self._build_payload(snippets, mode, eff_to, bypass_cache), self._headers(bypass_cache), eff_to + self.config.http_timeout_buffer_s)
        cache_hdr = hdrs.get("x-cache-status") or hdrs.get("x-cache") or hdrs.get("x-kimina-cache")

        def _err_batch(outcome: str, detail: str, msgs: List[str]) -> BatchCallResult:
            return BatchCallResult([VerificationResult(s.snippet_id, s.expected_outcome, outcome, outcome == s.expected_outcome, st, ms, error_detail=detail, error_messages=msgs) for s in snippets], st, ms, detail, cache_hdr)

        if err is not None or not (200 <= st < 300) or not isinstance(data, dict):
            outcome, _, msgs, _, detail = classify_response_item(None, st, err)
            return _err_batch(outcome, detail or err or f"HTTP {st}", msgs)

        raw_results = data.get("results")
        if not isinstance(raw_results, list):
            if len(snippets) == 1 and any(k in data for k in ("response", "messages", "success", "error")):
                raw_results = [data]
            else:
                return _err_batch(OUTCOME_SERVER_ERROR, f"Unexpected response shape (missing 'results'): keys={list(data)}", [])

        by_id = {str(it.get("id") or it.get("custom_id")): it for it in raw_results if isinstance(it, dict) and (it.get("id") or it.get("custom_id")) is not None}
        parsed = []
        for idx, s in enumerate(snippets):
            item = by_id.get(s.snippet_id) or (raw_results[idx] if idx < len(raw_results) and isinstance(raw_results[idx], dict) else None)
            outcome, has_sorry, msgs, srv_ms, detail = classify_response_item(item, st, None)
            parsed.append(VerificationResult(s.snippet_id, s.expected_outcome, outcome, outcome == s.expected_outcome, st, ms, srv_ms, detail, has_sorry, msgs, item))
        return BatchCallResult(parsed, st, ms, None, cache_hdr)

    def verify_one(self, snippet: ProofSnippet, timeout_s: Optional[float] = None, bypass_cache: bool = True) -> VerificationResult:
        return self.verify_batch([snippet], timeout_s=timeout_s, bypass_cache=bypass_cache).results[0]
