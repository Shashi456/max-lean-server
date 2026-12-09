#!/usr/bin/env python3
"""
HTTP client adapter and strict response classifier for Kimina Lean Server.

Supports multiple Kimina API dialects (auto-detected or explicitly configured):
  - kimina_v2: POST /api/check (or /verify) with {"snippets": [{"id": ..., "code": ...}], "timeout": ..., "reuse": ...}
  - kimina_v1: POST /verify with {"codes": [{"custom_id": ..., "proof": ...}], "infotree_type": ...}

Design goals:
  1. Zero third-party dependencies required on the Linux VM (uses Python stdlib
     http.client with thread-local persistent HTTP/1.1 keep-alive connections).
  2. Strict, conservative classification of verification responses so a broken
     or fast-failing server can NEVER be miscounted as high throughput.
  3. Explicit cache-bypass signaling (HTTP header `X-Bypass-Cache: 1` and optional
     body flag when supported) so uncached vs cached benchmarks stay cleanly separated.
"""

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


OUTCOME_VALID = "valid"
OUTCOME_SORRY = "sorry"
OUTCOME_INVALID = "invalid"
OUTCOME_TIMEOUT = "timeout"
OUTCOME_SERVER_ERROR = "server_error"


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
    api_mode: str = "auto"  # auto | kimina_v2 | kimina_v1
    endpoint: str = "auto"  # auto | /api/check | /verify
    auth_token: Optional[str] = None
    default_timeout_s: float = 30.0
    http_timeout_buffer_s: float = 15.0
    reuse: Optional[bool] = True
    infotree_type: Optional[str] = None
    send_bypass_header: bool = True
    send_bypass_body_field: bool = False  # enabled only if server schema accepts it
    bypass_body_field_name: str = "bypass_cache"


class _ThreadLocalConnPool:
    """Thread-local persistent HTTP/1.1 connection pool using stdlib http.client."""

    def __init__(self, base_url: str) -> None:
        parsed = urllib.parse.urlparse(base_url)
        if parsed.scheme not in ("http", "https"):
            raise ValueError(f"Unsupported URL scheme in {base_url!r}")
        self.scheme = parsed.scheme
        self.host = parsed.hostname or "127.0.0.1"
        self.port = parsed.port or (443 if self.scheme == "https" else 80)
        self.base_path = parsed.path.rstrip("/")
        self._local = threading.local()

    def _new_conn(self, timeout_s: float) -> http.client.HTTPConnection:
        if self.scheme == "https":
            return http.client.HTTPSConnection(self.host, self.port, timeout=timeout_s)
        return http.client.HTTPConnection(self.host, self.port, timeout=timeout_s)

    def get_conn(self, timeout_s: float) -> http.client.HTTPConnection:
        conn: Optional[http.client.HTTPConnection] = getattr(self._local, "conn", None)
        if conn is None:
            conn = self._new_conn(timeout_s)
            self._local.conn = conn
        else:
            conn.timeout = timeout_s
            if conn.sock is not None:
                try:
                    conn.sock.settimeout(timeout_s)
                except OSError:
                    self.reset_conn()
                    conn = self._new_conn(timeout_s)
                    self._local.conn = conn
        return conn

    def reset_conn(self) -> None:
        conn: Optional[http.client.HTTPConnection] = getattr(self._local, "conn", None)
        if conn is not None:
            try:
                conn.close()
            except Exception:
                pass
            self._local.conn = None

    def request_json(
        self,
        method: str,
        path: str,
        payload: Optional[Dict[str, Any]],
        headers: Dict[str, str],
        timeout_s: float,
    ) -> Tuple[int, Dict[str, str], Any, float, Optional[str]]:
        """Execute an HTTP JSON request with one automatic keep-alive reconnect retry."""
        full_path = f"{self.base_path}{path}" if not path.startswith(self.base_path) else path
        body_bytes = json.dumps(payload).encode("utf-8") if payload is not None else None
        req_headers = {"Connection": "keep-alive", **headers}
        if body_bytes is not None:
            req_headers.setdefault("Content-Type", "application/json")
            req_headers["Content-Length"] = str(len(body_bytes))

        t0 = time.perf_counter()
        last_err: Optional[str] = None
        for attempt in range(2):
            conn = self.get_conn(timeout_s)
            try:
                conn.request(method, full_path, body=body_bytes, headers=req_headers)
                resp = conn.getresponse()
                raw = resp.read()
                elapsed_ms = (time.perf_counter() - t0) * 1000.0
                resp_headers = {k.lower(): v for k, v in resp.getheaders()}
                if resp_headers.get("connection", "").lower() == "close":
                    self.reset_conn()
                if not raw:
                    return resp.status, resp_headers, None, elapsed_ms, None
                try:
                    data = json.loads(raw.decode("utf-8", errors="replace"))
                except json.JSONDecodeError as exc:
                    return (
                        resp.status,
                        resp_headers,
                        {"_raw_text": raw[:500].decode("utf-8", errors="replace")},
                        elapsed_ms,
                        f"Invalid JSON response: {exc}",
                    )
                return resp.status, resp_headers, data, elapsed_ms, None
            except (
                http.client.RemoteDisconnected,
                http.client.BadStatusLine,
                ConnectionResetError,
                BrokenPipeError,
            ) as exc:
                self.reset_conn()
                last_err = f"{type(exc).__name__}: {exc}"
                if attempt == 0:
                    continue
            except (socket.timeout, TimeoutError) as exc:
                self.reset_conn()
                elapsed_ms = (time.perf_counter() - t0) * 1000.0
                return 0, {}, None, elapsed_ms, f"HTTP client timeout after {timeout_s:.1f}s: {exc}"
            except Exception as exc:
                self.reset_conn()
                elapsed_ms = (time.perf_counter() - t0) * 1000.0
                return 0, {}, None, elapsed_ms, f"{type(exc).__name__}: {exc}"

        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return 0, {}, None, elapsed_ms, last_err or "Unknown HTTP error"


def classify_response_item(
    item: Optional[Dict[str, Any]],
    http_status: int,
    http_error: Optional[str] = None,
) -> Tuple[str, bool, List[str], Optional[float], Optional[str]]:
    """
    Classify a single verification result item from Kimina Lean Server.

    Returns:
      (outcome, has_sorry, error_messages, server_time_ms, error_detail)

    Handles both Kimina v2 (`{"id", "response": {"messages", "sorries", ...}, "error", "time"}`)
    and Kimina v1 (`{"custom_id", "response": ...}` or flat `{"custom_id", "messages", "success", "error"}`).
    """
    if http_error:
        lower_err = http_error.lower()
        if "timeout" in lower_err or "timed out" in lower_err:
            return OUTCOME_TIMEOUT, False, [], None, http_error
        return OUTCOME_SERVER_ERROR, False, [], None, http_error

    if http_status == 504 or http_status == 408:
        return OUTCOME_TIMEOUT, False, [], None, f"HTTP {http_status}"
    if http_status < 200 or http_status >= 300:
        return OUTCOME_SERVER_ERROR, False, [], None, f"HTTP {http_status}"

    if not isinstance(item, dict):
        return OUTCOME_SERVER_ERROR, False, [], None, f"Missing or non-dict result item: {item!r}"

    # Extract server-side timing if present
    server_time_ms: Optional[float] = None
    for time_key in ("time", "elapsed_s", "duration_s"):
        val = item.get(time_key)
        if isinstance(val, (int, float)):
            server_time_ms = float(val) * 1000.0
            break
    if server_time_ms is None and isinstance(item.get("time_ms"), (int, float)):
        server_time_ms = float(item["time_ms"])

    # Check top-level error string (Kimina puts timeout / REPL crash strings in `error`)
    top_error = item.get("error")
    if top_error is not None and str(top_error).strip() != "":
        err_str = str(top_error)
        err_low = err_str.lower()
        if any(tok in err_low for tok in ("timeout", "timed out", "time out", "deadline", "sigkill", "killed")):
            return OUTCOME_TIMEOUT, False, [err_str], server_time_ms, err_str
        # Some Kimina versions put REPL process errors here
        if any(tok in err_low for tok in ("repl", "broken pipe", "eof", "connection", "500", "internal", "oom", "memory")):
            return OUTCOME_SERVER_ERROR, False, [err_str], server_time_ms, err_str
        # Otherwise check if it's a Lean command error
        return OUTCOME_INVALID, False, [err_str], server_time_ms, err_str

    # Kimina nests Lean REPL output under `response` (dict), or may expose flat fields
    resp_obj = item.get("response")
    if resp_obj is None and any(k in item for k in ("messages", "sorries", "env", "success")):
        resp_obj = item

    if resp_obj is None:
        # Null response with no error string is suspicious / server error unless explicitly valid
        if item.get("status") in ("valid", "ok", "success") or item.get("success") is True:
            return OUTCOME_VALID, False, [], server_time_ms, None
        return OUTCOME_SERVER_ERROR, False, [], server_time_ms, "Null response object with no error"

    if not isinstance(resp_obj, dict):
        return OUTCOME_SERVER_ERROR, False, [], server_time_ms, f"Non-dict response payload: {type(resp_obj).__name__}"

    # Kimina v1 (/verify) nests `time` inside `response` rather than at top-level
    if server_time_ms is None and isinstance(resp_obj.get("time"), (int, float)):
        server_time_ms = float(resp_obj["time"]) * 1000.0

    # REPL-level error field inside response (e.g., Lean REPL `{"message": "..."}` on parse/protocol failure)
    if "message" in resp_obj and isinstance(resp_obj["message"], str) and "messages" not in resp_obj:
        msg = resp_obj["message"]
        msg_low = msg.lower()
        if "timeout" in msg_low or "timed out" in msg_low:
            return OUTCOME_TIMEOUT, False, [msg], server_time_ms, msg
        return OUTCOME_INVALID, False, [msg], server_time_ms, msg

    # Guard against empty/unwitnessed response dicts (e.g. `response: {}` with neither
    # `messages` nor an integer `env` witness from Lean REPL) being falsely counted VALID.
    if not resp_obj:
        if item.get("success") is True:
            return OUTCOME_VALID, False, [], server_time_ms, None
        return OUTCOME_SERVER_ERROR, False, [], server_time_ms, "Empty response dict `{}` missing REPL witness"

    has_messages_key = "messages" in resp_obj and isinstance(resp_obj.get("messages"), list)
    has_env_witness = "env" in resp_obj and isinstance(resp_obj["env"], int) and not isinstance(resp_obj["env"], bool)
    has_sorries_key = "sorries" in resp_obj and isinstance(resp_obj.get("sorries"), list)
    if not has_messages_key and not has_env_witness and not has_sorries_key:
        if item.get("success") is True or resp_obj.get("success") is True:
            return OUTCOME_VALID, False, [], server_time_ms, None
        return (
            OUTCOME_SERVER_ERROR,
            False,
            [],
            server_time_ms,
            "Unwitnessed response payload (missing both integer 'env' and 'messages')",
        )

    messages = resp_obj.get("messages") or []
    sorries = resp_obj.get("sorries") or []

    error_msgs: List[str] = []
    has_sorry = bool(sorries)

    if isinstance(messages, list):
        for m in messages:
            if not isinstance(m, dict):
                continue
            sev = str(m.get("severity", "")).lower()
            data = str(m.get("data", ""))
            if sev == "error":
                error_msgs.append(data)
            elif sev == "warning" and "sorry" in data.lower():
                has_sorry = True

    if error_msgs:
        combined = " | ".join(error_msgs).lower()
        if "maximum recursion depth" in combined or "deterministic timeout" in combined or "heartbeat" in combined:
            # Deterministic Lean heartbeat timeout still counts as invalid unless it's a wall-clock timeout,
            # EXCEPT if a controlled timeout proof tripped deterministic timeout; preserve exact detail.
            pass
        return OUTCOME_INVALID, has_sorry, error_msgs, server_time_ms, error_msgs[0]

    # Explicit failure boolean if provided by v1 or custom wrappers
    if item.get("success") is False or resp_obj.get("success") is False:
        return OUTCOME_INVALID, has_sorry, ["success=false"], server_time_ms, "success=false"

    if has_sorry:
        return OUTCOME_SORRY, True, [], server_time_ms, "declaration uses 'sorry'"

    return OUTCOME_VALID, False, [], server_time_ms, None


class KiminaClient:
    """Thread-safe Kimina Lean Server benchmark client with schema auto-detection."""

    def __init__(self, config: AdapterConfig) -> None:
        self.config = config
        self.pool = _ThreadLocalConnPool(config.base_url)
        self.api_mode = config.api_mode
        self.endpoint = config.endpoint
        self.supports_bypass_body_field = config.send_bypass_body_field
        self.detected_openapi: Optional[Dict[str, Any]] = None

    def _headers(self, bypass_cache: bool) -> Dict[str, str]:
        hdrs: Dict[str, str] = {"Accept": "application/json"}
        token = self.config.auth_token or os.environ.get("KIMINA_API_KEY")
        if token:
            hdrs["Authorization"] = f"Bearer {token}"
        if bypass_cache and self.config.send_bypass_header:
            hdrs["X-Bypass-Cache"] = "1"
            hdrs["Cache-Control"] = "no-cache"
        return hdrs

    def check_health(self, timeout_s: float = 5.0) -> Tuple[bool, int, Any, float, Optional[str]]:
        """Probe server health endpoints (/health, /api/health, /)."""
        for path in ("/health", "/api/health", "/"):
            status, _, data, ms, err = self.pool.request_json(
                "GET", path, None, self._headers(bypass_cache=False), timeout_s
            )
            if err is None and 200 <= status < 300:
                return True, status, data, ms, None
        return False, 0, None, 0.0, "All health endpoints (/health, /api/health, /) failed"

    def detect_schema(self, timeout_s: float = 10.0) -> Dict[str, Any]:
        """
        Inspect /openapi.json (if available) to auto-detect endpoint and request schema.
        Falls back to probing /api/check and /verify if /openapi.json is disabled.
        """
        if self.api_mode != "auto" and self.endpoint != "auto":
            return {
                "api_mode": self.api_mode,
                "endpoint": self.endpoint,
                "detected_from": "explicit_config",
                "supports_bypass_body_field": self.supports_bypass_body_field,
            }

        status, _, spec, _, err = self.pool.request_json(
            "GET", "/openapi.json", None, self._headers(bypass_cache=False), timeout_s
        )
        if err is None and status == 200 and isinstance(spec, dict) and "paths" in spec:
            self.detected_openapi = spec
            paths = spec.get("paths", {})
            schemas = (spec.get("components") or {}).get("schemas") or {}

            # Inspect schema property names to distinguish v2 (snippets) vs v1 (codes)
            preferred_endpoints = ["/api/check", "/verify", "/one_pass_verify_batch"]
            chosen_ep: Optional[str] = None
            if self.endpoint != "auto":
                chosen_ep = self.endpoint
            else:
                for ep in preferred_endpoints:
                    if ep in paths and "post" in paths[ep]:
                        chosen_ep = ep
                        break

            if chosen_ep:
                self.endpoint = chosen_ep
                post_op = paths[chosen_ep].get("post", {})
                body_schema = (
                    post_op.get("requestBody", {})
                    .get("content", {})
                    .get("application/json", {})
                    .get("schema", {})
                )
                props = self._resolve_schema_props(body_schema, schemas)
                if self.api_mode == "auto":
                    if "snippets" in props:
                        self.api_mode = "kimina_v2"
                    elif "codes" in props:
                        self.api_mode = "kimina_v1"
                    else:
                        self.api_mode = "kimina_v2" if chosen_ep == "/api/check" else "kimina_v1"
                if self.config.bypass_body_field_name in props:
                    self.supports_bypass_body_field = True
                return {
                    "api_mode": self.api_mode,
                    "endpoint": self.endpoint,
                    "detected_from": "openapi.json",
                    "request_properties": sorted(props.keys()),
                    "supports_bypass_body_field": self.supports_bypass_body_field,
                }

        # Fallback: probe /api/check then /verify with a trivial command
        probe_code = "example : True := trivial"
        for ep, mode in (("/api/check", "kimina_v2"), ("/verify", "kimina_v2"), ("/verify", "kimina_v1")):
            if self.endpoint != "auto" and ep != self.endpoint:
                continue
            if self.api_mode != "auto" and mode != self.api_mode:
                continue
            payload = self._build_payload(
                [ProofSnippet("probe_0", probe_code, OUTCOME_VALID, "probe", "probe", timeout_s)],
                mode=mode,
                timeout_s=timeout_s,
                bypass_cache=True,
            )
            st, _, data, _, req_err = self.pool.request_json(
                "POST", ep, payload, self._headers(bypass_cache=True), timeout_s + 5.0
            )
            if req_err is None and 200 <= st < 300 and isinstance(data, dict) and "results" in data:
                self.endpoint = ep
                self.api_mode = mode
                return {
                    "api_mode": self.api_mode,
                    "endpoint": self.endpoint,
                    "detected_from": "live_probe",
                    "supports_bypass_body_field": self.supports_bypass_body_field,
                }

        # Default fallback if server isn't up yet
        if self.endpoint == "auto":
            self.endpoint = "/api/check"
        if self.api_mode == "auto":
            self.api_mode = "kimina_v2"
        return {
            "api_mode": self.api_mode,
            "endpoint": self.endpoint,
            "detected_from": "default_fallback",
            "supports_bypass_body_field": self.supports_bypass_body_field,
        }

    @staticmethod
    def _resolve_schema_props(schema: Dict[str, Any], components: Dict[str, Any]) -> Dict[str, Any]:
        if "$ref" in schema:
            ref_name = schema["$ref"].rsplit("/", 1)[-1]
            schema = components.get(ref_name, {})
        return schema.get("properties", {}) if isinstance(schema, dict) else {}

    def _build_payload(
        self,
        snippets: Sequence[ProofSnippet],
        mode: str,
        timeout_s: float,
        bypass_cache: bool,
    ) -> Dict[str, Any]:
        if mode == "kimina_v1":
            payload: Dict[str, Any] = {
                "codes": [{"custom_id": s.snippet_id, "proof": s.code} for s in snippets],
                "timeout": int(max(1, round(timeout_s))),
            }
            if self.config.infotree_type is not None:
                payload["infotree_type"] = self.config.infotree_type
            # Note: on Kimina /verify, `disable_cache: true` disables REPL reuse (`reuse=False`).
            # Only set it when the user explicitly passed `--no-reuse`.
            if self.config.reuse is False:
                payload["disable_cache"] = True
        else:
            payload = {
                "snippets": [{"id": s.snippet_id, "code": s.code} for s in snippets],
                "timeout": int(max(1, round(timeout_s))),
                "debug": False,
            }
            if self.config.reuse is not None:
                payload["reuse"] = self.config.reuse
            if self.config.infotree_type is not None:
                payload["infotree"] = self.config.infotree_type

        if bypass_cache and self.supports_bypass_body_field:
            payload[self.config.bypass_body_field_name] = True
        return payload

    def verify_batch(
        self,
        snippets: Sequence[ProofSnippet],
        timeout_s: Optional[float] = None,
        bypass_cache: bool = True,
    ) -> BatchCallResult:
        """Send a batch of one or more ProofSnippets and classify every item."""
        if not snippets:
            return BatchCallResult(results=[], http_status=200, wall_latency_ms=0.0)

        eff_timeout = timeout_s if timeout_s is not None else max(s.timeout_s for s in snippets)
        mode = self.api_mode if self.api_mode != "auto" else "kimina_v2"
        endpoint = self.endpoint if self.endpoint != "auto" else "/api/check"
        payload = self._build_payload(snippets, mode=mode, timeout_s=eff_timeout, bypass_cache=bypass_cache)
        http_timeout = eff_timeout + self.config.http_timeout_buffer_s

        status, resp_headers, data, wall_ms, err = self.pool.request_json(
            "POST", endpoint, payload, self._headers(bypass_cache=bypass_cache), http_timeout
        )
        cache_hdr = (
            resp_headers.get("x-cache-status")
            or resp_headers.get("x-cache")
            or resp_headers.get("x-kimina-cache")
        )

        if err is not None or status < 200 or status >= 300 or not isinstance(data, dict):
            # Classify every snippet in the batch with the transport/HTTP error
            outcome, _, err_msgs, _, detail = classify_response_item(None, status, err)
            res_list = [
                VerificationResult(
                    snippet_id=s.snippet_id,
                    expected_outcome=s.expected_outcome,
                    actual_outcome=outcome,
                    matched=(outcome == s.expected_outcome),
                    http_status=status,
                    latency_ms=wall_ms,
                    error_detail=detail or err or f"HTTP {status}",
                    error_messages=err_msgs,
                )
                for s in snippets
            ]
            return BatchCallResult(
                results=res_list,
                http_status=status,
                wall_latency_ms=wall_ms,
                http_error=err or f"HTTP {status}",
                cache_header=cache_hdr,
            )

        raw_results = data.get("results")
        if not isinstance(raw_results, list):
            # Some custom endpoints might return a single result object
            if len(snippets) == 1 and isinstance(data, dict) and any(
                k in data for k in ("response", "messages", "success", "error")
            ):
                raw_results = [data]
            else:
                err_msg = f"Unexpected response shape (missing 'results' list): keys={list(data.keys())}"
                res_list = [
                    VerificationResult(
                        snippet_id=s.snippet_id,
                        expected_outcome=s.expected_outcome,
                        actual_outcome=OUTCOME_SERVER_ERROR,
                        matched=False,
                        http_status=status,
                        latency_ms=wall_ms,
                        error_detail=err_msg,
                    )
                    for s in snippets
                ]
                return BatchCallResult(
                    results=res_list,
                    http_status=status,
                    wall_latency_ms=wall_ms,
                    http_error=err_msg,
                    cache_header=cache_hdr,
                )

        # Map returned items by id / custom_id (falling back to positional match)
        by_id: Dict[str, Dict[str, Any]] = {}
        for item in raw_results:
            if isinstance(item, dict):
                item_id = item.get("id") or item.get("custom_id")
                if item_id is not None:
                    by_id[str(item_id)] = item

        parsed: List[VerificationResult] = []
        for idx, s in enumerate(snippets):
            item = by_id.get(s.snippet_id)
            if item is None and idx < len(raw_results) and isinstance(raw_results[idx], dict):
                item = raw_results[idx]
            outcome, has_sorry, err_msgs, srv_ms, detail = classify_response_item(item, status, None)
            parsed.append(
                VerificationResult(
                    snippet_id=s.snippet_id,
                    expected_outcome=s.expected_outcome,
                    actual_outcome=outcome,
                    matched=(outcome == s.expected_outcome),
                    http_status=status,
                    latency_ms=wall_ms,
                    server_time_ms=srv_ms,
                    error_detail=detail,
                    has_sorry=has_sorry,
                    error_messages=err_msgs,
                    raw_item=item,
                )
            )

        return BatchCallResult(
            results=parsed,
            http_status=status,
            wall_latency_ms=wall_ms,
            http_error=None,
            cache_header=cache_hdr,
        )

    def verify_one(
        self,
        snippet: ProofSnippet,
        timeout_s: Optional[float] = None,
        bypass_cache: bool = True,
    ) -> VerificationResult:
        batch = self.verify_batch([snippet], timeout_s=timeout_s, bypass_cache=bypass_cache)
        return batch.results[0]
