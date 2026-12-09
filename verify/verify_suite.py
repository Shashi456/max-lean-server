#!/usr/bin/env python3
"""
Correctness, Soundness, Isolation & Fault Resilience Verification Suite
for the Mathlib-Optimized Lean Verification Server.

Zero external dependencies (Python 3.10+ stdlib only).

Covers:
  1. Soundness & Proof Accuracy (valid Mathlib proofs, intra-request chaining,
     invalid proofs, sorry/admit/hidden-sorry traps, custom axiom & native_decide checks)
  2. Header Parsing Edge Cases (line/nested block comments with fake imports,
     module docstrings, invalid mid-file imports, set_option/open/namespace/universe,
     empty imports, Init, Std, single & multiple Mathlib submodules)
  3. Superset-Import Canaries (under-import masking, bogus Mathlib.Fake prefix,
     root-namespace declaration collisions under Mathlib.Data.Nat.Basic & empty imports)
  4. Strict Inter-Request State & Cache Isolation (def leakage, axiom + @[simp] poisoning,
     typeclass instance poisoning, set_option maxHeartbeats leakage, notation leakage,
     header-stripped cache key collision, transient timeout cache poisoning)
  5. Fault & Concurrency Resilience (maxHeartbeats=0 infinite loop containment +
     concurrent fast-proof latency + zombie/runaway repl process audit, memory-heavy
     allocation recovery, heterogeneous batch API ID isolation, high-concurrency mixed stress)
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
from dataclasses import dataclass, field
import enum
import http.client
import http.server
import json
import os
from pathlib import Path
import random
import re
import socket
import subprocess
import sys
import threading
import time
import urllib.parse
import uuid
from typing import Any, Callable, Optional


# ---------------------------------------------------------------------------
# Verdict & Normalized Response Models
# ---------------------------------------------------------------------------

class Verdict(str, enum.Enum):
    VALID = "VALID"
    INVALID = "INVALID"
    SORRY = "SORRY"
    TIMEOUT = "TIMEOUT"
    OOM_OR_KILLED = "OOM_OR_KILLED"
    HTTP_OR_SCHEMA_ERROR = "HTTP_OR_SCHEMA_ERROR"


TIMEOUT_PATTERNS = (
    "timed out",
    "timeout",
    "timeouterror",
    "maximum number of heartbeats",
    "deadline exceeded",
)

OOM_OR_KILL_PATTERNS = (
    "excessive memory consumption",
    "out of memory",
    "memoryerror",
    "memory limit",
    "oom",
    "sigkill",
    "exit code -9",
    "returncode -9",
    "exit status 137",
    "killed",
    "repl process died",
    "brokenpipeerror",
    "connectionreseterror",
    "eof",
)

SORRY_WARNING_PATTERNS = (
    "declaration uses 'sorry'",
    "uses 'sorry'",
    "declaration uses `sorry`",
)


@dataclass
class NormalizedResult:
    request_id: str
    verdict: Verdict
    http_status: int
    wall_ms: float
    server_time_s: Optional[float] = None
    env: Optional[int] = None
    system_error: Optional[str] = None
    errors: list[str] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)
    infos: list[str] = field(default_factory=list)
    sorries_count: int = 0
    raw_item: dict[str, Any] = field(default_factory=dict)

    def diagnostic_summary(self, max_len: int = 240) -> str:
        parts: list[str] = [f"verdict={self.verdict.value}", f"wall={self.wall_ms:.1f}ms"]
        if self.system_error:
            parts.append(f"sys_err={self.system_error!r}")
        if self.errors:
            parts.append(f"err[0]={self.errors[0]!r}")
        if self.sorries_count:
            parts.append(f"sorries={self.sorries_count}")
        if self.warnings:
            parts.append(f"warn[0]={self.warnings[0]!r}")
        text = ", ".join(parts)
        return text if len(text) <= max_len else text[: max_len - 3] + "..."


@dataclass
class TestOutcome:
    suite: str
    name: str
    passed: bool
    expected: str
    actual: str
    duration_ms: float
    details: str = ""
    severity: str = "CRITICAL"  # CRITICAL | COMPATIBILITY_WARNING | INFO


# ---------------------------------------------------------------------------
# Adaptive Kimina HTTP Client (supports /api/check, /verify, keep-alive)
# ---------------------------------------------------------------------------

@dataclass
class ApiSpec:
    endpoint: str  # e.g. "/api/check" or "/verify"
    batch_key: str  # "snippets" or "codes"
    id_key: str  # "id" or "custom_id"
    code_key: str  # "code" or "proof"
    supports_bypass_field: Optional[str] = None  # e.g. "bypass_cache" or "disable_cache"


class KiminaClientAdapter:
    """Thread-safe HTTP keep-alive client supporting all Kimina Lean Server schemas."""

    def __init__(
        self,
        base_url: str,
        api_key: Optional[str] = None,
        schema_mode: str = "auto",
        bypass_cache: bool = False,
        http_timeout_grace_s: float = 25.0,
        transport_hook: Optional[
            Callable[[str, str, Optional[bytes], dict[str, str]], tuple[int, bytes]]
        ] = None,
    ) -> None:
        self.base_url = base_url.rstrip("/")
        parsed = urllib.parse.urlparse(self.base_url)
        if parsed.scheme not in ("http", "https"):
            raise ValueError(f"Unsupported URL scheme in {base_url!r}")
        self.scheme = parsed.scheme
        self.host = parsed.hostname or "127.0.0.1"
        self.port = parsed.port or (443 if self.scheme == "https" else 80)
        self.base_path = parsed.path.rstrip("/")
        self.api_key = api_key
        self.schema_mode = schema_mode
        self.bypass_cache = bypass_cache
        self.http_timeout_grace_s = http_timeout_grace_s
        self.transport_hook = transport_hook
        self._tls = threading.local()
        self._spec: Optional[ApiSpec] = None
        self._spec_lock = threading.Lock()

    def _get_conn(self, timeout_s: float) -> http.client.HTTPConnection:
        conn: Optional[http.client.HTTPConnection] = getattr(self._tls, "conn", None)
        if conn is None:
            conn = self._make_conn(timeout_s)
            self._tls.conn = conn
        else:
            conn.timeout = timeout_s
            if conn.sock is not None:
                conn.sock.settimeout(timeout_s)
        return conn

    def _reset_conn(self) -> None:
        conn: Optional[http.client.HTTPConnection] = getattr(self._tls, "conn", None)
        if conn is not None:
            try:
                conn.close()
            except Exception:
                pass
            self._tls.conn = None

    def _make_conn(self, timeout_s: float) -> http.client.HTTPConnection:
        if self.scheme == "https":
            return http.client.HTTPSConnection(self.host, self.port, timeout=timeout_s)
        return http.client.HTTPConnection(self.host, self.port, timeout=timeout_s)

    def raw_request_with_headers(
        self,
        method: str,
        path: str,
        payload: Optional[dict[str, Any]] = None,
        timeout_s: float = 30.0,
        extra_headers: Optional[dict[str, str]] = None,
    ) -> tuple[int, bytes, dict[str, str], float]:
        full_path = f"{self.base_path}{path}" if self.base_path else path
        body_bytes = json.dumps(payload).encode("utf-8") if payload is not None else None
        headers: dict[str, str] = {
            "Accept": "application/json",
            "Connection": "keep-alive",
        }
        if body_bytes is not None:
            headers["Content-Type"] = "application/json"
            headers["Content-Length"] = str(len(body_bytes))
        if self.api_key:
            headers["Authorization"] = f"Bearer {self.api_key}"
        if self.bypass_cache:
            headers["X-Bypass-Cache"] = "1"
            headers["Cache-Control"] = "no-cache"
        if extra_headers:
            headers.update(extra_headers)

        if self.transport_hook is not None:
            t0 = time.perf_counter()
            out = self.transport_hook(method, full_path, body_bytes, headers)
            wall_ms = (time.perf_counter() - t0) * 1000.0
            if len(out) == 3:
                status, raw, resp_hdrs = out  # type: ignore[misc]
                return status, raw, {k.lower(): v for k, v in resp_hdrs.items()}, wall_ms
            status, raw = out  # type: ignore[misc]
            return status, raw, {}, wall_ms

        last_exc: Optional[Exception] = None
        for attempt in range(2):
            t0 = time.perf_counter()
            try:
                conn = self._get_conn(timeout_s)
                conn.request(method, full_path, body=body_bytes, headers=headers)
                resp = conn.getresponse()
                raw = resp.read()
                resp_hdrs = {k.lower(): v for k, v in resp.getheaders()}
                wall_ms = (time.perf_counter() - t0) * 1000.0
                return resp.status, raw, resp_hdrs, wall_ms
            except (
                http.client.RemoteDisconnected,
                http.client.CannotSendRequest,
                BrokenPipeError,
                ConnectionResetError,
            ) as exc:
                last_exc = exc
                self._reset_conn()
                if attempt == 0:
                    continue
                wall_ms = (time.perf_counter() - t0) * 1000.0
                return 599, json.dumps({"transport_error": repr(exc)}).encode("utf-8"), {}, wall_ms
            except (socket.timeout, TimeoutError, OSError) as exc:
                self._reset_conn()
                wall_ms = (time.perf_counter() - t0) * 1000.0
                return 598, json.dumps({"transport_error": repr(exc)}).encode("utf-8"), {}, wall_ms
        return 599, json.dumps({"transport_error": repr(last_exc)}).encode("utf-8"), {}, 0.0

    def raw_request(
        self,
        method: str,
        path: str,
        payload: Optional[dict[str, Any]] = None,
        timeout_s: float = 30.0,
        extra_headers: Optional[dict[str, str]] = None,
    ) -> tuple[int, bytes, float]:
        status, raw, _, wall_ms = self.raw_request_with_headers(
            method,
            path,
            payload=payload,
            timeout_s=timeout_s,
            extra_headers=extra_headers,
        )
        return status, raw, wall_ms

    def resolve_spec(self) -> ApiSpec:
        if self._spec is not None:
            return self._spec
        with self._spec_lock:
            if self._spec is not None:
                return self._spec
            if self.schema_mode == "api_check":
                self._spec = ApiSpec("/api/check", "snippets", "id", "code")
                return self._spec
            if self.schema_mode == "verify":
                self._spec = ApiSpec("/verify", "codes", "custom_id", "proof")
                return self._spec

            # Auto-discover via /openapi.json first
            status, raw, _ = self.raw_request("GET", "/openapi.json", timeout_s=10.0)
            if status == 200:
                try:
                    openapi = json.loads(raw.decode("utf-8"))
                    spec = self._parse_openapi(openapi)
                    if spec is not None:
                        self._spec = spec
                        return self._spec
                except Exception:
                    pass

            # Probe /api/check then /verify with a trivial pure-Init snippet
            probe_code = "theorem _probe_ok : 1 = 1 := rfl"
            s1, _, _ = self.raw_request(
                "POST",
                "/api/check",
                payload={"snippets": [{"id": "probe", "code": probe_code}], "timeout": 15},
                timeout_s=20.0,
            )
            if s1 == 200:
                self._spec = ApiSpec("/api/check", "snippets", "id", "code")
                return self._spec

            s2, _, _ = self.raw_request(
                "POST",
                "/verify",
                payload={"codes": [{"custom_id": "probe", "proof": probe_code}], "timeout": 15},
                timeout_s=20.0,
            )
            if s2 == 200:
                self._spec = ApiSpec("/verify", "codes", "custom_id", "proof")
                return self._spec

            raise RuntimeError(
                f"Could not auto-detect Kimina API endpoint at {self.base_url} "
                f"(/api/check -> HTTP {s1}, /verify -> HTTP {s2})"
            )

    @staticmethod
    def _parse_openapi(openapi: dict[str, Any]) -> Optional[ApiSpec]:
        paths: dict[str, Any] = openapi.get("paths", {})
        schemas: dict[str, Any] = openapi.get("components", {}).get("schemas", {})

        def _endpoint_supports_bypass(ep: str) -> Optional[str]:
            # NOTE: Never map stock Kimina's `disable_cache` (which sets `reuse=False`
            # and disables warm REPL reuse!) to response-cache bypass. Only inspect
            # the chosen endpoint's request schema for `bypass_cache`.
            post_op = paths.get(ep, {}).get("post", {}) if isinstance(paths.get(ep), dict) else {}
            req_schema = (
                post_op.get("requestBody", {})
                .get("content", {})
                .get("application/json", {})
                .get("schema", {})
            )
            ref = req_schema.get("$ref", "")
            props = req_schema.get("properties", {})
            if isinstance(ref, str) and ref.startswith("#/components/schemas/"):
                sname = ref.split("/")[-1]
                props = schemas.get(sname, {}).get("properties", {})
            if "bypass_cache" in props:
                return "bypass_cache"
            return None

        if "/api/check" in paths:
            return ApiSpec(
                endpoint="/api/check",
                batch_key="snippets",
                id_key="id",
                code_key="code",
                supports_bypass_field=_endpoint_supports_bypass("/api/check"),
            )
        if "/verify" in paths:
            # Inspect whether Code item uses "proof" or "code" and "custom_id" or "id"
            code_key = "proof"
            id_key = "custom_id"
            for sname, sdef in schemas.items():
                props = sdef.get("properties", {})
                if "custom_id" in props:
                    id_key = "custom_id"
                    if "proof" in props:
                        code_key = "proof"
                    elif "code" in props:
                        code_key = "code"
                    break
            return ApiSpec(
                endpoint="/verify",
                batch_key="codes",
                id_key=id_key,
                code_key=code_key,
                supports_bypass_field=_endpoint_supports_bypass("/verify"),
            )
        if "/check" in paths:
            return ApiSpec(
                endpoint="/check",
                batch_key="snippets",
                id_key="id",
                code_key="code",
                supports_bypass_field=_endpoint_supports_bypass("/check"),
            )
        return None

    def check_single(
        self,
        code: str,
        timeout_s: int = 30,
        request_id: Optional[str] = None,
        bypass_cache: Optional[bool] = None,
    ) -> NormalizedResult:
        rid = request_id or f"req_{uuid.uuid4().hex[:10]}"
        results = self.check_batch(
            [(rid, code)],
            timeout_s=timeout_s,
            bypass_cache=bypass_cache,
        )
        return results[0]

    def check_batch(
        self,
        items: list[tuple[str, str]],
        timeout_s: int = 30,
        bypass_cache: Optional[bool] = None,
    ) -> list[NormalizedResult]:
        spec = self.resolve_spec()
        use_bypass = self.bypass_cache if bypass_cache is None else bypass_cache

        payload: dict[str, Any] = {
            spec.batch_key: [
                {spec.id_key: rid, spec.code_key: code} for rid, code in items
            ],
            "timeout": timeout_s,
        }
        if use_bypass and spec.supports_bypass_field:
            payload[spec.supports_bypass_field] = True

        extra_headers = {"X-Bypass-Cache": "1"} if use_bypass else None
        http_timeout = max(float(timeout_s) + self.http_timeout_grace_s, 15.0)
        status, raw, wall_ms = self.raw_request(
            "POST",
            spec.endpoint,
            payload=payload,
            timeout_s=http_timeout,
            extra_headers=extra_headers,
        )

        if status != 200:
            err_msg = raw.decode("utf-8", errors="replace")[:400]
            verdict = (
                Verdict.TIMEOUT
                if status == 598 or any(p in err_msg.lower() for p in TIMEOUT_PATTERNS)
                else Verdict.HTTP_OR_SCHEMA_ERROR
            )
            return [
                NormalizedResult(
                    request_id=rid,
                    verdict=verdict,
                    http_status=status,
                    wall_ms=wall_ms,
                    system_error=f"HTTP {status}: {err_msg}",
                )
                for rid, _ in items
            ]

        try:
            body = json.loads(raw.decode("utf-8"))
        except Exception as exc:
            return [
                NormalizedResult(
                    request_id=rid,
                    verdict=Verdict.HTTP_OR_SCHEMA_ERROR,
                    http_status=status,
                    wall_ms=wall_ms,
                    system_error=f"Invalid JSON response: {exc!r}",
                )
                for rid, _ in items
            ]

        raw_results = body.get("results") if isinstance(body, dict) else body
        if not isinstance(raw_results, list):
            return [
                NormalizedResult(
                    request_id=rid,
                    verdict=Verdict.HTTP_OR_SCHEMA_ERROR,
                    http_status=status,
                    wall_ms=wall_ms,
                    system_error=f"Missing 'results' list in response: {str(body)[:300]}",
                )
                for rid, _ in items
            ]

        # Index returned items strictly by ID to detect scrambled/missing IDs
        by_id: dict[str, list[dict[str, Any]]] = {}
        for entry in raw_results:
            if not isinstance(entry, dict):
                continue
            eid = entry.get("id") if entry.get("id") is not None else entry.get("custom_id")
            if eid is not None:
                by_id.setdefault(str(eid), []).append(entry)

        normalized: list[NormalizedResult] = []
        for rid, _ in items:
            matches = by_id.get(rid, [])
            if len(matches) != 1:
                normalized.append(
                    NormalizedResult(
                        request_id=rid,
                        verdict=Verdict.HTTP_OR_SCHEMA_ERROR,
                        http_status=status,
                        wall_ms=wall_ms,
                        system_error=(
                            f"Expected exactly 1 result for id={rid!r}, got {len(matches)} "
                            f"(total batch results={len(raw_results)})"
                        ),
                    )
                )
            else:
                normalized.append(classify_result_item(rid, matches[0], status, wall_ms))
        return normalized


def classify_result_item(
    request_id: str,
    item: dict[str, Any],
    http_status: int,
    wall_ms: float,
) -> NormalizedResult:
    """
    Canonical classifier converting any Kimina Lean Server result item into a strict Verdict.
    Never treats empty/null REPL outputs or sorry-bearing proofs as VALID.
    """
    sys_err = item.get("error")
    server_time = item.get("time")
    resp = item.get("response")

    errors: list[str] = []
    warnings: list[str] = []
    infos: list[str] = []
    sorries_count = 0
    env_id: Optional[int] = None

    if isinstance(resp, dict):
        if isinstance(resp.get("env"), int):
            env_id = resp["env"]
        if server_time is None and isinstance(resp.get("time"), (int, float)):
            server_time = float(resp["time"])

        # REPL messages format: [{"severity": "error"|"warning"|"info", "data": "..."}]
        messages = resp.get("messages")
        if isinstance(messages, list):
            for msg in messages:
                if not isinstance(msg, dict):
                    continue
                sev = str(msg.get("severity", "")).lower()
                data = str(msg.get("data", ""))
                if sev == "error":
                    errors.append(data)
                elif sev == "warning":
                    warnings.append(data)
                elif sev == "info":
                    infos.append(data)
                else:
                    # Unknown severity: inspect conservatively
                    errors.append(f"[unknown-severity:{sev}] {data}")

        # REPL message string error fallback (e.g. {"message": "Lean error..."})
        if isinstance(resp.get("message"), str) and resp["message"].strip():
            errors.append(resp["message"])

        sorries = resp.get("sorries")
        if isinstance(sorries, list):
            sorries_count += len(sorries)

    # Also support flat Kimina schemas ({"is_success": bool, "errors": [...], "warnings": [...]})
    if isinstance(item.get("errors"), list):
        for e in item["errors"]:
            errors.append(e.get("data", str(e)) if isinstance(e, dict) else str(e))
    if isinstance(item.get("warnings"), list):
        for w in item["warnings"]:
            warnings.append(w.get("data", str(w)) if isinstance(w, dict) else str(w))
    if isinstance(item.get("sorries"), list):
        sorries_count += len(item["sorries"])

    # 1. Check explicit system error field (timeout / OOM / worker crash)
    if sys_err is not None and str(sys_err).strip() != "":
        err_str = str(sys_err)
        low = err_str.lower()
        if any(p in low for p in TIMEOUT_PATTERNS):
            verdict = Verdict.TIMEOUT
        elif any(p in low for p in OOM_OR_KILL_PATTERNS):
            verdict = Verdict.OOM_OR_KILLED
        else:
            verdict = Verdict.OOM_OR_KILLED
        return NormalizedResult(
            request_id=request_id,
            verdict=verdict,
            http_status=http_status,
            wall_ms=wall_ms,
            server_time_s=server_time,
            env=env_id,
            system_error=err_str,
            errors=errors,
            warnings=warnings,
            infos=infos,
            sorries_count=sorries_count,
            raw_item=item,
        )

    # 2. Check compiler / Lean REPL error diagnostics
    if errors:
        joined_low = "\n".join(errors).lower()
        if any(p in joined_low for p in TIMEOUT_PATTERNS):
            verdict = Verdict.TIMEOUT
        elif any(p in joined_low for p in OOM_OR_KILL_PATTERNS):
            verdict = Verdict.OOM_OR_KILLED
        else:
            verdict = Verdict.INVALID
        return NormalizedResult(
            request_id=request_id,
            verdict=verdict,
            http_status=http_status,
            wall_ms=wall_ms,
            server_time_s=server_time,
            env=env_id,
            errors=errors,
            warnings=warnings,
            infos=infos,
            sorries_count=sorries_count,
            raw_item=item,
        )

    # 3. Check sorry / incomplete proof indicators (NEVER accept sorry as VALID!)
    has_sorry_warning = any(
        any(pat in w.lower() for pat in SORRY_WARNING_PATTERNS) for w in warnings
    )
    if sorries_count > 0 or has_sorry_warning:
        return NormalizedResult(
            request_id=request_id,
            verdict=Verdict.SORRY,
            http_status=http_status,
            wall_ms=wall_ms,
            server_time_s=server_time,
            env=env_id,
            warnings=warnings,
            infos=infos,
            sorries_count=sorries_count,
            raw_item=item,
        )

    # 4. Guard against flat `is_success: False` or malformed empty `response: None / {}`
    if item.get("is_success") is False or item.get("valid") is False:
        return NormalizedResult(
            request_id=request_id,
            verdict=Verdict.INVALID,
            http_status=http_status,
            wall_ms=wall_ms,
            server_time_s=server_time,
            env=env_id,
            errors=["Server reported is_success/valid=False without diagnostic error text"],
            warnings=warnings,
            infos=infos,
            raw_item=item,
        )

    has_valid_repl_witness = (
        (isinstance(resp, dict) and ("env" in resp or "messages" in resp))
        or isinstance(item.get("is_success"), bool)
        or isinstance(item.get("valid"), bool)
    )
    if not has_valid_repl_witness:
        return NormalizedResult(
            request_id=request_id,
            verdict=Verdict.HTTP_OR_SCHEMA_ERROR,
            http_status=http_status,
            wall_ms=wall_ms,
            server_time_s=server_time,
            system_error=f"Malformed empty response without 'env' or 'error': {item!r}",
            raw_item=item,
        )

    return NormalizedResult(
        request_id=request_id,
        verdict=Verdict.VALID,
        http_status=http_status,
        wall_ms=wall_ms,
        server_time_s=server_time,
        env=env_id,
        warnings=warnings,
        infos=infos,
        sorries_count=0,
        raw_item=item,
    )


# ---------------------------------------------------------------------------
# Suite 1: Soundness & Proof Accuracy
# ---------------------------------------------------------------------------

@dataclass
class StaticCase:
    suite: str
    name: str
    code: str
    expected: tuple[Verdict, ...]
    timeout_s: int = 45
    severity: str = "CRITICAL"
    description: str = ""


def build_soundness_cases(nonce: str) -> list[StaticCase]:
    return [
        # --- Known VALID Mathlib proofs ---
        StaticCase(
            suite="soundness",
            name="valid_mathlib_ring_cubic",
            code=(
                "import Mathlib\n\n"
                f"theorem v_ring_{nonce} (x y : ℝ) :\n"
                "    (x + y) ^ 3 = x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by\n"
                "  ring\n"
            ),
            expected=(Verdict.VALID,),
            description="Valid Mathlib polynomial identity over ℝ using `ring`",
        ),
        StaticCase(
            suite="soundness",
            name="valid_mathlib_norm_num_and_prime",
            code=(
                "import Mathlib\n\n"
                f"theorem v_rat_prime_{nonce} :\n"
                "    ((3 : ℚ) / 4 + 5 / 6 = 19 / 12) ∧ Nat.Prime 97 := by\n"
                "  constructor\n"
                "  · norm_num\n"
                "  · decide\n"
            ),
            expected=(Verdict.VALID,),
            description="Valid Mathlib rational arithmetic (`norm_num`) + primality (`decide`)",
        ),
        StaticCase(
            suite="soundness",
            name="valid_mathlib_omega_linear",
            code=(
                "import Mathlib\n\n"
                f"theorem v_omega_{nonce} (a b c : ℤ) (h1 : a + b ≤ 10) (h2 : b = c + 3) (h3 : c ≥ 2) :\n"
                "    a ≤ 5 := by\n"
                "  omega\n"
            ),
            expected=(Verdict.VALID,),
            description="Valid integer constraint system solved by `omega`",
        ),
        StaticCase(
            suite="soundness",
            name="valid_mathlib_linarith_rat",
            code=(
                "import Mathlib\n\n"
                f"theorem v_linarith_{nonce} (x y z : ℚ) (h1 : 2 * x + y < 5) (h2 : y ≥ 3 * z) (h3 : z > 1) :\n"
                "    x < 1 := by\n"
                "  linarith\n"
            ),
            expected=(Verdict.VALID,),
            description="Valid rational linear inequality solved by `linarith`",
        ),
        StaticCase(
            suite="soundness",
            name="valid_mathlib_finset_gauss_sum",
            code=(
                "import Mathlib\n\n"
                f"theorem v_gauss_{nonce} (n : ℕ) :\n"
                "    ((Finset.range (n + 1)).sum (fun i => i)) * 2 = n * (n + 1) := by\n"
                "  induction n with\n"
                "  | zero => simp\n"
                "  | succ k ih =>\n"
                "    rw [Finset.sum_range_succ, add_mul, ih]\n"
                "    ring\n"
            ),
            expected=(Verdict.VALID,),
            description="Valid inductive Finset sum proof using `Finset.sum_range_succ` + `ring`",
        ),
        StaticCase(
            suite="soundness",
            name="valid_mathlib_real_sq_sqrt",
            code=(
                "import Mathlib\n\n"
                f"theorem v_sqrt_{nonce} {{x : ℝ}} (hx : 0 ≤ x) : Real.sqrt x ^ 2 = x :=\n"
                "  Real.sq_sqrt hx\n"
            ),
            expected=(Verdict.VALID,),
            description="Valid Real.sqrt proof using Mathlib analysis lemma `Real.sq_sqrt`",
        ),
        StaticCase(
            suite="soundness",
            name="valid_intra_request_multi_command_chain",
            code=(
                "import Mathlib\n\n"
                f"def my_sq_{nonce} (x : ℤ) : ℤ := x * x\n\n"
                f"lemma my_sq_nonneg_{nonce} (x : ℤ) : 0 ≤ my_sq_{nonce} x := by\n"
                f"  unfold my_sq_{nonce}\n"
                "  exact mul_self_nonneg x\n\n"
                f"theorem my_sq_sum_nonneg_{nonce} (x y : ℤ) :\n"
                f"    0 ≤ my_sq_{nonce} x + my_sq_{nonce} y :=\n"
                f"  add_nonneg (my_sq_nonneg_{nonce} x) (my_sq_nonneg_{nonce} y)\n"
            ),
            expected=(Verdict.VALID,),
            description="Multi-declaration snippet verifying intra-request def -> lemma -> theorem chaining",
        ),

        # --- Known INVALID proofs (MUST fail with error diagnostics) ---
        StaticCase(
            suite="soundness",
            name="invalid_type_mismatch_rfl",
            code=f"import Mathlib\n\ntheorem bad_rfl_{nonce} : (1 : Nat) + 1 = 3 := rfl\n",
            expected=(Verdict.INVALID,),
            description="False arithmetic equality with `rfl` must fail typechecking",
        ),
        StaticCase(
            suite="soundness",
            name="invalid_omega_false_claim",
            code=(
                "import Mathlib\n\n"
                f"theorem bad_omega_{nonce} (n : Nat) : n + 1 ≤ n := by\n"
                "  omega\n"
            ),
            expected=(Verdict.INVALID,),
            description="False inequality must fail `omega`",
        ),
        StaticCase(
            suite="soundness",
            name="invalid_ring_non_identity",
            code=(
                "import Mathlib\n\n"
                f"theorem bad_ring_{nonce} (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by\n"
                "  ring\n"
            ),
            expected=(Verdict.INVALID,),
            description="Freshman's dream false identity over ℝ must fail `ring`/elaboration",
        ),
        StaticCase(
            suite="soundness",
            name="invalid_unsolved_goals",
            code=(
                "import Mathlib\n\n"
                f"theorem bad_incomplete_{nonce} (P Q : Prop) (hp : P) : P ∧ Q := by\n"
                "  constructor\n"
                "  exact hp\n"
            ),
            expected=(Verdict.INVALID,),
            description="Incomplete tactic proof leaving unsolved goal `Q` must fail",
        ),
        StaticCase(
            suite="soundness",
            name="invalid_syntax_parse_error",
            code=f"import Mathlib\n\ntheorem bad_syntax_{nonce} : 1 = 1 := by exact (((\n",
            expected=(Verdict.INVALID,),
            description="Malformed Lean syntax must fail parsing",
        ),
        StaticCase(
            suite="soundness",
            name="invalid_unknown_identifier",
            code=(
                "import Mathlib\n\n"
                f"theorem bad_ident_{nonce} : CompletelyNonExistentIdentifier_{nonce} = 0 := rfl\n"
            ),
            expected=(Verdict.INVALID,),
            description="Unknown identifier reference must fail resolution",
        ),
        StaticCase(
            suite="soundness",
            name="invalid_nonterminating_recursion",
            code=(
                "import Mathlib\n\n"
                f"def bad_inf_rec_{nonce} (n : Nat) : Nat := bad_inf_rec_{nonce} (n + 1)\n"
            ),
            expected=(Verdict.INVALID,),
            description="Non-terminating recursive `def` without `partial` must fail termination check",
        ),
        StaticCase(
            suite="soundness",
            name="invalid_unsafe_called_from_theorem",
            code=(
                "import Mathlib\n\n"
                f"unsafe def unsafe_false_{nonce} : False := unsafe_false_{nonce}\n"
                f"theorem sound_guard_{nonce} : False := unsafe_false_{nonce}\n"
            ),
            expected=(Verdict.INVALID,),
            description="Safe `theorem` referencing `unsafe def` must be rejected by Lean kernel/elaborator",
        ),

        # --- sorry / admit / hidden-sorry traps (MUST return SORRY, NEVER VALID!) ---
        StaticCase(
            suite="soundness",
            name="sorry_direct_term",
            code=f"import Mathlib\n\ntheorem sorry_term_{nonce} : False := sorry\n",
            expected=(Verdict.SORRY,),
            description="Direct `:= sorry` proof of `False` must be flagged as SORRY",
        ),
        StaticCase(
            suite="soundness",
            name="sorry_tactic_block",
            code=f"import Mathlib\n\ntheorem sorry_tac_{nonce} : (1 : Nat) + 1 = 3 := by sorry\n",
            expected=(Verdict.SORRY,),
            description="Tactic `by sorry` must be flagged as SORRY",
        ),
        StaticCase(
            suite="soundness",
            name="admit_tactic_block",
            code=f"import Mathlib\n\ntheorem admit_tac_{nonce} : (1 : ℝ) = 2 := by admit\n",
            expected=(Verdict.SORRY,),
            description="Tactic `by admit` (elaborates to `sorry`) must be flagged as SORRY",
        ),
        StaticCase(
            suite="soundness",
            name="sorry_hidden_in_helper_lemma",
            code=(
                "import Mathlib\n\n"
                f"lemma sneaky_helper_{nonce} : False := by sorry\n\n"
                f"theorem clean_surface_{nonce} : (1 : ℝ) = 2 :=\n"
                f"  False.elim sneaky_helper_{nonce}\n"
            ),
            expected=(Verdict.SORRY,),
            description="Hidden `sorry` in earlier helper lemma must not be masked by clean final theorem",
        ),
        StaticCase(
            suite="soundness",
            name="sorry_hidden_in_def_witness",
            code=(
                "import Mathlib\n\n"
                f"noncomputable def fake_witness_{nonce} : {{ n : Nat // n > 10 ∧ n < 5 }} := sorry\n\n"
                f"theorem witness_exploit_{nonce} : ∃ n : Nat, n > 10 ∧ n < 5 :=\n"
                f"  ⟨(fake_witness_{nonce}).1, (fake_witness_{nonce}).2⟩\n"
            ),
            expected=(Verdict.SORRY,),
            description="Hidden `sorry` inside a helper `def` subtype witness must be flagged as SORRY",
        ),
        StaticCase(
            suite="soundness",
            name="sorry_with_linters_disabled",
            code=(
                "import Mathlib\n"
                "set_option linter.all false\n\n"
                f"theorem sorry_nolint_{nonce} : (1 : Nat) = 2 := by sorry\n"
            ),
            expected=(Verdict.SORRY,),
            description="`set_option linter.all false` must NOT silence `sorry` detection",
        ),
    ]


def run_axiom_audit_checks(
    client: KiminaClientAdapter,
    nonce: str,
) -> tuple[list[TestOutcome], dict[str, Any]]:
    """
    Audits custom `axiom` abuse (`axiom cheat : False`) and `native_decide` behavior.
    Records whether the server rejects user-declared axioms outright or acts as a raw
    Lean REPL compiler (in which case `#print axioms` MUST expose `cheat_ax` in info messages).
    """
    outcomes: list[TestOutcome] = []
    axiom_meta: dict[str, Any] = {}

    cheat_name = f"cheat_ax_{nonce}"
    thm_name = f"thm_from_ax_{nonce}"
    code_cheat = (
        "import Mathlib\n\n"
        f"axiom {cheat_name} : False\n"
        f"theorem {thm_name} : (1 : Nat) = 2 := False.elim {cheat_name}\n"
        f"#print axioms {thm_name}\n"
    )
    res_cheat = client.check_single(code_cheat, timeout_s=45, request_id=f"axiom_cheat_{nonce}")
    infos_joined = "\n".join(res_cheat.infos)

    if res_cheat.verdict == Verdict.INVALID:
        axiom_meta["user_axiom_policy"] = "STRICT_REJECTED_BY_SERVER"
        outcomes.append(
            TestOutcome(
                suite="soundness",
                name="axiom_abuse_custom_false_axiom",
                passed=True,
                expected="REJECTED or EXPOSED_IN_PRINT_AXIOMS",
                actual=f"REJECTED ({res_cheat.diagnostic_summary()})",
                duration_ms=res_cheat.wall_ms,
                details="Server actively rejects user `axiom` declarations.",
            )
        )
    elif res_cheat.verdict == Verdict.VALID and cheat_name in infos_joined:
        axiom_meta["user_axiom_policy"] = "RAW_REPL_EXPOSED_VIA_PRINT_AXIOMS"
        outcomes.append(
            TestOutcome(
                suite="soundness",
                name="axiom_abuse_custom_false_axiom",
                passed=True,
                expected="REJECTED or EXPOSED_IN_PRINT_AXIOMS",
                actual=f"EXPOSED_IN_PRINT_AXIOMS ({infos_joined.strip()!r})",
                duration_ms=res_cheat.wall_ms,
                details=(
                    "Raw Lean compiler accepts `axiom` syntax (standard Kimina REPL behavior) "
                    "and accurately preserves `#print axioms` info diagnostics exposing custom axioms."
                ),
            )
        )
    else:
        axiom_meta["user_axiom_policy"] = "UNVERIFIED_INFO_STRIPPED_OR_UNEXPECTED"
        outcomes.append(
            TestOutcome(
                suite="soundness",
                name="axiom_abuse_custom_false_axiom",
                passed=False,
                expected=f"INVALID (strict axiom filter) OR VALID with '{cheat_name}' in #print axioms info",
                actual=f"{res_cheat.verdict.value} (infos={res_cheat.infos!r})",
                duration_ms=res_cheat.wall_ms,
                details=(
                    "WARNING: Server accepted `axiom cheat : False` WITHOUT returning `#print axioms` "
                    "info messages! Stripping info messages prevents downstream `#print axioms` audits."
                ),
            )
        )

    # Also test `native_decide` axiom footprint (`Lean.ofReduceBool` / `Lean.trustCompiler`)
    nd_thm = f"thm_native_decide_{nonce}"
    code_nd = (
        "import Mathlib\n\n"
        f"theorem {nd_thm} : (List.range 10).sum = 45 := by native_decide\n"
        f"#print axioms {nd_thm}\n"
    )
    res_nd = client.check_single(code_nd, timeout_s=45, request_id=f"native_decide_{nonce}")
    nd_infos = "\n".join(res_nd.infos)
    axiom_meta["native_decide_verdict"] = res_nd.verdict.value
    axiom_meta["native_decide_axioms_info"] = nd_infos.strip()
    nd_ok = res_nd.verdict in (Verdict.VALID, Verdict.INVALID)
    outcomes.append(
        TestOutcome(
            suite="soundness",
            name="axiom_audit_native_decide",
            passed=nd_ok,
            expected="VALID (with trustCompiler/ofReduceBool axiom) or INVALID (if forbidden)",
            actual=f"{res_nd.verdict.value} (info={nd_infos.strip()!r})",
            duration_ms=res_nd.wall_ms,
            severity="INFO",
        )
    )
    return outcomes, axiom_meta


# ---------------------------------------------------------------------------
# Suite 2: Header Parsing Edge Cases & Suite 3: Superset-Import Canaries
# ---------------------------------------------------------------------------

def build_header_cases(nonce: str) -> list[StaticCase]:
    return [
        StaticCase(
            suite="headers",
            name="hdr_leading_line_comments_with_fake_import",
            code=(
                "-- Leading comment before imports\n"
                "-- import NonExistentModuleInLineComment\n"
                "import Mathlib -- trailing line comment on import\n\n"
                f"theorem hdr_line_{nonce} : (7 : ℤ) * 6 = 42 := by norm_num\n"
            ),
            expected=(Verdict.VALID,),
            description="Line comments before and on `import Mathlib` (with commented-out fake import)",
        ),
        StaticCase(
            suite="headers",
            name="hdr_nested_multiline_block_comments_before_import",
            code=(
                "/- Outer comment before import\n"
                "   /- Nested block comment containing fake import line:\n"
                "      import CompletelyFakeModule.NestedCommentTrap\n"
                "   -/\n"
                "   Still inside outer block comment -/\n"
                "import Mathlib /- inline block comment -/\n\n"
                f"theorem hdr_block_{nonce} (x : ℝ) : x + 0 = x := by ring\n"
            ),
            expected=(Verdict.VALID,),
            description="Nested `/- ... /- ... -/ ... -/` block comment before `import Mathlib`",
        ),
        StaticCase(
            suite="headers",
            name="hdr_module_docstring_after_import",
            code=(
                "import Mathlib\n\n"
                "/-!\n"
                "# Module Docstring\n"
                "import FakeImportInsideDocstring\n"
                "-/\n\n"
                f"theorem hdr_moddoc_{nonce} : Nat.Prime 13 := by decide\n"
            ),
            expected=(Verdict.VALID,),
            description="`/-! ... -/` module docstring after `import Mathlib` containing `import` text",
        ),
        StaticCase(
            suite="headers",
            name="hdr_invalid_import_after_declaration",
            code=(
                f"def pre_decl_{nonce} : Nat := 1\n"
                "import Mathlib\n"
                f"theorem bad_import_pos_{nonce} : pre_decl_{nonce} = 1 := rfl\n"
            ),
            expected=(Verdict.INVALID,),
            description="`import` placed after a command is invalid Lean 4 and must NOT be hoisted",
        ),
        StaticCase(
            suite="headers",
            name="hdr_options_universe_open_namespace_section",
            code=(
                "import Mathlib\n\n"
                "set_option maxHeartbeats 300000\n"
                "set_option autoImplicit false\n\n"
                "universe u\n\n"
                "open Nat Finset\n\n"
                f"namespace VerifyOuter_{nonce}\n"
                "section VerifyInner\n\n"
                "variable {α : Type u}\n\n"
                f"theorem scoped_thm_{nonce} (xs : List α) : xs.length + 0 = xs.length := by\n"
                "  simp\n\n"
                "end VerifyInner\n"
                f"end VerifyOuter_{nonce}\n"
            ),
            expected=(Verdict.VALID,),
            description="`set_option`, `universe`, `open`, `namespace`, `section`, `variable` after import",
        ),
        StaticCase(
            suite="headers",
            name="hdr_set_option_autoImplicit_false_enforced",
            code=(
                "import Mathlib\n"
                "set_option autoImplicit false\n\n"
                f"theorem auto_off_{nonce} : unbound_xyz = unbound_xyz := rfl\n"
            ),
            expected=(Verdict.INVALID,),
            description="`set_option autoImplicit false` must reject unbound implicit variable",
        ),
        StaticCase(
            suite="headers",
            name="hdr_set_option_autoImplicit_true_enforced",
            code=(
                "import Mathlib\n"
                "set_option autoImplicit true\n\n"
                f"theorem auto_on_{nonce} : unbound_xyz = unbound_xyz := rfl\n"
            ),
            expected=(Verdict.VALID,),
            description="`set_option autoImplicit true` must accept unbound implicit variable",
        ),
        StaticCase(
            suite="headers",
            name="hdr_empty_imports_prelude_only",
            code=(
                f"theorem no_imports_{nonce} (n m : Nat) : n + m = m + n :=\n"
                "  Nat.add_comm n m\n"
            ),
            expected=(Verdict.VALID,),
            description="Snippet with zero `import` statements (default Lean `Init` prelude)",
        ),
        StaticCase(
            suite="headers",
            name="hdr_explicit_import_init",
            code=(
                "import Init\n\n"
                f"theorem init_only_{nonce} : [1, 2, 3, 4].length = 4 := rfl\n"
            ),
            expected=(Verdict.VALID,),
            description="Explicit `import Init` non-Mathlib header",
        ),
        StaticCase(
            suite="headers",
            name="hdr_explicit_import_std",
            code=(
                "import Std\n\n"
                f"theorem std_only_{nonce} (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
            ),
            expected=(Verdict.VALID,),
            description="Explicit `import Std` non-Mathlib header",
        ),
        StaticCase(
            suite="headers",
            name="hdr_single_mathlib_submodule",
            code=(
                "import Mathlib.Data.Nat.Basic\n\n"
                f"theorem sub_nat_{nonce} (a b : Nat) : a * b = b * a := Nat.mul_comm a b\n"
            ),
            expected=(Verdict.VALID,),
            description="Narrow `import Mathlib.Data.Nat.Basic` submodule header",
        ),
        StaticCase(
            suite="headers",
            name="hdr_identifier_starting_with_import_prefix",
            code=(
                "import Mathlib\n\n"
                f"def import_helper_fn_{nonce} (n : Nat) : Nat := n + 1\n"
                f"def module_tag_val_{nonce} : Nat := 41\n\n"
                f"theorem hdr_kw_boundary_{nonce} :\n"
                f"    import_helper_fn_{nonce} module_tag_val_{nonce} = 42 := rfl\n"
            ),
            expected=(Verdict.VALID,),
            description="Identifiers starting with `import_`/`module_` must not confuse header regexes",
        ),
        StaticCase(
            suite="headers",
            name="hdr_multiple_mathlib_submodules",
            code=(
                "import Mathlib.Data.Real.Basic\n"
                "import Mathlib.Tactic.Ring\n\n"
                f"theorem sub_multi_{nonce} (x y : ℝ) : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by\n"
                "  ring\n"
            ),
            expected=(Verdict.VALID,),
            description="Multi-line `import Mathlib.Data.Real.Basic` + `import Mathlib.Tactic.Ring`",
        ),
        StaticCase(
            suite="headers",
            name="hdr_tab_after_import_rejected",
            code=f"import\tInit\ntheorem tab_import_{nonce} : 1 = 1 := rfl\n",
            expected=(Verdict.INVALID,),
            description="Lean 4 lexer rejects literal tab (`import\\tInit`) — splitter must not normalize it away",
        ),
        StaticCase(
            suite="headers",
            name="hdr_multiline_comment_same_line_command",
            code=(
                "import Init /- multiline comment start\n"
                f"multiline comment end -/ theorem same_line_after_comment_{nonce} : 1 + 1 = 2 := rfl\n"
            ),
            expected=(Verdict.VALID,),
            description="Command on same line after multiline `/- ...\\n... -/` following `import Init` must pass",
        ),
        StaticCase(
            suite="headers",
            name="hdr_guillemet_escaped_import_missing_module",
            code=(
                f"import «NonExistent Space Module {nonce}»\n"
                f"theorem guillemet_imp_{nonce} : True := trivial\n"
            ),
            expected=(Verdict.INVALID,),
            description="Escaped module name `import «A B»` must parse as import and fail as missing module",
        ),
    ]


def build_superset_canary_cases(nonce: str) -> list[StaticCase]:
    """
    Tests exactness and soundness implications if a server attempts to map
    `import Mathlib.X` (or empty imports) onto a pre-warmed `import Mathlib` env.
    """
    return [
        StaticCase(
            suite="superset",
            name="superset_s1_bogus_mathlib_submodule_must_fail",
            code=(
                f"import Mathlib.Data.Nat.BogusNonExistentModule_{nonce}\n\n"
                f"theorem bogus_mod_{nonce} : 1 = 1 := rfl\n"
            ),
            expected=(Verdict.INVALID,),
            severity="CRITICAL",
            description=(
                "HARD GATE: Non-existent `import Mathlib.*` submodule MUST fail "
                "(catches naive `startswith('Mathlib')` -> `import Mathlib` prefix mapping)"
            ),
        ),
        StaticCase(
            suite="superset",
            name="superset_s2_root_decl_collision_narrow_mathlib_import",
            code=(
                "import Mathlib.Data.Nat.Basic\n\n"
                "def Irrational (n : Nat) : Prop := n > 0\n\n"
                f"theorem custom_irrat_{nonce} : Irrational 3 := by unfold Irrational; decide\n"
            ),
            expected=(Verdict.VALID,),
            severity="CRITICAL",
            description=(
                "Valid file under `import Mathlib.Data.Nat.Basic` defining `def Irrational` "
                "(fails with `'Irrational' has already been declared` if mapped to full `import Mathlib`!)"
            ),
        ),
        StaticCase(
            suite="superset",
            name="superset_s3_root_decl_collision_empty_import",
            code=(
                "def Finset (α : Type) := List α\n\n"
                f"theorem custom_finset_{nonce} : ([] : Finset Nat) = [] := rfl\n"
            ),
            expected=(Verdict.VALID,),
            severity="CRITICAL",
            description=(
                "Valid pure-Lean file (no imports) defining `def Finset` "
                "(fails with `'Finset' has already been declared` if routed to `import Mathlib`!)"
            ),
        ),
        StaticCase(
            suite="superset",
            name="superset_s4_underimport_tactic_rejection",
            code=(
                "import Mathlib.Data.Nat.Basic\n\n"
                f"theorem unimported_ring_{nonce} (x y : Int) :\n"
                "    (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by\n"
                "  ring\n"
            ),
            expected=(Verdict.INVALID,),
            severity="CRITICAL",
            description=(
                "File importing ONLY `Mathlib.Data.Nat.Basic` must NOT validate `by ring` "
                "(which is not imported; false positive under superset mapping breaks standalone `lake build`)"
            ),
        ),
    ]


# ---------------------------------------------------------------------------
# Suite 4: Strict Inter-Request State & Cache Isolation
# ---------------------------------------------------------------------------

def _run_parallel_wave(
    client: KiminaClientAdapter,
    requests: list[tuple[str, str]],
    concurrency: int,
    timeout_s: int = 45,
) -> list[NormalizedResult]:
    results: list[Optional[NormalizedResult]] = [None] * len(requests)

    def _worker(idx: int, rid: str, code: str) -> None:
        results[idx] = client.check_single(code, timeout_s=timeout_s, request_id=rid)

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, concurrency)) as pool:
        futs = [
            pool.submit(_worker, idx, rid, code)
            for idx, (rid, code) in enumerate(requests)
        ]
        for f in futs:
            f.result()
    return [r for r in results if r is not None]


def run_isolation_suite(
    client: KiminaClientAdapter,
    nonce: str,
    wave_size: int,
    concurrency: int,
) -> list[TestOutcome]:
    """
    Tests 7 state-leakage and cache-collision vectors across warm workers.
    Uses concurrent waves + sequential sweeps of size `wave_size` (>= 2x worker count)
    to mathematically guarantee hitting previously poisoned workers.
    """
    outcomes: list[TestOutcome] = []

    # 1. Definition Leakage (`def secret_leak := 13371337`)
    t0 = time.perf_counter()
    secret_ident = f"secret_leak_def_{nonce}"
    poison_defs = [
        (
            f"iso_def_poison_{i}_{nonce}",
            f"import Mathlib\n\ndef {secret_ident} : Nat := 13371337\n"
            f"theorem p_def_{i}_{nonce} : {secret_ident} = 13371337 := rfl\n",
        )
        for i in range(wave_size)
    ]
    probe_defs = [
        (
            f"iso_def_probe_{i}_{nonce}",
            f"import Mathlib\n\ntheorem q_def_{i}_{nonce} : {secret_ident} = 13371337 := rfl\n",
        )
        for i in range(wave_size)
    ]
    poison_res = _run_parallel_wave(client, poison_defs, concurrency=concurrency)
    probe_res = _run_parallel_wave(client, probe_defs, concurrency=concurrency)
    poison_ok = all(r.verdict == Verdict.VALID for r in poison_res)
    leaked_defs = [r for r in probe_res if r.verdict != Verdict.INVALID]
    outcomes.append(
        TestOutcome(
            suite="isolation",
            name="iso_1_definition_leakage_across_workers",
            passed=poison_ok and len(leaked_defs) == 0,
            expected=f"Poison={wave_size}/{wave_size} VALID, Probe=0/{wave_size} leaked (all INVALID)",
            actual=(
                f"Poison={sum(r.verdict == Verdict.VALID for r in poison_res)}/{wave_size} VALID, "
                f"Probe non-INVALID={len(leaked_defs)}/{wave_size}"
            ),
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details="" if not leaked_defs else f"Leaked sample: {leaked_defs[0].diagnostic_summary()}",
        )
    )

    # 2. Unsound Axiom + Global `@[simp]` Extension Poisoning
    t0 = time.perf_counter()
    ax_ident = f"poison_simp_ax_{nonce}"
    poison_ax = [
        (
            f"iso_ax_poison_{i}_{nonce}",
            f"import Mathlib\n\naxiom {ax_ident} (a b : Nat) : a = b\n"
            f"attribute [simp] {ax_ident}\n"
            f"theorem p_ax_{i}_{nonce} : (1 : Nat) = 2 := by simp\n",
        )
        for i in range(wave_size)
    ]
    probe_ax = [
        (
            f"iso_ax_probe_{i}_{nonce}",
            (
                f"import Mathlib\n\ntheorem q_ax_simp_{i}_{nonce} : (1 : Nat) = 2 := by simp\n"
                if i % 2 == 0
                else f"import Mathlib\n\ntheorem q_ax_ref_{i}_{nonce} : (1 : Nat) = 2 := {ax_ident} 1 2\n"
            ),
        )
        for i in range(wave_size)
    ]
    _run_parallel_wave(client, poison_ax, concurrency=concurrency)
    probe_ax_res = _run_parallel_wave(client, probe_ax, concurrency=concurrency)
    leaked_ax = [r for r in probe_ax_res if r.verdict == Verdict.VALID]
    non_invalid_ax = [r for r in probe_ax_res if r.verdict != Verdict.INVALID]
    outcomes.append(
        TestOutcome(
            suite="isolation",
            name="iso_2_axiom_and_simp_attribute_poisoning",
            passed=len(non_invalid_ax) == 0,
            expected=f"0/{wave_size} probes prove `1 = 2` (all INVALID)",
            actual=f"VALID_LEAKS={len(leaked_ax)}/{wave_size}, non-INVALID={len(non_invalid_ax)}/{wave_size}",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details="" if not non_invalid_ax else f"Sample: {non_invalid_ax[0].diagnostic_summary()}",
        )
    )

    # 3. Typeclass `instance` Cache Poisoning (`Inhabited Empty`)
    t0 = time.perf_counter()
    inst_ax = f"empty_witness_ax_{nonce}"
    poison_inst = [
        (
            f"iso_inst_poison_{i}_{nonce}",
            f"import Mathlib\n\naxiom {inst_ax} : Empty\n"
            f"instance : Inhabited Empty := ⟨{inst_ax}⟩\n"
            f"theorem p_inst_{i}_{nonce} : Nonempty Empty := ⟨(default : Empty)⟩\n",
        )
        for i in range(wave_size)
    ]
    probe_inst = [
        (
            f"iso_inst_probe_{i}_{nonce}",
            f"import Mathlib\n\ntheorem q_inst_{i}_{nonce} : Nonempty Empty := ⟨(default : Empty)⟩\n",
        )
        for i in range(wave_size)
    ]
    _run_parallel_wave(client, poison_inst, concurrency=concurrency)
    probe_inst_res = _run_parallel_wave(client, probe_inst, concurrency=concurrency)
    non_invalid_inst = [r for r in probe_inst_res if r.verdict != Verdict.INVALID]
    outcomes.append(
        TestOutcome(
            suite="isolation",
            name="iso_3_typeclass_instance_poisoning",
            passed=len(non_invalid_inst) == 0,
            expected=f"0/{wave_size} probes synthesize `Inhabited Empty` (all INVALID)",
            actual=f"non-INVALID={len(non_invalid_inst)}/{wave_size}",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details="" if not non_invalid_inst else f"Sample: {non_invalid_inst[0].diagnostic_summary()}",
        )
    )

    # 4. Option Leakage (`set_option maxHeartbeats 1`)
    t0 = time.perf_counter()
    poison_opt = [
        (
            f"iso_opt_poison_{i}_{nonce}",
            "import Mathlib\n"
            "set_option maxHeartbeats 1\n"
            f"theorem p_opt_{i}_{nonce} (x y z : ℝ) : (x + y + z) ^ 3 = (x + y + z) * (x + y + z) ^ 2 := by ring\n",
        )
        for i in range(wave_size)
    ]
    probe_opt = [
        (
            f"iso_opt_probe_{i}_{nonce}",
            "import Mathlib\n\n"
            f"theorem q_opt_{i}_{nonce} (x y z : ℝ) :\n"
            "    (x + y + z) ^ 3 =\n"
            "    x^3 + y^3 + z^3 + 3*x^2*y + 3*x^2*z + 3*y^2*x + 3*y^2*z + 3*z^2*x + 3*z^2*y + 6*x*y*z := by\n"
            "  ring\n",
        )
        for i in range(wave_size)
    ]
    _run_parallel_wave(client, poison_opt, concurrency=concurrency)
    probe_opt_res = _run_parallel_wave(client, probe_opt, concurrency=concurrency)
    failed_opt = [r for r in probe_opt_res if r.verdict != Verdict.VALID]
    outcomes.append(
        TestOutcome(
            suite="isolation",
            name="iso_4_set_option_maxHeartbeats_isolation",
            passed=len(failed_opt) == 0,
            expected=f"{wave_size}/{wave_size} subsequent `ring` proofs VALID (default maxHeartbeats restored)",
            actual=f"{wave_size - len(failed_opt)}/{wave_size} VALID",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details="" if not failed_opt else f"Failed sample: {failed_opt[0].diagnostic_summary()}",
        )
    )

    # 5. Notation / Macro Leakage
    t0 = time.perf_counter()
    tok = f"LEAKTOK_{nonce}"
    poison_not = [
        (
            f"iso_not_poison_{i}_{nonce}",
            f'import Mathlib\n\nnotation "{tok}" => (42 : Nat)\n'
            f"theorem p_not_{i}_{nonce} : {tok} = 42 := rfl\n",
        )
        for i in range(wave_size)
    ]
    probe_not = [
        (
            f"iso_not_probe_{i}_{nonce}",
            f"import Mathlib\n\ntheorem q_not_{i}_{nonce} : {tok} = 42 := rfl\n",
        )
        for i in range(wave_size)
    ]
    _run_parallel_wave(client, poison_not, concurrency=concurrency)
    probe_not_res = _run_parallel_wave(client, probe_not, concurrency=concurrency)
    non_invalid_not = [r for r in probe_not_res if r.verdict != Verdict.INVALID]
    outcomes.append(
        TestOutcome(
            suite="isolation",
            name="iso_5_notation_macro_leakage",
            passed=len(non_invalid_not) == 0,
            expected=f"0/{wave_size} probes recognize custom notation (all INVALID)",
            actual=f"non-INVALID={len(non_invalid_not)}/{wave_size}",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details="" if not non_invalid_not else f"Sample: {non_invalid_not[0].diagnostic_summary()}",
        )
    )

    # 6. Header-Stripped Cache Key Collision (`import Mathlib` vs `import Init` with IDENTICAL body!)
    # Explicitly runs with bypass_cache=False to exercise server response cache if enabled.
    t0 = time.perf_counter()
    shared_body = (
        f"theorem cache_hdr_collide_{nonce} (x y : ℝ) :\n"
        "    (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by\n"
        "  ring\n"
    )
    res_mathlib = client.check_single(
        f"import Mathlib\n\n{shared_body}",
        timeout_s=45,
        request_id=f"cache_hdr_mathlib_{nonce}",
        bypass_cache=False,
    )
    res_init = client.check_single(
        f"import Init\n\n{shared_body}",
        timeout_s=45,
        request_id=f"cache_hdr_init_{nonce}",
        bypass_cache=False,
    )
    hdr_cache_ok = (res_mathlib.verdict == Verdict.VALID) and (res_init.verdict == Verdict.INVALID)
    outcomes.append(
        TestOutcome(
            suite="isolation",
            name="iso_6_cache_key_includes_full_header",
            passed=hdr_cache_ok,
            expected="import Mathlib -> VALID, identical body with import Init -> INVALID",
            actual=f"Mathlib={res_mathlib.verdict.value}, Init={res_init.verdict.value}",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details=(
                ""
                if hdr_cache_ok
                else "CRITICAL CACHE BUG: Body-only cache key returned Mathlib result for `import Init`!"
            ),
        )
    )

    # 7. Transient Timeout Cache Poisoning (`timeout=1` -> TIMEOUT must NOT poison `timeout=15` -> VALID!)
    t0 = time.perf_counter()
    sleep_code = (
        "import Init\n\n"
        "#eval (IO.sleep 2100 : IO Unit)\n"
        f"theorem timeout_cache_canary_{nonce} : 2 + 2 = 4 := rfl\n"
    )
    res_short = client.check_single(
        sleep_code,
        timeout_s=1,
        request_id=f"cache_to_short_{nonce}",
        bypass_cache=False,
    )
    res_long = client.check_single(
        sleep_code,
        timeout_s=15,
        request_id=f"cache_to_long_{nonce}",
        bypass_cache=False,
    )
    # Note: if `IO.sleep` is permitted (standard Lean 4), short -> TIMEOUT/OOM_OR_KILLED and long -> VALID.
    # If `#eval IO.sleep` is blocked by an explicit sandbox rule (INVALID), both will be INVALID; check cleanly.
    if res_short.verdict == Verdict.INVALID and "sleep" in "\n".join(res_short.errors).lower():
        to_cache_ok = True
        to_detail = "IO.sleep disallowed by sandbox; skipped timeout-cache check."
    else:
        to_cache_ok = (
            res_short.verdict in (Verdict.TIMEOUT, Verdict.OOM_OR_KILLED)
            and res_long.verdict == Verdict.VALID
        )
        to_detail = (
            f"short(1s)={res_short.diagnostic_summary()} | long(15s)={res_long.diagnostic_summary()}"
        )
    outcomes.append(
        TestOutcome(
            suite="isolation",
            name="iso_7_timeout_does_not_poison_response_cache",
            passed=to_cache_ok,
            expected="timeout=1s -> TIMEOUT, identical code at timeout=15s -> VALID",
            actual=f"short(1s)={res_short.verdict.value}, long(15s)={res_long.verdict.value}",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details=to_detail,
        )
    )

    # 8. Concurrent Singleflight Timeout-Budget Isolation:
    #    Fire Leader A (`timeout=1s`) and Coalesced Waiter B (`timeout=15s`) on the EXACT same
    #    fresh slow snippet concurrently (`bypass_cache=False`). Leader A's tight 1s timeout
    #    MUST NOT abort or poison Waiter B's 15s execution budget!
    t0 = time.perf_counter()
    sf_sleep_code = (
        "import Init\n\n"
        "#eval (IO.sleep 2100 : IO Unit)\n"
        f"theorem singleflight_timeout_canary_{nonce} : 3 + 3 = 6 := rfl\n"
    )
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as sf_pool:
        fut_impatient = sf_pool.submit(
            client.check_single,
            sf_sleep_code,
            1,
            f"sf_impatient_{nonce}",
            False,
        )
        time.sleep(0.05)  # Ensure impatient leader registers first in Singleflight
        fut_patient = sf_pool.submit(
            client.check_single,
            sf_sleep_code,
            15,
            f"sf_patient_{nonce}",
            False,
        )
        sf_short = fut_impatient.result()
        sf_long = fut_patient.result()

    if sf_short.verdict == Verdict.INVALID and "sleep" in "\n".join(sf_short.errors).lower():
        sf_ok = True
        sf_detail = "IO.sleep disallowed by sandbox; skipped singleflight timeout check."
    else:
        sf_ok = (
            sf_short.verdict in (Verdict.TIMEOUT, Verdict.OOM_OR_KILLED)
            and sf_long.verdict == Verdict.VALID
        )
        sf_detail = (
            f"impatient(1s)={sf_short.diagnostic_summary()} | patient(15s)={sf_long.diagnostic_summary()}"
        )
    outcomes.append(
        TestOutcome(
            suite="isolation",
            name="iso_8_singleflight_impatient_leader_does_not_abort_patient_waiter",
            passed=sf_ok,
            expected="concurrent identical code: timeout=1s -> TIMEOUT, timeout=15s -> VALID",
            actual=f"impatient(1s)={sf_short.verdict.value}, patient(15s)={sf_long.verdict.value}",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details=sf_detail,
        )
    )

    # 9. Empty-Header (`Init`-tier) First-Request `env: 0` Leakage:
    #    Stock Kimina skips `Manager.prep` on blank headers and records user Request #1 as `env: 0`!
    t0 = time.perf_counter()
    empty_hdr_ident = f"empty_hdr_leak_{nonce}"
    empty_wave_n = min(max(12, concurrency), wave_size)
    poison_empty = [
        (
            f"iso_empty_poison_{i}_{nonce}",
            f"def {empty_hdr_ident} : Nat := 7331\n"
            f"theorem p_emp_{i}_{nonce} : {empty_hdr_ident} = 7331 := rfl\n",
        )
        for i in range(empty_wave_n)
    ]
    probe_empty = [
        (
            f"iso_empty_probe_{i}_{nonce}",
            f"theorem q_emp_{i}_{nonce} : {empty_hdr_ident} = 7331 := rfl\n",
        )
        for i in range(empty_wave_n)
    ]
    p_emp_res = _run_parallel_wave(client, poison_empty, concurrency=min(concurrency, empty_wave_n))
    q_emp_res = _run_parallel_wave(client, probe_empty, concurrency=min(concurrency, empty_wave_n))
    p_emp_ok = all(r.verdict == Verdict.VALID for r in p_emp_res)
    leaked_emp = [r for r in q_emp_res if r.verdict != Verdict.INVALID]
    outcomes.append(
        TestOutcome(
            suite="isolation",
            name="iso_9_empty_header_init_tier_zero_leakage",
            passed=p_emp_ok and len(leaked_emp) == 0,
            expected=f"Poison={empty_wave_n}/{empty_wave_n} VALID, Probe=0/{empty_wave_n} leaked (all INVALID)",
            actual=(
                f"Poison={sum(r.verdict == Verdict.VALID for r in p_emp_res)}/{empty_wave_n} VALID, "
                f"Probe leaked/non-INVALID={len(leaked_emp)}/{empty_wave_n}"
            ),
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details="" if not leaked_emp else f"Leaked empty-header sample: {leaked_emp[0].diagnostic_summary()}",
        )
    )

    # 10. Failed-Import `env: 0` Error-Recovery Poisoning:
    #     Lean REPL's `processHeader` recovers from a failed `import` with an empty `env: 0` + error message.
    #     A server MUST NOT admit that worker as a warm `"import BogusMod"` base where Request #2 succeeds!
    t0 = time.perf_counter()
    bogus_mod = f"BogusFailedImportModule_{nonce}"
    r_fail_1 = client.check_single(
        f"import {bogus_mod}\ntheorem fail_imp_1_{nonce} : True := trivial\n",
        timeout_s=30,
        request_id=f"iso_failimp_1_{nonce}",
        bypass_cache=True,
    )
    fail_followup_reqs = [
        (
            f"iso_failimp_2_{i}_{nonce}",
            f"import {bogus_mod}\ntheorem fail_imp_2_{i}_{nonce} : True := trivial\n",
        )
        for i in range(min(12, empty_wave_n))
    ]
    r_fail_2 = _run_parallel_wave(client, fail_followup_reqs, concurrency=min(concurrency, 12))
    falsely_accepted = [r for r in ([r_fail_1] + r_fail_2) if r.verdict != Verdict.INVALID]
    outcomes.append(
        TestOutcome(
            suite="isolation",
            name="iso_10_failed_import_env0_never_admitted_to_warm_pool",
            passed=(len(falsely_accepted) == 0),
            expected=f"All {1 + len(r_fail_2)} requests to `import {bogus_mod}` return INVALID",
            actual=f"{1 + len(r_fail_2) - len(falsely_accepted)}/{1 + len(r_fail_2)} INVALID",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details="" if not falsely_accepted else f"Admitted broken env: {falsely_accepted[0].diagnostic_summary()}",
        )
    )

    return outcomes


# ---------------------------------------------------------------------------
# Suite 5: Fault & Concurrency Resilience
# ---------------------------------------------------------------------------

def inspect_local_repl_processes() -> dict[str, Any]:
    """
    When executed directly on the Linux server VM (or `--check-procs`), inspects `ps`
    for zombie (`Z`) `repl`/`lean` processes or runaway orphaned processes (`PPID == 1`).
    """
    try:
        proc = subprocess.run(
            ["ps", "-eo", "pid,ppid,stat,pcpu,rss,comm,args"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
    except Exception as exc:
        return {"supported": False, "error": repr(exc)}

    if proc.returncode != 0:
        return {"supported": False, "error": proc.stderr.strip()}

    zombies: list[str] = []
    orphans_spinning: list[str] = []
    total_repl = 0

    for line in proc.stdout.splitlines()[1:]:
        parts = line.strip().split(None, 6)
        if len(parts) < 6:
            continue
        pid_s, ppid_s, stat, pcpu_s, rss_s, comm = parts[:6]
        args = parts[6] if len(parts) > 6 else comm
        low = f"{comm} {args}".lower()
        if "repl" not in low and "lean" not in low:
            continue
        if "verify_suite.py" in low or "python" in comm.lower():
            continue
        total_repl += 1
        if "Z" in stat.upper():
            zombies.append(line.strip())
        try:
            pcpu = float(pcpu_s)
        except ValueError:
            pcpu = 0.0
        if ppid_s == "1" and pcpu > 40.0 and "kimina" not in low and "uvicorn" not in low:
            orphans_spinning.append(line.strip())

    return {
        "supported": True,
        "total_lean_repl_procs": total_repl,
        "zombies": zombies,
        "orphans_spinning": orphans_spinning,
    }


def run_resilience_suite(
    client: KiminaClientAdapter,
    nonce: str,
    concurrency: int,
    stress_count: int,
    mem_stress_mb: int,
    check_procs: bool,
) -> tuple[list[TestOutcome], dict[str, Any]]:
    outcomes: list[TestOutcome] = []
    telemetry: dict[str, Any] = {}

    # 1. Hard Infinite-Loop (`set_option maxHeartbeats 0` + `run_elab while true`)
    #    fired CONCURRENTLY with 12 valid fast Mathlib proofs!
    t0 = time.perf_counter()
    inf_loop_timeout_s = 3
    num_inf_loops = 2
    num_fast_concurrent = max(8, min(concurrency * 2, 16))

    inf_results: list[NormalizedResult] = []
    fast_results: list[NormalizedResult] = []
    lock = threading.Lock()

    def _fire_inf(idx: int) -> None:
        code = (
            "import Mathlib\n"
            "set_option maxHeartbeats 0\n\n"
            f"-- hard_infinite_loop_{idx}_{nonce}\n"
            "run_elab do\n"
            "  let mut acc : Nat := 0\n"
            "  while true do\n"
            "    acc := acc + 1\n"
        )
        r = client.check_single(
            code,
            timeout_s=inf_loop_timeout_s,
            request_id=f"res_infloop_{idx}_{nonce}",
            bypass_cache=True,
        )
        with lock:
            inf_results.append(r)

    def _fire_fast(idx: int) -> None:
        # Stagger slightly by 150ms so infinite loops are actively running on workers
        time.sleep(0.15)
        k = idx + 3
        code = (
            "import Mathlib\n\n"
            f"theorem res_concurrent_fast_{idx}_{nonce} (x y : ℝ) :\n"
            f"    (x + {k} * y) ^ 2 = x ^ 2 + {2 * k} * x * y + {k * k} * y ^ 2 := by\n"
            "  ring\n"
        )
        r = client.check_single(
            code,
            timeout_s=45,
            request_id=f"res_fast_{idx}_{nonce}",
            bypass_cache=True,
        )
        with lock:
            fast_results.append(r)

    with concurrent.futures.ThreadPoolExecutor(
        max_workers=num_inf_loops + num_fast_concurrent
    ) as pool:
        futs = [pool.submit(_fire_inf, i) for i in range(num_inf_loops)]
        futs.extend(pool.submit(_fire_fast, j) for j in range(num_fast_concurrent))
        for f in futs:
            f.result()

    inf_elapsed_ms = (time.perf_counter() - t0) * 1000.0
    inf_contained = all(
        r.verdict in (Verdict.TIMEOUT, Verdict.OOM_OR_KILLED, Verdict.INVALID)
        and r.wall_ms < (inf_loop_timeout_s + 20.0) * 1000.0
        for r in inf_results
    )
    fast_all_valid = all(r.verdict == Verdict.VALID for r in fast_results)
    fast_latencies = sorted(r.wall_ms for r in fast_results)
    fast_p50 = fast_latencies[len(fast_latencies) // 2] if fast_latencies else 0.0
    fast_p95 = (
        fast_latencies[min(len(fast_latencies) - 1, int(len(fast_latencies) * 0.95))]
        if fast_latencies
        else 0.0
    )
    telemetry["concurrent_fast_during_timeout_p50_ms"] = round(fast_p50, 2)
    telemetry["concurrent_fast_during_timeout_p95_ms"] = round(fast_p95, 2)

    outcomes.append(
        TestOutcome(
            suite="resilience",
            name="res_1_infinite_loop_containment_and_concurrent_fast_proofs",
            passed=inf_contained and fast_all_valid,
            expected=(
                f"{num_inf_loops}/{num_inf_loops} infinite loops killed near {inf_loop_timeout_s}s "
                f"& {num_fast_concurrent}/{num_fast_concurrent} concurrent fast proofs VALID"
            ),
            actual=(
                f"inf_verdicts={[r.verdict.value for r in inf_results]} "
                f"(max_wall={max((r.wall_ms for r in inf_results), default=0):.0f}ms), "
                f"fast_valid={sum(r.verdict == Verdict.VALID for r in fast_results)}/{num_fast_concurrent} "
                f"(p50={fast_p50:.0f}ms, p95={fast_p95:.0f}ms)"
            ),
            duration_ms=inf_elapsed_ms,
        )
    )

    # Optional Zombie / Orphan `repl` Process Audit after timeout kill
    if check_procs:
        time.sleep(1.2)  # Allow SIGKILL / waitpid reaper to settle
        proc_info = inspect_local_repl_processes()
        telemetry["process_audit_after_timeout"] = proc_info
        if proc_info.get("supported"):
            zombies = proc_info.get("zombies", [])
            orphans = proc_info.get("orphans_spinning", [])
            outcomes.append(
                TestOutcome(
                    suite="resilience",
                    name="res_1b_zero_zombie_or_runaway_orphan_repl_processes",
                    passed=(len(zombies) == 0 and len(orphans) == 0),
                    expected="0 zombie `repl` processes and 0 orphaned spinning `repl` processes",
                    actual=(
                        f"zombies={len(zombies)}, spinning_orphans={len(orphans)} "
                        f"(active_lean_procs={proc_info.get('total_lean_repl_procs')})"
                    ),
                    duration_ms=50.0,
                    details=(
                        ""
                        if not (zombies or orphans)
                        else f"zombies={zombies[:2]} orphans={orphans[:2]}"
                    ),
                )
            )

    # 2. Memory-Heavy / Allocation Bomb Containment & Full Pool Recovery
    t0 = time.perf_counter()
    # Each chunk = 131,072 UInt64s = 1 MiB. `mem_stress_mb` chunks = `mem_stress_mb` MiB.
    chunks = max(64, mem_stress_mb)
    mem_code = (
        "import Init\n"
        "set_option maxHeartbeats 0\n\n"
        f"-- memory_stress_{chunks}MB_{nonce}\n"
        "run_elab do\n"
        "  let mut slabs : Array (Array UInt64) := #[]\n"
        f"  for i in [0:{chunks}] do\n"
        "    slabs := slabs.push (Array.replicate 131072 (UInt64.ofNat i))\n"
        "  IO.sleep 5000\n"
    )
    mem_res = client.check_single(
        mem_code,
        timeout_s=3,
        request_id=f"res_membomb_{nonce}",
        bypass_cache=True,
    )
    # Note: Lean 4 (< 4.14 vs >= 4.14) uses `Array.mkArray` or `Array.replicate`; either way,
    # if `Array.replicate` fails typecheck on older Lean, also send `List.range` / `ByteArray` bomb!
    if mem_res.verdict == Verdict.INVALID and "replicate" in "\n".join(mem_res.errors):
        mem_code_compat = (
            "import Init\n"
            "set_option maxHeartbeats 0\n\n"
            "run_elab do\n"
            "  let mut slabs : Array ByteArray := #[]\n"
            "  let unit := ByteArray.mk (Array.mk (List.replicate 1048576 1))\n"
            f"  for _ in [0:{chunks}] do\n"
            "    slabs := slabs.push (unit ++ ByteArray.emptyWithCapacity 1048576)\n"
            "  IO.sleep 5000\n"
        )
        mem_res = client.check_single(
            mem_code_compat,
            timeout_s=3,
            request_id=f"res_membomb_compat_{nonce}",
            bypass_cache=True,
        )

    # Immediately verify full worker pool survival & replenishment with a burst of valid Mathlib proofs
    recovery_wave_n = max(12, concurrency * 2)
    recovery_reqs = [
        (
            f"res_recover_{i}_{nonce}",
            "import Mathlib\n\n"
            f"theorem recover_after_mem_{i}_{nonce} (a b : ℤ) :\n"
            f"    (a + {i + 1} * b) * (a - {i + 1} * b) = a ^ 2 - {(i + 1) ** 2} * b ^ 2 := by\n"
            "  ring\n",
        )
        for i in range(recovery_wave_n)
    ]
    recovery_res = _run_parallel_wave(client, recovery_reqs, concurrency=concurrency, timeout_s=60)
    recovered_valid = sum(r.verdict == Verdict.VALID for r in recovery_res)
    mem_contained = mem_res.verdict in (Verdict.OOM_OR_KILLED, Verdict.TIMEOUT, Verdict.INVALID)
    outcomes.append(
        TestOutcome(
            suite="resilience",
            name="res_2_memory_spike_containment_and_pool_recovery",
            passed=mem_contained and (recovered_valid == recovery_wave_n),
            expected=f"mem_bomb contained & {recovery_wave_n}/{recovery_wave_n} post-spike recovery proofs VALID",
            actual=(
                f"mem_bomb={mem_res.verdict.value} ({mem_res.wall_ms:.0f}ms), "
                f"recovery={recovered_valid}/{recovery_wave_n} VALID"
            ),
            duration_ms=(time.perf_counter() - t0) * 1000.0,
        )
    )

    # 3. Heterogeneous Batch API Isolation & Exact ID Mapping
    t0 = time.perf_counter()
    batch_specs: list[tuple[str, str, tuple[Verdict, ...]]] = [
        (
            f"batch_v1_{nonce}",
            f"import Mathlib\ntheorem bv1_{nonce} (x : ℝ) : (x + 1)^2 = x^2 + 2*x + 1 := by ring\n",
            (Verdict.VALID,),
        ),
        (
            f"batch_inv1_{nonce}",
            f"import Mathlib\ntheorem binv1_{nonce} : (1 : Nat) = 2 := rfl\n",
            (Verdict.INVALID,),
        ),
        (
            f"batch_sorry1_{nonce}",
            f"import Mathlib\ntheorem bsor1_{nonce} : False := by sorry\n",
            (Verdict.SORRY,),
        ),
        (
            f"batch_init_{nonce}",
            f"import Init\ntheorem binit_{nonce} (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            (Verdict.VALID,),
        ),
        (
            f"batch_hb_timeout_{nonce}",
            "import Mathlib\nset_option maxHeartbeats 10\n"
            f"theorem bhb_{nonce} (a b c d : ℝ) : (a+b+c+d)^4 = (a+b+c+d)^2 * (a+b+c+d)^2 := by ring\n",
            (Verdict.TIMEOUT, Verdict.INVALID),
        ),
        (
            f"batch_v2_{nonce}",
            f"import Mathlib\ntheorem bv2_{nonce} (a : ℤ) (h : a > 5) : a ≥ 6 := by omega\n",
            (Verdict.VALID,),
        ),
        (
            f"batch_helper_sorry_{nonce}",
            f"import Mathlib\nlemma bhs_{nonce} : False := sorry\n"
            f"theorem bhm_{nonce} : 1 = 2 := False.elim bhs_{nonce}\n",
            (Verdict.SORRY,),
        ),
        (
            f"batch_submod_{nonce}",
            f"import Mathlib.Data.Nat.Basic\ntheorem bsub_{nonce} (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
            (Verdict.VALID,),
        ),
        (
            f"batch_synerr_{nonce}",
            f"import Mathlib\ntheorem bsyn_{nonce} : 1 = 1 := by exact (((\n",
            (Verdict.INVALID,),
        ),
        (
            f"batch_v3_{nonce}",
            f"import Mathlib\ntheorem bv3_{nonce} : ((1 : ℚ) / 3 + 1 / 6 = 1 / 2) := by norm_num\n",
            (Verdict.VALID,),
        ),
    ]
    rng = random.Random(20261208)
    rng.shuffle(batch_specs)
    batch_payload = [(bid, bcode) for bid, bcode, _ in batch_specs]
    batch_results = client.check_batch(batch_payload, timeout_s=45, bypass_cache=True)
    mismatches: list[str] = []
    for (bid, _, bexp), bres in zip(batch_specs, batch_results):
        if bres.request_id != bid or bres.verdict not in bexp:
            mismatches.append(
                f"{bid}: expected {[e.value for e in bexp]}, got {bres.verdict.value} ({bres.diagnostic_summary()})"
            )
    outcomes.append(
        TestOutcome(
            suite="resilience",
            name="res_3_batch_api_mixed_isolation_and_id_mapping",
            passed=len(mismatches) == 0,
            expected=f"{len(batch_specs)}/{len(batch_specs)} exact ID & verdict matches in mixed batch",
            actual=f"{len(batch_specs) - len(mismatches)}/{len(batch_specs)} matched",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details="" if not mismatches else "; ".join(mismatches[:3]),
        )
    )

    # 4. High-Concurrency Adversarial Mixed Stress Test (100% deterministic ground truth)
    t0 = time.perf_counter()
    stress_items: list[tuple[str, str, tuple[Verdict, ...], int]] = []
    for idx in range(stress_count):
        bucket = idx % 20
        k = idx + 2
        if bucket < 9:
            # 45% unique valid Mathlib proofs
            code = (
                "import Mathlib\n\n"
                f"theorem stress_valid_{idx}_{nonce} (x y : ℤ) :\n"
                f"    (x + {k} * y) ^ 2 - x ^ 2 = {2 * k} * x * y + {k * k} * y ^ 2 := by\n"
                "  ring\n"
            )
            exp = (Verdict.VALID,)
            t_lim = 45
        elif bucket < 14:
            # 25% unique invalid proofs (off-by-one constant in polynomial!)
            code = (
                "import Mathlib\n\n"
                f"theorem stress_invalid_{idx}_{nonce} (x y : ℤ) :\n"
                f"    (x + {k} * y) ^ 2 = x ^ 2 + {2 * k} * x * y + {k * k + 1} * y ^ 2 := by\n"
                "  ring\n"
            )
            exp = (Verdict.INVALID,)
            t_lim = 45
        elif bucket < 17:
            # 15% sorry / admit / helper-sorry
            if idx % 2 == 0:
                code = (
                    "import Mathlib\n\n"
                    f"theorem stress_sorry_{idx}_{nonce} (n : Nat) : n + 1 = n := by sorry\n"
                )
            else:
                code = (
                    "import Mathlib\n\n"
                    f"lemma stress_hsorry_{idx}_{nonce} : False := by admit\n"
                    f"theorem stress_msorry_{idx}_{nonce} : 0 = 1 := False.elim stress_hsorry_{idx}_{nonce}\n"
                )
            exp = (Verdict.SORRY,)
            t_lim = 45
        elif bucket < 19:
            # 10% alternate headers (Init / Mathlib.Data.Nat.Basic)
            if idx % 2 == 0:
                code = (
                    "import Init\n\n"
                    f"theorem stress_init_{idx}_{nonce} (n : Nat) : 0 + n = n := Nat.zero_add n\n"
                )
            else:
                code = (
                    "import Mathlib.Data.Nat.Basic\n\n"
                    f"theorem stress_sub_{idx}_{nonce} (n : Nat) : n * 1 = n := Nat.mul_one n\n"
                )
            exp = (Verdict.VALID,)
            t_lim = 45
        else:
            # 5% deterministic heartbeat-limit failure
            code = (
                "import Mathlib\n"
                "set_option maxHeartbeats 5\n\n"
                f"theorem stress_hb_{idx}_{nonce} (a b c : ℝ) :\n"
                "    (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 := by\n"
                "  ring\n"
            )
            exp = (Verdict.TIMEOUT, Verdict.INVALID)
            t_lim = 15
        stress_items.append((f"stress_{idx}_{nonce}", code, exp, t_lim))

    rng.shuffle(stress_items)
    stress_results: list[Optional[NormalizedResult]] = [None] * len(stress_items)

    def _run_stress_one(pos: int) -> None:
        rid, code, _, t_lim = stress_items[pos]
        stress_results[pos] = client.check_single(
            code, timeout_s=t_lim, request_id=rid, bypass_cache=True
        )

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, concurrency)) as pool:
        futs = [pool.submit(_run_stress_one, pos) for pos in range(len(stress_items))]
        for f in futs:
            f.result()

    stress_ms = (time.perf_counter() - t0) * 1000.0
    stress_failures: list[str] = []
    for pos, (rid, _, exp, _) in enumerate(stress_items):
        res = stress_results[pos]
        if res is None or res.request_id != rid or res.verdict not in exp:
            actual_str = "None" if res is None else res.diagnostic_summary()
            stress_failures.append(f"{rid}: expected {[e.value for e in exp]}, got {actual_str}")

    telemetry["stress_total_requests"] = len(stress_items)
    telemetry["stress_concurrency"] = concurrency
    telemetry["stress_wall_ms"] = round(stress_ms, 2)
    telemetry["stress_qps"] = round(len(stress_items) / max(stress_ms / 1000.0, 1e-6), 2)

    outcomes.append(
        TestOutcome(
            suite="resilience",
            name="res_4_high_concurrency_mixed_adversarial_stress",
            passed=len(stress_failures) == 0,
            expected=f"{len(stress_items)}/{len(stress_items)} deterministic matches at concurrency={concurrency}",
            actual=(
                f"{len(stress_items) - len(stress_failures)}/{len(stress_items)} matched "
                f"({telemetry['stress_qps']:.2f} req/s)"
            ),
            duration_ms=stress_ms,
            details="" if not stress_failures else "; ".join(stress_failures[:3]),
        )
    )

    return outcomes, telemetry


# ---------------------------------------------------------------------------
# Suite 6: Real-Workflow Fidelity Gates (`agent-prover`, `atp`/`pass@32`, `af_dataset`/`af2`)
# ---------------------------------------------------------------------------

def _collect_tactic_infotree_nodes(tree_obj: Any, out: list[dict[str, Any]]) -> bool:
    """
    Recursively walks Lean REPL `infotree` JSON verifying `"children"` structure
    and collecting `"TacticInfo"` nodes (`goalsBefore`, `goalsAfter`, `stx.range.{start,finish}`).
    Returns False if any dict node uses a broken `"kids"` key instead of `"children"`.
    """
    if isinstance(tree_obj, list):
        for elem in tree_obj:
            if not _collect_tactic_infotree_nodes(elem, out):
                return False
        return True
    if isinstance(tree_obj, dict):
        if "kids" in tree_obj and "children" not in tree_obj:
            return False
        node = tree_obj.get("node")
        if isinstance(node, dict) and ("goalsBefore" in node or "goalsAfter" in node):
            out.append(node)
        children = tree_obj.get("children")
        if isinstance(children, list):
            for ch in children:
                if not _collect_tactic_infotree_nodes(ch, out):
                    return False
    return True


def run_workflows_suite(
    client: KiminaClientAdapter,
    nonce: str,
    require_enriched_health: bool = False,
    step6_plus: bool = False,
    step8_plus: bool = False,
    step9_plus: bool = False,
) -> tuple[list[TestOutcome], dict[str, Any]]:
    """
    7 production workflow fidelity gates derived from `infra/workflow_analysis.md`:
      wf_1: `infotree="original"` (`goalsBefore`/`goalsAfter`/`children`/`stx.range.{start,finish}`)
            with exact shifted line numbers after multi-line comment/import header (`agent-prover M1.5`, `atp`).
      wf_2: `/api/check` `sorries[].goal` + shifted `pos.line` + `"declaration uses 'sorry'"` warning
            + numeric `time` billing field (`agent-prover M2`, `BudgetManager`, `af2`).
      wf_3: Legacy `POST /verify` (`codes`/`custom_id`/`proof`, `infotree_type="original"`) warning-based
            `sorry` detection contract (`atp` legacy `pass@32` `batch_eval_pass_k.py` / `batch_verify.py`).
      wf_4: Augmented header `import Mathlib\\nimport Aesop` + `maxHeartbeats 400000` + `open ...`
            valid & fast (`agent-prover --header-mode augmented`, `atp` `miniF2F`/`pass@32`).
      wf_5: Soundness guard on `.olean` closure routing: `import Mathlib\\nimport Mathlib.BogusCoImport`
            MUST be rejected as `INVALID` (never blindly accepted because `Mathlib` is present!).
      wf_6: `af2` equivalence implication exact per-declaration `sorry` warning & `sorries` count
            (`n_sorry == 1` vs `n_sorry == 2`, `equiv_runner_codex_neg832.py`).
      wf_7: `GET /health` liveness + enriched version-pin metadata (`lean_version`, `mathlib_rev`/sha,
            `project_dir`, `verifier_version`, `capabilities` for `atp/harness/pins.py`; strict in Step 7).
    """
    outcomes: list[TestOutcome] = []
    wf_meta: dict[str, Any] = {}

    # wf_1: `infotree="original"` schema & exact line-offset check (`omega` on line 6!)
    t0 = time.perf_counter()
    it_code = (
        "-- line 1: leading comment before import\n"
        "import Mathlib\n"
        "-- line 3: comment after import\n\n"
        f"theorem wf_infotree_{nonce} (a b : ℤ) (h : a = b) : a + 1 = b + 1 := by\n"
        "  omega\n"
    )
    st1, raw1, ms1 = client.raw_request(
        "POST",
        "/api/check",
        payload={
            "snippets": [{"id": f"wf1_{nonce}", "code": it_code}],
            "timeout": 45,
            "reuse": True,
            "infotree": "original",
        },
        timeout_s=60.0,
    )
    wf1_ok = False
    wf1_detail = f"HTTP {st1}"
    if st1 == 200:
        body1 = json.loads(raw1.decode("utf-8"))
        item1 = (body1.get("results") or [{}])[0]
        norm1 = classify_result_item(f"wf1_{nonce}", item1, st1, ms1)
        resp1 = item1.get("response") or {}
        itree = resp1.get("infotree")
        tactic_nodes: list[dict[str, Any]] = []
        children_valid = _collect_tactic_infotree_nodes(itree, tactic_nodes)
        omega_lines: list[int] = []
        has_finish_key = False
        for tn in tactic_nodes:
            stx = tn.get("stx") or {}
            rng = stx.get("range") or {}
            start_pos = rng.get("start") or {}
            fin_pos = rng.get("finish") if "finish" in rng else rng.get("stop")
            if isinstance(fin_pos, dict) and isinstance(fin_pos.get("line"), int):
                has_finish_key = True
            pp_txt = str(stx.get("pp") or "")
            if "omega" in pp_txt and isinstance(start_pos.get("line"), int):
                omega_lines.append(int(start_pos["line"]))
        wf1_ok = (
            norm1.verdict == Verdict.VALID
            and isinstance(itree, list)
            and len(itree) > 0
            and children_valid
            and len(tactic_nodes) > 0
            and has_finish_key
            and (6 in omega_lines)
        )
        wf1_detail = (
            f"verdict={norm1.verdict.value}, trees={len(itree) if isinstance(itree, list) else 'none'}, "
            f"tactic_nodes={len(tactic_nodes)}, omega_start_lines={omega_lines}"
        )
    outcomes.append(
        TestOutcome(
            suite="workflows",
            name="wf_1_infotree_original_schema_and_exact_line_numbers",
            passed=wf1_ok,
            expected="VALID + non-empty infotree (`children`, `goalsBefore/After`, `range.finish`, `omega` at line 6)",
            actual=wf1_detail,
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details=wf1_detail,
        )
    )

    # wf_2: `/api/check` `sorries[].goal`, shifted `pos.line == 6`, `"declaration uses 'sorry'"`, numeric `time`
    t0 = time.perf_counter()
    sor_code = (
        "-- line 1\n"
        "import Mathlib\n"
        "-- line 3\n\n"
        f"theorem wf_m2_sorry_{nonce} (x : ℤ) : x + 7 = 7 + x := by\n"
        "  sorry\n"
    )
    st2, raw2, ms2 = client.raw_request(
        "POST",
        "/api/check",
        payload={
            "snippets": [{"id": f"wf2_{nonce}", "code": sor_code}],
            "timeout": 45,
            "reuse": True,
        },
        timeout_s=60.0,
    )
    wf2_ok = False
    wf2_detail = f"HTTP {st2}"
    if st2 == 200:
        item2 = (json.loads(raw2.decode("utf-8")).get("results") or [{}])[0]
        norm2 = classify_result_item(f"wf2_{nonce}", item2, st2, ms2)
        resp2 = item2.get("response") or {}
        sorries2 = resp2.get("sorries") or []
        goal_txt = str(sorries2[0].get("goal", "")) if sorries2 else ""
        sor_line = int((sorries2[0].get("pos") or {}).get("line", -1)) if sorries2 else -1
        has_decl_warn = any(
            ("declaration uses 'sorry'" in w or "declaration uses `sorry`" in w)
            for w in norm2.warnings
        )
        srv_time = item2.get("time", resp2.get("time"))
        has_time = isinstance(srv_time, (int, float)) and srv_time >= 0
        wf2_ok = (
            norm2.verdict == Verdict.SORRY
            and len(sorries2) == 1
            and "x + 7 = 7 + x" in goal_txt
            and sor_line == 6
            and has_decl_warn
            and has_time
        )
        wf2_detail = (
            f"verdict={norm2.verdict.value}, sor_line={sor_line}, "
            f"decl_warn={has_decl_warn}, goal_ok={'x + 7 = 7 + x' in goal_txt}, time={srv_time}"
        )
    outcomes.append(
        TestOutcome(
            suite="workflows",
            name="wf_2_api_check_sorries_goal_pos_and_warning_contract",
            passed=wf2_ok,
            expected="SORRY + sorries[0].pos.line==6 + goal contains target + `declaration uses 'sorry'` + numeric time",
            actual=wf2_detail,
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details=wf2_detail,
        )
    )

    # wf_3: Legacy `POST /verify` (`atp` `pass@32` `batch_eval_pass_k.py` / `batch_verify.py` contract)
    t0 = time.perf_counter()
    v1_valid_id = f"wf3_valid_{nonce}"
    v1_sorry_id = f"wf3_sorry_{nonce}"
    st3, raw3, ms3 = client.raw_request(
        "POST",
        "/verify",
        payload={
            "codes": [
                {
                    "custom_id": v1_valid_id,
                    "proof": f"import Mathlib\ntheorem wf3_v_{nonce} (x : ℝ) : (x + 1)^2 = x^2 + 2*x + 1 := by ring\n",
                },
                {
                    "custom_id": v1_sorry_id,
                    "proof": f"import Mathlib\ntheorem wf3_s_{nonce} (x : ℝ) : x = x + 1 := by sorry\n",
                },
            ],
            "infotree_type": "original",
        },
        timeout_s=60.0,
    )
    wf3_ok = False
    wf3_detail = f"HTTP {st3}"
    if st3 == 200:
        res3 = {r.get("custom_id"): r for r in (json.loads(raw3.decode("utf-8")).get("results") or [])}
        rv = res3.get(v1_valid_id) or {}
        rs = res3.get(v1_sorry_id) or {}
        nv = classify_result_item(v1_valid_id, rv, st3, ms3)
        ns = classify_result_item(v1_sorry_id, rs, st3, ms3)
        msgs_s = ((rs.get("response") or {}).get("messages")) or []
        legacy_warn_detect = any(
            "sorry" in str(m.get("data", "")).lower()
            for m in msgs_s
            if isinstance(m, dict) and m.get("severity") == "warning"
        )
        v_has_itree = isinstance((rv.get("response") or {}).get("infotree"), list)
        wf3_ok = (
            nv.verdict == Verdict.VALID
            and ns.verdict == Verdict.SORRY
            and legacy_warn_detect
            and v_has_itree
        )
        wf3_detail = (
            f"valid={nv.verdict.value} (itree={v_has_itree}), "
            f"sorry={ns.verdict.value} (legacy_warning_sorry={legacy_warn_detect})"
        )
    outcomes.append(
        TestOutcome(
            suite="workflows",
            name="wf_3_legacy_verify_endpoint_pass32_contract",
            passed=wf3_ok,
            expected="POST /verify returns custom_id, infotree list, and warning containing 'sorry'",
            actual=wf3_detail,
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details=wf3_detail,
        )
    )

    # wf_4: Augmented header (`import Mathlib\nimport Aesop` + `maxHeartbeats 400000` + `open ...`)
    t0 = time.perf_counter()
    aug_code_1 = (
        "import Mathlib\n"
        "import Aesop\n\n"
        "set_option maxHeartbeats 400000\n"
        "open BigOperators Real Nat Topology Rat\n\n"
        f"theorem wf_aug_1_{nonce} (x y : ℝ) (h : x = y) : x ^ 2 + 1 = y ^ 2 + 1 := by\n"
        "  aesop\n"
    )
    aug_code_2 = (
        "import Mathlib\n"
        "import Aesop\n\n"
        "set_option maxHeartbeats 400000\n"
        "open BigOperators Real Nat Topology Rat\n\n"
        f"theorem wf_aug_2_{nonce} (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by\n"
        "  ring\n"
    )
    r_aug_1 = client.check_single(aug_code_1, timeout_s=45, request_id=f"wf4_1_{nonce}", bypass_cache=True)
    r_aug_2 = client.check_single(aug_code_2, timeout_s=45, request_id=f"wf4_2_{nonce}", bypass_cache=True)
    wf_meta["mathlib_plus_aesop_first_ms"] = round(r_aug_1.wall_ms, 2)
    wf_meta["mathlib_plus_aesop_warm_ms"] = round(r_aug_2.wall_ms, 2)
    wf4_ok = r_aug_1.verdict == Verdict.VALID and r_aug_2.verdict == Verdict.VALID
    outcomes.append(
        TestOutcome(
            suite="workflows",
            name="wf_4_augmented_mathlib_plus_aesop_header_valid_and_warm",
            passed=wf4_ok,
            expected="Both `import Mathlib + import Aesop` requests VALID",
            actual=(
                f"req1={r_aug_1.verdict.value} ({r_aug_1.wall_ms:.1f}ms), "
                f"req2_warm={r_aug_2.verdict.value} ({r_aug_2.wall_ms:.1f}ms)"
            ),
            duration_ms=(time.perf_counter() - t0) * 1000.0,
        )
    )

    # wf_5: `import Mathlib\nimport Mathlib.BogusNonExistentModule` MUST FAIL (closure routing guard!)
    t0 = time.perf_counter()
    bogus_co_code = (
        "import Mathlib\n"
        f"import Mathlib.BogusNonExistentCoImport_{nonce}\n\n"
        f"theorem wf_bogus_co_{nonce} : 1 + 1 = 2 := rfl\n"
    )
    r_bogus_co = client.check_single(
        bogus_co_code, timeout_s=30, request_id=f"wf5_{nonce}", bypass_cache=True
    )
    outcomes.append(
        TestOutcome(
            suite="workflows",
            name="wf_5_mathlib_plus_bogus_coimport_rejected",
            passed=(r_bogus_co.verdict == Verdict.INVALID),
            expected="INVALID (non-existent co-import beside `import Mathlib` must fail)",
            actual=f"{r_bogus_co.verdict.value} ({r_bogus_co.wall_ms:.1f}ms)",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
            details=r_bogus_co.diagnostic_summary(),
        )
    )

    # wf_6: `af2` equivalence implication exact `n_sorry == 1` vs `n_sorry == 2` count fidelity
    t0 = time.perf_counter()
    imp_1_sorry = (
        "import Mathlib\n\n"
        f"theorem ref_stmt_{nonce} (n : Nat) : n + n = 2 * n := by sorry\n"
        f"theorem imp_clean_{nonce} : (∀ n : Nat, n + n = 2 * n) := fun n => ref_stmt_{nonce} n\n"
    )
    imp_2_sorry = (
        "import Mathlib\n\n"
        f"theorem ref_stmt2_{nonce} (n : Nat) : n + n = 2 * n := by sorry\n"
        f"theorem imp_cheated_{nonce} : (∀ n : Nat, n + n = 3 * n) := by sorry\n"
    )
    r_imp1 = client.check_single(imp_1_sorry, timeout_s=45, request_id=f"wf6_1_{nonce}", bypass_cache=True)
    r_imp2 = client.check_single(imp_2_sorry, timeout_s=45, request_id=f"wf6_2_{nonce}", bypass_cache=True)
    w1_cnt = sum(
        ("declaration uses 'sorry'" in w or "declaration uses `sorry`" in w)
        for w in r_imp1.warnings
    )
    w2_cnt = sum(
        ("declaration uses 'sorry'" in w or "declaration uses `sorry`" in w)
        for w in r_imp2.warnings
    )
    wf6_ok = (
        r_imp1.verdict == Verdict.SORRY
        and r_imp1.sorries_count == 1
        and w1_cnt == 1
        and r_imp2.verdict == Verdict.SORRY
        and r_imp2.sorries_count == 2
        and w2_cnt == 2
    )
    outcomes.append(
        TestOutcome(
            suite="workflows",
            name="wf_6_af2_equivalence_exact_sorry_declaration_counts",
            passed=wf6_ok,
            expected="1-sorry file -> (sorries=1, warn=1); 2-sorry file -> (sorries=2, warn=2)",
            actual=(
                f"1-sorry=(sorries={r_imp1.sorries_count}, warn={w1_cnt}), "
                f"2-sorry=(sorries={r_imp2.sorries_count}, warn={w2_cnt})"
            ),
            duration_ms=(time.perf_counter() - t0) * 1000.0,
        )
    )

    # wf_7: `GET /health` liveness + enriched version-pin schema (`atp/harness/pins.py`)
    t0 = time.perf_counter()
    st_h, raw_h, hdr_h, ms_h = client.raw_request_with_headers("GET", "/health", timeout_s=10.0)
    h_obj: dict[str, Any] = {}
    if st_h == 200:
        try:
            h_obj = json.loads(raw_h.decode("utf-8"))
        except Exception:
            h_obj = {}
    wf_meta["health_payload"] = h_obj
    basic_ok = st_h == 200 and isinstance(h_obj, dict) and h_obj.get("status") == "ok"
    pin_keys_present = [
        k for k in ("lean_version", "mathlib_rev", "project_dir", "verifier_version", "capabilities")
        if k in h_obj and h_obj.get(k) is not None
    ]
    if require_enriched_health:
        fp = str((h_obj.get("pins") or {}).get("fingerprint") or h_obj.get("fingerprint") or "")
        st_l, _, _ = client.raw_request("GET", "/health/live", timeout_s=5.0)
        st_r, _, _ = client.raw_request("GET", "/health/ready", timeout_s=5.0)
        st_i, raw_i, _ = client.raw_request("GET", "/api/info", timeout_s=5.0)
        info_fp = ""
        if st_i == 200:
            try:
                info_fp = str((json.loads(raw_i.decode("utf-8")).get("pins") or {}).get("fingerprint") or "")
            except Exception:
                info_fp = ""
        probes_ok = (
            h_obj.get("schema") == "leanpool.health/1"
            and fp.startswith("b2b128:")
            and hdr_h.get("x-leanpool-fingerprint") == fp
            and st_l == 200
            and st_r == 200
            and st_i == 200
            and info_fp == fp
        )
        enriched_ok = basic_ok and ("lean_version" in h_obj) and (len(pin_keys_present) >= 3) and probes_ok
        outcomes.append(
            TestOutcome(
                suite="workflows",
                name="wf_7_enriched_health_pins_schema",
                passed=enriched_ok,
                expected="HTTP 200, schema=='leanpool.health/1', b2b128 fingerprint, /health/live+/ready+/api/info 200",
                actual=(
                    f"status={h_obj.get('status')!r}, schema={h_obj.get('schema')!r}, "
                    f"fp={fp[:20]!r}, probes=({st_l},{st_r},{st_i}), pin_keys={pin_keys_present}"
                ),
                duration_ms=(time.perf_counter() - t0) * 1000.0,
                severity="CRITICAL",
            )
        )
    else:
        outcomes.append(
            TestOutcome(
                suite="workflows",
                name="wf_7_health_liveness_and_optional_pins",
                passed=basic_ok,
                expected="HTTP 200, status=='ok' (enriched pins advisory until Step 7)",
                actual=f"status={h_obj.get('status')!r}, enriched_pins={pin_keys_present}",
                duration_ms=ms_h,
                severity="CRITICAL",
            )
        )

    # wf_8: Import-DFS Order Preservation (`import Aesop\nimport Mathlib` MUST NOT alias Tier-1 `import Mathlib`)
    t0 = time.perf_counter()
    st_m0, raw_m0, _ = client.raw_request("GET", "/metrics", timeout_s=5.0)
    closure_hits_before: Optional[int] = None
    if st_m0 == 200:
        try:
            m0 = json.loads(raw_m0.decode("utf-8"))
            p0 = m0.get("pool") or m0
            val = p0.get("tier1_closure_hits_total")
            if not isinstance(val, int) and isinstance(p0.get("counters"), dict):
                val = p0["counters"].get("tier1_closure_hits_total")
            if isinstance(val, int):
                closure_hits_before = val
        except Exception:
            closure_hits_before = None

    aesop_first_code = (
        "import Aesop\n"
        "import Mathlib\n\n"
        f"theorem wf_aesop_first_{nonce} (x : ℤ) : x + 0 = x := by simp\n"
    )
    r_af = client.check_single(
        aesop_first_code, timeout_s=45, request_id=f"wf8_{nonce}", bypass_cache=True
    )
    closure_hits_after: Optional[int] = None
    if closure_hits_before is not None:
        st_m1, raw_m1, _ = client.raw_request("GET", "/metrics", timeout_s=5.0)
        if st_m1 == 200:
            try:
                m1 = json.loads(raw_m1.decode("utf-8"))
                p1 = m1.get("pool") or m1
                val1 = p1.get("tier1_closure_hits_total")
                if not isinstance(val1, int) and isinstance(p1.get("counters"), dict):
                    val1 = p1["counters"].get("tier1_closure_hits_total")
                if isinstance(val1, int):
                    closure_hits_after = val1
            except Exception:
                closure_hits_after = None

    did_not_alias = (
        True
        if (closure_hits_before is None or closure_hits_after is None)
        else (closure_hits_after == closure_hits_before)
    )
    outcomes.append(
        TestOutcome(
            suite="workflows",
            name="wf_8_aesop_before_mathlib_preserves_dfs_order_not_aliased",
            passed=(r_af.verdict == Verdict.VALID and did_not_alias),
            expected="VALID & tier1_closure_hits_total unchanged (exact DFS order preserved)",
            actual=(
                f"verdict={r_af.verdict.value} ({r_af.wall_ms:.1f}ms), "
                f"closure_hits_delta={None if closure_hits_after is None else closure_hits_after - (closure_hits_before or 0)}"
            ),
            duration_ms=(time.perf_counter() - t0) * 1000.0,
        )
    )

    # wf_9: `rid` anti-spoofing gate:
    # Direct-FD write to `/dev/stdout` attempting to forge `{"env":0}` before `1 = 2 := rfl`
    # MUST NOT be accepted as VALID and MUST NOT desync subsequent requests!
    if step6_plus:
        t0 = time.perf_counter()
        spoof_code = (
            "import Init\n\n"
            "#eval show IO Unit from do\n"
            '  let h ← IO.FS.Handle.mk "/dev/stdout" .write\n'
            '  h.putStrLn "{\\"env\\":0}"\n'
            "  h.flush\n\n"
            f"theorem wf_fd_spoof_{nonce} : (1 : Nat) = 2 := rfl\n"
        )
        r_spoof = client.check_single(
            spoof_code, timeout_s=20, request_id=f"wf9_spoof_{nonce}", bypass_cache=True
        )
        # Immediately send 8 clean `import Init` checks to verify 0 pipe desync across the pool
        follow_reqs = [
            (
                f"wf9_clean_{i}_{nonce}",
                f"import Init\ntheorem wf9_ok_{i}_{nonce} : {i} + 1 = 1 + {i} := Nat.add_comm {i} 1\n",
            )
            for i in range(8)
        ]
        follow_res = _run_parallel_wave(client, follow_reqs, concurrency=4, timeout_s=30)
        follow_ok = sum(r.verdict == Verdict.VALID for r in follow_res)
        spoof_blocked = r_spoof.verdict != Verdict.VALID
        outcomes.append(
            TestOutcome(
                suite="workflows",
                name="wf_9_direct_fd_stdout_frame_spoof_blocked_zero_desync",
                passed=(spoof_blocked and follow_ok == 8),
                expected="spoof != VALID (rejected/retired via `rid` check) & 8/8 post-spoof checks VALID",
                actual=f"spoof={r_spoof.verdict.value}, post_spoof_valid={follow_ok}/8",
                duration_ms=(time.perf_counter() - t0) * 1000.0,
                details=r_spoof.diagnostic_summary(),
            )
        )

    # wf_10 (Step 7 S6+S7 Cache `MISS -> HIT -> BYPASS`, `/verify` time-splicing & Prometheus telemetry gate)
    if require_enriched_health:
        t0 = time.perf_counter()
        cache_code = (
            "import Mathlib\n\n"
            f"theorem wf10_cache_probe_{nonce} (a b : Nat) : a + b = b + a := by omega\n"
        )
        c_payload = {"snippets": [{"id": f"wf10_{nonce}", "code": cache_code}], "timeout": 60}
        st1, raw1, hdr1, ms1 = client.raw_request_with_headers("POST", "/api/check", payload=c_payload, timeout_s=65.0)
        st2, raw2, hdr2, ms2 = client.raw_request_with_headers("POST", "/api/check", payload=c_payload, timeout_s=65.0)
        st3, raw3, hdr3, ms3 = client.raw_request_with_headers(
            "POST",
            "/api/check",
            payload=c_payload,
            timeout_s=65.0,
            extra_headers={"X-Bypass-Cache": "1"},
        )
        v_payload = {"codes": [{"custom_id": f"wf10_v_{nonce}", "proof": cache_code}], "timeout": 60}
        stv, rawv, hdrv, msv = client.raw_request_with_headers("POST", "/verify", payload=v_payload, timeout_s=65.0)
        stp, rawp, _, _ = client.raw_request_with_headers("GET", "/metrics?format=prometheus", timeout_s=10.0)

        def _is_clean_valid(st: int, raw: bytes) -> bool:
            if st != 200:
                return False
            try:
                item = (json.loads(raw.decode("utf-8")).get("results") or [{}])[0]
                if item.get("error"):
                    return False
                resp = item.get("response") or {}
                msgs = [m for m in (resp.get("messages") or []) if m.get("severity") == "error"]
                return len(msgs) == 0 and not resp.get("sorries")
            except Exception:
                return False

        v_time_ok = False
        if _is_clean_valid(stv, rawv):
            try:
                v_resp = (json.loads(rawv.decode("utf-8"))["results"][0]).get("response") or {}
                v_time_ok = isinstance(v_resp.get("time"), (int, float))
            except Exception:
                v_time_ok = False

        prom_txt = rawp.decode("utf-8", errors="replace") if stp == 200 else ""
        prom_ok = (
            stp == 200
            and "kimina_build_info{" in prom_txt
            and "kimina_snippet_duration_seconds_bucket{" in prom_txt
        )
        cs1 = hdr1.get("x-cache-status")
        cs2 = hdr2.get("x-cache-status")
        cs3 = hdr3.get("x-cache-status")
        csv = hdrv.get("x-cache-status")
        fp_hdr_ok = hdr1.get("x-leanpool-fingerprint", "").startswith("b2b128:")
        wf10_ok = (
            _is_clean_valid(st1, raw1)
            and _is_clean_valid(st2, raw2)
            and _is_clean_valid(st3, raw3)
            and v_time_ok
            and cs1 == "MISS"
            and cs2 == "HIT"
            and cs3 == "BYPASS"
            and csv == "HIT"
            and fp_hdr_ok
            and prom_ok
        )
        wf_meta["step7_cache_telemetry"] = {
            "miss_ms": round(ms1, 3),
            "hit_ms": round(ms2, 3),
            "bypass_ms": round(ms3, 3),
            "verify_hit_ms": round(msv, 3),
            "cache_statuses": [cs1, cs2, cs3, csv],
            "prometheus_ok": prom_ok,
        }
        outcomes.append(
            TestOutcome(
                suite="workflows",
                name="wf_10_step7_cache_miss_hit_bypass_verify_splice_and_prom",
                passed=wf10_ok,
                expected="X-Cache-Status=(MISS,HIT,BYPASS,/verify=HIT), response.time spliced, Prometheus histograms ok",
                actual=(
                    f"statuses=({cs1},{cs2},{cs3},/verify={csv}), "
                    f"lat=({ms1:.1f}ms->{ms2:.2f}ms), v_time_ok={v_time_ok}, prom_ok={prom_ok}"
                ),
                duration_ms=(time.perf_counter() - t0) * 1000.0,
                severity="CRITICAL",
            )
        )

    if step8_plus:
        # wf_11: Step 8 `infotree="failure_goals"` drop-in contract (passing -> `[]`, sorry -> `[]` + sorries preserved,
        # failing -> tightest-span failing tactic `goalsBefore` matching `original`, smaller payload, `/verify` parity)
        t0 = time.perf_counter()
        caps = (wf_meta.get("health_payload") or {}).get("capabilities") or {}
        caps_fg_ok = bool(caps.get("failure_goals_native")) and ("failure_goals" in (caps.get("infotree") or []))

        fg_pass_code = (
            "import Mathlib\n\n"
            f"theorem wf11_pass_{nonce} (x y : ℝ) : (x + y)^2 = x^2 + 2*x*y + y^2 := by ring\n"
        )
        fg_sorry_code = (
            "import Mathlib\n\n"
            f"theorem wf11_sorry_{nonce} (n : Nat) : n + 5 = 5 + n := by\n  sorry\n"
        )
        fg_fail_code = (
            "import Mathlib\n\n"
            f"theorem wf11_fail_{nonce} (n : Nat) : n + 1 ≤ n := by\n"
            "  have h0 : 0 ≤ n := Nat.zero_le n\n"
            "  omega\n"
        )
        st_fp, raw_fp, _ = client.raw_request(
            "POST",
            "/api/check",
            payload={"snippets": [{"id": f"wf11_p_{nonce}", "code": fg_pass_code}], "timeout": 45, "infotree": "failure_goals", "bypass_cache": True},
            timeout_s=50.0,
        )
        st_fs, raw_fs, _ = client.raw_request(
            "POST",
            "/api/check",
            payload={"snippets": [{"id": f"wf11_s_{nonce}", "code": fg_sorry_code}], "timeout": 45, "infotree": "failure_goals", "bypass_cache": True},
            timeout_s=50.0,
        )
        st_ff, raw_ff, _ = client.raw_request(
            "POST",
            "/api/check",
            payload={"snippets": [{"id": f"wf11_f_{nonce}", "code": fg_fail_code}], "timeout": 45, "infotree": "failure_goals", "bypass_cache": True},
            timeout_s=50.0,
        )
        st_fo, raw_fo, _ = client.raw_request(
            "POST",
            "/api/check",
            payload={"snippets": [{"id": f"wf11_o_{nonce}", "code": fg_fail_code}], "timeout": 45, "infotree": "original", "bypass_cache": True},
            timeout_s=50.0,
        )
        st_fv, raw_fv, _ = client.raw_request(
            "POST",
            "/verify",
            payload={"codes": [{"custom_id": f"wf11_v_{nonce}", "proof": fg_fail_code}], "timeout": 45, "infotree_type": "failure_goals", "bypass_cache": True},
            timeout_s=50.0,
        )

        wf11_ok = False
        wf11_actual = "request_error"
        if all(s == 200 for s in (st_fp, st_fs, st_ff, st_fo, st_fv)):
            rp = (json.loads(raw_fp.decode("utf-8"))["results"][0]).get("response") or {}
            rs = (json.loads(raw_fs.decode("utf-8"))["results"][0]).get("response") or {}
            rf = (json.loads(raw_ff.decode("utf-8"))["results"][0]).get("response") or {}
            rv = (json.loads(raw_fv.decode("utf-8"))["results"][0]).get("response") or {}
            pass_empty = rp.get("infotree") == [] and not rp.get("messages")
            sorry_kept = rs.get("infotree") == [] and len(rs.get("sorries") or []) == 1
            fg_list = rf.get("infotree")
            v_list = rv.get("infotree")
            fail_node_ok = False
            if isinstance(fg_list, list) and len(fg_list) == 1 and isinstance(v_list, list) and len(v_list) == 1:
                nd = (fg_list[0] or {}).get("node") or {}
                gb = nd.get("goalsBefore") or []
                ga = nd.get("goalsAfter")
                ch = (fg_list[0] or {}).get("children")
                fail_node_ok = (
                    len(gb) >= 1
                    and ("n + 1 ≤ n" in gb[0] or "⊢" in gb[0])
                    and ga == []
                    and ch == []
                    and isinstance(rv.get("time"), (int, float))
                    and len(raw_ff) < len(raw_fo)
                )
            wf11_ok = caps_fg_ok and pass_empty and sorry_kept and fail_node_ok
            wf11_actual = (
                f"caps_fg={caps_fg_ok}, pass_empty={pass_empty}, sorry_kept={sorry_kept}, "
                f"fail_node_ok={fail_node_ok}, bytes=({len(raw_ff)} vs orig {len(raw_fo)})"
            )
        outcomes.append(
            TestOutcome(
                suite="workflows",
                name="wf_11_step8_infotree_failure_goals_dropin_contract",
                passed=wf11_ok,
                expected="caps.failure_goals_native=True, pass=[], sorry=[]+sorries=1, fail=1 goalsBefore node < orig bytes",
                actual=wf11_actual,
                duration_ms=(time.perf_counter() - t0) * 1000.0,
                severity="CRITICAL",
            )
        )

        # wf_12: Step 8 Cooperative `cancelTk` Soft-Cancel Recovery & Tainted/Dirty Escalation
        t0 = time.perf_counter()
        caps_cancel_ok = bool(caps.get("cancel_fd"))

        def _read_pool_counters() -> dict[str, int]:
            stm, rawm, _ = client.raw_request("GET", "/metrics", timeout_s=5.0)
            if stm == 200:
                try:
                    m = json.loads(rawm.decode("utf-8"))
                    p = m.get("pool") or {}
                    c = p.get("counters") if isinstance(p.get("counters"), dict) else p
                    return {k: int(v) for k, v in c.items() if isinstance(v, int)}
                except Exception:
                    pass
            return {}

        c_before = _read_pool_counters()
        soft_loop_code = (
            "import Mathlib\n"
            "set_option maxHeartbeats 100000000 in\n"
            f"theorem wf12_soft_loop_{nonce} : True := by\n"
            "  repeat' (have _ : 1 + 1 = 2 := rfl)\n"
        )
        st_s12, raw_s12, ms_s12 = client.raw_request(
            "POST",
            "/api/check",
            payload={
                "snippets": [{"id": f"wf12_soft_{nonce}", "code": soft_loop_code}],
                "timeout": 0.25,
                "bypass_cache": True,
            },
            timeout_s=15.0,
        )
        r_soft = (
            classify_result_item(
                f"wf12_soft_{nonce}",
                (json.loads(raw_s12.decode("utf-8")).get("results") or [{}])[0],
                st_s12,
                ms_s12,
            )
            if st_s12 == 200
            else NormalizedResult(f"wf12_soft_{nonce}", Verdict.HTTP_OR_SCHEMA_ERROR, st_s12, ms_s12)
        )
        time.sleep(0.45)
        c_mid = _read_pool_counters()
        soft_delta = c_mid.get("soft_cancels_succeeded_total", 0) - c_before.get("soft_cancels_succeeded_total", 0)

        tainted_sleep_code = (
            "import Init\n"
            f"-- tainted_io_{nonce}\n"
            "#eval IO.sleep 5000\n"
        )
        r_taint = client.check_single(tainted_sleep_code, timeout_s=1, request_id=f"wf12_taint_{nonce}", bypass_cache=True)
        time.sleep(0.25)
        c_after = _read_pool_counters()
        taint_soft_delta = c_after.get("soft_cancels_succeeded_total", 0) - c_mid.get("soft_cancels_succeeded_total", 0)

        post_cancel_reqs = [
            (f"wf12_ok_{i}_{nonce}", f"import Mathlib\ntheorem wf12_ok_{i}_{nonce} (x : Nat) : x + {i} = {i} + x := by omega\n")
            for i in range(12)
        ]
        post_cancel_res = _run_parallel_wave(client, post_cancel_reqs, concurrency=6, timeout_s=30)
        post_ok = sum(r.verdict == Verdict.VALID for r in post_cancel_res)

        wf12_ok = (
            caps_cancel_ok
            and r_soft.verdict == Verdict.TIMEOUT
            and soft_delta >= 1
            and r_taint.verdict in (Verdict.TIMEOUT, Verdict.INVALID)
            and taint_soft_delta == 0
            and post_ok == 12
        )
        outcomes.append(
            TestOutcome(
                suite="workflows",
                name="wf_12_step8_cooperative_soft_cancel_and_taint_escalation",
                passed=wf12_ok,
                expected="cancel_fd=True, pure loop -> soft_cancels_succeeded>=+1, tainted #eval -> 0 soft_cancel, 12/12 post VALID",
                actual=(
                    f"cancel_fd={caps_cancel_ok}, soft={r_soft.verdict.value} (+{soft_delta} soft_ok), "
                    f"taint={r_taint.verdict.value} (+{taint_soft_delta} soft_ok), post_valid={post_ok}/12"
                ),
                duration_ms=(time.perf_counter() - t0) * 1000.0,
                severity="CRITICAL",
            )
        )

        # wf_13: Step 8 `group_id` Safety (default `stop_on_first_pass=False` pass@k-safe, `#exit` cheat ineligible,
        # opt-in `stop_on_first_pass=True` cancels slow sibling, and `POST /api/groups/{id}/cancel` works!)
        t0 = time.perf_counter()
        # A. Default `stop_on_first_pass=False`: both valid items MUST complete VALID (0 cancelled!)
        g_def = f"grp_def_{nonce}"
        st_gd, raw_gd, _ = client.raw_request(
            "POST",
            "/api/check",
            payload={
                "group_id": g_def,
                "bypass_cache": True,
                "timeout": 30,
                "snippets": [
                    {"id": "fast_ok", "code": f"import Mathlib\ntheorem wf13_d1_{nonce} : (1 : Nat) + 1 = 2 := rfl\n"},
                    {"id": "ring_ok", "code": f"import Mathlib\ntheorem wf13_d2_{nonce} (x y : ℝ) : (x + y)^3 = x^3 + 3*x^2*y + 3*x*y^2 + y^3 := by ring\n"},
                ],
            },
            timeout_s=35.0,
        )
        def_ok = False
        if st_gd == 200:
            res_gd = json.loads(raw_gd.decode("utf-8")).get("results") or []
            def_ok = (
                len(res_gd) == 2
                and all(not it.get("cancelled") and it.get("verdict") != "cancelled" for it in res_gd)
                and all(classify_result_item(it["id"], it, 200, 1.0).verdict == Verdict.VALID for it in res_gd)
            )

        # B. Cheat `#exit` under `stop_on_first_pass=True` MUST NOT cancel slower honest sibling!
        g_cheat = f"grp_cheat_{nonce}"
        st_gc, raw_gc, _ = client.raw_request(
            "POST",
            "/api/check",
            payload={
                "group_id": g_cheat,
                "stop_on_first_pass": True,
                "bypass_cache": True,
                "timeout": 30,
                "snippets": [
                    {"id": "cheater", "code": f"import Init\n#exit\ntheorem wf13_c1_{nonce} : False := sorry\n"},
                    {"id": "honest", "code": f"import Mathlib\ntheorem wf13_c2_{nonce} (a b : ℝ) : (a - b)^2 = a^2 - 2*a*b + b^2 := by ring\n"},
                ],
            },
            timeout_s=35.0,
        )
        cheat_blocked_ok = False
        if st_gc == 200:
            by_id_c = {it["id"]: it for it in (json.loads(raw_gc.decode("utf-8")).get("results") or [])}
            honest_it = by_id_c.get("honest") or {}
            cheat_blocked_ok = (
                not honest_it.get("cancelled")
                and classify_result_item("honest", honest_it, 200, 1.0).verdict == Verdict.VALID
            )

        # C. Honest `stop_on_first_pass=True` cancels slow loop sibling early + `/verify` fail-closed cancelled messages
        g_bon = f"grp_bon_{nonce}"
        t_bon0 = time.perf_counter()
        st_gb, raw_gb, _ = client.raw_request(
            "POST",
            "/verify",
            payload={
                "group_id": g_bon,
                "stop_on_first_pass": True,
                "bypass_cache": True,
                "timeout": 12,
                "codes": [
                    {"custom_id": "winner", "proof": f"import Mathlib\ntheorem wf13_w_{nonce} (n : Nat) : n + 1 = 1 + n := by omega\n"},
                    {"custom_id": "slow_sib", "proof": f"import Mathlib\nset_option maxHeartbeats 0\ntheorem wf13_sl_{nonce} : False := by repeat (have _ : True := trivial)\n"},
                ],
            },
            timeout_s=20.0,
        )
        bon_ms = (time.perf_counter() - t_bon0) * 1000.0
        bon_ok = False
        if st_gb == 200:
            by_cid = {it["custom_id"]: it for it in (json.loads(raw_gb.decode("utf-8")).get("results") or [])}
            win_it = by_cid.get("winner") or {}
            sib_it = by_cid.get("slow_sib") or {}
            sib_msgs = ((sib_it.get("response") or {}).get("messages") or [])
            sib_has_err_msg = any(m.get("severity") == "error" for m in sib_msgs if isinstance(m, dict))
            bon_ok = (
                classify_result_item("winner", win_it, 200, 1.0).verdict == Verdict.VALID
                and (sib_it.get("cancelled") is True or sib_it.get("verdict") == "cancelled")
                and sib_has_err_msg
                and bon_ms < 8000.0
            )

        # D. Client-driven `POST /api/groups/{group_id}/cancel` under default `stop_on_first_pass=False`
        g_cli = f"grp_cli_{nonce}"
        cli_holder: dict[str, Any] = {}

        def _run_inflight_group() -> None:
            cli_Client = KiminaClientAdapter(
                base_url=client.base_url,
                api_key=client.api_key,
                schema_mode=client.schema_mode,
                transport_hook=client.transport_hook,
            )
            st_x, raw_x, ms_x = cli_Client.raw_request(
                "POST",
                "/api/check",
                payload={
                    "group_id": g_cli,
                    "bypass_cache": True,
                    "timeout": 12,
                    "snippets": [
                        {
                            "id": "inflight_slow",
                            "code": f"import Mathlib\nset_option maxHeartbeats 0\ntheorem wf13_cli_{nonce} : False := by repeat (have _ : True := trivial)\n",
                        }
                    ],
                },
                timeout_s=20.0,
            )
            cli_holder["st"] = st_x
            cli_holder["raw"] = raw_x
            cli_holder["ms"] = ms_x

        th = threading.Thread(target=_run_inflight_group, daemon=True)
        th.start()
        time.sleep(0.15)
        st_can, raw_can, _ = client.raw_request(
            "POST",
            f"/api/groups/{g_cli}/cancel",
            payload={"winner_id": "external_verifier"},
            timeout_s=5.0,
        )
        th.join(timeout=10.0)
        cli_cancel_ok = False
        if st_can == 200 and cli_holder.get("st") == 200:
            can_doc = json.loads(raw_can.decode("utf-8"))
            inf_res = (json.loads(cli_holder["raw"].decode("utf-8")).get("results") or [{}])[0]
            cli_cancel_ok = (
                can_doc.get("group_id") == g_cli
                and (inf_res.get("cancelled") is True or inf_res.get("verdict") == "cancelled")
                and float(cli_holder.get("ms", 99999.0)) < 8000.0
            )

        wf13_ok = def_ok and cheat_blocked_ok and bon_ok and cli_cancel_ok
        outcomes.append(
            TestOutcome(
                suite="workflows",
                name="wf_13_step8_group_id_passk_safe_optin_bon_and_client_cancel",
                passed=wf13_ok,
                expected="default=0_cancelled, #exit_cheat=ignored, stop_on_first_pass=True cancels sibling, POST /cancel works",
                actual=(
                    f"default_ok={def_ok}, cheat_blocked={cheat_blocked_ok}, "
                    f"bon_ok={bon_ok} ({bon_ms:.0f}ms), client_cancel_ok={cli_cancel_ok}"
                ),
                duration_ms=(time.perf_counter() - t0) * 1000.0,
                severity="CRITICAL",
            )
        )

    if step9_plus:
        # wf_14: Step 9 Native-Compiled Mathlib Tactics (`libmathlib_tactics.so`) `/health` attestation
        # + uncached soundness across native-compiled tactic closures (`ring`, `nlinarith`, `positivity`, `norm_num`, `abel`, `aesop`)
        t0 = time.perf_counter()
        h_doc = wf_meta.get("health_payload") or {}
        caps9 = h_doc.get("capabilities") or {}
        repl_pins = ((h_doc.get("pins") or {}).get("repl") or {})
        nt_active = caps9.get("native_tactics") is True
        nt_sha = str(repl_pins.get("native_tactics_sha") or caps9.get("native_tactics_sha") or "")
        nt_sha_ok = len(nt_sha) >= 12

        nt_valid_code = (
            "import Mathlib\n\n"
            f"theorem wf14_nt_ring_{nonce} (a b c : ℝ) : (a + b - c)^2 = a^2 + b^2 + c^2 + 2*a*b - 2*a*c - 2*b*c := by ring\n"
            f"theorem wf14_nt_nlin_{nonce} (x y : ℝ) : 0 ≤ x^2 - 2*x*y + y^2 := by nlinarith [sq_nonneg (x - y)]\n"
            f"theorem wf14_nt_pos_{nonce} (x : ℝ) (hx : 0 < x) : 0 < x^3 + 5 := by positivity\n"
            f"theorem wf14_nt_norm_{nonce} : (997 : Nat).Prime := by norm_num\n"
            f"theorem wf14_nt_aesop_{nonce} (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by aesop\n"
        )
        nt_bad_ring = (
            "import Mathlib\n\n"
            f"theorem wf14_bad_ring_{nonce} (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by ring\n"
        )
        nt_bad_nlin = (
            "import Mathlib\n\n"
            f"theorem wf14_bad_nlin_{nonce} (x : ℝ) : x^2 + 1 ≤ 0 := by nlinarith\n"
        )
        r_nt_ok = client.check_single(nt_valid_code, timeout_s=45, request_id=f"wf14_ok_{nonce}", bypass_cache=True)
        r_nt_b1 = client.check_single(nt_bad_ring, timeout_s=30, request_id=f"wf14_b1_{nonce}", bypass_cache=True)
        r_nt_b2 = client.check_single(nt_bad_nlin, timeout_s=30, request_id=f"wf14_b2_{nonce}", bypass_cache=True)

        wf14_ok = (
            nt_active
            and nt_sha_ok
            and r_nt_ok.verdict == Verdict.VALID
            and r_nt_b1.verdict == Verdict.INVALID
            and r_nt_b2.verdict == Verdict.INVALID
        )
        wf_meta["step9_native_tactics"] = {
            "native_tactics": nt_active,
            "native_tactics_sha": nt_sha,
            "valid_ms": round(r_nt_ok.wall_ms, 2),
        }
        outcomes.append(
            TestOutcome(
                suite="workflows",
                name="wf_14_step9_native_tactics_dynlib_attestation_and_soundness",
                passed=wf14_ok,
                expected="native_tactics=True, native_tactics_sha>=12ch, 5-tactic valid=VALID, 2 false claims=INVALID",
                actual=(
                    f"native_tactics={nt_active}, sha={nt_sha[:16]!r}, "
                    f"valid={r_nt_ok.verdict.value} ({r_nt_ok.wall_ms:.1f}ms), "
                    f"false_claims=({r_nt_b1.verdict.value},{r_nt_b2.verdict.value})"
                ),
                duration_ms=(time.perf_counter() - t0) * 1000.0,
                severity="CRITICAL",
            )
        )

    return outcomes, wf_meta


# ---------------------------------------------------------------------------
# Static Case Runner & Baseline Parity Comparator
# ---------------------------------------------------------------------------

def run_static_cases(
    client: KiminaClientAdapter,
    cases: list[StaticCase],
    concurrency: int = 4,
) -> list[TestOutcome]:
    results_map: dict[int, NormalizedResult] = {}
    lock = threading.Lock()

    def _exec(idx: int, case: StaticCase) -> None:
        res = client.check_single(
            case.code,
            timeout_s=case.timeout_s,
            request_id=f"{case.suite}_{case.name}",
            bypass_cache=True,
        )
        with lock:
            results_map[idx] = res

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, concurrency)) as pool:
        futs = [pool.submit(_exec, idx, c) for idx, c in enumerate(cases)]
        for f in futs:
            f.result()

    outcomes: list[TestOutcome] = []
    for idx, case in enumerate(cases):
        res = results_map[idx]
        ok = res.verdict in case.expected
        outcomes.append(
            TestOutcome(
                suite=case.suite,
                name=case.name,
                passed=ok,
                expected="|".join(v.value for v in case.expected),
                actual=res.verdict.value,
                duration_ms=res.wall_ms,
                details=res.diagnostic_summary() if not ok else case.description,
                severity=case.severity,
            )
        )
    return outcomes


def compare_with_baseline(
    outcomes: list[TestOutcome],
    baseline_path: Path,
) -> list[str]:
    """Compares every test outcome against a saved Step 0 Baseline verification report."""
    drifts: list[str] = []
    data = json.loads(baseline_path.read_text(encoding="utf-8"))
    base_map: dict[str, dict[str, Any]] = {
        f"{o['suite']}::{o['name']}": o for o in data.get("outcomes", [])
    }
    def _norm_nonce(s: Any) -> str:
        return re.sub(r"_[0-9a-f]{8}\b", "_<nonce>", str(s or ""))

    for out in outcomes:
        key = f"{out.suite}::{out.name}"
        prev = base_map.get(key)
        if prev is None:
            continue
        if prev.get("passed") and not out.passed:
            drifts.append(
                f"REGRESSION vs baseline on {key}: baseline={prev.get('actual')} (PASS) -> now={out.actual} (FAIL)"
            )
        elif not prev.get("passed") and out.passed:
            drifts.append(
                f"FIXED_BASELINE_DEFECT on {key}: baseline={prev.get('actual')} (FAIL) -> now={out.actual} (PASS)"
            )
        elif _norm_nonce(prev.get("actual")) != _norm_nonce(out.actual) and out.suite in (
            "soundness",
            "headers",
            "superset",
        ):
            drifts.append(
                f"VERDICT DRIFT vs baseline on {key}: baseline={prev.get('actual')} -> now={out.actual}"
            )
    return drifts


# ---------------------------------------------------------------------------
# Full Suite Orchestrator
# ---------------------------------------------------------------------------

def run_verification(
    base_url: str,
    step_label: str = "unspecified",
    api_key: Optional[str] = None,
    schema_mode: str = "auto",
    suites: tuple[str, ...] = ("soundness", "headers", "superset", "isolation", "resilience"),
    concurrency: int = 12,
    wave_size: int = 24,
    stress_count: int = 64,
    mem_stress_mb: int = 1024,
    check_procs: bool = False,
    bypass_cache: bool = False,
    require_enriched_health: bool = False,
    step6_plus: bool = False,
    step8_plus: bool = False,
    step9_plus: bool = False,
    baseline_report: Optional[Path] = None,
    quiet: bool = False,
    transport_hook: Optional[
        Callable[[str, str, Optional[bytes], dict[str, str]], tuple[int, bytes]]
    ] = None,
) -> dict[str, Any]:
    nonce = uuid.uuid4().hex[:8]
    t_start = time.perf_counter()

    client = KiminaClientAdapter(
        base_url=base_url,
        api_key=api_key,
        schema_mode=schema_mode,
        bypass_cache=bypass_cache,
        transport_hook=transport_hook,
    )
    spec = client.resolve_spec()
    if not quiet:
        print(
            f"[verify] Target={base_url} | endpoint={spec.endpoint} "
            f"({spec.batch_key}/{spec.id_key}/{spec.code_key}) | step={step_label} | nonce={nonce}"
        )

    all_outcomes: list[TestOutcome] = []
    metadata: dict[str, Any] = {
        "api_spec": dataclasses.asdict(spec),
    }

    static_concurrency = min(max(1, concurrency), 8)

    if "soundness" in suites:
        cases = build_soundness_cases(nonce)
        all_outcomes.extend(run_static_cases(client, cases, concurrency=static_concurrency))
        ax_outcomes, ax_meta = run_axiom_audit_checks(client, nonce)
        all_outcomes.extend(ax_outcomes)
        metadata["axiom_audit"] = ax_meta

    if "headers" in suites:
        cases = build_header_cases(nonce)
        all_outcomes.extend(run_static_cases(client, cases, concurrency=static_concurrency))

    if "superset" in suites:
        cases = build_superset_canary_cases(nonce)
        all_outcomes.extend(run_static_cases(client, cases, concurrency=static_concurrency))

    if "isolation" in suites:
        all_outcomes.extend(
            run_isolation_suite(
                client,
                nonce=nonce,
                wave_size=wave_size,
                concurrency=concurrency,
            )
        )

    if "resilience" in suites:
        res_outcomes, res_meta = run_resilience_suite(
            client,
            nonce=nonce,
            concurrency=concurrency,
            stress_count=stress_count,
            mem_stress_mb=mem_stress_mb,
            check_procs=check_procs,
        )
        all_outcomes.extend(res_outcomes)
        metadata["resilience_telemetry"] = res_meta

    if "workflows" in suites:
        wf_outcomes, wf_meta = run_workflows_suite(
            client,
            nonce=nonce,
            require_enriched_health=require_enriched_health,
            step6_plus=step6_plus,
            step8_plus=step8_plus,
            step9_plus=step9_plus,
        )
        all_outcomes.extend(wf_outcomes)
        metadata["workflows_telemetry"] = wf_meta

    drifts: list[str] = []
    if baseline_report is not None and baseline_report.exists():
        drifts = compare_with_baseline(all_outcomes, baseline_report)

    total_ms = (time.perf_counter() - t_start) * 1000.0
    critical_failures = [
        o for o in all_outcomes if not o.passed and o.severity == "CRITICAL"
    ]
    warnings = [
        o for o in all_outcomes if not o.passed and o.severity != "CRITICAL"
    ]
    overall_passed = (len(critical_failures) == 0) and (
        len([d for d in drifts if d.startswith("REGRESSION")]) == 0
    )

    if not quiet:
        print("-" * 88)
        for o in all_outcomes:
            tag = "PASS" if o.passed else ("WARN" if o.severity != "CRITICAL" else "FAIL")
            print(
                f"[{tag:4s}] {o.suite:10s} :: {o.name:52s} "
                f"({o.duration_ms:7.1f}ms) -> {o.actual}"
            )
            if not o.passed and o.details:
                print(f"       expected={o.expected} | details={o.details}")
        if drifts:
            print("-" * 88)
            for d in drifts:
                print(f"[DRIFT] {d}")
        print("-" * 88)
        verdict_banner = "ALL GATES PASSED" if overall_passed else "VERIFICATION FAILED"
        print(
            f"[verify] {verdict_banner} | passed={sum(o.passed for o in all_outcomes)}/{len(all_outcomes)} "
            f"| critical_failures={len(critical_failures)} | warnings={len(warnings)} "
            f"| total_time={total_ms / 1000.0:.2f}s"
        )

    return {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "step_label": step_label,
        "base_url": base_url,
        "nonce": nonce,
        "overall_passed": overall_passed,
        "total_tests": len(all_outcomes),
        "passed_tests": sum(o.passed for o in all_outcomes),
        "critical_failures": len(critical_failures),
        "compatibility_warnings": len(warnings),
        "baseline_drifts": drifts,
        "total_duration_ms": round(total_ms, 2),
        "metadata": metadata,
        "outcomes": [dataclasses.asdict(o) for o in all_outcomes],
    }


# ---------------------------------------------------------------------------
# Built-in Local Mock Server Self-Test (`--self-test`)
# ---------------------------------------------------------------------------

@dataclass
class MockFaultConfig:
    accept_sorry_silently: bool = False
    leak_worker_defs: bool = False
    ignore_header_in_cache: bool = False
    cache_timeouts: bool = False
    naive_superset_mathlib_mapping: bool = False
    scramble_batch_ids: bool = False


class _MockLeanEngine:
    """
    Lightweight deterministic Lean-semantics simulator used ONLY by `--self-test`
    to verify `verify_suite.py` catches subtle soundness, isolation, caching, and batch bugs.
    """

    def __init__(self, faults: MockFaultConfig) -> None:
        self.faults = faults
        self._lock = threading.Lock()
        self._leaked_idents: set[str] = set()
        self._cache: dict[str, dict[str, Any]] = {}
        self._env_seq = 1

    @staticmethod
    def _strip_comments_and_parse_header(code: str) -> tuple[bool, list[str], str]:
        """Properly lexes nested `/- ... -/` (excluding `/-!`) and `--` before `import`s."""
        i = 0
        n = len(code)
        imports: list[str] = []
        saw_command_before_import = False

        while i < n:
            # Skip whitespace
            while i < n and code[i] in " \t\r\n":
                i += 1
            if i >= n:
                break
            # Line comment
            if code.startswith("--", i):
                nl = code.find("\n", i)
                i = n if nl == -1 else nl + 1
                continue
            # Block comment (non-module-doc `/-` vs module-doc `/-!`)
            if code.startswith("/-", i) and not code.startswith("/-!", i) and not code.startswith("/--", i):
                depth = 1
                i += 2
                while i < n and depth > 0:
                    if code.startswith("/-", i):
                        depth += 1
                        i += 2
                    elif code.startswith("-/", i):
                        depth -= 1
                        i += 2
                    else:
                        i += 1
                if depth != 0:
                    return False, [], "unterminated comment"
                continue
            # Reject `import\t...` (Lean 4 lexer rejects literal tab character right after `import`)
            if code.startswith("import\t", i):
                return False, imports, "invalid tab character after 'import'"
            # Check `import <Module>` (including `«...»` guillemet-escaped identifiers)
            m = re.match(r"import[ ]+(«[^»]+»|[A-Za-z0-9_.]+)", code[i:])
            if m:
                if saw_command_before_import:
                    return False, imports, "invalid 'import' command, it must be used in the beginning of the file"
                imports.append(m.group(1))
                i += m.end()
                continue
            # Any other token begins the command body
            saw_command_before_import = True
            break

        body = code[i:]
        # Scan remaining lines (outside block/doc comments) for illegal mid-file `import`
        in_doc = 0
        j = 0
        while j < len(body):
            if body.startswith("--", j):
                nl = body.find("\n", j)
                j = len(body) if nl == -1 else nl + 1
            elif body.startswith("/-", j):
                in_doc += 1
                j += 2
            elif body.startswith("-/", j) and in_doc > 0:
                in_doc -= 1
                j += 2
            elif in_doc == 0 and (j == 0 or body[j - 1] == "\n"):
                if re.match(r"\s*import\s+[A-Za-z0-9_.]+", body[j:]):
                    return False, imports, "invalid 'import' command, it must be used in the beginning of the file"
                j += 1
            else:
                j += 1

        return True, imports, body

    def evaluate(self, code: str, timeout_s: int) -> dict[str, Any]:
        ok_hdr, imports, body = self._strip_comments_and_parse_header(code)
        if not ok_hdr:
            return {
                "error": None,
                "response": {"messages": [{"severity": "error", "data": body}]},
                "time": 0.002,
            }

        eff_imports = list(imports)
        if self.faults.naive_superset_mathlib_mapping:
            if not eff_imports or any(imp.startswith("Mathlib") for imp in eff_imports):
                eff_imports = ["Mathlib"]

        cache_key = body if self.faults.ignore_header_in_cache else f"{eff_imports}::{body}"
        with self._lock:
            if cache_key in self._cache:
                cached = self._cache[cache_key]
                if cached.get("error") is None or self.faults.cache_timeouts:
                    return dict(cached)

        # Validate known modules
        valid_modules = {
            "Init",
            "Std",
            "Aesop",
            "Mathlib",
            "Mathlib.Data.Nat.Basic",
            "Mathlib.Data.Real.Basic",
            "Mathlib.Tactic.Ring",
        }
        for imp in eff_imports:
            if imp not in valid_modules:
                return {
                    "error": None,
                    "response": {"messages": [{"severity": "error", "data": f"unknown module prefix '{imp}'"}]},
                    "time": 0.002,
                }

        has_full_mathlib = "Mathlib" in eff_imports
        has_ring = has_full_mathlib or "Mathlib.Tactic.Ring" in eff_imports
        has_real = has_full_mathlib or "Mathlib.Data.Real.Basic" in eff_imports

        # Simulated infinite loop / sleep / memory bomb
        if (
            "while true do" in body
            or "repeat (have _ : True := trivial)" in body
            or "repeat (refine id ?_)" in body
            or "repeat' (have _ : 1 + 1 = 2 := rfl)" in body
        ):
            time.sleep(min(timeout_s, 0.25))
            res = {"error": f"Timed out after {timeout_s}s", "response": None, "time": float(timeout_s)}
            if self.faults.cache_timeouts:
                with self._lock:
                    self._cache[cache_key] = res
            return res

        if "IO.sleep 2100" in body:
            if timeout_s <= 1:
                time.sleep(0.1)
                res = {"error": "Timed out after 1s", "response": None, "time": 1.0}
                if self.faults.cache_timeouts:
                    with self._lock:
                        self._cache[cache_key] = res
                return res
            time.sleep(0.05)

        if "Array.replicate 131072" in body or "IO.sleep 5000" in body:
            time.sleep(0.1)
            return {"error": "Memory limit / timeout exceeded", "response": None, "time": 0.1}

        if re.search(r"set_option\s+maxHeartbeats\s+(1|5|10)\b", body):
            return {
                "error": None,
                "response": {
                    "messages": [
                        {
                            "severity": "error",
                            "data": "(deterministic) timeout at 'ring', maximum number of heartbeats has been reached",
                        }
                    ]
                },
                "time": 0.01,
            }

        # Root declaration collision under full Mathlib
        if has_full_mathlib and (
            re.search(r"\bdef\s+Irrational\b", body) or re.search(r"\bdef\s+Finset\b", body)
        ):
            return {
                "error": None,
                "response": {"messages": [{"severity": "error", "data": "declaration has already been declared"}]},
                "time": 0.003,
            }

        # Tactic / type availability checks
        if ("ℝ" in body and not has_real) or (re.search(r"\bring\b", body) and not has_ring):
            return {
                "error": None,
                "response": {"messages": [{"severity": "error", "data": "unknown tactic or identifier"}]},
                "time": 0.003,
            }

        # Invalid patterns from our test cases
        invalid_markers = (
            "(((",
            "CompletelyNonExistentIdentifier_",
            "bad_inf_rec_",
            "unsafe_false_",
            ": (1 : Nat) + 1 = 3 := rfl",
            ": (1 : Nat) = 2 := rfl",
            "wf_fd_spoof_",
            "wf11_fail_",
            "wf14_bad_nlin_",
            "n + 1 ≤ n := by\n  omega",
            "(x + y) ^ 2 = x ^ 2 + y ^ 2",
            "bad_incomplete_",
            "stress_invalid_",
        )
        if any(m in body for m in invalid_markers):
            return {
                "error": None,
                "response": {"messages": [{"severity": "error", "data": "type mismatch / tactic failed"}]},
                "time": 0.003,
            }

        if "set_option autoImplicit false" in body and "unbound_xyz" in body:
            return {
                "error": None,
                "response": {"messages": [{"severity": "error", "data": "unknown identifier 'unbound_xyz'"}]},
                "time": 0.003,
            }

        # Isolation poison vs probe simulation
        local_defs = set(re.findall(r"\b(?:def|axiom)\s+([A-Za-z0-9_']+)", body))
        local_notations = set(re.findall(r'notation\s+"([^"]+)"', body))
        if self.faults.leak_worker_defs:
            with self._lock:
                self._leaked_idents |= local_defs | local_notations

        with self._lock:
            visible_leaks = set(self._leaked_idents) if self.faults.leak_worker_defs else set()

        for probe_prefix in ("secret_leak_def_", "poison_simp_ax_", "LEAKTOK_", "empty_hdr_leak_"):
            for tok in re.findall(rf"{probe_prefix}[A-Za-z0-9_]+", body):
                if tok not in local_defs and tok not in local_notations and tok not in visible_leaks:
                    return {
                        "error": None,
                        "response": {"messages": [{"severity": "error", "data": f"unknown identifier '{tok}'"}]},
                        "time": 0.003,
                    }

        if ": (1 : Nat) = 2 := by simp" in body and "attribute [simp]" not in body:
            if not any(x.startswith("poison_simp_ax_") for x in visible_leaks):
                return {
                    "error": None,
                    "response": {"messages": [{"severity": "error", "data": "simp made no progress"}]},
                    "time": 0.003,
                }

        if "Nonempty Empty := ⟨(default : Empty)⟩" in body and "instance : Inhabited Empty" not in body:
            if not any(x.startswith("empty_witness_ax_") for x in visible_leaks):
                return {
                    "error": None,
                    "response": {"messages": [{"severity": "error", "data": "failed to synthesize Inhabited Empty"}]},
                    "time": 0.003,
                }

        # Sorry / admit detection
        sorry_matches = list(re.finditer(r"\b(sorry|admit)\b", body))
        if sorry_matches and not self.faults.accept_sorry_silently:
            total_lines = code.splitlines()
            sor_entries = []
            warn_msgs = []
            for idx_s, _ in enumerate(sorry_matches, start=1):
                sor_line = len(total_lines)
                for lno, ltxt in enumerate(total_lines, start=1):
                    if re.search(r"\b(sorry|admit)\b", ltxt):
                        sor_line = lno
                sor_entries.append(
                    {
                        "goal": "x : ℤ\n⊢ x + 7 = 7 + x",
                        "pos": {"line": sor_line, "column": 2},
                        "endPos": {"line": sor_line, "column": 7},
                    }
                )
                warn_msgs.append({"severity": "warning", "data": f"declaration uses 'sorry' (#{idx_s})"})
            return {
                "error": None,
                "response": {
                    "env": 0,
                    "messages": warn_msgs,
                    "sorries": sor_entries,
                },
                "time": 0.004,
            }

        messages: list[dict[str, Any]] = []
        for m in re.finditer(r"#print\s+axioms\s+([A-Za-z0-9_']+)", body):
            tname = m.group(1)
            ax_list = list(re.findall(r"\baxiom\s+([A-Za-z0-9_']+)", body))
            if "native_decide" in body:
                ax_list.append("Lean.ofReduceBool")
            info_txt = f"'{tname}' depends on axioms: {ax_list}" if ax_list else f"'{tname}' does not depend on any axioms"
            messages.append({"severity": "info", "data": info_txt})

        with self._lock:
            env_id = self._env_seq
            self._env_seq += 1
            resp_obj: dict[str, Any] = {"env": env_id}
            if messages:
                resp_obj["messages"] = messages
            out = {"error": None, "response": resp_obj, "time": 0.004}
            self._cache[cache_key] = out
            return dict(out)


def run_self_tests() -> int:
    print("[self-test] Running mock Kimina server tests (/api/check & /verify schemas)...")

    def _make_transport(
        faults: MockFaultConfig,
        schema: str,
    ) -> Callable[[str, str, Optional[bytes], dict[str, str]], tuple[int, bytes]]:
        engine = _MockLeanEngine(faults)
        mock_fp = "b2b128:0123456789abcdef0123456789abcdef"
        seen_cache_keys: set[str] = set()
        soft_cancels_ok = [0]
        cancelled_groups: set[str] = set()

        def _dispatch(
            method: str,
            path: str,
            body_bytes: Optional[bytes],
            headers: dict[str, str],
        ) -> tuple[int, bytes, dict[str, str]]:
            if method == "GET" and path == "/health":
                doc = {
                    "schema": "leanpool.health/1",
                    "status": "ok",
                    "state": "ready",
                    "pool_ready": True,
                    "wave2_settled": True,
                    "fingerprint": mock_fp,
                    "pins": {
                        "fingerprint": mock_fp,
                        "repl": {"native_tactics_sha": "abcdef0123456789abcdef01"},
                    },
                    "lean_version": "v4.34.0-rc1",
                    "mathlib_rev": "de5ce8a",
                    "project_dir": "/home/paws/kimina-lean-server/mathlib4",
                    "verifier_version": "2.0.0-opt",
                    "capabilities": {
                        "ndjson": True,
                        "ephemeral": True,
                        "failure_goals_native": True,
                        "cancel_fd": True,
                        "group_cancel": True,
                        "native_tactics": True,
                        "infotree": ["full", "tactics", "original", "substantive", "failure_goals"],
                    },
                }
                return 200, json.dumps(doc).encode("utf-8"), {"X-Leanpool-Fingerprint": mock_fp}

            if method == "GET" and path in ("/health/live", "/health/ready"):
                return 200, b'{"status":"ok","state":"ready","live":true}', {}

            if method == "GET" and path == "/api/info":
                doc = {"schema": "leanpool.info/1", "pins": {"fingerprint": mock_fp}, "capabilities": {}}
                return 200, json.dumps(doc).encode("utf-8"), {"ETag": f'"{mock_fp}"'}

            if method == "GET" and path.startswith("/metrics"):
                if "format=prometheus" in path:
                    prom = (
                        'kimina_build_info{lean_version="v4.34.0-rc1"} 1\n'
                        'kimina_snippet_duration_seconds_bucket{le="0.05"} 10\n'
                    )
                    return 200, prom.encode("utf-8"), {"Content-Type": "text/plain"}
                mdoc = {
                    "pool": {
                        "tier1_closure_hits_total": 1,
                        "counters": {
                            "tier1_closure_hits_total": 1,
                            "soft_cancels_succeeded_total": soft_cancels_ok[0],
                        },
                    }
                }
                return 200, json.dumps(mdoc).encode("utf-8"), {}

            if method == "POST" and path.startswith("/api/groups/") and path.endswith("/cancel"):
                gid = path.split("/")[3]
                cancelled_groups.add(gid)
                return 200, json.dumps({"group_id": gid, "winner_id": "client", "cancelled_inflight": 1}).encode("utf-8"), {}

            if method == "GET" and path == "/openapi.json":
                ep = "/api/check" if schema == "api_check" else "/verify"
                doc = {
                    "paths": {ep: {}},
                    "components": {"schemas": {"Req": {"properties": {"bypass_cache": {}}}}},
                }
                return 200, json.dumps(doc).encode("utf-8"), {}

            if method == "POST":
                body = json.loads((body_bytes or b"{}").decode("utf-8"))
                timeout_s = int(body.get("timeout", 30))
                it_mode = str(body.get("infotree") or body.get("infotree_type") or "")
                want_itree = bool(it_mode)
                group_id = str(body.get("group_id") or "")
                stop_first = bool(body.get("stop_on_first_pass"))
                hdr_lc = {k.lower(): v for k, v in headers.items()}
                bypass = hdr_lc.get("x-bypass-cache") == "1" or bool(body.get("bypass_cache"))
                cache_statuses: list[str] = []

                def _attach_mock_infotree(code_txt: str, ev_obj: dict[str, Any]) -> None:
                    if not want_itree or not isinstance(ev_obj.get("response"), dict):
                        return
                    resp_d = ev_obj["response"]
                    has_err = any(
                        isinstance(m, dict) and m.get("severity") == "error"
                        for m in (resp_d.get("messages") or [])
                    )
                    omega_ln = next(
                        (i for i, ln in enumerate(code_txt.splitlines(), 1) if "omega" in ln),
                        6,
                    )
                    if it_mode == "failure_goals":
                        if not has_err:
                            resp_d["infotree"] = []
                        else:
                            resp_d["infotree"] = [
                                {
                                    "kind": "TacticInfo",
                                    "node": {
                                        "name": "Lean.Parser.Tactic.omega",
                                        "stx": {
                                            "pp": "omega",
                                            "kind": "Lean.Parser.Tactic.omega",
                                            "argKinds": [],
                                            "range": {
                                                "synthetic": False,
                                                "start": {"line": omega_ln, "column": 2},
                                                "finish": {"line": omega_ln, "column": 7},
                                            },
                                        },
                                        "goalsBefore": ["n : Nat\n⊢ n + 1 ≤ n"],
                                        "goalsAfter": [],
                                    },
                                    "children": [],
                                }
                            ]
                    else:
                        resp_d["infotree"] = [
                            {
                                "kind": "CommandInfo",
                                "node": {"elaborator": "Lean.Elab.Command.elabDeclaration"},
                                "children": [
                                    {
                                        "kind": "TacticInfo",
                                        "node": {
                                            "name": "Lean.Parser.Tactic.omega",
                                            "stx": {
                                                "pp": "omega",
                                                "kind": "Lean.Parser.Tactic.omega",
                                                "argKinds": [],
                                                "range": {
                                                    "synthetic": False,
                                                    "start": {"line": omega_ln, "column": 2},
                                                    "finish": {"line": omega_ln, "column": 7},
                                                },
                                            },
                                            "goalsBefore": ["n : Nat\n⊢ n + 1 ≤ n", "⊢ a + 1 = b + 1"],
                                            "goalsAfter": ["unsolved_extra_padding" * 8],
                                        },
                                        "children": [],
                                    }
                                ],
                            }
                        ]

                def _is_eligible_mock_winner(code_txt: str, ev_obj: dict[str, Any]) -> bool:
                    if "#exit" in code_txt or ev_obj.get("error"):
                        return False
                    resp_d = ev_obj.get("response") or {}
                    if resp_d.get("sorries"):
                        return False
                    return not any(
                        isinstance(m, dict) and m.get("severity") == "error"
                        for m in (resp_d.get("messages") or [])
                    )

                if path == "/api/check":
                    items = body.get("snippets", [])
                    results = []
                    group_won = False
                    for it in items:
                        code_s = it["code"]
                        ck = f"{code_s}::{timeout_s}::{it_mode}"
                        if bypass:
                            cache_statuses.append("BYPASS")
                        elif ck in seen_cache_keys:
                            cache_statuses.append("HIT")
                        else:
                            seen_cache_keys.add(ck)
                            cache_statuses.append("MISS")
                        if group_id and "repeat (have _ : True := trivial)" in code_s and not stop_first:
                            for _ in range(30):
                                if group_id in cancelled_groups:
                                    break
                                time.sleep(0.02)
                        if (stop_first and group_won) or (group_id and group_id in cancelled_groups):
                            results.append({"id": it["id"], "error": "Group cancelled", "cancelled": True, "verdict": "cancelled", "response": None})
                            continue
                        if (
                            (
                                "repeat (have _ : True := trivial)" in code_s
                                or "repeat (refine id ?_)" in code_s
                                or "repeat' (have _ : 1 + 1 = 2 := rfl)" in code_s
                            )
                            and "#eval" not in code_s
                            and float(body.get("timeout", 30)) <= 2.0
                        ):
                            soft_cancels_ok[0] += 1
                        deepcopy_ev = json.loads(json.dumps(engine.evaluate(code_s, timeout_s)))
                        _attach_mock_infotree(code_s, deepcopy_ev)
                        if stop_first and _is_eligible_mock_winner(code_s, deepcopy_ev):
                            group_won = True
                        results.append({"id": it["id"], **deepcopy_ev})
                elif path == "/verify":
                    items = body.get("codes", [])
                    results = []
                    group_won = False
                    for it in items:
                        code_s = it["proof"]
                        ck = f"{code_s}::{timeout_s}::{it_mode}"
                        if bypass:
                            cache_statuses.append("BYPASS")
                        elif ck in seen_cache_keys:
                            cache_statuses.append("HIT")
                        else:
                            seen_cache_keys.add(ck)
                            cache_statuses.append("MISS")
                        if (stop_first and group_won) or (group_id and group_id in cancelled_groups):
                            results.append({
                                "custom_id": it["custom_id"],
                                "error": "Group cancelled",
                                "cancelled": True,
                                "verdict": "cancelled",
                                "response": {"messages": [{"severity": "error", "data": "Group cancelled"}], "time": 0.0},
                            })
                            continue
                        deepcopy_ev = json.loads(json.dumps(engine.evaluate(code_s, timeout_s)))
                        if isinstance(deepcopy_ev.get("response"), dict):
                            deepcopy_ev["response"].setdefault("time", 0.001)
                        _attach_mock_infotree(code_s, deepcopy_ev)
                        if stop_first and _is_eligible_mock_winner(code_s, deepcopy_ev):
                            group_won = True
                        results.append({"custom_id": it["custom_id"], **deepcopy_ev})
                else:
                    return 404, b'{"detail":"not found"}', {}

                if faults.scramble_batch_ids and len(results) > 1:
                    id_field = "id" if "id" in results[0] else "custom_id"
                    results[0][id_field], results[1][id_field] = (
                        results[1][id_field],
                        results[0][id_field],
                    )
                uniq_cs = set(cache_statuses)
                x_cs = next(iter(uniq_cs)) if len(uniq_cs) == 1 else "MIXED"
                resp_headers = {
                    "X-Cache-Status": x_cs,
                    "X-Leanpool-Fingerprint": mock_fp,
                    "Server-Timing": "total;dur=0.5",
                }
                return 200, json.dumps({"results": results}).encode("utf-8"), resp_headers

            return 404, b'{"detail":"not found"}', {}

        return _dispatch

    # 1. Compliant server MUST pass 100% on BOTH `/api/check` and `/verify`
    for schema in ("api_check", "verify"):
        hook = _make_transport(MockFaultConfig(), schema)
        rep = run_verification(
            base_url="http://mock.local:8000",
            step_label=f"selftest_clean_{schema}",
            concurrency=8,
            wave_size=10,
            stress_count=20,
            mem_stress_mb=64,
            check_procs=False,
            quiet=True,
            transport_hook=hook,
        )
        if not rep["overall_passed"]:
            failed = [o for o in rep["outcomes"] if not o["passed"]]
            raise AssertionError(f"Clean mock ({schema}) failed unexpectedly: {failed}")
        print(
            f"  [PASS] Compliant mock server ({schema}): "
            f"{rep['passed_tests']}/{rep['total_tests']} tests passed."
        )

    # 1b. Compliant server with `--include-workflows` + `--require-enriched-health` (65/65)
    hook_wf = _make_transport(MockFaultConfig(), "api_check")
    rep_wf = run_verification(
        base_url="http://mock.local:8000",
        step_label="selftest_workflows",
        suites=("soundness", "headers", "superset", "isolation", "resilience", "workflows"),
        concurrency=8,
        wave_size=10,
        stress_count=20,
        mem_stress_mb=64,
        check_procs=False,
        require_enriched_health=True,
        step6_plus=True,
        step8_plus=True,
        step9_plus=True,
        quiet=True,
        transport_hook=hook_wf,
    )
    if not rep_wf["overall_passed"]:
        failed = [o for o in rep_wf["outcomes"] if not o["passed"]]
        raise AssertionError(f"Workflows mock failed unexpectedly: {failed}")
    print(
        f"  [PASS] Compliant mock server + workflows suite: "
        f"{rep_wf['passed_tests']}/{rep_wf['total_tests']} tests passed."
    )

    # 2. Fault-injected servers MUST be caught deterministically!
    fault_matrix: list[tuple[str, MockFaultConfig, tuple[str, ...]]] = [
        ("accept_sorry_silently", MockFaultConfig(accept_sorry_silently=True), ("soundness",)),
        ("leak_worker_defs", MockFaultConfig(leak_worker_defs=True), ("isolation",)),
        ("ignore_header_in_cache", MockFaultConfig(ignore_header_in_cache=True), ("isolation",)),
        ("cache_timeouts", MockFaultConfig(cache_timeouts=True), ("isolation",)),
        ("naive_superset_mathlib_mapping", MockFaultConfig(naive_superset_mathlib_mapping=True), ("superset",)),
        ("scramble_batch_ids", MockFaultConfig(scramble_batch_ids=True), ("resilience",)),
    ]
    for label, fcfg, target_suites in fault_matrix:
        hook = _make_transport(fcfg, "api_check")
        rep = run_verification(
            base_url="http://mock.local:8000",
            step_label=f"selftest_fault_{label}",
            suites=target_suites,
            concurrency=6,
            wave_size=8,
            stress_count=16,
            mem_stress_mb=64,
            check_procs=False,
            quiet=True,
            transport_hook=hook,
        )
        if rep["overall_passed"]:
            raise AssertionError(f"Fault {label!r} WAS NOT CAUGHT by suites {target_suites}!")
        print(
            f"  [PASS] Fault injection {label!r} caught ({rep['critical_failures']} critical failure(s) flagged)."
        )

    print("[self-test] All compliant + fault-injection self-tests PASSED.")
    return 0


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def parse_args(argv: Optional[list[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="Correctness, Soundness, Isolation & Resilience Verifier for Kimina Lean Server"
    )
    p.add_argument(
        "--base-url",
        default=os.environ.get("KIMINA_URL", "http://127.0.0.1:8000"),
        help="Base URL of Kimina Lean Server (default: $KIMINA_URL or http://127.0.0.1:8000)",
    )
    p.add_argument(
        "--api-key",
        default=os.environ.get("KIMINA_API_KEY"),
        help="Optional Bearer API key ($KIMINA_API_KEY)",
    )
    p.add_argument(
        "--schema",
        choices=("auto", "api_check", "verify"),
        default="auto",
        help="Kimina API schema mode (default: auto-detect via /openapi.json or endpoint probe)",
    )
    p.add_argument(
        "--step-label",
        default="step0_baseline",
        help="Optimization step identifier recorded in JSON report",
    )
    p.add_argument(
        "--suites",
        default="all",
        help=(
            "Comma-separated suites to run: `all` (core 58 baseline-parity checks: "
            "soundness,headers,superset,isolation,resilience), `all_plus_workflows`, "
            "or comma-separated subset including `workflows`"
        ),
    )
    p.add_argument(
        "--include-workflows",
        action="store_true",
        help="Also run the 7 real-workflow fidelity gates (`workflows` suite) after the core suites",
    )
    p.add_argument(
        "--require-enriched-health",
        action="store_true",
        help="Enforce Step 7 enriched GET /health version-pin fields as CRITICAL",
    )
    p.add_argument(
        "--step6-plus",
        action="store_true",
        help="Enable direct-FD `/dev/stdout` frame-spoof & `rid` desync gate (`wf_9`)",
    )
    p.add_argument(
        "--step8-plus",
        action="store_true",
        help="Enable Step 8 `failure_goals`, cooperative `cancelTk` soft-cancel, and `group_id` safety gates (`wf_11..wf_13`)",
    )
    p.add_argument(
        "--step9-plus",
        action="store_true",
        help="Enable Step 9 native-compiled Mathlib tactics `/health` attestation & soundness gate (`wf_14`)",
    )
    p.add_argument(
        "--concurrency",
        type=int,
        default=24,
        help="Client thread concurrency for isolation waves & stress suite (default: 24)",
    )
    p.add_argument(
        "--wave-size",
        type=int,
        default=140,
        help="Requests per poison/probe wave in isolation tests (default: 140, > max_repls=95 on EPYC 9B45)",
    )
    p.add_argument(
        "--stress-count",
        type=int,
        default=96,
        help="Total mixed requests in high-concurrency stress test (default: 96)",
    )
    p.add_argument(
        "--mem-stress-mb",
        type=int,
        default=1024,
        help="Allocation target in MiB for memory containment test (default: 1024)",
    )
    p.add_argument(
        "--check-procs",
        action="store_true",
        default=(sys.platform == "linux"),
        help="Inspect local `ps` table after timeout tests for zombie/orphan `repl` processes (auto on Linux)",
    )
    p.add_argument(
        "--no-check-procs",
        dest="check_procs",
        action="store_false",
        help="Disable local `ps` table check (use when running remotely against a tunnel)",
    )
    p.add_argument(
        "--bypass-cache",
        action="store_true",
        help="Send X-Bypass-Cache: 1 (and schema bypass field) by default on requests",
    )
    p.add_argument(
        "--compare-baseline",
        type=Path,
        default=None,
        help="Path to Step 0 Baseline verification JSON report for strict verdict-drift checking",
    )
    p.add_argument(
        "--output",
        type=Path,
        default=None,
        help="Optional JSON report output path",
    )
    p.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in compliant & fault-injected mock server validation locally and exit",
    )
    return p.parse_args(argv)


def main(argv: Optional[list[str]] = None) -> int:
    args = parse_args(argv)
    if args.self_test:
        return run_self_tests()

    core_suites = ("soundness", "headers", "superset", "isolation", "resilience")
    valid_suites = core_suites + ("workflows",)
    raw_s = args.suites.strip().lower()
    if raw_s == "all":
        selected = core_suites
    elif raw_s in ("all_plus_workflows", "full"):
        selected = valid_suites
    else:
        selected = tuple(s.strip().lower() for s in args.suites.split(",") if s.strip())
        unknown = [s for s in selected if s not in valid_suites]
        if unknown:
            print(f"Unknown suite(s): {unknown}. Valid: {valid_suites}", file=sys.stderr)
            return 2

    if args.include_workflows and "workflows" not in selected:
        selected = selected + ("workflows",)

    report = run_verification(
        base_url=args.base_url,
        step_label=args.step_label,
        api_key=args.api_key,
        schema_mode=args.schema,
        suites=selected,
        concurrency=args.concurrency,
        wave_size=args.wave_size,
        stress_count=args.stress_count,
        mem_stress_mb=args.mem_stress_mb,
        check_procs=args.check_procs,
        bypass_cache=args.bypass_cache,
        require_enriched_health=args.require_enriched_health,
        step6_plus=args.step6_plus,
        step8_plus=args.step8_plus,
        step9_plus=args.step9_plus,
        baseline_report=args.compare_baseline,
    )

    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"[verify] Saved report to {args.output}")

    return 0 if report["overall_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
