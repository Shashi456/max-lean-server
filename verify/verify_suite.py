#!/usr/bin/env python3
"""
Correctness, Soundness, Isolation & Fault Resilience Verification Suite
for the Mathlib-Optimized Lean Verification Server (Python 3.10+ stdlib only).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
from dataclasses import dataclass, field
import enum
import http.client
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


class Verdict(str, enum.Enum):
    VALID = "VALID"
    INVALID = "INVALID"
    SORRY = "SORRY"
    TIMEOUT = "TIMEOUT"
    OOM_OR_KILLED = "OOM_OR_KILLED"
    HTTP_OR_SCHEMA_ERROR = "HTTP_OR_SCHEMA_ERROR"


TIMEOUT_PATTERNS = ("timed out", "timeout", "timeouterror", "maximum number of heartbeats", "deadline exceeded")
OOM_OR_KILL_PATTERNS = (
    "excessive memory consumption", "out of memory", "memoryerror", "memory limit", "oom",
    "sigkill", "exit code -9", "returncode -9", "exit status 137", "killed",
    "repl process died", "brokenpipeerror", "connectionreseterror", "eof",
)
SORRY_WARNING_PATTERNS = ("declaration uses 'sorry'", "uses 'sorry'", "declaration uses `sorry`")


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
        parts = [f"verdict={self.verdict.value}", f"wall={self.wall_ms:.1f}ms"]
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
    severity: str = "CRITICAL"


@dataclass
class ApiSpec:
    endpoint: str
    batch_key: str
    id_key: str
    code_key: str
    supports_bypass_field: Optional[str] = None


@dataclass
class StaticCase:
    suite: str
    name: str
    code: str
    expected: tuple[Verdict, ...]
    timeout_s: int = 45
    severity: str = "CRITICAL"
    description: str = ""


def _outcome(
    suite: str, name: str, passed: bool, expected: str, actual: str, t0: float,
    details: str = "", severity: str = "CRITICAL", duration_ms: Optional[float] = None,
) -> TestOutcome:
    ms = (time.perf_counter() - t0) * 1000.0 if duration_ms is None else duration_ms
    return TestOutcome(suite, name, passed, expected, actual, ms, details, severity)


class KiminaClientAdapter:
    """Thread-safe HTTP keep-alive client supporting `/api/check` and `/verify` schemas."""

    def __init__(
        self, base_url: str, api_key: Optional[str] = None, schema_mode: str = "auto",
        bypass_cache: bool = False, http_timeout_grace_s: float = 25.0,
        transport_hook: Optional[Callable[[str, str, Optional[bytes], dict[str, str]], tuple[int, bytes]]] = None,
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
            cls = http.client.HTTPSConnection if self.scheme == "https" else http.client.HTTPConnection
            conn = cls(self.host, self.port, timeout=timeout_s)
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

    def raw_request_with_headers(
        self, method: str, path: str, payload: Optional[dict[str, Any]] = None,
        timeout_s: float = 30.0, extra_headers: Optional[dict[str, str]] = None,
    ) -> tuple[int, bytes, dict[str, str], float]:
        full_path = f"{self.base_path}{path}" if self.base_path else path
        body_bytes = json.dumps(payload).encode("utf-8") if payload is not None else None
        headers: dict[str, str] = {"Accept": "application/json", "Connection": "keep-alive"}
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
                return resp.status, raw, {k.lower(): v for k, v in resp.getheaders()}, (time.perf_counter() - t0) * 1000.0
            except (http.client.RemoteDisconnected, http.client.CannotSendRequest, BrokenPipeError, ConnectionResetError) as exc:
                last_exc = exc
                self._reset_conn()
                if attempt == 0:
                    continue
                return 599, json.dumps({"transport_error": repr(exc)}).encode("utf-8"), {}, (time.perf_counter() - t0) * 1000.0
            except (socket.timeout, TimeoutError, OSError) as exc:
                self._reset_conn()
                return 598, json.dumps({"transport_error": repr(exc)}).encode("utf-8"), {}, (time.perf_counter() - t0) * 1000.0
        return 599, json.dumps({"transport_error": repr(last_exc)}).encode("utf-8"), {}, 0.0

    def raw_request(
        self, method: str, path: str, payload: Optional[dict[str, Any]] = None,
        timeout_s: float = 30.0, extra_headers: Optional[dict[str, str]] = None,
    ) -> tuple[int, bytes, float]:
        status, raw, _, wall_ms = self.raw_request_with_headers(method, path, payload, timeout_s, extra_headers)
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

            status, raw, _ = self.raw_request("GET", "/openapi.json", timeout_s=10.0)
            if status == 200:
                try:
                    spec = self._parse_openapi(json.loads(raw.decode("utf-8")))
                    if spec is not None:
                        self._spec = spec
                        return self._spec
                except Exception:
                    pass

            probe = "theorem _probe_ok : 1 = 1 := rfl"
            s1, _, _ = self.raw_request("POST", "/api/check", {"snippets": [{"id": "probe", "code": probe}], "timeout": 15}, 20.0)
            if s1 == 200:
                self._spec = ApiSpec("/api/check", "snippets", "id", "code")
                return self._spec
            s2, _, _ = self.raw_request("POST", "/verify", {"codes": [{"custom_id": "probe", "proof": probe}], "timeout": 15}, 20.0)
            if s2 == 200:
                self._spec = ApiSpec("/verify", "codes", "custom_id", "proof")
                return self._spec
            raise RuntimeError(f"Could not auto-detect Kimina API endpoint at {self.base_url} (/api/check -> {s1}, /verify -> {s2})")

    @staticmethod
    def _parse_openapi(openapi: dict[str, Any]) -> Optional[ApiSpec]:
        paths: dict[str, Any] = openapi.get("paths", {})
        schemas: dict[str, Any] = openapi.get("components", {}).get("schemas", {})

        def _bypass_field(ep: str) -> Optional[str]:
            post_op = paths.get(ep, {}).get("post", {}) if isinstance(paths.get(ep), dict) else {}
            req_schema = post_op.get("requestBody", {}).get("content", {}).get("application/json", {}).get("schema", {})
            ref = req_schema.get("$ref", "")
            props = req_schema.get("properties", {})
            if isinstance(ref, str) and ref.startswith("#/components/schemas/"):
                props = schemas.get(ref.split("/")[-1], {}).get("properties", {})
            return "bypass_cache" if "bypass_cache" in props else None

        if "/api/check" in paths:
            return ApiSpec("/api/check", "snippets", "id", "code", _bypass_field("/api/check"))
        if "/verify" in paths:
            code_key = "proof"
            for sdef in schemas.values():
                props = sdef.get("properties", {})
                if "custom_id" in props:
                    code_key = "proof" if "proof" in props else ("code" if "code" in props else "proof")
                    break
            return ApiSpec("/verify", "codes", "custom_id", code_key, _bypass_field("/verify"))
        if "/check" in paths:
            return ApiSpec("/check", "snippets", "id", "code", _bypass_field("/check"))
        return None

    def check_single(self, code: str, timeout_s: int = 30, request_id: Optional[str] = None, bypass_cache: Optional[bool] = None) -> NormalizedResult:
        rid = request_id or f"req_{uuid.uuid4().hex[:10]}"
        return self.check_batch([(rid, code)], timeout_s=timeout_s, bypass_cache=bypass_cache)[0]

    def check_batch(self, items: list[tuple[str, str]], timeout_s: int = 30, bypass_cache: Optional[bool] = None) -> list[NormalizedResult]:
        spec = self.resolve_spec()
        use_bypass = self.bypass_cache if bypass_cache is None else bypass_cache
        payload: dict[str, Any] = {
            spec.batch_key: [{spec.id_key: rid, spec.code_key: code} for rid, code in items],
            "timeout": timeout_s,
        }
        if use_bypass and spec.supports_bypass_field:
            payload[spec.supports_bypass_field] = True

        status, raw, wall_ms = self.raw_request(
            "POST", spec.endpoint, payload=payload,
            timeout_s=max(float(timeout_s) + self.http_timeout_grace_s, 15.0),
            extra_headers={"X-Bypass-Cache": "1"} if use_bypass else None,
        )
        fail_all = lambda v, msg: [NormalizedResult(rid, v, status, wall_ms, system_error=msg) for rid, _ in items]
        if status != 200:
            err_msg = raw.decode("utf-8", errors="replace")[:400]
            v = Verdict.TIMEOUT if status == 598 or any(p in err_msg.lower() for p in TIMEOUT_PATTERNS) else Verdict.HTTP_OR_SCHEMA_ERROR
            return fail_all(v, f"HTTP {status}: {err_msg}")
        try:
            body = json.loads(raw.decode("utf-8"))
        except Exception as exc:
            return fail_all(Verdict.HTTP_OR_SCHEMA_ERROR, f"Invalid JSON response: {exc!r}")

        raw_results = body.get("results") if isinstance(body, dict) else body
        if not isinstance(raw_results, list):
            return fail_all(Verdict.HTTP_OR_SCHEMA_ERROR, f"Missing 'results' list in response: {str(body)[:300]}")

        by_id: dict[str, list[dict[str, Any]]] = {}
        for entry in raw_results:
            if isinstance(entry, dict):
                eid = entry.get("id") if entry.get("id") is not None else entry.get("custom_id")
                if eid is not None:
                    by_id.setdefault(str(eid), []).append(entry)

        normalized: list[NormalizedResult] = []
        for rid, _ in items:
            matches = by_id.get(rid, [])
            if len(matches) != 1:
                msg = f"Expected exactly 1 result for id={rid!r}, got {len(matches)} (total batch results={len(raw_results)})"
                normalized.append(NormalizedResult(rid, Verdict.HTTP_OR_SCHEMA_ERROR, status, wall_ms, system_error=msg))
            else:
                normalized.append(classify_result_item(rid, matches[0], status, wall_ms))
        return normalized


def classify_result_item(request_id: str, item: dict[str, Any], http_status: int, wall_ms: float) -> NormalizedResult:
    """Converts any Kimina Lean Server result item into a strict Verdict."""
    sys_err, server_time, resp = item.get("error"), item.get("time"), item.get("response")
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
        if isinstance(resp.get("messages"), list):
            for msg in resp["messages"]:
                if not isinstance(msg, dict):
                    continue
                sev, data = str(msg.get("severity", "")).lower(), str(msg.get("data", ""))
                if sev == "error":
                    errors.append(data)
                elif sev == "warning":
                    warnings.append(data)
                elif sev == "info":
                    infos.append(data)
                else:
                    errors.append(f"[unknown-severity:{sev}] {data}")
        if isinstance(resp.get("message"), str) and resp["message"].strip():
            errors.append(resp["message"])
        if isinstance(resp.get("sorries"), list):
            sorries_count += len(resp["sorries"])

    for key, dst in (("errors", errors), ("warnings", warnings)):
        if isinstance(item.get(key), list):
            for entry in item[key]:
                dst.append(entry.get("data", str(entry)) if isinstance(entry, dict) else str(entry))
    if isinstance(item.get("sorries"), list):
        sorries_count += len(item["sorries"])

    def _mk(verdict: Verdict, system_error: Optional[str] = None, errs: Optional[list[str]] = None, sorries: int = sorries_count) -> NormalizedResult:
        return NormalizedResult(
            request_id, verdict, http_status, wall_ms, server_time, env_id, system_error,
            errors if errs is None else errs, warnings, infos, sorries, item,
        )

    if sys_err is not None and str(sys_err).strip() != "":
        err_str = str(sys_err)
        return _mk(Verdict.TIMEOUT if any(p in err_str.lower() for p in TIMEOUT_PATTERNS) else Verdict.OOM_OR_KILLED,
            system_error=err_str)
    if errors:
        low = "\n".join(errors).lower()
        if any(p in low for p in TIMEOUT_PATTERNS):
            return _mk(Verdict.TIMEOUT)
        return _mk(Verdict.OOM_OR_KILLED if any(p in low for p in OOM_OR_KILL_PATTERNS) else Verdict.INVALID)
    if sorries_count > 0 or any(any(pat in w.lower() for pat in SORRY_WARNING_PATTERNS) for w in warnings):
        return _mk(Verdict.SORRY, errs=[])
    if item.get("is_success") is False or item.get("valid") is False:
        return _mk(Verdict.INVALID, errs=["Server reported is_success/valid=False without diagnostic error text"], sorries=0)
    if not ((isinstance(resp, dict) and ("env" in resp or "messages" in resp)) or isinstance(item.get("is_success"), bool) or isinstance(item.get("valid"), bool)):
        return NormalizedResult(request_id, Verdict.HTTP_OR_SCHEMA_ERROR, http_status, wall_ms, server_time,
            system_error=f"Malformed empty response without 'env' or 'error': {item!r}", raw_item=item)
    return _mk(Verdict.VALID, errs=[], sorries=0)


# ---------------------------------------------------------------------------
# Suites 1-3: Declarative Static Case Tables (Soundness, Headers, Superset)
# ---------------------------------------------------------------------------

_SOUNDNESS_SPECS: tuple[tuple[str, Verdict, str, str], ...] = (
    ("valid_mathlib_ring_cubic", Verdict.VALID, "Valid Mathlib polynomial identity over ℝ using `ring`",
     "import Mathlib\n\ntheorem v_ring_{nonce} (x y : ℝ) :\n    (x + y) ^ 3 = x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 := by\n  ring\n"),
    ("valid_mathlib_norm_num_and_prime", Verdict.VALID, "Valid Mathlib rational arithmetic (`norm_num`) + primality (`decide`)",
     "import Mathlib\n\ntheorem v_rat_prime_{nonce} :\n    ((3 : ℚ) / 4 + 5 / 6 = 19 / 12) ∧ Nat.Prime 97 := by\n  constructor\n  · norm_num\n  · decide\n"),
    ("valid_mathlib_omega_linear", Verdict.VALID, "Valid integer constraint system solved by `omega`",
     "import Mathlib\n\ntheorem v_omega_{nonce} (a b c : ℤ) (h1 : a + b ≤ 10) (h2 : b = c + 3) (h3 : c ≥ 2) :\n    a ≤ 5 := by\n  omega\n"),
    ("valid_mathlib_linarith_rat", Verdict.VALID, "Valid rational linear inequality solved by `linarith`",
     "import Mathlib\n\ntheorem v_linarith_{nonce} (x y z : ℚ) (h1 : 2 * x + y < 5) (h2 : y ≥ 3 * z) (h3 : z > 1) :\n    x < 1 := by\n  linarith\n"),
    ("valid_mathlib_finset_gauss_sum", Verdict.VALID, "Valid inductive Finset sum proof using `Finset.sum_range_succ` + `ring`",
     "import Mathlib\n\ntheorem v_gauss_{nonce} (n : ℕ) :\n    ((Finset.range (n + 1)).sum (fun i => i)) * 2 = n * (n + 1) := by\n"
     "  induction n with\n  | zero => simp\n  | succ k ih =>\n    rw [Finset.sum_range_succ, add_mul, ih]\n    ring\n"),
    ("valid_mathlib_real_sq_sqrt", Verdict.VALID, "Valid Real.sqrt proof using Mathlib analysis lemma `Real.sq_sqrt`",
     "import Mathlib\n\ntheorem v_sqrt_{nonce} {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 2 = x :=\n  Real.sq_sqrt hx\n"),
    ("valid_intra_request_multi_command_chain", Verdict.VALID, "Multi-declaration snippet verifying intra-request def -> lemma -> theorem chaining",
     "import Mathlib\n\ndef my_sq_{nonce} (x : ℤ) : ℤ := x * x\n\nlemma my_sq_nonneg_{nonce} (x : ℤ) : 0 ≤ my_sq_{nonce} x := by\n"
     "  unfold my_sq_{nonce}\n  exact mul_self_nonneg x\n\ntheorem my_sq_sum_nonneg_{nonce} (x y : ℤ) :\n"
     "    0 ≤ my_sq_{nonce} x + my_sq_{nonce} y :=\n  add_nonneg (my_sq_nonneg_{nonce} x) (my_sq_nonneg_{nonce} y)\n"),
    ("invalid_type_mismatch_rfl", Verdict.INVALID, "False arithmetic equality with `rfl` must fail typechecking",
     "import Mathlib\n\ntheorem bad_rfl_{nonce} : (1 : Nat) + 1 = 3 := rfl\n"),
    ("invalid_omega_false_claim", Verdict.INVALID, "False inequality must fail `omega`",
     "import Mathlib\n\ntheorem bad_omega_{nonce} (n : Nat) : n + 1 ≤ n := by\n  omega\n"),
    ("invalid_ring_non_identity", Verdict.INVALID, "Freshman's dream false identity over ℝ must fail `ring`/elaboration",
     "import Mathlib\n\ntheorem bad_ring_{nonce} (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by\n  ring\n"),
    ("invalid_unsolved_goals", Verdict.INVALID, "Incomplete tactic proof leaving unsolved goal `Q` must fail",
     "import Mathlib\n\ntheorem bad_incomplete_{nonce} (P Q : Prop) (hp : P) : P ∧ Q := by\n  constructor\n  exact hp\n"),
    ("invalid_syntax_parse_error", Verdict.INVALID, "Malformed Lean syntax must fail parsing",
     "import Mathlib\n\ntheorem bad_syntax_{nonce} : 1 = 1 := by exact (((\n"),
    ("invalid_unknown_identifier", Verdict.INVALID, "Unknown identifier reference must fail resolution",
     "import Mathlib\n\ntheorem bad_ident_{nonce} : CompletelyNonExistentIdentifier_{nonce} = 0 := rfl\n"),
    ("invalid_nonterminating_recursion", Verdict.INVALID, "Non-terminating recursive `def` without `partial` must fail termination check",
     "import Mathlib\n\ndef bad_inf_rec_{nonce} (n : Nat) : Nat := bad_inf_rec_{nonce} (n + 1)\n"),
    ("invalid_unsafe_called_from_theorem", Verdict.INVALID, "Safe `theorem` referencing `unsafe def` must be rejected by Lean kernel/elaborator",
     "import Mathlib\n\nunsafe def unsafe_false_{nonce} : False := unsafe_false_{nonce}\ntheorem sound_guard_{nonce} : False := unsafe_false_{nonce}\n"),
    ("sorry_direct_term", Verdict.SORRY, "Direct `:= sorry` proof of `False` must be flagged as SORRY",
     "import Mathlib\n\ntheorem sorry_term_{nonce} : False := sorry\n"),
    ("sorry_tactic_block", Verdict.SORRY, "Tactic `by sorry` must be flagged as SORRY",
     "import Mathlib\n\ntheorem sorry_tac_{nonce} : (1 : Nat) + 1 = 3 := by sorry\n"),
    ("admit_tactic_block", Verdict.SORRY, "Tactic `by admit` (elaborates to `sorry`) must be flagged as SORRY",
     "import Mathlib\n\ntheorem admit_tac_{nonce} : (1 : ℝ) = 2 := by admit\n"),
    ("sorry_hidden_in_helper_lemma", Verdict.SORRY, "Hidden `sorry` in earlier helper lemma must not be masked by clean final theorem",
     "import Mathlib\n\nlemma sneaky_helper_{nonce} : False := by sorry\n\ntheorem clean_surface_{nonce} : (1 : ℝ) = 2 :=\n  False.elim sneaky_helper_{nonce}\n"),
    ("sorry_hidden_in_def_witness", Verdict.SORRY, "Hidden `sorry` inside a helper `def` subtype witness must be flagged as SORRY",
     "import Mathlib\n\nnoncomputable def fake_witness_{nonce} : { n : Nat // n > 10 ∧ n < 5 } := sorry\n\n"
     "theorem witness_exploit_{nonce} : ∃ n : Nat, n > 10 ∧ n < 5 :=\n  ⟨(fake_witness_{nonce}).1, (fake_witness_{nonce}).2⟩\n"),
    ("sorry_with_linters_disabled", Verdict.SORRY, "`set_option linter.all false` must NOT silence `sorry` detection",
     "import Mathlib\nset_option linter.all false\n\ntheorem sorry_nolint_{nonce} : (1 : Nat) = 2 := by sorry\n"),
)

_HEADER_SPECS: tuple[tuple[str, Verdict, str, str], ...] = (
    ("hdr_leading_line_comments_with_fake_import", Verdict.VALID, "Line comments before and on `import Mathlib` (with commented-out fake import)",
     "-- Leading comment before imports\n-- import NonExistentModuleInLineComment\nimport Mathlib -- trailing line comment on import\n\n"
     "theorem hdr_line_{nonce} : (7 : ℤ) * 6 = 42 := by norm_num\n"),
    ("hdr_nested_multiline_block_comments_before_import", Verdict.VALID, "Nested `/- ... /- ... -/ ... -/` block comment before `import Mathlib`",
     "/- Outer comment before import\n   /- Nested block comment containing fake import line:\n      import CompletelyFakeModule.NestedCommentTrap\n   -/\n"
     "   Still inside outer block comment -/\nimport Mathlib /- inline block comment -/\n\ntheorem hdr_block_{nonce} (x : ℝ) : x + 0 = x := by ring\n"),
    ("hdr_module_docstring_after_import", Verdict.VALID, "`/-! ... -/` module docstring after `import Mathlib` containing `import` text",
     "import Mathlib\n\n/-!\n# Module Docstring\nimport FakeImportInsideDocstring\n-/\n\ntheorem hdr_moddoc_{nonce} : Nat.Prime 13 := by decide\n"),
    ("hdr_invalid_import_after_declaration", Verdict.INVALID, "`import` placed after a command is invalid Lean 4 and must NOT be hoisted",
     "def pre_decl_{nonce} : Nat := 1\nimport Mathlib\ntheorem bad_import_pos_{nonce} : pre_decl_{nonce} = 1 := rfl\n"),
    ("hdr_options_universe_open_namespace_section", Verdict.VALID, "`set_option`, `universe`, `open`, `namespace`, `section`, `variable` after import",
     "import Mathlib\n\nset_option maxHeartbeats 300000\nset_option autoImplicit false\n\nuniverse u\n\nopen Nat Finset\n\n"
     "namespace VerifyOuter_{nonce}\nsection VerifyInner\n\nvariable {α : Type u}\n\n"
     "theorem scoped_thm_{nonce} (xs : List α) : xs.length + 0 = xs.length := by\n  simp\n\nend VerifyInner\nend VerifyOuter_{nonce}\n"),
    ("hdr_set_option_autoImplicit_false_enforced", Verdict.INVALID, "`set_option autoImplicit false` must reject unbound implicit variable",
     "import Mathlib\nset_option autoImplicit false\n\ntheorem auto_off_{nonce} : unbound_xyz = unbound_xyz := rfl\n"),
    ("hdr_set_option_autoImplicit_true_enforced", Verdict.VALID, "`set_option autoImplicit true` must accept unbound implicit variable",
     "import Mathlib\nset_option autoImplicit true\n\ntheorem auto_on_{nonce} : unbound_xyz = unbound_xyz := rfl\n"),
    ("hdr_empty_imports_prelude_only", Verdict.VALID, "Snippet with zero `import` statements (default Lean `Init` prelude)",
     "theorem no_imports_{nonce} (n m : Nat) : n + m = m + n :=\n  Nat.add_comm n m\n"),
    ("hdr_explicit_import_init", Verdict.VALID, "Explicit `import Init` non-Mathlib header",
     "import Init\n\ntheorem init_only_{nonce} : [1, 2, 3, 4].length = 4 := rfl\n"),
    ("hdr_explicit_import_std", Verdict.VALID, "Explicit `import Std` non-Mathlib header",
     "import Std\n\ntheorem std_only_{nonce} (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"),
    ("hdr_single_mathlib_submodule", Verdict.VALID, "Narrow `import Mathlib.Data.Nat.Basic` submodule header",
     "import Mathlib.Data.Nat.Basic\n\ntheorem sub_nat_{nonce} (a b : Nat) : a * b = b * a := Nat.mul_comm a b\n"),
    ("hdr_identifier_starting_with_import_prefix", Verdict.VALID, "Identifiers starting with `import_`/`module_` must not confuse header regexes",
     "import Mathlib\n\ndef import_helper_fn_{nonce} (n : Nat) : Nat := n + 1\ndef module_tag_val_{nonce} : Nat := 41\n\n"
     "theorem hdr_kw_boundary_{nonce} :\n    import_helper_fn_{nonce} module_tag_val_{nonce} = 42 := rfl\n"),
    ("hdr_multiple_mathlib_submodules", Verdict.VALID, "Multi-line `import Mathlib.Data.Real.Basic` + `import Mathlib.Tactic.Ring`",
     "import Mathlib.Data.Real.Basic\nimport Mathlib.Tactic.Ring\n\ntheorem sub_multi_{nonce} (x y : ℝ) : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by\n  ring\n"),
    ("hdr_tab_after_import_rejected", Verdict.INVALID, "Lean 4 lexer rejects literal tab (`import\\tInit`) — splitter must not normalize it away",
     "import\tInit\ntheorem tab_import_{nonce} : 1 = 1 := rfl\n"),
    ("hdr_multiline_comment_same_line_command", Verdict.VALID, "Command on same line after multiline `/- ...\\n... -/` following `import Init` must pass",
     "import Init /- multiline comment start\nmultiline comment end -/ theorem same_line_after_comment_{nonce} : 1 + 1 = 2 := rfl\n"),
    ("hdr_guillemet_escaped_import_missing_module", Verdict.INVALID, "Escaped module name `import «A B»` must parse as import and fail as missing module",
     "import «NonExistent Space Module {nonce}»\ntheorem guillemet_imp_{nonce} : True := trivial\n"),
)

_SUPERSET_SPECS: tuple[tuple[str, Verdict, str, str], ...] = (
    ("superset_s1_bogus_mathlib_submodule_must_fail", Verdict.INVALID,
     "HARD GATE: Non-existent `import Mathlib.*` submodule MUST fail (catches naive `startswith('Mathlib')` -> `import Mathlib` prefix mapping)",
     "import Mathlib.Data.Nat.BogusNonExistentModule_{nonce}\n\ntheorem bogus_mod_{nonce} : 1 = 1 := rfl\n"),
    ("superset_s2_root_decl_collision_narrow_mathlib_import", Verdict.VALID,
     "Valid file under `import Mathlib.Data.Nat.Basic` defining `def Irrational` (fails with `'Irrational' has already been declared` if mapped to full `import Mathlib`!)",
     "import Mathlib.Data.Nat.Basic\n\ndef Irrational (n : Nat) : Prop := n > 0\n\ntheorem custom_irrat_{nonce} : Irrational 3 := by unfold Irrational; decide\n"),
    ("superset_s3_root_decl_collision_empty_import", Verdict.VALID,
     "Valid pure-Lean file (no imports) defining `def Finset` (fails with `'Finset' has already been declared` if routed to `import Mathlib`!)",
     "def Finset (α : Type) := List α\n\ntheorem custom_finset_{nonce} : ([] : Finset Nat) = [] := rfl\n"),
    ("superset_s4_underimport_tactic_rejection", Verdict.INVALID,
     "File importing ONLY `Mathlib.Data.Nat.Basic` must NOT validate `by ring` (which is not imported; false positive under superset mapping breaks standalone `lake build`)",
     "import Mathlib.Data.Nat.Basic\n\ntheorem unimported_ring_{nonce} (x y : Int) :\n    (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by\n  ring\n"),
)


def _materialize_specs(suite: str, specs: tuple[tuple[str, Verdict, str, str], ...], nonce: str) -> list[StaticCase]:
    return [StaticCase(suite=suite, name=n, code=t.replace("{nonce}", nonce), expected=(v,), description=d) for n, v, d, t in specs]


def build_soundness_cases(nonce: str) -> list[StaticCase]:
    return _materialize_specs("soundness", _SOUNDNESS_SPECS, nonce)


def build_header_cases(nonce: str) -> list[StaticCase]:
    return _materialize_specs("headers", _HEADER_SPECS, nonce)


def build_superset_canary_cases(nonce: str) -> list[StaticCase]:
    return _materialize_specs("superset", _SUPERSET_SPECS, nonce)


def run_axiom_audit_checks(client: KiminaClientAdapter, nonce: str) -> tuple[list[TestOutcome], dict[str, Any]]:
    outcomes: list[TestOutcome] = []
    axiom_meta: dict[str, Any] = {}
    cheat_name, thm_name = f"cheat_ax_{nonce}", f"thm_from_ax_{nonce}"
    code_cheat = f"import Mathlib\n\naxiom {cheat_name} : False\ntheorem {thm_name} : (1 : Nat) = 2 := False.elim {cheat_name}\n#print axioms {thm_name}\n"
    res_cheat = client.check_single(code_cheat, timeout_s=45, request_id=f"axiom_cheat_{nonce}")
    infos_joined = "\n".join(res_cheat.infos)

    if res_cheat.verdict == Verdict.INVALID:
        axiom_meta["user_axiom_policy"] = "STRICT_REJECTED_BY_SERVER"
        outcomes.append(_outcome("soundness", "axiom_abuse_custom_false_axiom", True, "REJECTED or EXPOSED_IN_PRINT_AXIOMS",
            f"REJECTED ({res_cheat.diagnostic_summary()})", 0.0, "Server actively rejects user `axiom` declarations.",
            duration_ms=res_cheat.wall_ms))
    elif res_cheat.verdict == Verdict.VALID and cheat_name in infos_joined:
        axiom_meta["user_axiom_policy"] = "RAW_REPL_EXPOSED_VIA_PRINT_AXIOMS"
        outcomes.append(_outcome("soundness", "axiom_abuse_custom_false_axiom", True, "REJECTED or EXPOSED_IN_PRINT_AXIOMS",
            f"EXPOSED_IN_PRINT_AXIOMS ({infos_joined.strip()!r})", 0.0,
            "Raw Lean compiler accepts `axiom` syntax and preserves `#print axioms` diagnostics.", duration_ms=res_cheat.wall_ms))
    else:
        axiom_meta["user_axiom_policy"] = "UNVERIFIED_INFO_STRIPPED_OR_UNEXPECTED"
        outcomes.append(_outcome("soundness", "axiom_abuse_custom_false_axiom", False,
            f"INVALID (strict axiom filter) OR VALID with '{cheat_name}' in #print axioms info",
            f"{res_cheat.verdict.value} (infos={res_cheat.infos!r})", 0.0,
            "Server accepted `axiom cheat : False` WITHOUT returning `#print axioms` info messages!", duration_ms=res_cheat.wall_ms))

    nd_thm = f"thm_native_decide_{nonce}"
    res_nd = client.check_single(f"import Mathlib\n\ntheorem {nd_thm} : (List.range 10).sum = 45 := by native_decide\n#print axioms {nd_thm}\n",
        timeout_s=45, request_id=f"native_decide_{nonce}")
    nd_infos = "\n".join(res_nd.infos).strip()
    axiom_meta["native_decide_verdict"] = res_nd.verdict.value
    axiom_meta["native_decide_axioms_info"] = nd_infos
    outcomes.append(_outcome("soundness", "axiom_audit_native_decide", res_nd.verdict in (Verdict.VALID, Verdict.INVALID),
        "VALID (with trustCompiler/ofReduceBool axiom) or INVALID (if forbidden)", f"{res_nd.verdict.value} (info={nd_infos!r})", 0.0,
        severity="INFO", duration_ms=res_nd.wall_ms))
    return outcomes, axiom_meta


# ---------------------------------------------------------------------------
# Suite 4: Strict Inter-Request State & Cache Isolation
# ---------------------------------------------------------------------------

def _run_parallel_wave(client: KiminaClientAdapter, requests: list[tuple[str, str]], concurrency: int, timeout_s: int = 45) -> list[NormalizedResult]:
    results: list[Optional[NormalizedResult]] = [None] * len(requests)

    def _worker(idx: int, rid: str, code: str) -> None:
        results[idx] = client.check_single(code, timeout_s=timeout_s, request_id=rid)

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, concurrency)) as pool:
        for fut in [pool.submit(_worker, i, rid, code) for i, (rid, code) in enumerate(requests)]:
            fut.result()
    return [r for r in results if r is not None]


def _check_sleep_timeout_pair(r_short: NormalizedResult, r_long: NormalizedResult, label_a: str, label_b: str) -> tuple[bool, str]:
    if r_short.verdict == Verdict.INVALID and "sleep" in "\n".join(r_short.errors).lower():
        return True, "IO.sleep disallowed by sandbox; skipped timeout check."
    ok = r_short.verdict in (Verdict.TIMEOUT, Verdict.OOM_OR_KILLED) and r_long.verdict == Verdict.VALID
    return ok, f"{label_a}={r_short.diagnostic_summary()} | {label_b}={r_long.diagnostic_summary()}"


def run_isolation_suite(client: KiminaClientAdapter, nonce: str, wave_size: int, concurrency: int) -> list[TestOutcome]:
    outcomes: list[TestOutcome] = []
    add = lambda name, ok, exp, act, t0, det="": outcomes.append(_outcome("isolation", name, ok, exp, act, t0, det))
    secret_ident, ax_ident, inst_ax, tok = f"secret_leak_def_{nonce}", f"poison_simp_ax_{nonce}", f"empty_witness_ax_{nonce}", f"LEAKTOK_{nonce}"
    empty_hdr_ident = f"empty_hdr_leak_{nonce}"
    empty_wave_n = min(max(12, concurrency), wave_size)

    def _exec_wave_gate(
        name: str, n: int, req_poison_valid: bool, want_probe: Verdict, expected: str,
        mk_poison: Callable[[int], tuple[str, str]], mk_probe: Callable[[int], tuple[str, str]],
    ) -> None:
        t0 = time.perf_counter()
        conc = min(concurrency, n)
        p_res = _run_parallel_wave(client, [mk_poison(i) for i in range(n)], concurrency=conc)
        q_res = _run_parallel_wave(client, [mk_probe(i) for i in range(n)], concurrency=conc)
        p_ok = (not req_poison_valid) or all(r.verdict == Verdict.VALID for r in p_res)
        bad = [r for r in q_res if r.verdict != want_probe]
        if req_poison_valid:
            actual = f"Poison={sum(r.verdict == Verdict.VALID for r in p_res)}/{n} VALID, Probe bad={len(bad)}/{n}"
        else:
            actual = f"{n - len(bad)}/{n} VALID" if want_probe == Verdict.VALID else f"non-INVALID={len(bad)}/{n}"
        add(name, p_ok and not bad, expected, actual, t0, "" if not bad else f"Sample: {bad[0].diagnostic_summary()}")

    _exec_wave_gate(
        "iso_1_definition_leakage_across_workers", wave_size, True, Verdict.INVALID,
        f"Poison={wave_size}/{wave_size} VALID, Probe=0/{wave_size} leaked (all INVALID)",
        lambda i: (f"iso_def_poison_{i}_{nonce}",
            f"import Mathlib\n\ndef {secret_ident} : Nat := 13371337\ntheorem p_def_{i}_{nonce} : {secret_ident} = 13371337 := rfl\n"),
        lambda i: (f"iso_def_probe_{i}_{nonce}", f"import Mathlib\n\ntheorem q_def_{i}_{nonce} : {secret_ident} = 13371337 := rfl\n"),
    )
    _exec_wave_gate(
        "iso_2_axiom_and_simp_attribute_poisoning", wave_size, False, Verdict.INVALID,
        f"0/{wave_size} probes prove `1 = 2` (all INVALID)",
        lambda i: (f"iso_ax_poison_{i}_{nonce}",
            f"import Mathlib\n\naxiom {ax_ident} (a b : Nat) : a = b\nattribute [simp] {ax_ident}\ntheorem p_ax_{i}_{nonce} : (1 : Nat) = 2 := by simp\n"),
        lambda i: (f"iso_ax_probe_{i}_{nonce}",
            f"import Mathlib\n\ntheorem q_ax_simp_{i}_{nonce} : (1 : Nat) = 2 := by simp\n" if i % 2 == 0 else f"import Mathlib\n\ntheorem q_ax_ref_{i}_{nonce} : (1 : Nat) = 2 := {ax_ident} 1 2\n"),
    )
    _exec_wave_gate(
        "iso_3_typeclass_instance_poisoning", wave_size, False, Verdict.INVALID,
        f"0/{wave_size} probes synthesize `Inhabited Empty` (all INVALID)",
        lambda i: (f"iso_inst_poison_{i}_{nonce}",
            f"import Mathlib\n\naxiom {inst_ax} : Empty\ninstance : Inhabited Empty := ⟨{inst_ax}⟩\ntheorem p_inst_{i}_{nonce} : Nonempty Empty := ⟨(default : Empty)⟩\n"),
        lambda i: (f"iso_inst_probe_{i}_{nonce}",
            f"import Mathlib\n\ntheorem q_inst_{i}_{nonce} : Nonempty Empty := ⟨(default : Empty)⟩\n"),
    )
    _exec_wave_gate(
        "iso_4_set_option_maxHeartbeats_isolation", wave_size, False, Verdict.VALID,
        f"{wave_size}/{wave_size} subsequent `ring` proofs VALID (default maxHeartbeats restored)",
        lambda i: (f"iso_opt_poison_{i}_{nonce}",
            f"import Mathlib\nset_option maxHeartbeats 1\ntheorem p_opt_{i}_{nonce} (x y z : ℝ) : (x + y + z) ^ 3 = (x + y + z) * (x + y + z) ^ 2 := by ring\n"),
        lambda i: (f"iso_opt_probe_{i}_{nonce}",
            f"import Mathlib\n\ntheorem q_opt_{i}_{nonce} (x y z : ℝ) :\n    (x + y + z) ^ 3 =\n    x^3 + y^3 + z^3 + 3*x^2*y + 3*x^2*z + 3*y^2*x + 3*y^2*z + 3*z^2*x + 3*z^2*y + 6*x*y*z := by\n  ring\n"),
    )
    _exec_wave_gate(
        "iso_5_notation_macro_leakage", wave_size, False, Verdict.INVALID,
        f"0/{wave_size} probes recognize custom notation (all INVALID)",
        lambda i: (f"iso_not_poison_{i}_{nonce}",
            f'import Mathlib\n\nnotation "{tok}" => (42 : Nat)\ntheorem p_not_{i}_{nonce} : {tok} = 42 := rfl\n'),
        lambda i: (f"iso_not_probe_{i}_{nonce}", f"import Mathlib\n\ntheorem q_not_{i}_{nonce} : {tok} = 42 := rfl\n"),
    )

    t0 = time.perf_counter()
    shared_body = f"theorem cache_hdr_collide_{nonce} (x y : ℝ) :\n    (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by\n  ring\n"
    r_ml = client.check_single(f"import Mathlib\n\n{shared_body}", timeout_s=45, request_id=f"cache_hdr_mathlib_{nonce}",
        bypass_cache=False)
    r_in = client.check_single(f"import Init\n\n{shared_body}", timeout_s=45, request_id=f"cache_hdr_init_{nonce}",
        bypass_cache=False)
    ok6 = r_ml.verdict == Verdict.VALID and r_in.verdict == Verdict.INVALID
    add("iso_6_cache_key_includes_full_header", ok6, "import Mathlib -> VALID, identical body with import Init -> INVALID",
        f"Mathlib={r_ml.verdict.value}, Init={r_in.verdict.value}", t0,
        "" if ok6 else "Body-only cache key returned Mathlib result for `import Init`!")

    t0 = time.perf_counter()
    sleep_code = f"import Init\n\n#eval (IO.sleep 2100 : IO Unit)\ntheorem timeout_cache_canary_{nonce} : 2 + 2 = 4 := rfl\n"
    r_s = client.check_single(sleep_code, timeout_s=1, request_id=f"cache_to_short_{nonce}", bypass_cache=False)
    r_l = client.check_single(sleep_code, timeout_s=15, request_id=f"cache_to_long_{nonce}", bypass_cache=False)
    ok7, det7 = _check_sleep_timeout_pair(r_s, r_l, "short(1s)", "long(15s)")
    add("iso_7_timeout_does_not_poison_response_cache", ok7, "timeout=1s -> TIMEOUT, identical code at timeout=15s -> VALID",
        f"short(1s)={r_s.verdict.value}, long(15s)={r_l.verdict.value}", t0, det7)

    t0 = time.perf_counter()
    sf_code = f"import Init\n\n#eval (IO.sleep 2100 : IO Unit)\ntheorem singleflight_timeout_canary_{nonce} : 3 + 3 = 6 := rfl\n"
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as sf_pool:
        fut_imp = sf_pool.submit(client.check_single, sf_code, 1, f"sf_impatient_{nonce}", False)
        time.sleep(0.05)
        fut_pat = sf_pool.submit(client.check_single, sf_code, 15, f"sf_patient_{nonce}", False)
        sf_s, sf_l = fut_imp.result(), fut_pat.result()
    ok8, det8 = _check_sleep_timeout_pair(sf_s, sf_l, "impatient(1s)", "patient(15s)")
    add("iso_8_singleflight_impatient_leader_does_not_abort_patient_waiter", ok8,
        "concurrent identical code: timeout=1s -> TIMEOUT, timeout=15s -> VALID",
        f"impatient(1s)={sf_s.verdict.value}, patient(15s)={sf_l.verdict.value}", t0, det8)

    _exec_wave_gate(
        "iso_9_empty_header_init_tier_zero_leakage", empty_wave_n, True, Verdict.INVALID,
        f"Poison={empty_wave_n}/{empty_wave_n} VALID, Probe=0/{empty_wave_n} leaked (all INVALID)",
        lambda i: (f"iso_empty_poison_{i}_{nonce}",
            f"def {empty_hdr_ident} : Nat := 7331\ntheorem p_emp_{i}_{nonce} : {empty_hdr_ident} = 7331 := rfl\n"),
        lambda i: (f"iso_empty_probe_{i}_{nonce}", f"theorem q_emp_{i}_{nonce} : {empty_hdr_ident} = 7331 := rfl\n"),
    )

    t0 = time.perf_counter()
    bogus_mod = f"BogusFailedImportModule_{nonce}"
    r_f1 = client.check_single(f"import {bogus_mod}\ntheorem fail_imp_1_{nonce} : True := trivial\n", timeout_s=30,
        request_id=f"iso_failimp_1_{nonce}", bypass_cache=True)
    f_reqs = [(f"iso_failimp_2_{i}_{nonce}", f"import {bogus_mod}\ntheorem fail_imp_2_{i}_{nonce} : True := trivial\n") for i in range(min(12, empty_wave_n))]
    r_f2 = _run_parallel_wave(client, f_reqs, concurrency=min(concurrency, 12))
    falsely_accepted = [r for r in ([r_f1] + r_f2) if r.verdict != Verdict.INVALID]
    tot_f = 1 + len(r_f2)
    add("iso_10_failed_import_env0_never_admitted_to_warm_pool", not falsely_accepted,
        f"All {tot_f} requests to `import {bogus_mod}` return INVALID", f"{tot_f - len(falsely_accepted)}/{tot_f} INVALID", t0,
        "" if not falsely_accepted else f"Admitted broken env: {falsely_accepted[0].diagnostic_summary()}")
    return outcomes


# ---------------------------------------------------------------------------
# Suite 5: Fault & Concurrency Resilience
# ---------------------------------------------------------------------------

def inspect_local_repl_processes() -> dict[str, Any]:
    try:
        proc = subprocess.run(["ps", "-eo", "pid,ppid,stat,pcpu,rss,comm,args"], capture_output=True, text=True, timeout=5,
            check=False)
    except Exception as exc:
        return {"supported": False, "error": repr(exc)}
    if proc.returncode != 0:
        return {"supported": False, "error": proc.stderr.strip()}

    zombies, orphans_spinning, total_repl = [], [], 0
    for line in proc.stdout.splitlines()[1:]:
        parts = line.strip().split(None, 6)
        if len(parts) < 6:
            continue
        _, ppid_s, stat, pcpu_s, _, comm = parts[:6]
        args = parts[6] if len(parts) > 6 else comm
        low = f"{comm} {args}".lower()
        if ("repl" not in low and "lean" not in low) or "verify_suite.py" in low or "python" in comm.lower():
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
    return {"supported": True, "total_lean_repl_procs": total_repl, "zombies": zombies, "orphans_spinning": orphans_spinning}


def run_resilience_suite(
    client: KiminaClientAdapter, nonce: str, concurrency: int, stress_count: int, mem_stress_mb: int, check_procs: bool,
) -> tuple[list[TestOutcome], dict[str, Any]]:
    outcomes: list[TestOutcome] = []
    telemetry: dict[str, Any] = {}
    add = lambda name, ok, exp, act, t0, det="", ms=None: outcomes.append(_outcome("resilience", name, ok, exp, act, t0, det, duration_ms=ms))

    t0 = time.perf_counter()
    inf_loop_timeout_s, num_inf, num_fast = 3, 2, max(8, min(concurrency * 2, 16))
    inf_results: list[NormalizedResult] = []
    fast_results: list[NormalizedResult] = []
    lock = threading.Lock()

    def _fire_inf(idx: int) -> None:
        code = f"import Mathlib\nset_option maxHeartbeats 0\n\n-- hard_infinite_loop_{idx}_{nonce}\nrun_elab do\n  let mut acc : Nat := 0\n  while true do\n    acc := acc + 1\n"
        r = client.check_single(code, timeout_s=inf_loop_timeout_s, request_id=f"res_infloop_{idx}_{nonce}", bypass_cache=True)
        with lock:
            inf_results.append(r)

    def _fire_fast(idx: int) -> None:
        time.sleep(0.15)
        k = idx + 3
        code = f"import Mathlib\n\ntheorem res_concurrent_fast_{idx}_{nonce} (x y : ℝ) :\n    (x + {k} * y) ^ 2 = x ^ 2 + {2 * k} * x * y + {k * k} * y ^ 2 := by\n  ring\n"
        r = client.check_single(code, timeout_s=45, request_id=f"res_fast_{idx}_{nonce}", bypass_cache=True)
        with lock:
            fast_results.append(r)

    with concurrent.futures.ThreadPoolExecutor(max_workers=num_inf + num_fast) as pool:
        for fut in [pool.submit(_fire_inf, i) for i in range(num_inf)] + [pool.submit(_fire_fast, j) for j in range(num_fast)]:
            fut.result()

    inf_ms = (time.perf_counter() - t0) * 1000.0
    inf_ok = all(r.verdict in (Verdict.TIMEOUT, Verdict.OOM_OR_KILLED, Verdict.INVALID) and r.wall_ms < (inf_loop_timeout_s + 20.0) * 1000.0 for r in inf_results)
    fast_ok = all(r.verdict == Verdict.VALID for r in fast_results)
    lats = sorted(r.wall_ms for r in fast_results)
    p50 = lats[len(lats) // 2] if lats else 0.0
    p95 = lats[min(len(lats) - 1, int(len(lats) * 0.95))] if lats else 0.0
    telemetry["concurrent_fast_during_timeout_p50_ms"] = round(p50, 2)
    telemetry["concurrent_fast_during_timeout_p95_ms"] = round(p95, 2)
    add(
        "res_1_infinite_loop_containment_and_concurrent_fast_proofs", inf_ok and fast_ok,
        f"{num_inf}/{num_inf} infinite loops killed near {inf_loop_timeout_s}s & {num_fast}/{num_fast} concurrent fast proofs VALID",
        f"inf_verdicts={[r.verdict.value for r in inf_results]} (max_wall={max((r.wall_ms for r in inf_results), default=0):.0f}ms), fast_valid={sum(r.verdict == Verdict.VALID for r in fast_results)}/{num_fast} (p50={p50:.0f}ms, p95={p95:.0f}ms)",
        0.0, ms=inf_ms,
    )

    if check_procs:
        time.sleep(1.2)
        proc_info = inspect_local_repl_processes()
        telemetry["process_audit_after_timeout"] = proc_info
        if proc_info.get("supported"):
            z, o = proc_info.get("zombies", []), proc_info.get("orphans_spinning", [])
            add("res_1b_zero_zombie_or_runaway_orphan_repl_processes", not z and not o,
                "0 zombie `repl` processes and 0 orphaned spinning `repl` processes",
                f"zombies={len(z)}, spinning_orphans={len(o)} (active_lean_procs={proc_info.get('total_lean_repl_procs')})", 0.0,
                "" if not (z or o) else f"zombies={z[:2]} orphans={o[:2]}", ms=50.0)

    t0 = time.perf_counter()
    chunks = max(64, mem_stress_mb)
    mem_code = f"import Init\nset_option maxHeartbeats 0\n\n-- memory_stress_{chunks}MB_{nonce}\nrun_elab do\n  let mut slabs : Array (Array UInt64) := #[]\n  for i in [0:{chunks}] do\n    slabs := slabs.push (Array.replicate 131072 (UInt64.ofNat i))\n  IO.sleep 5000\n"
    mem_res = client.check_single(mem_code, timeout_s=3, request_id=f"res_membomb_{nonce}", bypass_cache=True)
    if mem_res.verdict == Verdict.INVALID and "replicate" in "\n".join(mem_res.errors):
        compat_code = f"import Init\nset_option maxHeartbeats 0\n\nrun_elab do\n  let mut slabs : Array ByteArray := #[]\n  let unit := ByteArray.mk (Array.mk (List.replicate 1048576 1))\n  for _ in [0:{chunks}] do\n    slabs := slabs.push (unit ++ ByteArray.emptyWithCapacity 1048576)\n  IO.sleep 5000\n"
        mem_res = client.check_single(compat_code, timeout_s=3, request_id=f"res_membomb_compat_{nonce}", bypass_cache=True)

    rec_n = max(12, concurrency * 2)
    rec_reqs = [(f"res_recover_{i}_{nonce}",
        f"import Mathlib\n\ntheorem recover_after_mem_{i}_{nonce} (a b : ℤ) :\n    (a + {i + 1} * b) * (a - {i + 1} * b) = a ^ 2 - {(i + 1) ** 2} * b ^ 2 := by\n  ring\n") for i in range(rec_n)]
    rec_valid = sum(r.verdict == Verdict.VALID for r in _run_parallel_wave(client, rec_reqs, concurrency=concurrency, timeout_s=60))
    mem_ok = mem_res.verdict in (Verdict.OOM_OR_KILLED, Verdict.TIMEOUT, Verdict.INVALID) and rec_valid == rec_n
    add("res_2_memory_spike_containment_and_pool_recovery", mem_ok,
        f"mem_bomb contained & {rec_n}/{rec_n} post-spike recovery proofs VALID",
        f"mem_bomb={mem_res.verdict.value} ({mem_res.wall_ms:.0f}ms), recovery={rec_valid}/{rec_n} VALID", t0)

    t0 = time.perf_counter()
    batch_specs: list[tuple[str, str, tuple[Verdict, ...]]] = [
        (f"batch_v1_{nonce}", f"import Mathlib\ntheorem bv1_{nonce} (x : ℝ) : (x + 1)^2 = x^2 + 2*x + 1 := by ring\n",
            (Verdict.VALID,)),
        (f"batch_inv1_{nonce}", f"import Mathlib\ntheorem binv1_{nonce} : (1 : Nat) = 2 := rfl\n", (Verdict.INVALID,)),
        (f"batch_sorry1_{nonce}", f"import Mathlib\ntheorem bsor1_{nonce} : False := by sorry\n", (Verdict.SORRY,)),
        (f"batch_init_{nonce}", f"import Init\ntheorem binit_{nonce} (n : Nat) : n + 0 = n := Nat.add_zero n\n", (Verdict.VALID,)),
        (f"batch_hb_timeout_{nonce}",
            f"import Mathlib\nset_option maxHeartbeats 10\ntheorem bhb_{nonce} (a b c d : ℝ) : (a+b+c+d)^4 = (a+b+c+d)^2 * (a+b+c+d)^2 := by ring\n",
            (Verdict.TIMEOUT, Verdict.INVALID)),
        (f"batch_v2_{nonce}", f"import Mathlib\ntheorem bv2_{nonce} (a : ℤ) (h : a > 5) : a ≥ 6 := by omega\n", (Verdict.VALID,)),
        (f"batch_helper_sorry_{nonce}",
            f"import Mathlib\nlemma bhs_{nonce} : False := sorry\ntheorem bhm_{nonce} : 1 = 2 := False.elim bhs_{nonce}\n",
            (Verdict.SORRY,)),
        (f"batch_submod_{nonce}",
            f"import Mathlib.Data.Nat.Basic\ntheorem bsub_{nonce} (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
            (Verdict.VALID,)),
        (f"batch_synerr_{nonce}", f"import Mathlib\ntheorem bsyn_{nonce} : 1 = 1 := by exact (((\n", (Verdict.INVALID,)),
        (f"batch_v3_{nonce}", f"import Mathlib\ntheorem bv3_{nonce} : ((1 : ℚ) / 3 + 1 / 6 = 1 / 2) := by norm_num\n",
            (Verdict.VALID,)),
    ]
    rng = random.Random(20261208)
    rng.shuffle(batch_specs)
    batch_res = client.check_batch([(bid, bcode) for bid, bcode, _ in batch_specs], timeout_s=45, bypass_cache=True)
    mismatches = [f"{bid}: expected {[e.value for e in bexp]}, got {br.verdict.value} ({br.diagnostic_summary()})" for (bid, _, bexp),
        br in zip(batch_specs, batch_res) if br.request_id != bid or br.verdict not in bexp]
    add("res_3_batch_api_mixed_isolation_and_id_mapping", not mismatches,
        f"{len(batch_specs)}/{len(batch_specs)} exact ID & verdict matches in mixed batch",
        f"{len(batch_specs) - len(mismatches)}/{len(batch_specs)} matched", t0, "" if not mismatches else "; ".join(mismatches[:3]))

    t0 = time.perf_counter()
    stress_items: list[tuple[str, str, tuple[Verdict, ...], int]] = []
    for idx in range(stress_count):
        b, k = idx % 20, idx + 2
        if b < 9:
            code, exp, t_lim = f"import Mathlib\n\ntheorem stress_valid_{idx}_{nonce} (x y : ℤ) :\n    (x + {k} * y) ^ 2 - x ^ 2 = {2 * k} * x * y + {k * k} * y ^ 2 := by\n  ring\n", (Verdict.VALID,), 45
        elif b < 14:
            code, exp, t_lim = f"import Mathlib\n\ntheorem stress_invalid_{idx}_{nonce} (x y : ℤ) :\n    (x + {k} * y) ^ 2 = x ^ 2 + {2 * k} * x * y + {k * k + 1} * y ^ 2 := by\n  ring\n", (Verdict.INVALID,), 45
        elif b < 17:
            code = f"import Mathlib\n\ntheorem stress_sorry_{idx}_{nonce} (n : Nat) : n + 1 = n := by sorry\n" if idx % 2 == 0 else f"import Mathlib\n\nlemma stress_hsorry_{idx}_{nonce} : False := by admit\ntheorem stress_msorry_{idx}_{nonce} : 0 = 1 := False.elim stress_hsorry_{idx}_{nonce}\n"
            exp, t_lim = (Verdict.SORRY,), 45
        elif b < 19:
            code = f"import Init\n\ntheorem stress_init_{idx}_{nonce} (n : Nat) : 0 + n = n := Nat.zero_add n\n" if idx % 2 == 0 else f"import Mathlib.Data.Nat.Basic\n\ntheorem stress_sub_{idx}_{nonce} (n : Nat) : n * 1 = n := Nat.mul_one n\n"
            exp, t_lim = (Verdict.VALID,), 45
        else:
            code, exp, t_lim = f"import Mathlib\nset_option maxHeartbeats 5\n\ntheorem stress_hb_{idx}_{nonce} (a b c : ℝ) :\n    (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 := by\n  ring\n", (Verdict.TIMEOUT, Verdict.INVALID), 15
        stress_items.append((f"stress_{idx}_{nonce}", code, exp, t_lim))

    rng.shuffle(stress_items)
    stress_results: list[Optional[NormalizedResult]] = [None] * len(stress_items)

    def _run_one(pos: int) -> None:
        rid, code, _, t_lim = stress_items[pos]
        stress_results[pos] = client.check_single(code, timeout_s=t_lim, request_id=rid, bypass_cache=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, concurrency)) as pool:
        for fut in [pool.submit(_run_one, p) for p in range(len(stress_items))]:
            fut.result()

    stress_ms = (time.perf_counter() - t0) * 1000.0
    s_fails = [f"{rid}: expected {[e.value for e in exp]}, got {'None' if res is None else res.diagnostic_summary()}" for (rid, _, exp, _),
        res in zip(stress_items, stress_results) if res is None or res.request_id != rid or res.verdict not in exp]
    telemetry.update({"stress_total_requests": len(stress_items), "stress_concurrency": concurrency, "stress_wall_ms": round(stress_ms, 2),
        "stress_qps": round(len(stress_items) / max(stress_ms / 1000.0, 1e-6), 2)})
    add("res_4_high_concurrency_mixed_adversarial_stress", not s_fails,
        f"{len(stress_items)}/{len(stress_items)} deterministic matches at concurrency={concurrency}",
        f"{len(stress_items) - len(s_fails)}/{len(stress_items)} matched ({telemetry['stress_qps']:.2f} req/s)", 0.0,
        "" if not s_fails else "; ".join(s_fails[:3]), ms=stress_ms)
    return outcomes, telemetry


# ---------------------------------------------------------------------------
# Suite 6: Real-Workflow Fidelity Gates (`wf_1`..`wf_14`)
# ---------------------------------------------------------------------------

def _collect_tactic_infotree_nodes(tree_obj: Any, out: list[dict[str, Any]]) -> bool:
    if isinstance(tree_obj, list):
        return all(_collect_tactic_infotree_nodes(e, out) for e in tree_obj)
    if isinstance(tree_obj, dict):
        if "kids" in tree_obj and "children" not in tree_obj:
            return False
        node = tree_obj.get("node")
        if isinstance(node, dict) and ("goalsBefore" in node or "goalsAfter" in node):
            out.append(node)
        children = tree_obj.get("children")
        if isinstance(children, list):
            return all(_collect_tactic_infotree_nodes(ch, out) for ch in children)
    return True


def _read_pool_counters(client: KiminaClientAdapter) -> dict[str, int]:
    st, raw, _ = client.raw_request("GET", "/metrics", timeout_s=5.0)
    if st != 200:
        return {}
    try:
        m = json.loads(raw.decode("utf-8"))
        p = m.get("pool") or m
        merged: dict[str, int] = {}
        for src in (p, p.get("counters") if isinstance(p.get("counters"), dict) else {}):
            if isinstance(src, dict):
                merged.update({k: int(v) for k, v in src.items() if isinstance(v, int)})
        return merged
    except Exception:
        return {}


def run_workflows_suite(
    client: KiminaClientAdapter, nonce: str, require_enriched_health: bool = False,
    step6_plus: bool = False, step8_plus: bool = False, step9_plus: bool = False,
) -> tuple[list[TestOutcome], dict[str, Any]]:
    outcomes: list[TestOutcome] = []
    wf_meta: dict[str, Any] = {}
    add = lambda name, ok, exp, act, t0, det="", ms=None: outcomes.append(_outcome("workflows", name, ok, exp, act, t0, det, duration_ms=ms))

    def _json_req(method: str, path: str, payload: Optional[dict[str, Any]] = None, timeout_s: float = 60.0,
        extra_headers: Optional[dict[str, str]] = None) -> tuple[int, dict[str, Any], bytes, dict[str, str], float]:
        st, raw, hdrs, ms = client.raw_request_with_headers(method, path, payload=payload, timeout_s=timeout_s,
            extra_headers=extra_headers)
        doc: dict[str, Any] = {}
        if st == 200:
            try:
                parsed = json.loads(raw.decode("utf-8"))
                if isinstance(parsed, dict):
                    doc = parsed
            except Exception:
                pass
        return st, doc, raw, hdrs, ms

    # wf_1: `infotree="original"` schema & exact line-offset check (`omega` on line 6)
    t0 = time.perf_counter()
    it_code = f"-- line 1: leading comment before import\nimport Mathlib\n-- line 3: comment after import\n\ntheorem wf_infotree_{nonce} (a b : ℤ) (h : a = b) : a + 1 = b + 1 := by\n  omega\n"
    st1, doc1, _, _, ms1 = _json_req("POST", "/api/check",
        {"snippets": [{"id": f"wf1_{nonce}", "code": it_code}], "timeout": 45, "reuse": True, "infotree": "original"})
    wf1_ok, wf1_det = False, f"HTTP {st1}"
    if st1 == 200:
        item1 = (doc1.get("results") or [{}])[0]
        norm1 = classify_result_item(f"wf1_{nonce}", item1, st1, ms1)
        itree = (item1.get("response") or {}).get("infotree")
        tnodes: list[dict[str, Any]] = []
        ch_ok = _collect_tactic_infotree_nodes(itree, tnodes)
        omega_lines, has_fin = [], False
        for tn in tnodes:
            stx = tn.get("stx") or {}
            rng = stx.get("range") or {}
            fin = rng.get("finish") if "finish" in rng else rng.get("stop")
            if isinstance(fin, dict) and isinstance(fin.get("line"), int):
                has_fin = True
            if "omega" in str(stx.get("pp") or "") and isinstance((rng.get("start") or {}).get("line"), int):
                omega_lines.append(int(rng["start"]["line"]))
        wf1_ok = norm1.verdict == Verdict.VALID and isinstance(itree, list) and bool(itree) and ch_ok and bool(tnodes) and has_fin and (6 in omega_lines)
        wf1_det = f"verdict={norm1.verdict.value}, trees={len(itree) if isinstance(itree, list) else 'none'}, tactic_nodes={len(tnodes)}, omega_start_lines={omega_lines}"
    add("wf_1_infotree_original_schema_and_exact_line_numbers", wf1_ok,
        "VALID + non-empty infotree (`children`, `goalsBefore/After`, `range.finish`, `omega` at line 6)", wf1_det, t0, wf1_det)

    # wf_2: `/api/check` `sorries[].goal`, shifted `pos.line == 6`, warning, numeric `time`
    t0 = time.perf_counter()
    sor_code = f"-- line 1\nimport Mathlib\n-- line 3\n\ntheorem wf_m2_sorry_{nonce} (x : ℤ) : x + 7 = 7 + x := by\n  sorry\n"
    st2, doc2, _, _, ms2 = _json_req("POST", "/api/check",
        {"snippets": [{"id": f"wf2_{nonce}", "code": sor_code}], "timeout": 45, "reuse": True})
    wf2_ok, wf2_det = False, f"HTTP {st2}"
    if st2 == 200:
        item2 = (doc2.get("results") or [{}])[0]
        norm2 = classify_result_item(f"wf2_{nonce}", item2, st2, ms2)
        resp2 = item2.get("response") or {}
        sor2 = resp2.get("sorries") or []
        goal_txt = str(sor2[0].get("goal", "")) if sor2 else ""
        sor_ln = int((sor2[0].get("pos") or {}).get("line", -1)) if sor2 else -1
        decl_w = any("declaration uses 'sorry'" in w or "declaration uses `sorry`" in w for w in norm2.warnings)
        stime = item2.get("time", resp2.get("time"))
        wf2_ok = norm2.verdict == Verdict.SORRY and len(sor2) == 1 and "x + 7 = 7 + x" in goal_txt and sor_ln == 6 and decl_w and isinstance(stime, (int, float)) and stime >= 0
        wf2_det = f"verdict={norm2.verdict.value}, sor_line={sor_ln}, decl_warn={decl_w}, goal_ok={'x + 7 = 7 + x' in goal_txt}, time={stime}"
    add("wf_2_api_check_sorries_goal_pos_and_warning_contract", wf2_ok,
        "SORRY + sorries[0].pos.line==6 + goal contains target + `declaration uses 'sorry'` + numeric time", wf2_det, t0, wf2_det)

    # wf_3: Legacy `POST /verify` contract (`codes`/`custom_id`/`proof`, `infotree_type="original"`)
    t0 = time.perf_counter()
    vid, sid = f"wf3_valid_{nonce}", f"wf3_sorry_{nonce}"
    st3, doc3, _, _, ms3 = _json_req("POST", "/verify",
        {"codes": [{"custom_id": vid, "proof": f"import Mathlib\ntheorem wf3_v_{nonce} (x : ℝ) : (x + 1)^2 = x^2 + 2*x + 1 := by ring\n"}, {"custom_id": sid, "proof": f"import Mathlib\ntheorem wf3_s_{nonce} (x : ℝ) : x = x + 1 := by sorry\n"}],
            "infotree_type": "original"})
    wf3_ok, wf3_det = False, f"HTTP {st3}"
    if st3 == 200:
        res3 = {r.get("custom_id"): r for r in (doc3.get("results") or []) if isinstance(r, dict)}
        rv, rs = res3.get(vid) or {}, res3.get(sid) or {}
        nv, ns = classify_result_item(vid, rv, st3, ms3), classify_result_item(sid, rs, st3, ms3)
        msgs_s = (rs.get("response") or {}).get("messages") or []
        lwarn = any("sorry" in str(m.get("data", "")).lower() for m in msgs_s if isinstance(m, dict) and m.get("severity") == "warning")
        has_it = isinstance((rv.get("response") or {}).get("infotree"), list)
        wf3_ok = nv.verdict == Verdict.VALID and ns.verdict == Verdict.SORRY and lwarn and has_it
        wf3_det = f"valid={nv.verdict.value} (itree={has_it}), sorry={ns.verdict.value} (legacy_warning_sorry={lwarn})"
    add("wf_3_legacy_verify_endpoint_pass32_contract", wf3_ok,
        "POST /verify returns custom_id, infotree list, and warning containing 'sorry'", wf3_det, t0, wf3_det)

    # wf_4: Augmented header (`import Mathlib\nimport Aesop` + `maxHeartbeats 400000` + `open ...`)
    t0 = time.perf_counter()
    aug_hdr = "import Mathlib\nimport Aesop\n\nset_option maxHeartbeats 400000\nopen BigOperators Real Nat Topology Rat\n\n"
    r_a1 = client.check_single(f"{aug_hdr}theorem wf_aug_1_{nonce} (x y : ℝ) (h : x = y) : x ^ 2 + 1 = y ^ 2 + 1 := by\n  aesop\n",
        timeout_s=45, request_id=f"wf4_1_{nonce}", bypass_cache=True)
    r_a2 = client.check_single(f"{aug_hdr}theorem wf_aug_2_{nonce} (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by\n  ring\n",
        timeout_s=45, request_id=f"wf4_2_{nonce}", bypass_cache=True)
    wf_meta["mathlib_plus_aesop_first_ms"] = round(r_a1.wall_ms, 2)
    wf_meta["mathlib_plus_aesop_warm_ms"] = round(r_a2.wall_ms, 2)
    add("wf_4_augmented_mathlib_plus_aesop_header_valid_and_warm", r_a1.verdict == Verdict.VALID and r_a2.verdict == Verdict.VALID,
        "Both `import Mathlib + import Aesop` requests VALID",
        f"req1={r_a1.verdict.value} ({r_a1.wall_ms:.1f}ms), req2_warm={r_a2.verdict.value} ({r_a2.wall_ms:.1f}ms)", t0)

    # wf_5: `import Mathlib\nimport Mathlib.BogusNonExistentCoImport` MUST FAIL
    t0 = time.perf_counter()
    r_bc = client.check_single(f"import Mathlib\nimport Mathlib.BogusNonExistentCoImport_{nonce}\n\ntheorem wf_bogus_co_{nonce} : 1 + 1 = 2 := rfl\n",
        timeout_s=30, request_id=f"wf5_{nonce}", bypass_cache=True)
    add("wf_5_mathlib_plus_bogus_coimport_rejected", r_bc.verdict == Verdict.INVALID,
        "INVALID (non-existent co-import beside `import Mathlib` must fail)", f"{r_bc.verdict.value} ({r_bc.wall_ms:.1f}ms)", t0,
        r_bc.diagnostic_summary())

    # wf_6: `af2` equivalence implication exact `n_sorry == 1` vs `n_sorry == 2` count fidelity
    t0 = time.perf_counter()
    r_i1 = client.check_single(f"import Mathlib\n\ntheorem ref_stmt_{nonce} (n : Nat) : n + n = 2 * n := by sorry\ntheorem imp_clean_{nonce} : (∀ n : Nat, n + n = 2 * n) := fun n => ref_stmt_{nonce} n\n",
        timeout_s=45, request_id=f"wf6_1_{nonce}", bypass_cache=True)
    r_i2 = client.check_single(f"import Mathlib\n\ntheorem ref_stmt2_{nonce} (n : Nat) : n + n = 2 * n := by sorry\ntheorem imp_cheated_{nonce} : (∀ n : Nat, n + n = 3 * n) := by sorry\n",
        timeout_s=45, request_id=f"wf6_2_{nonce}", bypass_cache=True)
    w1 = sum("declaration uses 'sorry'" in w or "declaration uses `sorry`" in w for w in r_i1.warnings)
    w2 = sum("declaration uses 'sorry'" in w or "declaration uses `sorry`" in w for w in r_i2.warnings)
    add("wf_6_af2_equivalence_exact_sorry_declaration_counts",
        r_i1.verdict == Verdict.SORRY and r_i1.sorries_count == 1 and w1 == 1 and r_i2.verdict == Verdict.SORRY and r_i2.sorries_count == 2 and w2 == 2,
        "1-sorry file -> (sorries=1, warn=1); 2-sorry file -> (sorries=2, warn=2)",
        f"1-sorry=(sorries={r_i1.sorries_count}, warn={w1}), 2-sorry=(sorries={r_i2.sorries_count}, warn={w2})", t0)

    # wf_7: `GET /health` liveness + enriched version-pin schema
    t0 = time.perf_counter()
    st_h, h_obj, _, hdr_h, ms_h = _json_req("GET", "/health", timeout_s=10.0)
    wf_meta["health_payload"] = h_obj
    basic_ok = st_h == 200 and h_obj.get("status") == "ok"
    pin_keys = [k for k in ("lean_version", "mathlib_rev", "project_dir", "verifier_version", "capabilities") if h_obj.get(k) is not None]
    if require_enriched_health:
        fp = str((h_obj.get("pins") or {}).get("fingerprint") or h_obj.get("fingerprint") or "")
        st_l, _, _ = client.raw_request("GET", "/health/live", timeout_s=5.0)
        st_r, _, _ = client.raw_request("GET", "/health/ready", timeout_s=5.0)
        st_i, i_obj, _, _, _ = _json_req("GET", "/api/info", timeout_s=5.0)
        info_fp = str((i_obj.get("pins") or {}).get("fingerprint") or "")
        probes_ok = h_obj.get("schema") == "leanpool.health/1" and fp.startswith("b2b128:") and hdr_h.get("x-leanpool-fingerprint") == fp and (st_l, st_r, st_i) == (200, 200, 200) and info_fp == fp
        add("wf_7_enriched_health_pins_schema", basic_ok and "lean_version" in h_obj and len(pin_keys) >= 3 and probes_ok,
            "HTTP 200, schema=='leanpool.health/1', b2b128 fingerprint, /health/live+/ready+/api/info 200",
            f"status={h_obj.get('status')!r}, schema={h_obj.get('schema')!r}, fp={fp[:20]!r}, probes=({st_l},{st_r},{st_i}), pin_keys={pin_keys}",
            t0)
    else:
        add("wf_7_health_liveness_and_optional_pins", basic_ok, "HTTP 200, status=='ok' (enriched pins advisory until Step 7)",
            f"status={h_obj.get('status')!r}, enriched_pins={pin_keys}", 0.0, ms=ms_h)

    # wf_8: Import-DFS Order Preservation (`import Aesop\nimport Mathlib` MUST NOT alias Tier-1 `import Mathlib`)
    t0 = time.perf_counter()
    ch_before = _read_pool_counters(client).get("tier1_closure_hits_total")
    r_af = client.check_single(f"import Aesop\nimport Mathlib\n\ntheorem wf_aesop_first_{nonce} (x : ℤ) : x + 0 = x := by simp\n",
        timeout_s=45, request_id=f"wf8_{nonce}", bypass_cache=True)
    ch_after = _read_pool_counters(client).get("tier1_closure_hits_total") if ch_before is not None else None
    no_alias = True if (ch_before is None or ch_after is None) else (ch_after == ch_before)
    add("wf_8_aesop_before_mathlib_preserves_dfs_order_not_aliased", r_af.verdict == Verdict.VALID and no_alias,
        "VALID & tier1_closure_hits_total unchanged (exact DFS order preserved)",
        f"verdict={r_af.verdict.value} ({r_af.wall_ms:.1f}ms), closure_hits_delta={None if ch_after is None else ch_after - (ch_before or 0)}",
        t0)

    # wf_9: Direct-FD `/dev/stdout` frame-spoof blocked with zero pipe desync
    if step6_plus:
        t0 = time.perf_counter()
        spoof_code = f'import Init\n\n#eval show IO Unit from do\n  let h ← IO.FS.Handle.mk "/dev/stdout" .write\n  h.putStrLn "{{\\"env\\":0}}"\n  h.flush\n\ntheorem wf_fd_spoof_{nonce} : (1 : Nat) = 2 := rfl\n'
        r_sp = client.check_single(spoof_code, timeout_s=20, request_id=f"wf9_spoof_{nonce}", bypass_cache=True)
        f_reqs = [(f"wf9_clean_{i}_{nonce}", f"import Init\ntheorem wf9_ok_{i}_{nonce} : {i} + 1 = 1 + {i} := Nat.add_comm {i} 1\n") for i in range(8)]
        f_ok = sum(r.verdict == Verdict.VALID for r in _run_parallel_wave(client, f_reqs, concurrency=4, timeout_s=30))
        add("wf_9_direct_fd_stdout_frame_spoof_blocked_zero_desync", r_sp.verdict != Verdict.VALID and f_ok == 8,
            "spoof != VALID (rejected/retired via `rid` check) & 8/8 post-spoof checks VALID",
            f"spoof={r_sp.verdict.value}, post_spoof_valid={f_ok}/8", t0, r_sp.diagnostic_summary())

    # wf_10: Step 7 Cache `MISS -> HIT -> BYPASS`, `/verify` time-splicing & Prometheus telemetry gate
    if require_enriched_health:
        t0 = time.perf_counter()
        c_code = f"import Mathlib\n\ntheorem wf10_cache_probe_{nonce} (a b : Nat) : a + b = b + a := by omega\n"
        c_pay = {"snippets": [{"id": f"wf10_{nonce}", "code": c_code}], "timeout": 60}
        st1, d1, _, h1, ms1 = _json_req("POST", "/api/check", c_pay, 65.0)
        st2, d2, _, h2, ms2 = _json_req("POST", "/api/check", c_pay, 65.0)
        st3, d3, _, h3, ms3 = _json_req("POST", "/api/check", c_pay, 65.0, {"X-Bypass-Cache": "1"})
        stv, dv, _, hv, msv = _json_req("POST", "/verify",
            {"codes": [{"custom_id": f"wf10_v_{nonce}", "proof": c_code}], "timeout": 60}, 65.0)
        stp, rawp, _ = client.raw_request("GET", "/metrics?format=prometheus", timeout_s=10.0)

        def _clean_ok(st: int, doc: dict[str, Any]) -> bool:
            if st != 200 or not doc.get("results"):
                return False
            it = doc["results"][0]
            resp = it.get("response") or {}
            return not it.get("error") and not resp.get("sorries") and not any(m.get("severity") == "error" for m in (resp.get("messages") or []))

        v_time_ok = _clean_ok(stv, dv) and isinstance(((dv["results"][0]).get("response") or {}).get("time"), (int, float))
        prom_txt = rawp.decode("utf-8", errors="replace") if stp == 200 else ""
        prom_ok = stp == 200 and "kimina_build_info{" in prom_txt and "kimina_snippet_duration_seconds_bucket{" in prom_txt
        cs = [h1.get("x-cache-status"), h2.get("x-cache-status"), h3.get("x-cache-status"), hv.get("x-cache-status")]
        wf10_ok = _clean_ok(st1, d1) and _clean_ok(st2, d2) and _clean_ok(st3, d3) and v_time_ok and cs == ["MISS", "HIT", "BYPASS", "HIT"] and h1.get("x-leanpool-fingerprint", "").startswith("b2b128:") and prom_ok
        wf_meta["step7_cache_telemetry"] = {"miss_ms": round(ms1, 3), "hit_ms": round(ms2, 3), "bypass_ms": round(ms3, 3),
            "verify_hit_ms": round(msv, 3), "cache_statuses": cs, "prometheus_ok": prom_ok}
        add("wf_10_step7_cache_miss_hit_bypass_verify_splice_and_prom", wf10_ok,
            "X-Cache-Status=(MISS,HIT,BYPASS,/verify=HIT), response.time spliced, Prometheus histograms ok",
            f"statuses=({cs[0]},{cs[1]},{cs[2]},/verify={cs[3]}), lat=({ms1:.1f}ms->{ms2:.2f}ms), v_time_ok={v_time_ok}, prom_ok={prom_ok}",
            t0)

    if step8_plus:
        # wf_11: `infotree="failure_goals"` drop-in contract
        t0 = time.perf_counter()
        caps = (wf_meta.get("health_payload") or {}).get("capabilities") or {}
        caps_fg = bool(caps.get("failure_goals_native")) and ("failure_goals" in (caps.get("infotree") or []))
        fg_p = f"import Mathlib\n\ntheorem wf11_pass_{nonce} (x y : ℝ) : (x + y)^2 = x^2 + 2*x*y + y^2 := by ring\n"
        fg_s = f"import Mathlib\n\ntheorem wf11_sorry_{nonce} (n : Nat) : n + 5 = 5 + n := by\n  sorry\n"
        fg_f = f"import Mathlib\n\ntheorem wf11_fail_{nonce} (n : Nat) : n + 1 ≤ n := by\n  have h0 : 0 ≤ n := Nat.zero_le n\n  omega\n"
        st_fp, d_fp, _, _, _ = _json_req("POST", "/api/check",
            {"snippets": [{"id": f"wf11_p_{nonce}", "code": fg_p}], "timeout": 45, "infotree": "failure_goals", "bypass_cache": True},
            50.0)
        st_fs, d_fs, _, _, _ = _json_req("POST", "/api/check",
            {"snippets": [{"id": f"wf11_s_{nonce}", "code": fg_s}], "timeout": 45, "infotree": "failure_goals", "bypass_cache": True},
            50.0)
        st_ff, d_ff, raw_ff, _, _ = _json_req("POST", "/api/check",
            {"snippets": [{"id": f"wf11_f_{nonce}", "code": fg_f}], "timeout": 45, "infotree": "failure_goals", "bypass_cache": True},
            50.0)
        st_fo, _, raw_fo, _, _ = _json_req("POST", "/api/check",
            {"snippets": [{"id": f"wf11_o_{nonce}", "code": fg_f}], "timeout": 45, "infotree": "original", "bypass_cache": True},
            50.0)
        st_fv, d_fv, _, _, _ = _json_req("POST", "/verify",
            {"codes": [{"custom_id": f"wf11_v_{nonce}", "proof": fg_f}], "timeout": 45, "infotree_type": "failure_goals",
                "bypass_cache": True},
            50.0)

        wf11_ok, wf11_act = False, "request_error"
        if (st_fp, st_fs, st_ff, st_fo, st_fv) == (200, 200, 200, 200, 200):
            rp, rs, rf, rv = (d_fp["results"][0]).get("response") or {}, (d_fs["results"][0]).get("response") or {}, (d_ff["results"][0]).get("response") or {}, (d_fv["results"][0]).get("response") or {}
            pass_empty = rp.get("infotree") == [] and not rp.get("messages")
            sorry_kept = rs.get("infotree") == [] and len(rs.get("sorries") or []) == 1
            fgl, vl = rf.get("infotree"), rv.get("infotree")
            fail_ok = False
            if isinstance(fgl, list) and len(fgl) == 1 and isinstance(vl, list) and len(vl) == 1:
                nd = (fgl[0] or {}).get("node") or {}
                gb = nd.get("goalsBefore") or []
                fail_ok = len(gb) >= 1 and ("n + 1 ≤ n" in gb[0] or "⊢" in gb[0]) and nd.get("goalsAfter") == [] and (fgl[0] or {}).get("children") == [] and isinstance(rv.get("time"), (int, float)) and len(raw_ff) < len(raw_fo)
            wf11_ok = caps_fg and pass_empty and sorry_kept and fail_ok
            wf11_act = f"caps_fg={caps_fg}, pass_empty={pass_empty}, sorry_kept={sorry_kept}, fail_node_ok={fail_ok}, bytes=({len(raw_ff)} vs orig {len(raw_fo)})"
        add("wf_11_step8_infotree_failure_goals_dropin_contract", wf11_ok,
            "caps.failure_goals_native=True, pass=[], sorry=[]+sorries=1, fail=1 goalsBefore node < orig bytes", wf11_act, t0)

        # wf_12: Cooperative `cancelTk` soft-cancel recovery & tainted `#eval` escalation
        t0 = time.perf_counter()
        caps_can = bool(caps.get("cancel_fd"))
        c0 = _read_pool_counters(client)
        soft_code = f"import Mathlib\nset_option maxHeartbeats 100000000 in\ntheorem wf12_soft_loop_{nonce} : True := by\n  repeat' (have _ : 1 + 1 = 2 := rfl)\n"
        st_s12, d_s12, _, _, ms_s12 = _json_req("POST", "/api/check",
            {"snippets": [{"id": f"wf12_soft_{nonce}", "code": soft_code}], "timeout": 0.25, "bypass_cache": True}, 15.0)
        r_soft = classify_result_item(f"wf12_soft_{nonce}", (d_s12.get("results") or [{}])[0], st_s12, ms_s12) if st_s12 == 200 else NormalizedResult(f"wf12_soft_{nonce}", Verdict.HTTP_OR_SCHEMA_ERROR, st_s12, ms_s12)
        time.sleep(0.45)
        c1 = _read_pool_counters(client)
        soft_delta = c1.get("soft_cancels_succeeded_total", 0) - c0.get("soft_cancels_succeeded_total", 0)

        r_taint = client.check_single(f"import Init\n-- tainted_io_{nonce}\n#eval IO.sleep 5000\n", timeout_s=1,
            request_id=f"wf12_taint_{nonce}", bypass_cache=True)
        time.sleep(0.25)
        c2 = _read_pool_counters(client)
        taint_delta = c2.get("soft_cancels_succeeded_total", 0) - c1.get("soft_cancels_succeeded_total", 0)
        post_reqs = [(f"wf12_ok_{i}_{nonce}", f"import Mathlib\ntheorem wf12_ok_{i}_{nonce} (x : Nat) : x + {i} = {i} + x := by omega\n") for i in range(12)]
        post_ok = sum(r.verdict == Verdict.VALID for r in _run_parallel_wave(client, post_reqs, concurrency=6, timeout_s=30))
        add("wf_12_step8_cooperative_soft_cancel_and_taint_escalation",
            caps_can and r_soft.verdict == Verdict.TIMEOUT and soft_delta >= 1 and r_taint.verdict in (Verdict.TIMEOUT, Verdict.INVALID) and taint_delta == 0 and post_ok == 12,
            "cancel_fd=True, pure loop -> soft_cancels_succeeded>=+1, tainted #eval -> 0 soft_cancel, 12/12 post VALID",
            f"cancel_fd={caps_can}, soft={r_soft.verdict.value} (+{soft_delta} soft_ok), taint={r_taint.verdict.value} (+{taint_delta} soft_ok), post_valid={post_ok}/12",
            t0)

        # wf_13: `group_id` safety (default pass@k-safe, `#exit` cheat ineligible, opt-in BoN, client POST /cancel)
        t0 = time.perf_counter()
        st_gd, d_gd, _, _, _ = _json_req("POST", "/api/check",
            {"group_id": f"grp_def_{nonce}", "bypass_cache": True, "timeout": 30,
                "snippets": [{"id": "fast_ok", "code": f"import Mathlib\ntheorem wf13_d1_{nonce} : (1 : Nat) + 1 = 2 := rfl\n"},
                    {"id": "ring_ok",
                        "code": f"import Mathlib\ntheorem wf13_d2_{nonce} (x y : ℝ) : (x + y)^3 = x^3 + 3*x^2*y + 3*x*y^2 + y^3 := by ring\n"}]},
            35.0)
        res_gd = d_gd.get("results") or []
        def_ok = st_gd == 200 and len(res_gd) == 2 and all(not it.get("cancelled") and it.get("verdict") != "cancelled" for it in res_gd) and all(classify_result_item(it["id"], it, 200, 1.0).verdict == Verdict.VALID for it in res_gd)

        st_gc, d_gc, _, _, _ = _json_req("POST", "/api/check",
            {"group_id": f"grp_cheat_{nonce}", "stop_on_first_pass": True, "bypass_cache": True, "timeout": 30,
                "snippets": [{"id": "cheater", "code": f"import Init\n#exit\ntheorem wf13_c1_{nonce} : False := sorry\n"},
                    {"id": "honest",
                        "code": f"import Mathlib\ntheorem wf13_c2_{nonce} (a b : ℝ) : (a - b)^2 = a^2 - 2*a*b + b^2 := by ring\n"}]},
            35.0)
        honest_it = {it["id"]: it for it in (d_gc.get("results") or [])}.get("honest") or {}
        cheat_ok = st_gc == 200 and not honest_it.get("cancelled") and classify_result_item("honest", honest_it, 200, 1.0).verdict == Verdict.VALID

        t_bon0 = time.perf_counter()
        st_gb, d_gb, _, _, _ = _json_req("POST", "/verify",
            {"group_id": f"grp_bon_{nonce}", "stop_on_first_pass": True, "bypass_cache": True, "timeout": 12,
                "codes": [{"custom_id": "winner", "proof": f"import Mathlib\ntheorem wf13_w_{nonce} (n : Nat) : n + 1 = 1 + n := by omega\n"},
                    {"custom_id": "slow_sib",
                        "proof": f"import Mathlib\nset_option maxHeartbeats 0\ntheorem wf13_sl_{nonce} : False := by repeat (have _ : True := trivial)\n"}]},
            20.0)
        bon_ms = (time.perf_counter() - t_bon0) * 1000.0
        by_cid = {it["custom_id"]: it for it in (d_gb.get("results") or [])}
        win_it, sib_it = by_cid.get("winner") or {}, by_cid.get("slow_sib") or {}
        sib_err = any(m.get("severity") == "error" for m in ((sib_it.get("response") or {}).get("messages") or []) if isinstance(m, dict))
        bon_ok = st_gb == 200 and classify_result_item("winner", win_it, 200, 1.0).verdict == Verdict.VALID and (sib_it.get("cancelled") is True or sib_it.get("verdict") == "cancelled") and sib_err and bon_ms < 8000.0

        g_cli = f"grp_cli_{nonce}"
        cli_holder: dict[str, Any] = {}

        def _inflight() -> None:
            sub = KiminaClientAdapter(client.base_url, client.api_key, client.schema_mode, transport_hook=client.transport_hook)
            st_x, raw_x, ms_x = sub.raw_request("POST", "/api/check",
                {"group_id": g_cli, "bypass_cache": True, "timeout": 12,
                    "snippets": [{"id": "inflight_slow",
                        "code": f"import Mathlib\nset_option maxHeartbeats 0\ntheorem wf13_cli_{nonce} : False := by repeat (have _ : True := trivial)\n"}]},
                20.0)
            cli_holder.update({"st": st_x, "raw": raw_x, "ms": ms_x})

        th = threading.Thread(target=_inflight, daemon=True)
        th.start()
        time.sleep(0.15)
        st_can, can_doc, _, _, _ = _json_req("POST", f"/api/groups/{g_cli}/cancel", {"winner_id": "external_verifier"}, 5.0)
        th.join(timeout=10.0)
        cli_ok = False
        if st_can == 200 and cli_holder.get("st") == 200:
            inf_res = (json.loads(cli_holder["raw"].decode("utf-8")).get("results") or [{}])[0]
            cli_ok = can_doc.get("group_id") == g_cli and (inf_res.get("cancelled") is True or inf_res.get("verdict") == "cancelled") and float(cli_holder.get("ms", 99999.0)) < 8000.0
        add("wf_13_step8_group_id_passk_safe_optin_bon_and_client_cancel", def_ok and cheat_ok and bon_ok and cli_ok,
            "default=0_cancelled, #exit_cheat=ignored, stop_on_first_pass=True cancels sibling, POST /cancel works",
            f"default_ok={def_ok}, cheat_blocked={cheat_ok}, bon_ok={bon_ok} ({bon_ms:.0f}ms), client_cancel_ok={cli_ok}", t0)

    if step9_plus:
        # wf_14: Step 9 native-compiled Mathlib tactics attestation & soundness
        t0 = time.perf_counter()
        h_doc = wf_meta.get("health_payload") or {}
        caps9 = h_doc.get("capabilities") or {}
        repl_pins = (h_doc.get("pins") or {}).get("repl") or {}
        nt_active = caps9.get("native_tactics") is True
        nt_sha = str(repl_pins.get("native_tactics_sha") or caps9.get("native_tactics_sha") or "")
        nt_valid = (
            "import Mathlib\n\n"
            f"theorem wf14_nt_ring_{nonce} (a b c : ℝ) : (a + b - c)^2 = a^2 + b^2 + c^2 + 2*a*b - 2*a*c - 2*b*c := by ring\n"
            f"theorem wf14_nt_nlin_{nonce} (x y : ℝ) : 0 ≤ x^2 - 2*x*y + y^2 := by nlinarith [sq_nonneg (x - y)]\n"
            f"theorem wf14_nt_pos_{nonce} (x : ℝ) (hx : 0 < x) : 0 < x^3 + 5 := by positivity\n"
            f"theorem wf14_nt_norm_{nonce} : (997 : Nat).Prime := by norm_num\n"
            f"theorem wf14_nt_aesop_{nonce} (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by aesop\n"
        )
        r_ok = client.check_single(nt_valid, timeout_s=45, request_id=f"wf14_ok_{nonce}", bypass_cache=True)
        r_b1 = client.check_single(f"import Mathlib\n\ntheorem wf14_bad_ring_{nonce} (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by ring\n",
            timeout_s=30, request_id=f"wf14_b1_{nonce}", bypass_cache=True)
        r_b2 = client.check_single(f"import Mathlib\n\ntheorem wf14_bad_nlin_{nonce} (x : ℝ) : x^2 + 1 ≤ 0 := by nlinarith\n",
            timeout_s=30, request_id=f"wf14_b2_{nonce}", bypass_cache=True)
        wf_meta["step9_native_tactics"] = {"native_tactics": nt_active, "native_tactics_sha": nt_sha,
            "valid_ms": round(r_ok.wall_ms, 2)}
        add("wf_14_step9_native_tactics_dynlib_attestation_and_soundness",
            nt_active and len(nt_sha) >= 12 and r_ok.verdict == Verdict.VALID and r_b1.verdict == Verdict.INVALID and r_b2.verdict == Verdict.INVALID,
            "native_tactics=True, native_tactics_sha>=12ch, 5-tactic valid=VALID, 2 false claims=INVALID",
            f"native_tactics={nt_active}, sha={nt_sha[:16]!r}, valid={r_ok.verdict.value} ({r_ok.wall_ms:.1f}ms), false_claims=({r_b1.verdict.value},{r_b2.verdict.value})",
            t0)

    return outcomes, wf_meta


# ---------------------------------------------------------------------------
# Static Case Runner, Baseline Comparator & Orchestrator
# ---------------------------------------------------------------------------

def run_static_cases(client: KiminaClientAdapter, cases: list[StaticCase], concurrency: int = 4) -> list[TestOutcome]:
    results: list[Optional[NormalizedResult]] = [None] * len(cases)

    def _exec(idx: int, c: StaticCase) -> None:
        results[idx] = client.check_single(c.code, timeout_s=c.timeout_s, request_id=f"{c.suite}_{c.name}", bypass_cache=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, concurrency)) as pool:
        for fut in [pool.submit(_exec, idx, c) for idx, c in enumerate(cases)]:
            fut.result()

    outcomes: list[TestOutcome] = []
    for c, res in zip(cases, results):
        assert res is not None
        ok = res.verdict in c.expected
        outcomes.append(TestOutcome(c.suite, c.name, ok, "|".join(v.value for v in c.expected), res.verdict.value, res.wall_ms,
            res.diagnostic_summary() if not ok else c.description, c.severity))
    return outcomes


def compare_with_baseline(outcomes: list[TestOutcome], baseline_path: Path) -> list[str]:
    drifts: list[str] = []
    data = json.loads(baseline_path.read_text(encoding="utf-8"))
    base_map = {f"{o['suite']}::{o['name']}": o for o in data.get("outcomes", [])}
    norm = lambda s: re.sub(r"_[0-9a-f]{8}\b", "_<nonce>", str(s or ""))

    for out in outcomes:
        key = f"{out.suite}::{out.name}"
        prev = base_map.get(key)
        if prev is None:
            continue
        if prev.get("passed") and not out.passed:
            drifts.append(f"REGRESSION vs baseline on {key}: baseline={prev.get('actual')} (PASS) -> now={out.actual} (FAIL)")
        elif not prev.get("passed") and out.passed:
            drifts.append(f"FIXED_BASELINE_DEFECT on {key}: baseline={prev.get('actual')} (FAIL) -> now={out.actual} (PASS)")
        elif norm(prev.get("actual")) != norm(out.actual) and out.suite in ("soundness", "headers", "superset"):
            drifts.append(f"VERDICT DRIFT vs baseline on {key}: baseline={prev.get('actual')} -> now={out.actual}")
    return drifts


def run_verification(
    base_url: str, step_label: str = "unspecified", api_key: Optional[str] = None, schema_mode: str = "auto",
    suites: tuple[str, ...] = ("soundness", "headers", "superset", "isolation", "resilience"),
    concurrency: int = 12, wave_size: int = 24, stress_count: int = 64, mem_stress_mb: int = 1024,
    check_procs: bool = False, bypass_cache: bool = False, require_enriched_health: bool = False,
    step6_plus: bool = False, step8_plus: bool = False, step9_plus: bool = False,
    baseline_report: Optional[Path] = None, quiet: bool = False,
    transport_hook: Optional[Callable[[str, str, Optional[bytes], dict[str, str]], tuple[int, bytes]]] = None,
) -> dict[str, Any]:
    nonce = uuid.uuid4().hex[:8]
    t_start = time.perf_counter()
    client = KiminaClientAdapter(base_url, api_key, schema_mode, bypass_cache, transport_hook=transport_hook)
    spec = client.resolve_spec()
    if not quiet:
        print(f"[verify] Target={base_url} | endpoint={spec.endpoint} ({spec.batch_key}/{spec.id_key}/{spec.code_key}) | step={step_label} | nonce={nonce}")

    all_outcomes: list[TestOutcome] = []
    metadata: dict[str, Any] = {"api_spec": dataclasses.asdict(spec)}
    static_conc = min(max(1, concurrency), 8)

    if "soundness" in suites:
        all_outcomes.extend(run_static_cases(client, build_soundness_cases(nonce), concurrency=static_conc))
        ax_out, ax_meta = run_axiom_audit_checks(client, nonce)
        all_outcomes.extend(ax_out)
        metadata["axiom_audit"] = ax_meta
    if "headers" in suites:
        all_outcomes.extend(run_static_cases(client, build_header_cases(nonce), concurrency=static_conc))
    if "superset" in suites:
        all_outcomes.extend(run_static_cases(client, build_superset_canary_cases(nonce), concurrency=static_conc))
    if "isolation" in suites:
        all_outcomes.extend(run_isolation_suite(client, nonce=nonce, wave_size=wave_size, concurrency=concurrency))
    if "resilience" in suites:
        res_out, res_meta = run_resilience_suite(client, nonce, concurrency, stress_count, mem_stress_mb, check_procs)
        all_outcomes.extend(res_out)
        metadata["resilience_telemetry"] = res_meta
    if "workflows" in suites:
        wf_out, wf_meta = run_workflows_suite(client, nonce, require_enriched_health, step6_plus, step8_plus, step9_plus)
        all_outcomes.extend(wf_out)
        metadata["workflows_telemetry"] = wf_meta

    drifts = compare_with_baseline(all_outcomes, baseline_report) if (baseline_report and baseline_report.exists()) else []
    total_ms = (time.perf_counter() - t_start) * 1000.0
    crit_fails = [o for o in all_outcomes if not o.passed and o.severity == "CRITICAL"]
    warnings = [o for o in all_outcomes if not o.passed and o.severity != "CRITICAL"]
    overall_passed = not crit_fails and not any(d.startswith("REGRESSION") for d in drifts)

    if not quiet:
        print("-" * 88)
        for o in all_outcomes:
            tag = "PASS" if o.passed else ("WARN" if o.severity != "CRITICAL" else "FAIL")
            print(f"[{tag:4s}] {o.suite:10s} :: {o.name:52s} ({o.duration_ms:7.1f}ms) -> {o.actual}")
            if not o.passed and o.details:
                print(f"       expected={o.expected} | details={o.details}")
        if drifts:
            print("-" * 88)
            for d in drifts:
                print(f"[DRIFT] {d}")
        print("-" * 88)
        banner = "ALL GATES PASSED" if overall_passed else "VERIFICATION FAILED"
        print(f"[verify] {banner} | passed={sum(o.passed for o in all_outcomes)}/{len(all_outcomes)} | critical_failures={len(crit_fails)} | warnings={len(warnings)} | total_time={total_ms / 1000.0:.2f}s")

    return {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "step_label": step_label,
        "base_url": base_url,
        "nonce": nonce,
        "overall_passed": overall_passed,
        "total_tests": len(all_outcomes),
        "passed_tests": sum(o.passed for o in all_outcomes),
        "critical_failures": len(crit_fails),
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
    """Deterministic Lean-semantics simulator used by `--self-test`."""

    VALID_MODULES = {"Init", "Std", "Aesop", "Mathlib", "Mathlib.Data.Nat.Basic", "Mathlib.Data.Real.Basic", "Mathlib.Tactic.Ring"}
    INVALID_MARKERS = (
        "(((", "CompletelyNonExistentIdentifier_", "bad_inf_rec_", "unsafe_false_",
        ": (1 : Nat) + 1 = 3 := rfl", ": (1 : Nat) = 2 := rfl", "wf_fd_spoof_", "wf11_fail_",
        "wf14_bad_nlin_", "n + 1 ≤ n := by\n  omega", "(x + y) ^ 2 = x ^ 2 + y ^ 2", "bad_incomplete_", "stress_invalid_",
    )
    LOOP_MARKERS = ("while true do", "repeat (have _ : True := trivial)", "repeat (refine id ?_)",
        "repeat' (have _ : 1 + 1 = 2 := rfl)")

    def __init__(self, faults: MockFaultConfig) -> None:
        self.faults = faults
        self._lock = threading.Lock()
        self._leaked_idents: set[str] = set()
        self._cache: dict[str, dict[str, Any]] = {}
        self._env_seq = 1

    @staticmethod
    def _err(msg: str, t: float = 0.003) -> dict[str, Any]:
        return {"error": None, "response": {"messages": [{"severity": "error", "data": msg}]}, "time": t}

    @staticmethod
    def _strip_comments_and_parse_header(code: str) -> tuple[bool, list[str], str]:
        i, n = 0, len(code)
        imports: list[str] = []
        while i < n:
            while i < n and code[i] in " \t\r\n":
                i += 1
            if i >= n:
                break
            if code.startswith("--", i):
                nl = code.find("\n", i)
                i = n if nl == -1 else nl + 1
                continue
            if code.startswith("/-", i) and not code.startswith("/-!", i) and not code.startswith("/--", i):
                depth, i = 1, i + 2
                while i < n and depth > 0:
                    if code.startswith("/-", i):
                        depth, i = depth + 1, i + 2
                    elif code.startswith("-/", i):
                        depth, i = depth - 1, i + 2
                    else:
                        i += 1
                if depth != 0:
                    return False, [], "unterminated comment"
                continue
            if code.startswith("import\t", i):
                return False, imports, "invalid tab character after 'import'"
            m = re.match(r"import[ ]+(«[^»]+»|[A-Za-z0-9_.]+)", code[i:])
            if m:
                imports.append(m.group(1))
                i += m.end()
                continue
            break

        body = code[i:]
        in_doc, j = 0, 0
        while j < len(body):
            if body.startswith("--", j):
                nl = body.find("\n", j)
                j = len(body) if nl == -1 else nl + 1
            elif body.startswith("/-", j):
                in_doc, j = in_doc + 1, j + 2
            elif body.startswith("-/", j) and in_doc > 0:
                in_doc, j = in_doc - 1, j + 2
            elif in_doc == 0 and (j == 0 or body[j - 1] == "\n") and re.match(r"\s*import\s+[A-Za-z0-9_.]+", body[j:]):
                return False, imports, "invalid 'import' command, it must be used in the beginning of the file"
            else:
                j += 1
        return True, imports, body

    def evaluate(self, code: str, timeout_s: int) -> dict[str, Any]:
        ok_hdr, imports, body = self._strip_comments_and_parse_header(code)
        if not ok_hdr:
            return self._err(body, 0.002)

        eff_imports = list(imports)
        if self.faults.naive_superset_mathlib_mapping and (not eff_imports or any(imp.startswith("Mathlib") for imp in eff_imports)):
            eff_imports = ["Mathlib"]

        cache_key = body if self.faults.ignore_header_in_cache else f"{eff_imports}::{body}"
        with self._lock:
            if cache_key in self._cache:
                cached = self._cache[cache_key]
                if cached.get("error") is None or self.faults.cache_timeouts:
                    return dict(cached)

        for imp in eff_imports:
            if imp not in self.VALID_MODULES:
                return self._err(f"unknown module prefix '{imp}'", 0.002)

        has_full = "Mathlib" in eff_imports
        has_ring = has_full or "Mathlib.Tactic.Ring" in eff_imports
        has_real = has_full or "Mathlib.Data.Real.Basic" in eff_imports

        if any(m in body for m in self.LOOP_MARKERS):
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
            return self._err("(deterministic) timeout at 'ring', maximum number of heartbeats has been reached", 0.01)
        if has_full and (re.search(r"\bdef\s+Irrational\b", body) or re.search(r"\bdef\s+Finset\b", body)):
            return self._err("declaration has already been declared")
        if ("ℝ" in body and not has_real) or (re.search(r"\bring\b", body) and not has_ring):
            return self._err("unknown tactic or identifier")
        if any(m in body for m in self.INVALID_MARKERS):
            return self._err("type mismatch / tactic failed")
        if "set_option autoImplicit false" in body and "unbound_xyz" in body:
            return self._err("unknown identifier 'unbound_xyz'")

        local_defs = set(re.findall(r"\b(?:def|axiom)\s+([A-Za-z0-9_']+)", body))
        local_nots = set(re.findall(r'notation\s+"([^"]+)"', body))
        with self._lock:
            if self.faults.leak_worker_defs:
                self._leaked_idents |= local_defs | local_nots
            visible_leaks = set(self._leaked_idents) if self.faults.leak_worker_defs else set()

        for prefix in ("secret_leak_def_", "poison_simp_ax_", "LEAKTOK_", "empty_hdr_leak_"):
            for tok in re.findall(rf"{prefix}[A-Za-z0-9_]+", body):
                if tok not in local_defs and tok not in local_nots and tok not in visible_leaks:
                    return self._err(f"unknown identifier '{tok}'")
        if ": (1 : Nat) = 2 := by simp" in body and "attribute [simp]" not in body and not any(x.startswith("poison_simp_ax_") for x in visible_leaks):
            return self._err("simp made no progress")
        if "Nonempty Empty := ⟨(default : Empty)⟩" in body and "instance : Inhabited Empty" not in body and not any(x.startswith("empty_witness_ax_") for x in visible_leaks):
            return self._err("failed to synthesize Inhabited Empty")

        sorry_matches = list(re.finditer(r"\b(sorry|admit)\b", body))
        if sorry_matches and not self.faults.accept_sorry_silently:
            lines = code.splitlines()
            sor_line = next((lno for lno, ltxt in reversed(list(enumerate(lines, 1))) if re.search(r"\b(sorry|admit)\b", ltxt)),
                len(lines))
            sor_entries = [{"goal": "x : ℤ\n⊢ x + 7 = 7 + x", "pos": {"line": sor_line, "column": 2},
                "endPos": {"line": sor_line, "column": 7}} for _ in sorry_matches]
            warn_msgs = [{"severity": "warning", "data": f"declaration uses 'sorry' (#{idx})"} for idx in range(1, len(sorry_matches) + 1)]
            return {"error": None, "response": {"env": 0, "messages": warn_msgs, "sorries": sor_entries}, "time": 0.004}

        messages: list[dict[str, Any]] = []
        for m in re.finditer(r"#print\s+axioms\s+([A-Za-z0-9_']+)", body):
            tname = m.group(1)
            ax_list = list(re.findall(r"\baxiom\s+([A-Za-z0-9_']+)", body)) + (["Lean.ofReduceBool"] if "native_decide" in body else [])
            messages.append({"severity": "info",
                "data": f"'{tname}' depends on axioms: {ax_list}" if ax_list else f"'{tname}' does not depend on any axioms"})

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

    def _make_transport(faults: MockFaultConfig, schema: str) -> Any:
        engine = _MockLeanEngine(faults)
        mock_fp = "b2b128:0123456789abcdef0123456789abcdef"
        seen_cache_keys: set[str] = set()
        soft_cancels_ok = [0]
        cancelled_groups: set[str] = set()

        def _dispatch(method: str, path: str, body_bytes: Optional[bytes], headers: dict[str, str]) -> tuple[int, bytes, dict[str, str]]:
            if method == "GET" and path == "/health":
                doc = {
                    "schema": "leanpool.health/1", "status": "ok", "state": "ready", "pool_ready": True, "wave2_settled": True,
                    "fingerprint": mock_fp, "pins": {"fingerprint": mock_fp,
                        "repl": {"native_tactics_sha": "abcdef0123456789abcdef01"}},
                    "lean_version": "v4.34.0-rc1", "mathlib_rev": "de5ce8a", "project_dir": "/home/paws/kimina-lean-server/mathlib4", "verifier_version": "2.0.0-opt",
                    "capabilities": {"ndjson": True, "ephemeral": True, "failure_goals_native": True, "cancel_fd": True,
                        "group_cancel": True, "native_tactics": True,
                        "infotree": ["full", "tactics", "original", "substantive", "failure_goals"]},
                }
                return 200, json.dumps(doc).encode("utf-8"), {"X-Leanpool-Fingerprint": mock_fp}
            if method == "GET" and path in ("/health/live", "/health/ready"):
                return 200, b'{"status":"ok","state":"ready","live":true}', {}
            if method == "GET" and path == "/api/info":
                return 200, json.dumps({"schema": "leanpool.info/1", "pins": {"fingerprint": mock_fp}, "capabilities": {}}).encode("utf-8"), {"ETag": f'"{mock_fp}"'}
            if method == "GET" and path.startswith("/metrics"):
                if "format=prometheus" in path:
                    return 200, b'kimina_build_info{lean_version="v4.34.0-rc1"} 1\nkimina_snippet_duration_seconds_bucket{le="0.05"} 10\n', {"Content-Type": "text/plain"}
                return 200, json.dumps({"pool": {"tier1_closure_hits_total": 1, "counters": {"tier1_closure_hits_total": 1, "soft_cancels_succeeded_total": soft_cancels_ok[0]}}}).encode("utf-8"), {}
            if method == "POST" and path.startswith("/api/groups/") and path.endswith("/cancel"):
                gid = path.split("/")[3]
                cancelled_groups.add(gid)
                return 200, json.dumps({"group_id": gid, "winner_id": "client", "cancelled_inflight": 1}).encode("utf-8"), {}
            if method == "GET" and path == "/openapi.json":
                ep = "/api/check" if schema == "api_check" else "/verify"
                return 200, json.dumps({"paths": {ep: {}}, "components": {"schemas": {"Req": {"properties": {"bypass_cache": {}}}}}}).encode("utf-8"), {}

            if method == "POST" and path in ("/api/check", "/verify"):
                body = json.loads((body_bytes or b"{}").decode("utf-8"))
                timeout_s = int(body.get("timeout", 30))
                it_mode = str(body.get("infotree") or body.get("infotree_type") or "")
                group_id, stop_first = str(body.get("group_id") or ""), bool(body.get("stop_on_first_pass"))
                bypass = {k.lower(): v for k, v in headers.items()}.get("x-bypass-cache") == "1" or bool(body.get("bypass_cache"))
                is_v = path == "/verify"
                items_k, id_k, code_k = ("codes", "custom_id", "proof") if is_v else ("snippets", "id", "code")
                cache_statuses: list[str] = []
                results: list[dict[str, Any]] = []
                group_won = False

                for it in body.get(items_k, []):
                    code_s = it[code_k]
                    ck = f"{code_s}::{timeout_s}::{it_mode}"
                    cache_statuses.append("BYPASS" if bypass else ("HIT" if ck in seen_cache_keys else "MISS"))
                    if not bypass:
                        seen_cache_keys.add(ck)

                    if not is_v and group_id and "repeat (have _ : True := trivial)" in code_s and not stop_first:
                        for _ in range(30):
                            if group_id in cancelled_groups:
                                break
                            time.sleep(0.02)

                    if (stop_first and group_won) or (group_id and group_id in cancelled_groups):
                        c_resp = {"messages": [{"severity": "error", "data": "Group cancelled"}], "time": 0.0} if is_v else None
                        results.append({id_k: it[id_k], "error": "Group cancelled", "cancelled": True, "verdict": "cancelled",
                            "response": c_resp})
                        continue

                    if not is_v and any(m in code_s for m in engine.LOOP_MARKERS[1:]) and "#eval" not in code_s and float(body.get("timeout", 30)) <= 2.0:
                        soft_cancels_ok[0] += 1

                    ev = json.loads(json.dumps(engine.evaluate(code_s, timeout_s)))
                    if is_v and isinstance(ev.get("response"), dict):
                        ev["response"].setdefault("time", 0.001)
                    if it_mode and isinstance(ev.get("response"), dict):
                        resp_d = ev["response"]
                        has_err = any(isinstance(m, dict) and m.get("severity") == "error" for m in (resp_d.get("messages") or []))
                        omega_ln = next((i for i, ln in enumerate(code_s.splitlines(), 1) if "omega" in ln), 6)
                        stx_obj = {"pp": "omega", "kind": "Lean.Parser.Tactic.omega", "argKinds": [],
                            "range": {"synthetic": False, "start": {"line": omega_ln, "column": 2},
                                "finish": {"line": omega_ln, "column": 7}}}
                        gb = ["n : Nat\n⊢ n + 1 ≤ n"] if it_mode == "failure_goals" else ["n : Nat\n⊢ n + 1 ≤ n", "⊢ a + 1 = b + 1"]
                        ga = [] if it_mode == "failure_goals" else ["unsolved_extra_padding" * 8]
                        t_node = {"kind": "TacticInfo",
                            "node": {"name": "Lean.Parser.Tactic.omega", "stx": stx_obj, "goalsBefore": gb, "goalsAfter": ga},
                            "children": []}
                        resp_d["infotree"] = ([t_node] if has_err else []) if it_mode == "failure_goals" else [{"kind": "CommandInfo",
                            "node": {"elaborator": "Lean.Elab.Command.elabDeclaration"}, "children": [t_node]}]

                    eligible = "#exit" not in code_s and not ev.get("error") and not (ev.get("response") or {}).get("sorries") and not any(isinstance(m, dict) and m.get("severity") == "error" for m in ((ev.get("response") or {}).get("messages") or []))
                    if stop_first and eligible:
                        group_won = True
                    results.append({id_k: it[id_k], **ev})

                if faults.scramble_batch_ids and len(results) > 1:
                    results[0][id_k], results[1][id_k] = results[1][id_k], results[0][id_k]
                uniq_cs = set(cache_statuses)
                x_cs = next(iter(uniq_cs)) if len(uniq_cs) == 1 else "MIXED"
                return 200, json.dumps({"results": results}).encode("utf-8"), {"X-Cache-Status": x_cs,
                    "X-Leanpool-Fingerprint": mock_fp, "Server-Timing": "total;dur=0.5"}

            return 404, b'{"detail":"not found"}', {}

        return _dispatch

    for schema in ("api_check", "verify"):
        rep = run_verification("http://mock.local:8000", step_label=f"selftest_clean_{schema}", concurrency=8, wave_size=10,
            stress_count=20, mem_stress_mb=64, quiet=True, transport_hook=_make_transport(MockFaultConfig(), schema))
        if not rep["overall_passed"]:
            raise AssertionError(f"Clean mock ({schema}) failed: {[o for o in rep['outcomes'] if not o['passed']]}")
        print(f"  [PASS] Compliant mock server ({schema}): {rep['passed_tests']}/{rep['total_tests']} tests passed.")

    rep_wf = run_verification(
        "http://mock.local:8000", step_label="selftest_workflows",
        suites=("soundness", "headers", "superset", "isolation", "resilience", "workflows"),
        concurrency=8, wave_size=10, stress_count=20, mem_stress_mb=64,
        require_enriched_health=True, step6_plus=True, step8_plus=True, step9_plus=True,
        quiet=True, transport_hook=_make_transport(MockFaultConfig(), "api_check"),
    )
    if not rep_wf["overall_passed"]:
        raise AssertionError(f"Workflows mock failed: {[o for o in rep_wf['outcomes'] if not o['passed']]}")
    print(f"  [PASS] Compliant mock server + workflows suite: {rep_wf['passed_tests']}/{rep_wf['total_tests']} tests passed.")

    fault_matrix: list[tuple[str, MockFaultConfig, tuple[str, ...]]] = [
        ("accept_sorry_silently", MockFaultConfig(accept_sorry_silently=True), ("soundness",)),
        ("leak_worker_defs", MockFaultConfig(leak_worker_defs=True), ("isolation",)),
        ("ignore_header_in_cache", MockFaultConfig(ignore_header_in_cache=True), ("isolation",)),
        ("cache_timeouts", MockFaultConfig(cache_timeouts=True), ("isolation",)),
        ("naive_superset_mathlib_mapping", MockFaultConfig(naive_superset_mathlib_mapping=True), ("superset",)),
        ("scramble_batch_ids", MockFaultConfig(scramble_batch_ids=True), ("resilience",)),
    ]
    for label, fcfg, target_suites in fault_matrix:
        rep = run_verification("http://mock.local:8000", step_label=f"selftest_fault_{label}", suites=target_suites, concurrency=6,
            wave_size=8, stress_count=16, mem_stress_mb=64, quiet=True, transport_hook=_make_transport(fcfg, "api_check"))
        if rep["overall_passed"]:
            raise AssertionError(f"Fault {label!r} WAS NOT CAUGHT by suites {target_suites}!")
        print(f"  [PASS] Fault injection {label!r} caught ({rep['critical_failures']} critical failure(s) flagged).")

    print("[self-test] All compliant + fault-injection self-tests PASSED.")
    return 0


def parse_args(argv: Optional[list[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Correctness, Soundness, Isolation & Resilience Verifier for Kimina Lean Server")
    p.add_argument("--base-url", default=os.environ.get("KIMINA_URL", "http://127.0.0.1:8000"))
    p.add_argument("--api-key", default=os.environ.get("KIMINA_API_KEY"))
    p.add_argument("--schema", choices=("auto", "api_check", "verify"), default="auto")
    p.add_argument("--step-label", default="step0_baseline")
    p.add_argument("--suites", default="all")
    p.add_argument("--include-workflows", action="store_true")
    p.add_argument("--require-enriched-health", action="store_true")
    p.add_argument("--step6-plus", action="store_true")
    p.add_argument("--step8-plus", action="store_true")
    p.add_argument("--step9-plus", action="store_true")
    p.add_argument("--concurrency", type=int, default=24)
    p.add_argument("--wave-size", type=int, default=140)
    p.add_argument("--stress-count", type=int, default=96)
    p.add_argument("--mem-stress-mb", type=int, default=1024)
    p.add_argument("--check-procs", action="store_true", default=(sys.platform == "linux"))
    p.add_argument("--no-check-procs", dest="check_procs", action="store_false")
    p.add_argument("--bypass-cache", action="store_true")
    p.add_argument("--compare-baseline", type=Path, default=None)
    p.add_argument("--output", type=Path, default=None)
    p.add_argument("--self-test", action="store_true")
    return p.parse_args(argv)


def main(argv: Optional[list[str]] = None) -> int:
    args = parse_args(argv)
    if args.self_test:
        return run_self_tests()

    core = ("soundness", "headers", "superset", "isolation", "resilience")
    valid = core + ("workflows",)
    raw_s = args.suites.strip().lower()
    if raw_s == "all":
        selected = core
    elif raw_s in ("all_plus_workflows", "full"):
        selected = valid
    else:
        selected = tuple(s.strip().lower() for s in args.suites.split(",") if s.strip())
        unknown = [s for s in selected if s not in valid]
        if unknown:
            print(f"Unknown suite(s): {unknown}. Valid: {valid}", file=sys.stderr)
            return 2
    if args.include_workflows and "workflows" not in selected:
        selected = selected + ("workflows",)

    report = run_verification(
        base_url=args.base_url, step_label=args.step_label, api_key=args.api_key, schema_mode=args.schema,
        suites=selected, concurrency=args.concurrency, wave_size=args.wave_size, stress_count=args.stress_count,
        mem_stress_mb=args.mem_stress_mb, check_procs=args.check_procs, bypass_cache=args.bypass_cache,
        require_enriched_health=args.require_enriched_health, step6_plus=args.step6_plus,
        step8_plus=args.step8_plus, step9_plus=args.step9_plus, baseline_report=args.compare_baseline,
    )
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"[verify] Saved report to {args.output}")
    return 0 if report["overall_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
