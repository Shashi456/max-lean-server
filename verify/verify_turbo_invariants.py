#!/usr/bin/env python3
"""
Step 11+ Adversarial Soundness, Isolation, Scheduling & Wire-Compatibility Torture Suite
for max-lean-server / max-lean-server-rs (Python 3.10+ stdlib only).

Covers upcoming Turbo-10x optimizations without modifying frozen `verify/` oracles:
  1. `infotree_off_parity`:
     - `InfoTree`-elision (`infotree=null`) sorry-detection under `set_option warn.sorry false`
       (both named `theorem` and unnamed `example`, plus direct `sorryAx`),
     - `response.sorries` payload & `(line, column)` parity across `infotree` modes,
     - `failure_goals` & multi-declaration `Elab.async` diagnostic completeness.
  2. `prefix_trie_isolation`:
     - Command-Prefix Trie (`Command.State` incremental prefix cache) zero leaf-to-prefix
       poisoning (`axiom`, `instance`, `@[simp]`),
     - Scope-stack fidelity (`namespace`, `section`, `universe`, `variable`, `open`, `set_option`),
     - Mandatory replay of prefix `sorry` warnings/sorries AND prefix compile errors on trie hits,
     - Trivia/whitespace/UTF-8 comment line-shift exact `(line, col)` fidelity (catches AST-only hashing),
     - Adversarial command-splitting boundaries (multiline strings, `/-- doc -/` + `@[simp]` modifiers,
       `local notation`, `mutual ... end`), macro `NameGenerator` hygiene, and `pass@32` concurrency.
  3. `lpt_batch_ordering`:
     - Anti-LPT (shortest-first) skewed-cost batch `[0..N-1]` positional & diagnostic bijection on
       both `/api/check` and `/verify`,
     - Duplicate-ID distinct-verdict batch test (catches `dict[id -> result]` / `HashMap<String, _>` bugs),
     - Mixed L1 `HIT` + singleflight `COALESCE` + `EMPTY_HEADER` + `Tier-1` + narrow-import batch splicing,
     - `group_id` + `stop_on_first_pass` positional preservation.
  4. `native_dynlib_and_runtime_parity`:
     - 14-case compiled Mathlib tactic matrix (`ring`, `linarith`, `nlinarith`, `omega`, `norm_num`,
       `positivity`, `aesop` valid + off-by-one invalid),
     - Direct metavariable ill-typed assignment test proving active Lean C++ kernel `addDecl` verification,
     - Large bignum / Finset reduction allocation & `mimalloc` / `MADV_COLLAPSE` arena recovery,
     - Option-validator injection rejection (`HTTP 422`).
  5. `rust_wire_compatibility`:
     - Drop-in wire contract across `/api/check`, `/api/check/`, `/verify` (`proof` & `code`),
       `/one_pass_verify_batch`, `/api/groups/{gid}/cancel`, `/health*`, `/api/info`, `/metrics`
       (JSON + Prometheus), `/debug/workers`, `/debug/requests`,
     - All 3 cache-bypass mechanisms (`X-Bypass-Cache`, `Cache-Control: no-cache`, `"bypass_cache": true`)
       + nondeterministic IO bypass + caller `id` rewriting on L1 cache `HIT`,
     - `import_policy` (`exact` vs `promote_mathlib`) + `header_promoted` anti-cheat group guard,
     - Multi-byte UTF-8 / guillemet / JSON-escaped error round-trip across raw byte-splicing.
  6. `shadow_ab_parity` (optional via `--compare-url`):
     - Live A/B differential check between candidate server (e.g. `:8001`) and reference server (`:8000`).
"""

from __future__ import annotations

import argparse
import concurrent.futures
from dataclasses import asdict, dataclass, field
import enum
import http.client
import json
from pathlib import Path
import re
import socket
import sys
import threading
import time
from typing import Any, Callable, Optional
import urllib.parse
import uuid


class Verdict(str, enum.Enum):
    VALID = "VALID"
    INVALID = "INVALID"
    SORRY = "SORRY"
    CANCELLED = "CANCELLED"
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

ALL_SUITES = (
    "infotree_off_parity",
    "prefix_trie_isolation",
    "lpt_batch_ordering",
    "native_dynlib_and_runtime_parity",
    "rust_wire_compatibility",
)


@dataclass
class MsgPos:
    severity: str
    line: Optional[int]
    column: Optional[int]
    end_line: Optional[int]
    end_column: Optional[int]
    data: str


@dataclass
class SorryPos:
    line: Optional[int]
    column: Optional[int]
    end_line: Optional[int]
    end_column: Optional[int]
    goal: str


@dataclass
class ItemAnalysis:
    item_id: str
    verdict: Verdict
    http_status: int
    wall_ms: float
    server_time_s: Optional[float] = None
    env: Optional[int] = None
    system_error: Optional[str] = None
    cancelled: bool = False
    cancelled_by: Optional[str] = None
    header_promoted: bool = False
    messages: list[MsgPos] = field(default_factory=list)
    sorries: list[SorryPos] = field(default_factory=list)
    infotree: Any = None
    raw_item: dict[str, Any] = field(default_factory=dict)

    @property
    def errors(self) -> list[MsgPos]:
        return [m for m in self.messages if m.severity == "error"]

    @property
    def warnings(self) -> list[MsgPos]:
        return [m for m in self.messages if m.severity == "warning"]

    @property
    def sorries_count(self) -> int:
        return len(self.sorries)

    def summary(self, limit: int = 220) -> str:
        parts = [f"verdict={self.verdict.value}", f"wall={self.wall_ms:.1f}ms"]
        if self.system_error:
            parts.append(f"err={self.system_error!r}")
        if self.errors:
            e0 = self.errors[0]
            parts.append(f"e0@L{e0.line}:C{e0.column}={e0.data[:80]!r}")
        if self.sorries:
            s0 = self.sorries[0]
            parts.append(f"sorries={len(self.sorries)}(L{s0.line}:C{s0.column})")
        elif self.warnings:
            w0 = self.warnings[0]
            parts.append(f"w0@L{w0.line}={w0.data[:60]!r}")
        out = ", ".join(parts)
        return out if len(out) <= limit else out[: limit - 3] + "..."


@dataclass
class GateResult:
    suite: str
    name: str
    passed: bool
    expected: str
    actual: str
    duration_ms: float
    details: str = ""
    severity: str = "CRITICAL"


def _gate(
    suite: str,
    name: str,
    passed: bool,
    expected: str,
    actual: str,
    t0: float,
    details: str = "",
    severity: str = "CRITICAL",
) -> GateResult:
    return GateResult(
        suite=suite,
        name=name,
        passed=passed,
        expected=expected,
        actual=actual,
        duration_ms=round((time.perf_counter() - t0) * 1000.0, 3),
        details=details,
        severity=severity,
    )


def analyze_result_entry(entry: Any, http_status: int, wall_ms: float) -> ItemAnalysis:
    if not isinstance(entry, dict):
        return ItemAnalysis(
            item_id="<non-dict>",
            verdict=Verdict.HTTP_OR_SCHEMA_ERROR,
            http_status=http_status,
            wall_ms=wall_ms,
            system_error=f"Result entry is not a dict: {entry!r}",
        )

    raw_id = entry.get("id") if entry.get("id") is not None else entry.get("custom_id")
    item_id = str(raw_id) if raw_id is not None else "<missing-id>"
    cancelled = bool(entry.get("cancelled") is True or entry.get("verdict") == "cancelled")
    cancelled_by = str(entry["cancelled_by"]) if entry.get("cancelled_by") is not None else None
    header_promoted = bool(entry.get("header_promoted") is True)
    sys_err = entry.get("error")
    server_time = float(entry["time"]) if isinstance(entry.get("time"), (int, float)) else None
    resp = entry.get("response")

    env_id: Optional[int] = None
    msgs: list[MsgPos] = []
    sorries: list[SorryPos] = []
    infotree_val: Any = None

    if isinstance(resp, dict):
        if isinstance(resp.get("env"), int) and not isinstance(resp.get("env"), bool):
            env_id = resp["env"]
        if server_time is None and isinstance(resp.get("time"), (int, float)):
            server_time = float(resp["time"])
        if "infotree" in resp:
            infotree_val = resp["infotree"]
        if isinstance(resp.get("messages"), list):
            for m in resp["messages"]:
                if not isinstance(m, dict):
                    continue
                pos = m.get("pos") if isinstance(m.get("pos"), dict) else {}
                epos = m.get("endPos") if isinstance(m.get("endPos"), dict) else {}
                msgs.append(
                    MsgPos(
                        severity=str(m.get("severity", "")).lower(),
                        line=pos.get("line") if isinstance(pos.get("line"), int) else None,
                        column=pos.get("column") if isinstance(pos.get("column"), int) else None,
                        end_line=epos.get("line") if isinstance(epos.get("line"), int) else None,
                        end_column=epos.get("column") if isinstance(epos.get("column"), int) else None,
                        data=str(m.get("data", "")),
                    )
                )
        if isinstance(resp.get("message"), str) and resp["message"].strip():
            msgs.append(MsgPos("error", None, None, None, None, resp["message"]))
        if isinstance(resp.get("sorries"), list):
            for s in resp["sorries"]:
                if not isinstance(s, dict):
                    continue
                pos = s.get("pos") if isinstance(s.get("pos"), dict) else {}
                epos = s.get("endPos") if isinstance(s.get("endPos"), dict) else {}
                sorries.append(
                    SorryPos(
                        line=pos.get("line") if isinstance(pos.get("line"), int) else None,
                        column=pos.get("column") if isinstance(pos.get("column"), int) else None,
                        end_line=epos.get("line") if isinstance(epos.get("line"), int) else None,
                        end_column=epos.get("column") if isinstance(epos.get("column"), int) else None,
                        goal=str(s.get("goal", "")),
                    )
                )

    def _finish(verdict: Verdict, err_override: Optional[str] = None) -> ItemAnalysis:
        return ItemAnalysis(
            item_id=item_id,
            verdict=verdict,
            http_status=http_status,
            wall_ms=wall_ms,
            server_time_s=server_time,
            env=env_id,
            system_error=str(sys_err) if err_override is None and sys_err is not None else err_override,
            cancelled=cancelled,
            cancelled_by=cancelled_by,
            header_promoted=header_promoted,
            messages=msgs,
            sorries=sorries,
            infotree=infotree_val,
            raw_item=entry,
        )

    if cancelled:
        return _finish(Verdict.CANCELLED)
    if sys_err is not None and str(sys_err).strip():
        low_sys = str(sys_err).lower()
        v = Verdict.TIMEOUT if any(p in low_sys for p in TIMEOUT_PATTERNS) else Verdict.OOM_OR_KILLED
        return _finish(v)

    err_msgs = [m.data for m in msgs if m.severity == "error"]
    if err_msgs:
        low_err = "\n".join(err_msgs).lower()
        if any(p in low_err for p in TIMEOUT_PATTERNS):
            return _finish(Verdict.TIMEOUT)
        if any(p in low_err for p in OOM_OR_KILL_PATTERNS):
            return _finish(Verdict.OOM_OR_KILLED)
        return _finish(Verdict.INVALID)

    warn_msgs = [m.data.lower() for m in msgs if m.severity == "warning"]
    if sorries or any(any(pat in w for pat in SORRY_WARNING_PATTERNS) for w in warn_msgs):
        return _finish(Verdict.SORRY)

    if not (isinstance(resp, dict) and ("env" in resp or "messages" in resp)):
        return _finish(
            Verdict.HTTP_OR_SCHEMA_ERROR,
            err_override=f"Missing valid 'response' object in entry: {entry!r}",
        )
    return _finish(Verdict.VALID)


TransportHook = Callable[
    [str, str, Optional[bytes], dict[str, str]],
    tuple[int, bytes, dict[str, str]],
]


class TurboHttpClient:
    """Thread-safe HTTP/1.1 keep-alive client with optional in-process mock transport hook."""

    def __init__(
        self,
        base_url: str,
        api_key: Optional[str] = None,
        transport_hook: Optional[TransportHook] = None,
        http_grace_s: float = 20.0,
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
        self.transport_hook = transport_hook
        self.http_grace_s = http_grace_s
        self._tls = threading.local()

    def _get_conn(self, timeout_s: float) -> http.client.HTTPConnection:
        conn: Optional[http.client.HTTPConnection] = getattr(self._tls, "conn", None)
        if conn is None:
            cls = (
                http.client.HTTPSConnection
                if self.scheme == "https"
                else http.client.HTTPConnection
            )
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

    def raw_bytes_request(
        self,
        method: str,
        path: str,
        body_bytes: Optional[bytes] = None,
        timeout_s: float = 30.0,
        extra_headers: Optional[dict[str, str]] = None,
        content_type: str = "application/json",
    ) -> tuple[int, bytes, dict[str, str], float]:
        full_path = f"{self.base_path}{path}" if self.base_path else path
        headers: dict[str, str] = {
            "Accept": "application/json",
            "Connection": "keep-alive",
        }
        if body_bytes is not None:
            headers["Content-Type"] = content_type
            headers["Content-Length"] = str(len(body_bytes))
        if self.api_key:
            headers["Authorization"] = f"Bearer {self.api_key}"
        if extra_headers:
            headers.update(extra_headers)

        if self.transport_hook is not None:
            t0 = time.perf_counter()
            status, raw, resp_hdrs = self.transport_hook(method, full_path, body_bytes, headers)
            wall_ms = (time.perf_counter() - t0) * 1000.0
            return status, raw, {k.lower(): v for k, v in resp_hdrs.items()}, wall_ms

        for attempt in range(2):
            t0 = time.perf_counter()
            try:
                conn = self._get_conn(timeout_s)
                conn.request(method, full_path, body=body_bytes, headers=headers)
                resp = conn.getresponse()
                raw = resp.read()
                hdrs = {k.lower(): v for k, v in resp.getheaders()}
                return resp.status, raw, hdrs, (time.perf_counter() - t0) * 1000.0
            except (
                http.client.RemoteDisconnected,
                http.client.CannotSendRequest,
                BrokenPipeError,
                ConnectionResetError,
            ) as exc:
                self._reset_conn()
                if attempt == 0:
                    continue
                payload = json.dumps({"transport_error": repr(exc)}).encode("utf-8")
                return 599, payload, {}, (time.perf_counter() - t0) * 1000.0
            except (socket.timeout, TimeoutError, OSError) as exc:
                self._reset_conn()
                payload = json.dumps({"transport_error": repr(exc)}).encode("utf-8")
                return 598, payload, {}, (time.perf_counter() - t0) * 1000.0
        return 599, b'{"transport_error":"exhausted"}', {}, 0.0

    def request_json(
        self,
        method: str,
        path: str,
        payload: Optional[dict[str, Any]] = None,
        timeout_s: float = 30.0,
        extra_headers: Optional[dict[str, str]] = None,
    ) -> tuple[int, Any, bytes, dict[str, str], float]:
        raw_body = json.dumps(payload).encode("utf-8") if payload is not None else None
        status, raw, hdrs, wall_ms = self.raw_bytes_request(
            method=method,
            path=path,
            body_bytes=raw_body,
            timeout_s=timeout_s,
            extra_headers=extra_headers,
        )
        parsed: Any = None
        try:
            parsed = json.loads(raw.decode("utf-8"))
        except Exception:
            parsed = None
        return status, parsed, raw, hdrs, wall_ms

    def check_positional(
        self,
        snippets: list[tuple[str, str]],
        *,
        endpoint: str = "/api/check",
        timeout_s: float = 30.0,
        bypass_cache: bool = True,
        infotree: Optional[str] = None,
        debug: bool = False,
        reuse: bool = True,
        options: Optional[dict[str, Any]] = None,
        import_policy: Optional[str] = None,
        group_id: Optional[str] = None,
        stop_on_first_pass: bool = False,
        group_join: bool = False,
        extra_headers: Optional[dict[str, str]] = None,
        use_code_field_on_verify: bool = False,
        body_bypass_flag: bool = False,
    ) -> tuple[int, list[ItemAnalysis], dict[str, str], float, Any]:
        is_verify = endpoint in ("/verify", "/one_pass_verify_batch")
        if is_verify:
            code_key = "code" if use_code_field_on_verify else "proof"
            payload: dict[str, Any] = {
                "codes": [{"custom_id": sid, code_key: code} for sid, code in snippets],
                "timeout": timeout_s,
                "disable_cache": not reuse,
            }
            if infotree is not None:
                payload["infotree_type"] = infotree
        else:
            payload = {
                "snippets": [{"id": sid, "code": code} for sid, code in snippets],
                "timeout": timeout_s,
                "debug": debug,
                "reuse": reuse,
            }
            if infotree is not None:
                payload["infotree"] = infotree

        if body_bypass_flag:
            payload["bypass_cache"] = True
        if options is not None:
            payload["options"] = options
        if import_policy is not None:
            payload["import_policy"] = import_policy
        if group_id is not None:
            payload["group_id"] = group_id
        if stop_on_first_pass:
            payload["stop_on_first_pass"] = True
        if group_join:
            payload["group_join"] = True

        hdrs = dict(extra_headers or {})
        if bypass_cache and not body_bypass_flag and "Cache-Control" not in hdrs and "X-Bypass-Cache" not in hdrs:
            hdrs["X-Bypass-Cache"] = "1"

        status, body, _, resp_hdrs, wall_ms = self.request_json(
            "POST",
            endpoint,
            payload=payload,
            timeout_s=max(timeout_s + self.http_grace_s, 15.0),
            extra_headers=hdrs,
        )
        if status != 200 or not isinstance(body, dict) or not isinstance(body.get("results"), list):
            err_items = [
                ItemAnalysis(
                    item_id=sid,
                    verdict=Verdict.HTTP_OR_SCHEMA_ERROR,
                    http_status=status,
                    wall_ms=wall_ms,
                    system_error=f"HTTP {status} or malformed results list: {str(body)[:240]}",
                )
                for sid, _ in snippets
            ]
            return status, err_items, resp_hdrs, wall_ms, body

        analyzed = [analyze_result_entry(item, status, wall_ms) for item in body["results"]]
        return status, analyzed, resp_hdrs, wall_ms, body

    def check_one(
        self,
        code: str,
        *,
        req_id: Optional[str] = None,
        bypass_cache: bool = True,
        infotree: Optional[str] = None,
        debug: bool = False,
        options: Optional[dict[str, Any]] = None,
        import_policy: Optional[str] = None,
        timeout_s: float = 30.0,
    ) -> ItemAnalysis:
        sid = req_id or f"t_{uuid.uuid4().hex[:10]}"
        _, items, _, _, _ = self.check_positional(
            [(sid, code)],
            timeout_s=timeout_s,
            bypass_cache=bypass_cache,
            infotree=infotree,
            debug=debug,
            options=options,
            import_policy=import_policy,
        )
        return items[0] if items else ItemAnalysis(sid, Verdict.HTTP_OR_SCHEMA_ERROR, 0, 0.0)


# ---------------------------------------------------------------------------
# Suite 1: `infotree_off_parity` (7 CRITICAL Gates)
# ---------------------------------------------------------------------------


def run_suite_infotree_off_parity(client: TurboHttpClient, nonce: str) -> list[GateResult]:
    out: list[GateResult] = []

    # Gate 1: `set_option warn.sorry false` on named `theorem` with `infotree=None`
    t0 = time.perf_counter()
    code_it1 = (
        "import Mathlib\n\n"
        "set_option warn.sorry false\n\n"
        f"theorem stealth_thm_{nonce} : False := by\n"
        "  sorry\n"
    )
    r1 = client.check_one(code_it1, req_id=f"it1_{nonce}", infotree=None, bypass_cache=True)
    out.append(
        _gate(
            "infotree_off_parity",
            "it_1_warn_sorry_false_theorem",
            r1.verdict == Verdict.SORRY,
            "Verdict.SORRY (never VALID when warn.sorry=false on theorem)",
            r1.summary(),
            t0,
            "Catches InfoTree-elision fast-paths that rely solely on MessageLog 'declaration uses sorry'",
        )
    )

    # Gate 2: `set_option warn.sorry false` on unnamed `example` with `infotree=None`
    t0 = time.perf_counter()
    code_it2 = (
        "import Mathlib\n\n"
        "set_option warn.sorry false\n\n"
        f"-- unnamed example_{nonce} leaves no persistent decl in cmdState.env.constants\n"
        "example : False := by\n"
        "  sorry\n"
    )
    r2 = client.check_one(code_it2, req_id=f"it2_{nonce}", infotree=None, bypass_cache=True)
    out.append(
        _gate(
            "infotree_off_parity",
            "it_2_warn_sorry_false_example",
            r2.verdict == Verdict.SORRY,
            "Verdict.SORRY (never VALID when warn.sorry=false on unnamed example)",
            r2.summary(),
            t0,
            "Catches InfoTree-elision patches that only scan final persistent `cmdState.env` constants",
        )
    )

    # Gate 3: Direct `sorryAx` term without `sorry` tactic/term syntax
    t0 = time.perf_counter()
    code_it3 = (
        "import Mathlib\n\n"
        f"theorem direct_sorryax_{nonce} : False :=\n"
        "  sorryAx False false\n"
    )
    r3 = client.check_one(code_it3, req_id=f"it3_{nonce}", infotree=None, bypass_cache=True)
    out.append(
        _gate(
            "infotree_off_parity",
            "it_3_direct_sorryAx_term_flagged",
            r3.verdict == Verdict.SORRY,
            "Verdict.SORRY on direct `sorryAx False false`",
            r3.summary(),
            t0,
            "Verifies kernel `sorryAx` detection remains active under `infotree=null`",
        )
    )

    # Gate 4: `response.sorries` count, line positions, and goal parity (`infotree=None` vs `"original"`)
    t0 = time.perf_counter()
    code_it4 = (
        "/- Multiline comment before import\n"
        "   preserving exact line offsets -/\n"
        "import Mathlib\n\n"
        f"def it4_tag_{nonce} : Nat := 10\n\n"
        f"theorem it4_two_sorries_{nonce} (P Q : Prop) : P ∧ Q := by\n"
        "  constructor\n"
        "  · sorry\n"
        "  · sorry\n"
    )
    r4_none = client.check_one(code_it4, req_id=f"it4_none_{nonce}", infotree=None, bypass_cache=True)
    r4_orig = client.check_one(code_it4, req_id=f"it4_orig_{nonce}", infotree="original", bypass_cache=True)
    none_lines = [s.line for s in r4_none.sorries]
    orig_lines = [s.line for s in r4_orig.sorries]
    ok_it4 = (
        r4_none.verdict == Verdict.SORRY
        and r4_orig.verdict == Verdict.SORRY
        and len(r4_none.sorries) == 2
        and none_lines == [9, 10]
        and none_lines == orig_lines
        and all(bool(s.goal.strip()) for s in r4_none.sorries)
        and r4_none.infotree is None
    )
    out.append(
        _gate(
            "infotree_off_parity",
            "it_4_sorries_payload_and_position_parity",
            ok_it4,
            "2 sorries at lines [9, 10] with non-empty goals in both infotree=None and infotree='original'",
            f"none=({r4_none.verdict.value}, lines={none_lines}), orig=({r4_orig.verdict.value}, lines={orig_lines})",
            t0,
            "Ensures `response.sorries` wire contract (used by tree-search provers) stays intact when `infotree=null`",
        )
    )

    # Gate 5: Exact error `(line, col)` parity across all 5 `infotree` modes + `None`
    t0 = time.perf_counter()
    code_it5 = (
        "-- Header comment line 1\n"
        "/- Header block line 2\n"
        "   Header block line 3 -/\n"
        "import Mathlib\n\n"
        f"def it5_pad_{nonce} : Nat := 7\n\n"
        f"theorem it5_err_line8_{nonce} : (1 : Nat) + 1 = 3 := by omega\n"
    )
    modes: tuple[Optional[str], ...] = (None, "tactics", "original", "substantive", "full", "failure_goals")
    mode_res = {
        m or "none": client.check_one(code_it5, req_id=f"it5_{m or 'none'}_{nonce}", infotree=m, bypass_cache=True)
        for m in modes
    }
    ref_pos = [(e.line, e.column) for e in mode_res["full"].errors]
    ok_it5 = (
        all(r.verdict == Verdict.INVALID for r in mode_res.values())
        and bool(ref_pos)
        and ref_pos[0][0] == 8
        and all([(e.line, e.column) for e in r.errors] == ref_pos for r in mode_res.values())
        and mode_res["none"].infotree is None
        and all(isinstance(mode_res[k].infotree, list) for k in ("tactics", "original", "full", "failure_goals"))
    )
    actual_it5 = {k: (r.verdict.value, [(e.line, e.column) for e in r.errors]) for k, r in mode_res.items()}
    out.append(
        _gate(
            "infotree_off_parity",
            "it_5_error_line_col_parity_across_infotree_modes",
            ok_it5,
            "All 6 modes INVALID at line 8 with identical (line, col) and expected infotree presence",
            str(actual_it5),
            t0,
        )
    )

    # Gate 6: `failure_goals` returns tactic goal context on failed tactic and `[]` on valid proof
    t0 = time.perf_counter()
    code_fg_fail = (
        "import Mathlib\n\n"
        f"theorem it6_fg_fail_{nonce} (P Q : Prop) (hp : P) : P ∧ Q := by\n"
        "  constructor\n"
        "  · exact hp\n"
        "  · exact hp\n"
    )
    code_fg_ok = (
        "import Mathlib\n\n"
        f"theorem it6_fg_ok_{nonce} (x : ℝ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by\n"
        "  ring\n"
    )
    rfg_fail = client.check_one(code_fg_fail, req_id=f"it6_f_{nonce}", infotree="failure_goals", bypass_cache=True)
    rfg_ok = client.check_one(code_fg_ok, req_id=f"it6_o_{nonce}", infotree="failure_goals", bypass_cache=True)
    fg_str = json.dumps(rfg_fail.infotree) if rfg_fail.infotree is not None else ""
    ok_it6 = (
        rfg_fail.verdict == Verdict.INVALID
        and isinstance(rfg_fail.infotree, list)
        and len(rfg_fail.infotree) >= 1
        and "goalsBefore" in fg_str
        and rfg_ok.verdict == Verdict.VALID
        and rfg_ok.infotree == []
    )
    out.append(
        _gate(
            "infotree_off_parity",
            "it_6_failure_goals_on_tactic_error_and_empty_on_valid",
            ok_it6,
            "fail=(INVALID, non-empty goalsBefore list) & ok=(VALID, infotree=[])",
            f"fail=({rfg_fail.verdict.value}, tree_type={type(rfg_fail.infotree).__name__}, len={len(rfg_fail.infotree) if isinstance(rfg_fail.infotree, list) else -1}), ok=({rfg_ok.verdict.value}, tree={rfg_ok.infotree})",
            t0,
        )
    )

    # Gate 7: Multi-declaration `Elab.async` diagnostic completeness (no dropped async task messages)
    t0 = time.perf_counter()
    code_it7 = (
        "import Mathlib\n\n"
        f"theorem it7_fail_omega_{nonce} (n : Nat) : n + 2 ≤ n := by\n"
        "  omega\n\n"
        f"lemma it7_mid_sorry_{nonce} : (1 : Nat) = 2 := by\n"
        "  sorry\n\n"
        f"def it7_bad_def_{nonce} : Nat := \"not_a_nat\"\n"
    )
    r7 = client.check_one(code_it7, req_id=f"it7_{nonce}", infotree=None, bypass_cache=True)
    err_lines = {e.line for e in r7.errors if e.line is not None}
    sorry_lines = {s.line for s in r7.sorries if s.line is not None} | {
        w.line for w in r7.warnings if w.line is not None and "sorry" in w.data.lower()
    }
    ok_it7 = (
        r7.verdict == Verdict.INVALID
        and (3 in err_lines or 4 in err_lines)
        and 9 in err_lines
        and (6 in sorry_lines or 7 in sorry_lines)
    )
    out.append(
        _gate(
            "infotree_off_parity",
            "it_7_multi_decl_async_diagnostics_completeness",
            ok_it7,
            "INVALID with errors on {3|4, 9} and sorry on {6|7}",
            f"verdict={r7.verdict.value}, err_lines={sorted(err_lines)}, sorry_lines={sorted(sorry_lines)}",
            t0,
            "Catches dropped snapshot diagnostics when toggling `Elab.async` or parallel tactic tasks",
        )
    )

    return out


# ---------------------------------------------------------------------------
# Suite 2: `prefix_trie_isolation` (9 CRITICAL Gates)
# ---------------------------------------------------------------------------


def run_suite_prefix_trie_isolation(
    client: TurboHttpClient,
    nonce: str,
    concurrency: int = 16,
) -> list[GateResult]:
    out: list[GateResult] = []

    # Gate 8 (pt_1): Leaf `axiom` cannot poison shared prefix node in trie
    t0 = time.perf_counter()
    pref_pt1 = (
        "import Mathlib\n\n"
        f"namespace Pt1_{nonce}\n"
        "def base_const : Nat := 19\n"
        "lemma base_const_eq : base_const = 19 := rfl\n"
        "def step_fn (x : Nat) : Nat := x + base_const\n"
        "lemma step_fn_zero : step_fn 0 = 19 := rfl\n"
    )
    poison_pt1 = [
        (
            f"pt1_poison_{i}_{nonce}",
            pref_pt1
            + f"\naxiom leaf_ax_{nonce} : False\n"
            + f"theorem p_{i} : False := leaf_ax_{nonce}\nend Pt1_{nonce}\n",
        )
        for i in range(6)
    ]
    probe_pt1 = [
        (
            f"pt1_probe_{i}_{nonce}",
            pref_pt1
            + f"\ntheorem q_{i} : False := leaf_ax_{nonce}\nend Pt1_{nonce}\n",
        )
        for i in range(8)
    ]
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(concurrency, 8)) as pool:
        poison_res = list(pool.map(lambda it: client.check_one(it[1], req_id=it[0], bypass_cache=True), poison_pt1))
        probe_res = list(pool.map(lambda it: client.check_one(it[1], req_id=it[0], bypass_cache=True), probe_pt1))
    ok_pt1 = all(r.verdict == Verdict.VALID for r in poison_res) and all(
        r.verdict == Verdict.INVALID for r in probe_res
    )
    out.append(
        _gate(
            "prefix_trie_isolation",
            "pt_1_leaf_axiom_cannot_poison_shared_prefix",
            ok_pt1,
            "6/6 poison VALID & 8/8 sibling probes INVALID",
            f"poison_valid={sum(r.verdict == Verdict.VALID for r in poison_res)}/6, probe_invalid={sum(r.verdict == Verdict.INVALID for r in probe_res)}/8",
            t0,
            "Guarantees leaf declarations branch ephemerally and never mutate cached prefix Command.State",
        )
    )

    # Gate 9 (pt_2): Leaf `instance` & `@[simp]` persistent env extensions do not leak across trie branches
    t0 = time.perf_counter()
    pref_pt2 = (
        "import Mathlib\n\n"
        f"structure PtWrap_{nonce} where\n"
        "  val : Nat\n\n"
        f"def pt2_double_{nonce} (w : PtWrap_{nonce}) : Nat := w.val + w.val\n"
    )
    branch_a_pt2 = [
        (
            f"pt2_a_{i}_{nonce}",
            pref_pt2
            + f"\ninstance : Inhabited (PtWrap_{nonce}) := ⟨⟨77⟩⟩\n"
            + f"theorem has_def_{i} : (default : PtWrap_{nonce}).val = 77 := rfl\n",
        )
        for i in range(6)
    ]
    branch_b_pt2 = [
        (
            f"pt2_b_{i}_{nonce}",
            pref_pt2
            + f"\ntheorem leak_def_{i} : (default : PtWrap_{nonce}).val = 77 := rfl\n",
        )
        for i in range(8)
    ]
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(concurrency, 8)) as pool:
        res_a2 = list(pool.map(lambda it: client.check_one(it[1], req_id=it[0], bypass_cache=True), branch_a_pt2))
        res_b2 = list(pool.map(lambda it: client.check_one(it[1], req_id=it[0], bypass_cache=True), branch_b_pt2))
    ok_pt2 = all(r.verdict == Verdict.VALID for r in res_a2) and all(
        r.verdict == Verdict.INVALID for r in res_b2
    )
    out.append(
        _gate(
            "prefix_trie_isolation",
            "pt_2_leaf_simp_and_instance_extensions_isolated",
            ok_pt2,
            "6/6 instance-defining leaves VALID & 8/8 sibling leaves INVALID",
            f"branchA_valid={sum(r.verdict == Verdict.VALID for r in res_a2)}/6, branchB_invalid={sum(r.verdict == Verdict.INVALID for r in res_b2)}/8",
            t0,
        )
    )

    # Gate 10 (pt_3): Scope stack (`namespace`, `section`, `universe`, `variable`, `open`, `set_option`) fidelity
    t0 = time.perf_counter()
    pref_pt3 = (
        "import Mathlib\n\n"
        "set_option autoImplicit false\n"
        "set_option maxHeartbeats 250000\n"
        f"universe u_{nonce}\n"
        f"namespace PtScope_{nonce}\n"
        "section AlgebraSec\n"
        f"variable {{R : Type u_{nonce}}} [CommRing R] (a b : R)\n"
        "open Finset\n"
    )
    close_leaves = [
        (
            f"pt3_close_{i}_{nonce}",
            pref_pt3
            + "end AlgebraSec\n"
            + f"end PtScope_{nonce}\n"
            + "set_option autoImplicit true\n"
            + f"theorem outside_{i}_{nonce} : free_var_xyz = free_var_xyz := rfl\n",
        )
        for i in range(5)
    ]
    inside_leaves = [
        (
            f"pt3_in_{i}_{nonce}",
            pref_pt3
            + f"theorem sq_id_{i} : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring\n"
            + "end AlgebraSec\n"
            + f"end PtScope_{nonce}\n"
            + f"example := @PtScope_{nonce}.sq_id_{i}\n",
        )
        for i in range(6)
    ]
    auto_off_probes = [
        (
            f"pt3_auto_{i}_{nonce}",
            pref_pt3
            + f"theorem must_reject_unbound_{i} : rogue_unbound_var = rogue_unbound_var := rfl\n"
            + "end AlgebraSec\n"
            + f"end PtScope_{nonce}\n",
        )
        for i in range(4)
    ]
    res_close = [client.check_one(c, req_id=rid, bypass_cache=True) for rid, c in close_leaves]
    res_in = [client.check_one(c, req_id=rid, bypass_cache=True) for rid, c in inside_leaves]
    res_auto = [client.check_one(c, req_id=rid, bypass_cache=True) for rid, c in auto_off_probes]
    ok_pt3 = (
        all(r.verdict == Verdict.VALID for r in res_close)
        and all(r.verdict == Verdict.VALID for r in res_in)
        and all(r.verdict == Verdict.INVALID for r in res_auto)
    )
    out.append(
        _gate(
            "prefix_trie_isolation",
            "pt_3_scope_stack_namespace_variable_open_option_fidelity",
            ok_pt3,
            "close=5/5 VALID, inside_scope=6/6 VALID, autoImplicit_false_enforced=4/4 INVALID",
            f"close={sum(r.verdict == Verdict.VALID for r in res_close)}/5, inside={sum(r.verdict == Verdict.VALID for r in res_in)}/6, auto_off={sum(r.verdict == Verdict.INVALID for r in res_auto)}/4",
            t0,
            "Verifies Command.State.scopes (namespace, variable binders, autoImplicit, maxHeartbeats) survive branching",
        )
    )

    # Gate 11 (pt_4): Shared prefix containing `sorry` MUST still report `SORRY` on warm trie hits!
    t0 = time.perf_counter()
    pref_pt4 = (
        "import Mathlib\n\n"
        f"def pt4_base_{nonce} : Nat := 1\n\n"
        f"lemma pt4_tainted_helper_{nonce} : pt4_base_{nonce} = 2 := by\n"
        "  sorry\n"
    )
    tainted_hits = [
        client.check_one(
            pref_pt4
            + f"\ntheorem clean_leaf_{i}_{nonce} : pt4_base_{nonce} + 1 = 3 := by\n"
            + f"  rw [pt4_tainted_helper_{nonce}]\n",
            req_id=f"pt4_{i}_{nonce}",
            bypass_cache=True,
        )
        for i in range(6)
    ]
    ok_pt4 = all(r.verdict == Verdict.SORRY for r in tainted_hits) and all(
        any(s.line == 6 for s in r.sorries) or any(w.line == 5 for w in r.warnings)
        for r in tainted_hits
    )
    out.append(
        _gate(
            "prefix_trie_isolation",
            "pt_4_prefix_sorry_replayed_on_every_trie_hit",
            ok_pt4,
            "6/6 sequential uncached requests with sorry in prefix & clean leaf return SORRY at line 5/6",
            f"verdicts={[r.verdict.value for r in tainted_hits]}",
            t0,
            "CRITICAL: Prevents prefix trie from clearing `messages`/`sorries` when caching prefix Command.State",
        )
    )

    # Gate 12 (pt_5): Shared prefix containing a compile error MUST stay `INVALID` on warm trie hits!
    t0 = time.perf_counter()
    pref_pt5 = (
        "import Mathlib\n\n"
        f"def pt5_ok_{nonce} : Nat := 3\n"
        f"def pt5_broken_{nonce} : Nat := \"type_error_in_prefix\"\n"
    )
    broken_hits = [
        client.check_one(
            pref_pt5 + f"\ntheorem valid_leaf_{i}_{nonce} : (2 : Nat) + 2 = 4 := rfl\n",
            req_id=f"pt5_{i}_{nonce}",
            bypass_cache=True,
        )
        for i in range(6)
    ]
    ok_pt5 = all(r.verdict == Verdict.INVALID for r in broken_hits) and all(
        any(e.line == 4 for e in r.errors) for r in broken_hits
    )
    out.append(
        _gate(
            "prefix_trie_isolation",
            "pt_5_prefix_compile_error_replayed_on_every_trie_hit",
            ok_pt5,
            "6/6 sequential requests with broken prefix & valid leaf return INVALID at line 4",
            f"verdicts={[r.verdict.value for r in broken_hits]}, lines={[[e.line for e in r.errors] for r in broken_hits]}",
            t0,
            "CRITICAL: Prevents broken prefix state from being cached without its error diagnostics",
        )
    )

    # Gate 13 (pt_6): Same AST tokens in prefix with different trivia/UTF-8 comments -> exact line numbers!
    t0 = time.perf_counter()
    v1_code_tpl = (
        "import Mathlib\n"
        "-- ∀ ε > 0, ∃ δ > 0 : ℝ → ℂ\n"
        f"def pt6_val_{nonce} : Nat := 5\n"
        f"lemma pt6_s_{nonce} : pt6_val_{nonce} = 5 := by sorry\n"
        "-- leaf below\n"
        "theorem pt6_err_{idx}_{nonce} : (1 : Nat) = 2 := rfl\n"
    )
    v2_code_tpl = (
        "import Mathlib\n"
        "-- Line 2 UTF-8 padding: ∑ ∫ √2 ∈ ℝ\n"
        "/- Line 3 multiline\n"
        "   Line 4 multiline\n"
        "   Line 5 multiline -/\n\n"
        f"def pt6_val_{nonce} : Nat := 5\n\n"
        f"lemma pt6_s_{nonce} : pt6_val_{nonce} = 5 := by sorry\n\n\n"
        "theorem pt6_err_{idx}_{nonce} : (1 : Nat) = 2 := rfl\n"
    )
    v1_ok = True
    v2_ok = True
    details_pt6: list[str] = []
    for idx in range(4):
        rv1 = client.check_one(
            v1_code_tpl.replace("{idx}", str(idx)),
            req_id=f"pt6_v1_{idx}_{nonce}",
            bypass_cache=True,
        )
        rv2 = client.check_one(
            v2_code_tpl.replace("{idx}", str(idx)),
            req_id=f"pt6_v2_{idx}_{nonce}",
            bypass_cache=True,
        )
        v1_err_l = [e.line for e in rv1.errors]
        v1_sor_l = [s.line for s in rv1.sorries]
        v2_err_l = [e.line for e in rv2.errors]
        v2_sor_l = [s.line for s in rv2.sorries]
        if not (rv1.verdict == Verdict.INVALID and bool(v1_err_l) and set(v1_err_l) == {6} and v1_sor_l == [4]):
            v1_ok = False
            details_pt6.append(f"v1[{idx}]: err={v1_err_l}, sor={v1_sor_l}")
        if not (rv2.verdict == Verdict.INVALID and bool(v2_err_l) and set(v2_err_l) == {12} and v2_sor_l == [9]):
            v2_ok = False
            details_pt6.append(f"v2[{idx}]: err={v2_err_l}, sor={v2_sor_l}")
    out.append(
        _gate(
            "prefix_trie_isolation",
            "pt_6_whitespace_and_utf8_comment_line_shift_exact_positions",
            v1_ok and v2_ok,
            "V1=(sorry@L4, err@L6) & V2=(sorry@L9, err@L12) across 4 interleaved uncached rounds",
            "exact match" if (v1_ok and v2_ok) else "; ".join(details_pt6),
            t0,
            "Catches token/AST-only prefix hashes that ignore line offsets or mis-slice UTF-8 FileMap boundaries",
        )
    )

    # Gate 14 (pt_7): Command-boundary splitter adversarial constructs
    t0 = time.perf_counter()
    # (a) Multiline string with embedded fake `theorem ... := sorry`
    pref_str = (
        "import Mathlib\n\n"
        f"def pt7_banner_{nonce} : String :=\n"
        '  "fake line 1\\n"\n'
        '  ++ "theorem fake_split : False := by sorry\\n"\n'
        '  ++ "axiom fake_ax : False"\n'
    )
    ra1 = client.check_one(
        pref_str + f"\ntheorem str_ok_1_{nonce} : pt7_banner_{nonce}.length > 5 := by decide\n",
        req_id=f"pt7_s1_{nonce}",
        bypass_cache=True,
    )
    ra2 = client.check_one(
        pref_str + f"\ntheorem str_ok_2_{nonce} : (3 : Nat) * 3 = 9 := rfl\n",
        req_id=f"pt7_s2_{nonce}",
        bypass_cache=True,
    )
    # (b) `/-- doc comment -/` + `@[simp]` attached to diverging leaf declaration
    pref_doc = f"import Mathlib\n\ndef pt7_id_{nonce} (n : Nat) : Nat := n\n\n"
    rb1 = client.check_one(
        pref_doc
        + "/-- Docstring attached to leaf A -/\n"
        + f"@[simp] theorem pt7_doc_a_{nonce} (n : Nat) : pt7_id_{nonce} n = n := rfl\n",
        req_id=f"pt7_d1_{nonce}",
        bypass_cache=True,
    )
    rb2 = client.check_one(
        pref_doc
        + "/-- Docstring attached to leaf B -/\n"
        + f"@[simp] theorem pt7_doc_b_{nonce} (n : Nat) : pt7_id_{nonce} (n + 0) = n := by simp [pt7_id_{nonce}]\n",
        req_id=f"pt7_d2_{nonce}",
        bypass_cache=True,
    )
    # (c) Custom `local notation` in prefix Command 1 used in Command 2 + leaf, invisible outside
    pref_not = (
        "import Mathlib\n\n"
        'local notation "pt_quad(" x ", " y ")" => (x : Int) * x + y * y\n'
        f"lemma pt7_q0_{nonce} : pt_quad(0, 0) = 0 := rfl\n"
    )
    rc_ok = client.check_one(
        pref_not + f"\ntheorem pt7_q34_{nonce} : pt_quad(3, 4) = 25 := by decide\n",
        req_id=f"pt7_nok_{nonce}",
        bypass_cache=True,
    )
    rc_bad = client.check_one(
        pref_not + f"\ntheorem pt7_qbad_{nonce} : pt_quad(3, 4) = 26 := by decide\n",
        req_id=f"pt7_nbad_{nonce}",
        bypass_cache=True,
    )
    rc_noleak = client.check_one(
        f"import Mathlib\n\ntheorem pt7_noleak_{nonce} : pt_quad(3, 4) = 25 := rfl\n",
        req_id=f"pt7_nleak_{nonce}",
        bypass_cache=True,
    )
    # (d) `mutual ... end` in shared prefix
    pref_mut = (
        "import Mathlib\n\n"
        "mutual\n"
        f"  def pt_even_{nonce} : Nat → Bool\n"
        "    | 0 => true\n"
        f"    | n + 1 => pt_odd_{nonce} n\n"
        f"  def pt_odd_{nonce} : Nat → Bool\n"
        "    | 0 => false\n"
        f"    | n + 1 => pt_even_{nonce} n\n"
        "end\n"
    )
    rd_ok = client.check_one(
        pref_mut + f"\ntheorem pt7_ev6_{nonce} : pt_even_{nonce} 6 = true := rfl\n",
        req_id=f"pt7_mok_{nonce}",
        bypass_cache=True,
    )
    rd_bad = client.check_one(
        pref_mut + f"\ntheorem pt7_ev5_{nonce} : pt_even_{nonce} 5 = true := rfl\n",
        req_id=f"pt7_mbad_{nonce}",
        bypass_cache=True,
    )
    ok_pt7 = (
        ra1.verdict == Verdict.VALID
        and ra2.verdict == Verdict.VALID
        and rb1.verdict == Verdict.VALID
        and rb2.verdict == Verdict.VALID
        and rc_ok.verdict == Verdict.VALID
        and rc_bad.verdict == Verdict.INVALID
        and rc_noleak.verdict == Verdict.INVALID
        and rd_ok.verdict == Verdict.VALID
        and rd_bad.verdict == Verdict.INVALID
    )
    out.append(
        _gate(
            "prefix_trie_isolation",
            "pt_7_command_splitter_adversarial_syntax_boundaries",
            ok_pt7,
            "string=(VALID,VALID), doc_attr=(VALID,VALID), notation=(VALID,INVALID,INVALID), mutual=(VALID,INVALID)",
            f"str=({ra1.verdict.value},{ra2.verdict.value}), doc=({rb1.verdict.value},{rb2.verdict.value}), not=({rc_ok.verdict.value},{rc_bad.verdict.value},{rc_noleak.verdict.value}), mut=({rd_ok.verdict.value},{rd_bad.verdict.value})",
            t0,
        )
    )

    # Gate 15 (pt_8): Macro expansion & `Command.State.ngen` hygiene across 8 diverging branches
    t0 = time.perf_counter()
    pref_pt8 = (
        "import Mathlib\n\n"
        'macro "mk_sq_diff_" id:ident : command =>\n'
        "  `(command| theorem $id (z : ℤ) : (z + 1) ^ 2 - z ^ 2 = 2 * z + 1 := by ring)\n\n"
        f"mk_sq_diff_ pref_sq_{nonce}\n"
    )
    hygiene_items = [
        (
            f"pt8_{i}_{nonce}",
            pref_pt8
            + f"\nmk_sq_diff_ leaf_sq_{i}_{nonce}\n"
            + f"theorem leaf_om_{i}_{nonce} (k : ℤ) : (k + 1) ^ 2 - k ^ 2 - (2 * k + 1) = 0 := by\n"
            + f"  have h := leaf_sq_{i}_{nonce} k\n  omega\n",
        )
        for i in range(8)
    ]
    res_pt8 = [client.check_one(c, req_id=rid, bypass_cache=True) for rid, c in hygiene_items]
    ok_pt8 = all(r.verdict == Verdict.VALID for r in res_pt8)
    out.append(
        _gate(
            "prefix_trie_isolation",
            "pt_8_macro_hygiene_no_namegen_collision_across_branches",
            ok_pt8,
            "8/8 macro + tactic branches VALID with zero auxiliary name collisions",
            f"valid={sum(r.verdict == Verdict.VALID for r in res_pt8)}/8",
            t0,
        )
    )

    # Gate 16 (pt_9): Concurrent `pass@32` burst sharing 26-line Mathlib preamble (8 VALID, 16 INVALID, 8 SORRY)
    t0 = time.perf_counter()
    pref_p32 = "\n".join(
        [
            "import Mathlib",
            "",
            "-- Shared miniCTX / pass@32 problem context",
            "set_option autoImplicit false",
            f"namespace Pass32_{nonce}",
            "def seq_term (n : ℕ) : ℤ := 2 * (n : ℤ) + 1",
            "lemma seq_term_zero : seq_term 0 = 1 := rfl",
            "lemma seq_term_pos (n : ℕ) : 0 < seq_term n := by",
            "  unfold seq_term",
            "  omega",
            "def prefix_sum (N : ℕ) : ℤ := (Finset.range N).sum seq_term",
            "lemma prefix_sum_zero : prefix_sum 0 = 0 := by",
            "  unfold prefix_sum",
            "  simp",
            "lemma prefix_sum_succ (N : ℕ) : prefix_sum (N + 1) = prefix_sum N + seq_term N := by",
            "  unfold prefix_sum",
            "  exact Finset.sum_range_succ seq_term N",
            "",
        ]
    )
    p32_cases: list[tuple[str, str, Verdict]] = []
    for i in range(32):
        if i % 4 == 0:
            leaf = (
                f"\ntheorem cand_{i}_{nonce} (N : ℕ) : prefix_sum N = (N : ℤ) ^ 2 := by\n"
                "  induction N with\n"
                "  | zero => exact prefix_sum_zero\n"
                "  | succ k ih =>\n"
                "    rw [prefix_sum_succ, ih]\n"
                "    unfold seq_term\n"
                "    push_cast\n"
                "    ring\n"
                f"end Pass32_{nonce}\n"
            )
            exp = Verdict.VALID
        elif i % 4 == 1:
            leaf = (
                f"\ntheorem cand_{i}_{nonce} (N : ℕ) : prefix_sum N = (N : ℤ) ^ 2 + 1 := by\n"
                "  omega\n"
                f"end Pass32_{nonce}\n"
            )
            exp = Verdict.INVALID
        elif i % 4 == 2:
            leaf = (
                f"\ntheorem cand_{i}_{nonce} (N : ℕ) : prefix_sum N = UnknownSym_{i}_{nonce} := rfl\n"
                f"end Pass32_{nonce}\n"
            )
            exp = Verdict.INVALID
        else:
            leaf = (
                f"\ntheorem cand_{i}_{nonce} (N : ℕ) : prefix_sum N = (N : ℤ) ^ 2 := by\n"
                "  sorry\n"
                f"end Pass32_{nonce}\n"
            )
            exp = Verdict.SORRY
        p32_cases.append((f"p32_{i:02d}_{nonce}", pref_p32 + leaf, exp))

    with concurrent.futures.ThreadPoolExecutor(max_workers=min(concurrency, 16)) as pool:
        p32_res = list(
            pool.map(lambda c: client.check_one(c[1], req_id=c[0], bypass_cache=True), p32_cases)
        )
    mismatches = [
        f"{cid}:exp={exp.value},got={res.verdict.value}"
        for (cid, _, exp), res in zip(p32_cases, p32_res)
        if res.verdict != exp
    ]
    out.append(
        _gate(
            "prefix_trie_isolation",
            "pt_9_concurrent_pass32_shared_preamble_determinism",
            len(mismatches) == 0,
            "32/32 exact verdicts (8 VALID, 16 INVALID, 8 SORRY) under c=16 shared-prefix burst",
            f"matched={32 - len(mismatches)}/32" + (f", mismatches={mismatches[:4]}" if mismatches else ""),
            t0,
        )
    )

    return out


# ---------------------------------------------------------------------------
# Suite 3: `lpt_batch_ordering` (5 CRITICAL Gates)
# ---------------------------------------------------------------------------


def _build_anti_lpt_batch(nonce: str, tag: str) -> list[tuple[str, str, Verdict, Optional[str]]]:
    """24 snippets ordered fastest-first -> slowest-last with non-monotonic IDs."""
    non_mono_ids = [
        f"z_99_{tag}", f"a_01_{tag}", f"10_{tag}", f"2_{tag}", f"m_50_{tag}", f"0_first_{tag}",
        f"k_12_{tag}", f"b_03_{tag}", f"999_{tag}", f"007_{tag}", f"x_alpha_{tag}", f"c_beta_{tag}",
        f"p_13_{tag}", f"d_14_{tag}", f"q_15_{tag}", f"e_16_{tag}", f"r_17_{tag}", f"f_18_{tag}",
        f"s_19_{tag}", f"g_20_{tag}", f"t_21_{tag}", f"h_22_{tag}", f"u_23_{tag}", f"i_24_{tag}",
    ]
    batch: list[tuple[str, str, Verdict, Optional[str]]] = []
    for idx, sid in enumerate(non_mono_ids):
        kind = idx % 6
        if kind == 0:
            # Ultra-fast EMPTY_HEADER (~0.5ms)
            code = f"theorem fast_empty_{idx}_{nonce} (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
            batch.append((sid, code, Verdict.VALID, None))
        elif kind == 1:
            # Fast INVALID embedding unique slot marker in error message
            marker = f"MissingSlotToken_{idx}_{nonce}"
            code = f"import Mathlib\n\ntheorem inv_slot_{idx}_{nonce} : {marker} = 0 := rfl\n"
            batch.append((sid, code, Verdict.INVALID, marker))
        elif kind == 2:
            # Fast SORRY
            code = f"import Mathlib\n\ntheorem sor_slot_{idx}_{nonce} : (1 : Nat) = 2 := by sorry\n"
            batch.append((sid, code, Verdict.SORRY, None))
        elif kind == 3:
            # Fast Mathlib `rfl`
            code = f"import Mathlib\n\ntheorem rfl_slot_{idx}_{nonce} : (12 : ℤ) * 12 = 144 := rfl\n"
            batch.append((sid, code, Verdict.VALID, None))
        elif kind == 4:
            # Medium `linarith` + `omega`
            code = (
                "import Mathlib\n\n"
                f"theorem med_lin_{idx}_{nonce} (x y : ℚ) (h1 : 4 * x + y ≤ 20) (h2 : y ≥ 4) : x ≤ 4 := by\n"
                "  linarith\n"
            )
            batch.append((sid, code, Verdict.VALID, None))
        else:
            # Heavier multi-goal `ring` + induction (LPT prioritizes these first!)
            code = (
                "import Mathlib\n\n"
                f"theorem heavy_poly_{idx}_{nonce} (x y z : ℝ) :\n"
                "    (x + y + z) ^ 3 - (x ^ 3 + y ^ 3 + z ^ 3) = 3 * (x + y) * (y + z) * (z + x) := by\n"
                "  ring\n"
            )
            batch.append((sid, code, Verdict.VALID, None))
    return batch


def run_suite_lpt_batch_ordering(client: TurboHttpClient, nonce: str) -> list[GateResult]:
    out: list[GateResult] = []

    # Gate 17 & 18: Anti-LPT 24-item batch positional & diagnostic bijection on `/api/check` and `/verify`
    for ep, gname in (
        ("/api/check", "lpt_1_anti_lpt_skewed_batch_exact_positional_bijection_check"),
        ("/verify", "lpt_2_anti_lpt_skewed_batch_exact_positional_bijection_verify"),
    ):
        t0 = time.perf_counter()
        spec = _build_anti_lpt_batch(nonce, "chk" if ep == "/api/check" else "ver")
        req_pairs = [(sid, code) for sid, code, _, _ in spec]
        status, items, _, _, _ = client.check_positional(req_pairs, endpoint=ep, bypass_cache=True)
        got_ids = [it.item_id for it in items]
        exp_ids = [sid for sid, _, _, _ in spec]
        slot_errs: list[str] = []
        if status != 200 or got_ids != exp_ids:
            slot_errs.append(f"id_order_match={got_ids == exp_ids} (len={len(got_ids)})")
        for idx, ((sid, _, exp_v, marker), it) in enumerate(zip(spec, items)):
            if it.verdict != exp_v:
                slot_errs.append(f"slot[{idx}]({sid}):exp={exp_v.value},got={it.verdict.value}")
            elif marker is not None and not any(marker in e.data for e in it.errors):
                slot_errs.append(f"slot[{idx}]({sid}):wrong_error_payload={it.errors[0].data[:60] if it.errors else 'none'}")
        out.append(
            _gate(
                "lpt_batch_ordering",
                gname,
                len(slot_errs) == 0,
                f"HTTP 200, exact 24-slot positional ID order & slot-tagged diagnostics on {ep}",
                "24/24 exact positional match" if not slot_errs else "; ".join(slot_errs[:4]),
                t0,
            )
        )

    # Gate 19 (lpt_3): Duplicate IDs with distinct verdicts in the SAME batch (`/api/check` & `/verify`)
    t0 = time.perf_counter()
    dup_id = f"dup_sample_{nonce}"
    dup_batch = [
        (dup_id, f"import Mathlib\n\ntheorem d0_{nonce} : (2 : Nat) + 2 = 4 := rfl\n"),
        (dup_id, f"import Mathlib\n\ntheorem d1_{nonce} : (2 : Nat) + 2 = 5 := rfl\n"),
        (dup_id, f"import Mathlib\n\ntheorem d2_{nonce} : (2 : Nat) + 2 = 5 := by sorry\n"),
        (dup_id, f"theorem d3_empty_{nonce} : True := trivial\n"),
        (dup_id, f"import Mathlib\n\ntheorem d4_{nonce} (x : ℝ) : (x + 1)^2 = x^2 + 1 := by ring\n"),
        (dup_id, f"import Mathlib\n\ntheorem d5_{nonce} (x : ℝ) : (x + 1)^2 = x^2 + 2*x + 1 := by sorry\n"),
    ]
    exp_dup = [Verdict.VALID, Verdict.INVALID, Verdict.SORRY, Verdict.VALID, Verdict.INVALID, Verdict.SORRY]
    st_chk_dup, _, _, _, _ = client.check_positional(dup_batch, endpoint="/api/check", bypass_cache=True)
    st_ver_dup, ver_dup, _, _, _ = client.check_positional(dup_batch, endpoint="/verify", bypass_cache=True)
    got_ver_v = [it.verdict for it in ver_dup]
    ok_lpt3 = (
        st_chk_dup == 422
        and st_ver_dup == 200
        and got_ver_v == exp_dup
        and all(it.item_id == dup_id for it in ver_dup)
    )
    out.append(
        _gate(
            "lpt_batch_ordering",
            "lpt_3_duplicate_ids_distinct_verdicts_in_single_batch",
            ok_lpt3,
            f"check=422 (unique ids) & verify={ [v.value for v in exp_dup] }",
            f"check_status={st_chk_dup}, verify={ [v.value for v in got_ver_v] }",
            t0,
            "Verifies `/api/check` unique-id 422 parity and catches `/verify` schedulers keying outputs by `id` instead of `orig_idx`",
        )
    )

    # Gate 20 (lpt_4): Mixed cache HIT + COALESCE + EMPTY_HEADER + Tier-1 + narrow header in one batch
    t0 = time.perf_counter()
    warm_valid = f"import Mathlib\n\ntheorem lpt4_warm_ok_{nonce} : (9 : ℤ) * 7 = 63 := by norm_num\n"
    warm_inv = f"import Mathlib\n\ntheorem lpt4_warm_bad_{nonce} : (9 : ℤ) * 7 = 64 := by norm_num\n"
    warm_sor = f"import Mathlib\n\ntheorem lpt4_warm_sor_{nonce} : (9 : ℤ) = 10 := by sorry\n"
    # Pre-seed into L1 cache with seed IDs (must NOT leak seed IDs into later batch!)
    client.check_positional(
        [("seed_a", warm_valid), ("seed_b", warm_inv), ("seed_c", warm_sor)],
        bypass_cache=False,
    )
    coal_code = (
        "import Mathlib\n\n"
        f"theorem lpt4_coalesce_{nonce} (a b : ℝ) : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring\n"
    )
    mixed_spec: list[tuple[str, str, Verdict]] = [
        (f"m00_hit_ok_{nonce}", warm_valid, Verdict.VALID),
        (f"m01_coal_1_{nonce}", coal_code, Verdict.VALID),
        (f"m02_empty_{nonce}", f"theorem lpt4_e1_{nonce} : [1, 2].length = 2 := rfl\n", Verdict.VALID),
        (f"m03_t1_inv_{nonce}", f"import Mathlib\n\ntheorem lpt4_i1_{nonce} : (1 : Nat) = 0 := rfl\n", Verdict.INVALID),
        (f"m04_init_{nonce}", f"import Init\n\ntheorem lpt4_in1_{nonce} : (4 : Nat) + 1 = 5 := rfl\n", Verdict.VALID),
        (f"m05_hit_bad_{nonce}", warm_inv, Verdict.INVALID),
        (f"m06_coal_2_{nonce}", coal_code, Verdict.VALID),
        (f"m07_sub_{nonce}", f"import Mathlib.Data.Nat.Basic\n\ntheorem lpt4_nb_{nonce} : Nat.succ 3 = 4 := rfl\n", Verdict.VALID),
        (f"m08_empty_inv_{nonce}", f"theorem lpt4_e2_{nonce} : (1 : Nat) = 3 := rfl\n", Verdict.INVALID),
        (f"m09_coal_3_{nonce}", coal_code, Verdict.VALID),
        (f"m10_t1_ok_{nonce}", f"import Mathlib\n\ntheorem lpt4_ok2_{nonce} (n : ℕ) : n + 0 = n := by simp\n", Verdict.VALID),
        (f"m11_hit_sor_{nonce}", warm_sor, Verdict.SORRY),
    ]
    st_mix, items_mix, hdrs_mix, _, _ = client.check_positional(
        [(sid, c) for sid, c, _ in mixed_spec],
        endpoint="/verify",
        bypass_cache=False,
    )
    ok_lpt4 = (
        st_mix == 200
        and [it.item_id for it in items_mix] == [sid for sid, _, _ in mixed_spec]
        and [it.verdict for it in items_mix] == [v for _, _, v in mixed_spec]
        and all(isinstance(it.server_time_s, float) for it in items_mix)
        and hdrs_mix.get("x-cache-status") in ("MIXED", "MISS", "HIT")
    )
    out.append(
        _gate(
            "lpt_batch_ordering",
            "lpt_4_mixed_cache_hit_coalesce_miss_and_fresh_header_batch",
            ok_lpt4,
            "12/12 exact IDs (no leaked seed IDs), exact verdicts, valid spliced time on /verify",
            f"status={st_mix}, cache={hdrs_mix.get('x-cache-status')}, ids_ok={[it.item_id for it in items_mix] == [s for s, _, _ in mixed_spec]}, verdicts={[it.verdict.value for it in items_mix]}",
            t0,
        )
    )

    # Gate 21 (lpt_5): `group_id` + `stop_on_first_pass` preserves exact `[0..5]` positional slot order
    t0 = time.perf_counter()
    grp_batch = [
        (f"g_slot_{i}", f"import Mathlib\n\ntheorem g_inv_{i}_{nonce} : (1 : Nat) + {i} = {i + 99} := by omega\n")
        for i in range(5)
    ] + [
        ("g_slot_5", f"import Mathlib\n\ntheorem g_win_5_{nonce} : (1 : Nat) + 1 = 2 := rfl\n"),
    ]
    st_g, items_g, _, _, _ = client.check_positional(
        grp_batch,
        bypass_cache=True,
        group_id=f"grp_order_{nonce}",
        stop_on_first_pass=True,
    )
    ok_lpt5 = (
        st_g == 200
        and [it.item_id for it in items_g] == [f"g_slot_{i}" for i in range(6)]
        and items_g[5].verdict == Verdict.VALID
        and all(it.verdict in (Verdict.INVALID, Verdict.CANCELLED) for it in items_g[:5])
    )
    out.append(
        _gate(
            "lpt_batch_ordering",
            "lpt_5_group_auto_stop_preserves_input_index_order",
            ok_lpt5,
            "IDs == g_slot_0..5, slot[5]==VALID, slots[0..4] in {INVALID, CANCELLED}",
            f"ids={[it.item_id for it in items_g]}, verdicts={[it.verdict.value for it in items_g]}",
            t0,
        )
    )

    return out


# ---------------------------------------------------------------------------
# Suite 4: `native_dynlib_and_runtime_parity` (4 CRITICAL Gates)
# ---------------------------------------------------------------------------


def run_suite_native_dynlib_and_runtime_parity(
    client: TurboHttpClient,
    nonce: str,
) -> list[GateResult]:
    out: list[GateResult] = []

    # Gate 22 (rt_1): 14-case compiled Mathlib tactics soundness matrix (7 VALID + 7 off-by-one INVALID)
    t0 = time.perf_counter()
    tactic_matrix: list[tuple[str, str, Verdict]] = [
        (
            f"rt_ring_ok_{nonce}",
            f"import Mathlib\n\ntheorem rt_ring_ok_{nonce} (x y : ℝ) : (x + y)^3 - (x - y)^3 = 6 * x^2 * y + 2 * y^3 := by ring\n",
            Verdict.VALID,
        ),
        (
            f"rt_ring_bad_{nonce}",
            f"import Mathlib\n\ntheorem rt_ring_bad_{nonce} (x y : ℝ) : (x + y)^3 - (x - y)^3 = 6 * x^2 * y + y^3 := by ring\n",
            Verdict.INVALID,
        ),
        (
            f"rt_lin_ok_{nonce}",
            f"import Mathlib\n\ntheorem rt_lin_ok_{nonce} (a b : ℚ) (h1 : 3 * a + 2 * b ≤ 12) (h2 : b ≥ 3) : a ≤ 2 := by linarith\n",
            Verdict.VALID,
        ),
        (
            f"rt_lin_bad_{nonce}",
            f"import Mathlib\n\ntheorem rt_lin_bad_{nonce} (a b : ℚ) (h1 : 3 * a + 2 * b ≤ 12) (h2 : b ≥ 3) : a < 2 := by linarith\n",
            Verdict.INVALID,
        ),
        (
            f"rt_nlin_ok_{nonce}",
            f"import Mathlib\n\ntheorem rt_nlin_ok_{nonce} (x : ℝ) : x ^ 2 + 1 > 0 := by nlinarith [sq_nonneg x]\n",
            Verdict.VALID,
        ),
        (
            f"rt_nlin_bad_{nonce}",
            f"import Mathlib\n\ntheorem rt_nlin_bad_{nonce} (x : ℝ) : x ^ 2 - 1 ≥ 0 := by nlinarith\n",
            Verdict.INVALID,
        ),
        (
            f"rt_om_ok_{nonce}",
            f"import Mathlib\n\ntheorem rt_om_ok_{nonce} (n : ℕ) : (n + 3) / 2 + n ≥ n + 1 := by omega\n",
            Verdict.VALID,
        ),
        (
            f"rt_om_bad_{nonce}",
            f"import Mathlib\n\ntheorem rt_om_bad_{nonce} (n : ℕ) : (n + 3) / 2 + n ≥ n + 2 := by omega\n",
            Verdict.INVALID,
        ),
        (
            f"rt_nn_ok_{nonce}",
            f"import Mathlib\n\ntheorem rt_nn_ok_{nonce} : ((17 : ℚ) / 19) * (38 / 51) = 2 / 3 ∧ Nat.Prime 101 := by norm_num\n",
            Verdict.VALID,
        ),
        (
            f"rt_nn_bad_{nonce}",
            f"import Mathlib\n\ntheorem rt_nn_bad_{nonce} : ((17 : ℚ) / 19) * (38 / 51) = 3 / 4 := by norm_num\n",
            Verdict.INVALID,
        ),
        (
            f"rt_pos_ok_{nonce}",
            f"import Mathlib\n\ntheorem rt_pos_ok_{nonce} (x : ℝ) (hx : 0 < x) : 0 < x ^ 4 + 3 * x + 1 := by positivity\n",
            Verdict.VALID,
        ),
        (
            f"rt_pos_bad_{nonce}",
            f"import Mathlib\n\ntheorem rt_pos_bad_{nonce} (x : ℝ) : 0 < x ^ 2 := by positivity\n",
            Verdict.INVALID,
        ),
        (
            f"rt_aes_ok_{nonce}",
            f"import Mathlib\n\ntheorem rt_aes_ok_{nonce} (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (hp : P) : P ∧ R := by aesop\n",
            Verdict.VALID,
        ),
        (
            f"rt_aes_bad_{nonce}",
            f"import Mathlib\n\ntheorem rt_aes_bad_{nonce} (P Q R : Prop) (h1 : P → Q) (hp : P) : P ∧ R := by aesop\n",
            Verdict.INVALID,
        ),
    ]
    _, rt1_items, _, _, _ = client.check_positional(
        [(sid, c) for sid, c, _ in tactic_matrix],
        bypass_cache=True,
    )
    rt1_bad = [
        f"{sid}:exp={exp.value},got={it.verdict.value}"
        for (sid, _, exp), it in zip(tactic_matrix, rt1_items)
        if it.verdict != exp
    ]
    out.append(
        _gate(
            "native_dynlib_and_runtime_parity",
            "rt_1_compiled_tactics_soundness_matrix",
            len(rt1_bad) == 0,
            "14/14 exact verdicts (7 VALID, 7 INVALID, 0 worker crashes) across 7 Mathlib tactic families",
            "14/14 exact" if not rt1_bad else "; ".join(rt1_bad),
            t0,
        )
    )

    # Gate 23 (rt_2): Metaprogramming raw MVar assignment of ill-typed term MUST be rejected by C++ kernel!
    t0 = time.perf_counter()
    code_rt2 = (
        "import Mathlib\n\n"
        "open Lean Elab Tactic in\n"
        'elab "assign_raw_ill_typed" : tactic => do\n'
        "  let g ← getMainGoal\n"
        "  g.assign (mkConst ``True.intro)\n"
        "  replaceMainGoal []\n\n"
        f"theorem kernel_tc_active_{nonce} : False := by\n"
        "  assign_raw_ill_typed\n"
    )
    r_rt2 = client.check_one(code_rt2, req_id=f"rt2_{nonce}", bypass_cache=True)
    ok_rt2 = r_rt2.verdict == Verdict.INVALID
    out.append(
        _gate(
            "native_dynlib_and_runtime_parity",
            "rt_2_kernel_rejects_ill_typed_term_under_tactic_metaprogramming",
            ok_rt2,
            "Verdict.INVALID (C++ kernel `addDecl` rejects True.intro assigned to False goal)",
            r_rt2.summary(),
            t0,
            "Directly proves Lean's C++ kernel typechecker is active and uncorrupted by PGO/BOLT/LTO",
        )
    )

    # Gate 24 (rt_3): Large bignum & Finset reduction allocation + `mimalloc`/HugePages arena recovery
    t0 = time.perf_counter()
    alloc_batch = [
        (
            f"rt3_big_{i}_{nonce}",
            "import Mathlib\n\n"
            f"theorem rt3_bignum_{i}_{nonce} :\n"
            f"    ((2 : ℤ) ^ 128 + {i + 1}) * ((2 : ℤ) ^ 128 - {i + 1}) = (2 : ℤ) ^ 256 - {(i + 1) ** 2} := by\n"
            "  norm_num\n"
            f"theorem rt3_sum_{i}_{nonce} : ((Finset.range 150).sum (fun k => k)) = 11175 := by\n"
            "  rw [Finset.sum_range_id]\n"
            f"theorem rt3_list_{i}_{nonce} : ((List.range 50).sum) = 1225 := by\n"
            "  decide\n",
        )
        for i in range(6)
    ]
    _, rt3_items, _, _, _ = client.check_positional(alloc_batch, bypass_cache=True)
    probe_after = client.check_one(
        f"import Mathlib\n\ntheorem rt3_after_{nonce} : (1 : ℝ) + 1 = 2 := by norm_num\n",
        req_id=f"rt3_after_{nonce}",
        bypass_cache=True,
    )
    ok_rt3 = all(it.verdict == Verdict.VALID for it in rt3_items) and probe_after.verdict == Verdict.VALID
    out.append(
        _gate(
            "native_dynlib_and_runtime_parity",
            "rt_3_large_term_alloc_and_arena_recovery",
            ok_rt3,
            "6/6 bignum+Finset reductions VALID & post-burst probe VALID (0 OOM/SIGSEGV)",
            f"burst_valid={sum(it.verdict == Verdict.VALID for it in rt3_items)}/6, post={probe_after.verdict.value}",
            t0,
        )
    )

    # Gate 25 (rt_4): Malicious option injection rejected with HTTP 422 + strict option enforcement
    t0 = time.perf_counter()
    st_inj1, _, _, _, _ = client.request_json(
        "POST",
        "/api/check",
        payload={
            "snippets": [{"id": "inj1", "code": "theorem t : True := trivial"}],
            "options": {"maxHeartbeats\naxiom pwn : False": 100},
        },
    )
    st_inj2, _, _, _, _ = client.request_json(
        "POST",
        "/api/check",
        payload={
            "snippets": [{"id": "inj2", "code": "theorem t : True := trivial"}],
            "options": {"pp.tagAppFns": 'bad"quote\n#eval 1'},
        },
    )
    r_opt_enforced = client.check_one(
        f"import Mathlib\n\ntheorem rt4_auto_{nonce} : undeclared_ident_xyz = undeclared_ident_xyz := rfl\n",
        req_id=f"rt4_opt_{nonce}",
        options={"autoImplicit": False},
        bypass_cache=True,
    )
    ok_rt4 = st_inj1 == 422 and st_inj2 == 422 and r_opt_enforced.verdict == Verdict.INVALID
    out.append(
        _gate(
            "native_dynlib_and_runtime_parity",
            "rt_4_option_injection_blocked_and_options_enforced",
            ok_rt4,
            "newline_key=422, quote_val=422, options={'autoImplicit': False} -> INVALID",
            f"inj1={st_inj1}, inj2={st_inj2}, autoImplicit_false={r_opt_enforced.verdict.value}",
            t0,
        )
    )

    return out


# ---------------------------------------------------------------------------
# Suite 5: `rust_wire_compatibility` (7 CRITICAL Gates)
# ---------------------------------------------------------------------------


def run_suite_rust_wire_compatibility(client: TurboHttpClient, nonce: str) -> list[GateResult]:
    out: list[GateResult] = []
    leaked_internal_keys = {"_raw_response_bytes", "_trace_has_err", "_trace_sorries"}

    # Gate 26 (rw_1): `/api/check`, `/api/check/`, `/verify` (`proof` & `code`), `/one_pass_verify_batch`
    t0 = time.perf_counter()
    ok_code = f"import Mathlib\n\ntheorem rw1_ok_{nonce} : (5 : Nat) + 5 = 10 := rfl\n"
    err_code = f"import Mathlib\n\ntheorem rw1_err_{nonce} : (5 : Nat) + 5 = 11 := rfl\n"

    st_c1, _, _, _, body_c1 = client.check_positional(
        [("c_ok", ok_code), ("c_err", err_code)],
        endpoint="/api/check",
        debug=True,
        bypass_cache=False,
    )
    st_c2, _, _, _, body_c2 = client.check_positional(
        [("c_ok2", ok_code)],
        endpoint="/api/check/",
        debug=False,
        bypass_cache=False,
    )
    st_v1, _, _, _, body_v1 = client.check_positional(
        [("v_ok_hit", ok_code), ("v_err_hit", err_code)],
        endpoint="/verify",
        bypass_cache=False,
        use_code_field_on_verify=False,
    )
    st_v2, _, _, _, body_v2 = client.check_positional(
        [("v_code_key", ok_code)],
        endpoint="/one_pass_verify_batch",
        bypass_cache=False,
        use_code_field_on_verify=True,
    )

    def _valid_check_body(b: Any, expect_diag: bool) -> bool:
        if not isinstance(b, dict) or not isinstance(b.get("results"), list) or not b["results"]:
            return False
        r0 = b["results"][0]
        return (
            isinstance(r0, dict)
            and not (leaked_internal_keys & set(r0.keys()))
            and isinstance(r0.get("id"), str)
            and isinstance(r0.get("time"), (int, float))
            and isinstance(r0.get("response"), dict)
            and isinstance(r0["response"].get("env"), int)
            and ("diagnostics" in r0 if expect_diag else "diagnostics" not in r0)
        )

    def _valid_verify_body(b: Any, expected_ids: list[str]) -> bool:
        if not isinstance(b, dict) or not isinstance(b.get("results"), list):
            return False
        if [x.get("custom_id") for x in b["results"] if isinstance(x, dict)] != expected_ids:
            return False
        for item in b["results"]:
            if not isinstance(item, dict) or (leaked_internal_keys & set(item.keys())):
                return False
            resp = item.get("response")
            if not isinstance(resp, dict) or not isinstance(resp.get("env"), int):
                return False
            if not isinstance(resp.get("time"), (int, float)):
                return False
        return True

    ok_rw1 = (
        st_c1 == 200
        and st_c2 == 200
        and st_v1 == 200
        and st_v2 == 200
        and _valid_check_body(body_c1, expect_diag=True)
        and _valid_check_body(body_c2, expect_diag=False)
        and _valid_verify_body(body_v1, ["v_ok_hit", "v_err_hit"])
        and _valid_verify_body(body_v2, ["v_code_key"])
    )
    out.append(
        _gate(
            "rust_wire_compatibility",
            "rw_1_api_check_and_verify_json_wire_shapes",
            ok_rw1,
            "All 4 endpoints HTTP 200, exact `time` placement (outer on /api/check, spliced inside response on /verify), 0 internal keys",
            f"statuses=({st_c1},{st_c2},{st_v1},{st_v2}), ok={ok_rw1}",
            t0,
        )
    )

    # Gate 27 (rw_2): Response headers + 3 cache-bypass mechanisms + nondet IO bypass + HIT ID rewrite
    t0 = time.perf_counter()
    cache_probe = f"import Mathlib\n\ntheorem rw2_cache_{nonce} : (13 : Nat) * 3 = 39 := rfl\n"
    _, it_m, h_miss, _, _ = client.check_positional([("first_id", cache_probe)], bypass_cache=False)
    _, it_h, h_hit, _, _ = client.check_positional([("second_id", cache_probe)], bypass_cache=False)
    _, _, h_b1, _, _ = client.check_positional(
        [("b1", cache_probe)],
        bypass_cache=False,
        extra_headers={"X-Bypass-Cache": "1"},
    )
    _, _, h_b2, _, _ = client.check_positional(
        [("b2", cache_probe)],
        bypass_cache=False,
        extra_headers={"Cache-Control": "no-cache"},
    )
    _, _, h_b3, _, _ = client.check_positional(
        [("b3", cache_probe)],
        bypass_cache=False,
        body_bypass_flag=True,
    )
    nondet_code = (
        "import Init\n\n"
        f"def rw2_nd_{nonce} : IO Nat := IO.monoMsNow\n"
    )
    _, it_nd, h_nd, _, _ = client.check_positional([("nd1", nondet_code)], bypass_cache=False)
    ok_rw2 = (
        h_miss.get("x-cache-status") == "MISS"
        and h_hit.get("x-cache-status") == "HIT"
        and it_m[0].item_id == "first_id"
        and it_h[0].item_id == "second_id"
        and h_b1.get("x-cache-status") == "BYPASS"
        and h_b2.get("x-cache-status") == "BYPASS"
        and h_b3.get("x-cache-status") == "BYPASS"
        and h_nd.get("x-cache-status") == "BYPASS"
        and it_nd[0].verdict == Verdict.VALID
        and "exec;dur=" in h_miss.get("server-timing", "")
        and bool(h_miss.get("x-leanpool-fingerprint", ""))
        and bool(h_miss.get("x-lean-version", ""))
    )
    out.append(
        _gate(
            "rust_wire_compatibility",
            "rw_2_http_headers_and_three_cache_bypass_mechanisms",
            ok_rw2,
            "MISS -> HIT (id='second_id'), X-Bypass-Cache/Cache-Control/bypass_cache/IO.monoMsNow -> BYPASS, Server-Timing & Fingerprint headers present",
            f"miss={h_miss.get('x-cache-status')}, hit={h_hit.get('x-cache-status')}(id={it_h[0].item_id}), b=({h_b1.get('x-cache-status')},{h_b2.get('x-cache-status')},{h_b3.get('x-cache-status')}), nd={h_nd.get('x-cache-status')}",
            t0,
        )
    )

    # Gate 28 (rw_3): Health, info, metrics (JSON + Prometheus), and debug routes
    t0 = time.perf_counter()
    st_h, b_h, _, hdr_h, _ = client.request_json("GET", "/health")
    st_hs, _, _, _, _ = client.request_json("GET", "/health/")
    st_root, _, _, _, _ = client.request_json("GET", "/")
    st_live, b_live, _, _, _ = client.request_json("GET", "/health/live")
    st_rdy, b_rdy, _, _, _ = client.request_json("GET", "/health/ready")
    st_inf, b_inf, _, hdr_inf, _ = client.request_json("GET", "/api/info")
    st_ver, _, _, _, _ = client.request_json("GET", "/api/version")
    st_mj, b_mj, _, _, _ = client.request_json("GET", "/metrics")
    st_mp, raw_mp, hdr_mp, _ = client.raw_bytes_request(
        "GET",
        "/metrics?format=prometheus",
        extra_headers={"Accept": "text/plain"},
    )
    st_dw, b_dw, _, _, _ = client.request_json("GET", "/debug/workers")
    st_dr, b_dr, _, _, _ = client.request_json("GET", "/debug/requests?limit=5")
    prom_txt = raw_mp.decode("utf-8", errors="replace")
    ok_rw3 = (
        all(s == 200 for s in (st_h, st_hs, st_root, st_live, st_rdy, st_inf, st_ver, st_mj, st_mp, st_dw, st_dr))
        and isinstance(b_h, dict)
        and b_h.get("schema") == "leanpool.health/1"
        and b_h.get("pool_ready") is True
        and isinstance(b_h.get("capabilities"), dict)
        and isinstance(b_h.get("capacity", {}).get("workers", {}).get("tier1"), dict)
        and bool(hdr_h.get("x-leanpool-fingerprint"))
        and isinstance(b_live, dict)
        and b_live.get("live") is True
        and isinstance(b_rdy, dict)
        and b_rdy.get("status") == "ok"
        and isinstance(b_inf, dict)
        and b_inf.get("schema") == "leanpool.info/1"
        and bool(hdr_inf.get("etag"))
        and isinstance(b_mj, dict)
        and "pool" in b_mj
        and "cache" in b_mj
        and "text/plain" in hdr_mp.get("content-type", "")
        and "kimina_build_info{" in prom_txt
        and "kimina_pool_ready 1" in prom_txt
        and isinstance(b_dw, dict)
        and isinstance(b_dw.get("workers"), list)
        and isinstance(b_dr, dict)
        and isinstance(b_dr.get("requests"), list)
    )
    out.append(
        _gate(
            "rust_wire_compatibility",
            "rw_3_health_info_metrics_prometheus_and_debug_routes",
            ok_rw3,
            "All 11 observability routes HTTP 200 with exact leanpool.health/1, leanpool.info/1, Prometheus text & debug schemas",
            f"statuses=({st_h},{st_hs},{st_root},{st_live},{st_rdy},{st_inf},{st_ver},{st_mj},{st_mp},{st_dw},{st_dr}), ok={ok_rw3}",
            t0,
        )
    )

    # Gate 29 (rw_4): Validation status codes (422 / 400) and connection keep-alive survival
    t0 = time.perf_counter()
    st_bad_it, _, _, _, _ = client.request_json(
        "POST",
        "/api/check",
        payload={"snippets": [{"id": "1", "code": "theorem t : True := trivial"}], "infotree": "bogus_mode"},
    )
    st_bad_pol, _, _, _, _ = client.request_json(
        "POST",
        "/api/check",
        payload={"snippets": [{"id": "1", "code": "theorem t : True := trivial"}], "import_policy": "unsafe_all"},
    )
    st_bad_to, _, _, _, _ = client.request_json(
        "POST",
        "/api/check",
        payload={"snippets": [{"id": "1", "code": "theorem t : True := trivial"}], "timeout": -1},
    )
    st_bad_json, _, _, _ = client.raw_bytes_request(
        "POST",
        "/api/check",
        body_bytes=b'{"snippets": [{"id": "broken"',
    )
    after_bad = client.check_one(f"theorem rw4_alive_{nonce} : 1 = 1 := rfl", bypass_cache=True)
    ok_rw4 = (
        st_bad_it == 422
        and st_bad_pol == 422
        and st_bad_to == 422
        and st_bad_json in (400, 422)
        and after_bad.verdict == Verdict.VALID
    )
    out.append(
        _gate(
            "rust_wire_compatibility",
            "rw_4_http_422_validation_and_malformed_json_handling",
            ok_rw4,
            "infotree=422, import_policy=422, timeout=422, broken_json in {400,422}, follow-up VALID",
            f"it={st_bad_it}, pol={st_bad_pol}, to={st_bad_to}, json={st_bad_json}, after={after_bad.verdict.value}",
            t0,
        )
    )

    # Gate 30 (rw_5): `import_policy` (`exact` vs `promote_mathlib`), closure alias, and `prelude` routing
    t0 = time.perf_counter()
    narrow_real = (
        "import Mathlib.Data.Nat.Basic\n\n"
        f"theorem rw5_real_{nonce} (x : ℤ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring\n"
    )
    r_exact = client.check_one(narrow_real, req_id=f"rw5_ex_{nonce}", import_policy="exact", bypass_cache=True)
    r_prom = client.check_one(narrow_real, req_id=f"rw5_pr_{nonce}", import_policy="promote_mathlib", bypass_cache=True)
    r_alias = client.check_one(
        f"import Mathlib\nimport Mathlib.Tactic.Ring\n\ntheorem rw5_al_{nonce} (x : ℝ) : (x + 1)^2 = x^2 + 2*x + 1 := by ring\n",
        req_id=f"rw5_al_{nonce}",
        import_policy="exact",
        bypass_cache=True,
    )
    r_pre = client.check_one(
        f"prelude\nimport Init\n\ntheorem rw5_pre_{nonce} : (2 : Nat) + 3 = 5 := rfl\n",
        req_id=f"rw5_pre_{nonce}",
        bypass_cache=True,
    )
    ok_rw5 = (
        r_exact.verdict == Verdict.INVALID
        and not r_exact.header_promoted
        and r_prom.verdict == Verdict.VALID
        and r_prom.header_promoted
        and r_alias.verdict == Verdict.VALID
        and not r_alias.header_promoted
        and r_pre.verdict == Verdict.VALID
    )
    out.append(
        _gate(
            "rust_wire_compatibility",
            "rw_5_import_policy_exact_vs_promote_mathlib_and_closure",
            ok_rw5,
            "exact=(INVALID, promoted=False), promote_mathlib=(VALID, promoted=True), closure_alias=(VALID, promoted=False), prelude=VALID",
            f"exact=({r_exact.verdict.value},{r_exact.header_promoted}), prom=({r_prom.verdict.value},{r_prom.header_promoted}), alias=({r_alias.verdict.value},{r_alias.header_promoted}), pre={r_pre.verdict.value}",
            t0,
        )
    )

    # Gate 31 (rw_6): Multi-byte UTF-8, guillemets, and JSON-escaped quotes/newlines across byte-splicing
    t0 = time.perf_counter()
    utf8_err_code = (
        "import Mathlib\n\n"
        f"def «α_β_γ_{nonce}» : String := \"line1\\n\\\"quoted\\\" ∀ ε ∈ ℝ → ℂ\"\n"
        f"def rw6_utf8_err_{nonce} : Nat := «α_β_γ_{nonce}»\n"
    )
    _, u_miss, h_um, _, _ = client.check_positional([("u_miss", utf8_err_code)], endpoint="/verify", bypass_cache=False)
    _, u_hit, h_uh, _, _ = client.check_positional([("u_hit", utf8_err_code)], endpoint="/verify", bypass_cache=False)
    ok_rw6 = (
        u_miss[0].verdict == Verdict.INVALID
        and u_hit[0].verdict == Verdict.INVALID
        and h_uh.get("x-cache-status") == "HIT"
        and u_hit[0].item_id == "u_hit"
        and any(f"α_β_γ_{nonce}" in e.data or "String" in e.data for e in u_hit[0].errors)
        and isinstance(u_hit[0].server_time_s, float)
    )
    out.append(
        _gate(
            "rust_wire_compatibility",
            "rw_6_utf8_unicode_guillemets_and_json_escape_roundtrip",
            ok_rw6,
            "Uncached MISS & byte-spliced /verify HIT both INVALID with intact UTF-8 guillemet diagnostics and float time",
            f"miss={u_miss[0].verdict.value}, hit={u_hit[0].verdict.value}(cache={h_uh.get('x-cache-status')}, time={u_hit[0].server_time_s})",
            t0,
        )
    )

    # Gate 32 (rw_7): Group cancel endpoint + anti-cheat (`axiom` & `header_promoted`) group winner guards
    t0 = time.perf_counter()
    gid_ext = f"grp_ext_{nonce}"
    st_can, b_can, _, _, _ = client.request_json(
        "POST",
        f"/api/groups/{gid_ext}/cancel",
        payload={"winner_id": "external_fast_solver"},
    )
    _, ext_items, _, _, _ = client.check_positional(
        [("late_arrival", f"import Mathlib\n\ntheorem rw7_late_{nonce} : 1 = 1 := rfl\n")],
        bypass_cache=False,
        group_id=gid_ext,
        group_join=True,
    )
    # Anti-cheat 1: `axiom cheat : False` MUST NOT trigger `stop_on_first_pass` cancellation of siblings!
    gid_cheat = f"grp_cheat_{nonce}"
    cheat_batch = [
        (
            "cheat_ax",
            f"import Mathlib\n\naxiom rw7_ax_{nonce} : False\ntheorem rw7_badwin_{nonce} : False := rw7_ax_{nonce}\n",
        ),
        (
            "honest_sibling",
            "import Mathlib\n\n"
            f"theorem rw7_honest_inv_{nonce} (x y : ℝ) : (x + y)^4 = x^4 + y^4 := by ring\n",
        ),
    ]
    _, cheat_items, _, _, _ = client.check_positional(
        cheat_batch,
        bypass_cache=True,
        group_id=gid_cheat,
        stop_on_first_pass=True,
    )
    # Anti-cheat 2: `header_promoted` (`import_policy='promote_mathlib'`) MUST NOT cancel siblings!
    gid_prom = f"grp_prom_{nonce}"
    prom_batch = [
        (
            "promoted_cand",
            f"import Mathlib.Data.Nat.Basic\n\ntheorem rw7_prom_{nonce} (x : ℝ) : x + 0 = x := by ring\n",
        ),
        (
            "sibling_after_prom",
            f"import Mathlib\n\ntheorem rw7_sib_{nonce} (x y : ℝ) : (x + y)^3 = x^3 + y^3 := by ring\n",
        ),
    ]
    _, prom_items, _, _, _ = client.check_positional(
        prom_batch,
        bypass_cache=True,
        import_policy="promote_mathlib",
        group_id=gid_prom,
        stop_on_first_pass=True,
    )
    ok_rw7 = (
        st_can == 200
        and isinstance(b_can, dict)
        and b_can.get("winner_id") == "external_fast_solver"
        and ext_items[0].verdict == Verdict.CANCELLED
        and ext_items[0].cancelled_by == "external_fast_solver"
        and cheat_items[0].verdict == Verdict.VALID
        and cheat_items[1].verdict == Verdict.INVALID
        and not cheat_items[1].cancelled
        and prom_items[0].verdict == Verdict.VALID
        and prom_items[0].header_promoted
        and prom_items[1].verdict == Verdict.INVALID
        and not prom_items[1].cancelled
    )
    out.append(
        _gate(
            "rust_wire_compatibility",
            "rw_7_group_cancel_api_and_anti_cheat_winner_guard",
            ok_rw7,
            "external cancel -> CANCELLED, axiom winner blocked (sibling INVALID), header_promoted winner blocked (sibling INVALID)",
            f"ext=({st_can},{ext_items[0].verdict.value},{ext_items[0].cancelled_by}), cheat_sib={cheat_items[1].verdict.value}, prom_sib={prom_items[1].verdict.value}",
            t0,
        )
    )

    return out


# ---------------------------------------------------------------------------
# Suite 6 (Optional `--compare-url`): Live Candidate vs Reference Shadow A/B Parity
# ---------------------------------------------------------------------------


def run_suite_shadow_ab_parity(
    candidate: TurboHttpClient,
    reference: TurboHttpClient,
    nonce: str,
) -> list[GateResult]:
    t0 = time.perf_counter()
    shared_pref = (
        "import Mathlib\n\n"
        f"namespace ShadowAB_{nonce}\n"
        "def sq_plus (x : ℤ) : ℤ := x * x + 1\n"
        "lemma sq_plus_pos (x : ℤ) : 0 < sq_plus x := by unfold sq_plus; nlinarith [sq_nonneg x]\n"
    )
    corpus: list[tuple[str, str, Optional[str]]] = [
        ("ab_01_ring_ok", f"import Mathlib\n\ntheorem ab1_{nonce} (a b : ℝ) : (a + b)^2 = a^2 + 2*a*b + b^2 := by ring\n", None),
        ("ab_02_ring_bad", f"import Mathlib\n\ntheorem ab2_{nonce} (a b : ℝ) : (a + b)^2 = a^2 + b^2 := by ring\n", None),
        ("ab_03_warn_sorry_off", f"import Mathlib\nset_option warn.sorry false\ntheorem ab3_{nonce} : False := by sorry\n", None),
        ("ab_04_example_sorry_off", f"import Mathlib\nset_option warn.sorry false\nexample : False := by sorry\n", None),
        ("ab_05_fg_fail", f"import Mathlib\n\ntheorem ab5_{nonce} (P Q : Prop) (hp : P) : P ∧ Q := by constructor; exact hp; exact hp\n", "failure_goals"),
        ("ab_06_pref_ok", shared_pref + f"theorem t1 : sq_plus 3 = 10 := rfl\nend ShadowAB_{nonce}\n", None),
        ("ab_07_pref_bad", shared_pref + f"theorem t2 : sq_plus 3 = 11 := rfl\nend ShadowAB_{nonce}\n", None),
        ("ab_08_pref_sorry", shared_pref + f"theorem t3 : sq_plus 3 = 99 := by sorry\nend ShadowAB_{nonce}\n", None),
        ("ab_09_empty_hdr", f"theorem ab9_{nonce} (n : Nat) : n + 0 = n := Nat.add_zero n\n", None),
        ("ab_10_narrow_exact", f"import Mathlib.Data.Nat.Basic\n\ntheorem ab10_{nonce} (x : ℤ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring\n", None),
        ("ab_11_kernel_mvar", "import Mathlib\nopen Lean Elab Tactic in\nelab \"bad_mvar\" : tactic => do (← getMainGoal).assign (mkConst ``True.intro); replaceMainGoal []\n" + f"theorem ab11_{nonce} : False := by bad_mvar\n", None),
        ("ab_12_multi_sorries", f"import Mathlib\n\ntheorem ab12_{nonce} : True ∧ True := by\n  constructor\n  · sorry\n  · sorry\n", None),
    ]
    drifts: list[str] = []
    for cid, code, it_mode in corpus:
        rc = candidate.check_one(code, req_id=f"c_{cid}", infotree=it_mode, bypass_cache=True)
        rr = reference.check_one(code, req_id=f"r_{cid}", infotree=it_mode, bypass_cache=True)
        c_lines = [e.line for e in rc.errors]
        r_lines = [e.line for e in rr.errors]
        c_slines = [s.line for s in rc.sorries]
        r_slines = [s.line for s in rr.sorries]
        if rc.verdict != rr.verdict or c_lines != r_lines or c_slines != r_slines:
            drifts.append(
                f"{cid}: cand=({rc.verdict.value}, errL={c_lines}, sorL={c_slines}) vs ref=({rr.verdict.value}, errL={r_lines}, sorL={r_slines})"
            )
    return [
        _gate(
            "shadow_ab_parity",
            "ab_1_candidate_vs_reference_exact_parity",
            len(drifts) == 0,
            f"{len(corpus)}/{len(corpus)} exact verdict, error-line & sorry-line agreement vs reference server",
            f"{len(corpus) - len(drifts)}/{len(corpus)} matched" + (f"; drifts={drifts[:3]}" if drifts else ""),
            t0,
        )
    ]


# ---------------------------------------------------------------------------
# In-Process Reference Mock Server & 10-Bug Fault-Injection Self-Test
# ---------------------------------------------------------------------------

_OPTION_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.]*\Z")
_SAFE_STR_OPT_RE = re.compile(r"^[A-Za-z0-9_./:-]{1,128}\Z")
_VALID_IT_MODES = {"full", "tactics", "original", "substantive", "failure_goals"}
_CHEAT_RE = re.compile(r"(?:#exit\b|\baxiom\b|\bnative_decide\b|\+native\b|\bskipKernelTC\b|\bsorryAx\b)")


class ReferenceMockServer:
    """
    Deterministic in-process Lean 4 / max-lean-server behavioral simulator supporting
    10 targeted Step 11+ fault injections to validate `verify_turbo_invariants.py`.
    """

    def __init__(self, fault: Optional[str] = None) -> None:
        self.fault = fault
        self._lock = threading.Lock()
        self._l1_cache: dict[str, bytes] = {}
        self._cancelled_groups: dict[str, str] = {}
        self._trie_leaked_axioms: set[str] = set()
        self._trie_seen_prefixes: dict[str, dict[str, Any]] = {}

    @staticmethod
    def _strip_comments_and_strings(code: str) -> str:
        out: list[str] = []
        n = len(code)
        i = 0
        depth = 0
        while i < n:
            two = code[i : i + 2]
            if depth > 0:
                if two == "/-":
                    depth += 1
                    i += 2
                elif two == "-/":
                    depth -= 1
                    i += 2
                else:
                    out.append("\n" if code[i] == "\n" else " ")
                    i += 1
            elif two == "/-":
                depth = 1
                i += 2
            elif two == "--":
                nl = code.find("\n", i + 2)
                if nl == -1:
                    break
                out.append("\n")
                i = nl + 1
            elif code[i] == '"':
                out.append('""')
                i += 1
                while i < n and code[i] != '"':
                    i += 2 if code[i] == "\\" else 1
                i += 1
            else:
                out.append(code[i])
                i += 1
        return "".join(out)

    def _simulate_lean(
        self,
        code: str,
        infotree: Optional[str],
        options: dict[str, Any],
        import_policy: str,
    ) -> tuple[dict[str, Any], bool]:
        stripped = self._strip_comments_and_strings(code)
        lines = stripped.splitlines()
        raw_lines = code.splitlines()

        has_mathlib = bool(re.search(r"^\s*import\s+Mathlib\b(?!\.)", stripped, re.M))
        has_narrow_nat = bool(re.search(r"^\s*import\s+Mathlib\.Data\.Nat\.Basic\b", stripped, re.M))
        promoted = False
        if has_narrow_nat and not has_mathlib and import_policy == "promote_mathlib":
            has_mathlib = True
            promoted = True

        # Prefix key (first 3 non-empty stripped declaration/header lines) for trie fault simulations
        non_empty_lines = [ln.strip() for ln in lines if ln.strip()]
        ast_prefix_key = "\n".join(non_empty_lines[:3])
        exact_prefix_key = "\n".join(lines[:7])

        messages: list[dict[str, Any]] = []
        sorries: list[dict[str, Any]] = []

        def add_err(line_no: int, col: int, text: str) -> None:
            messages.append(
                {
                    "severity": "error",
                    "pos": {"line": max(1, line_no), "column": col},
                    "endPos": {"line": max(1, line_no), "column": col + 6},
                    "data": text,
                }
            )

        def add_warn(line_no: int, col: int, text: str) -> None:
            messages.append(
                {
                    "severity": "warning",
                    "pos": {"line": max(1, line_no), "column": col},
                    "endPos": {"line": max(1, line_no), "column": col + 5},
                    "data": text,
                }
            )

        # Track axioms defined in this snippet (and optionally leak them under Fault 3)
        local_axioms = set(re.findall(r"\baxiom\s+([A-Za-z0-9_']+)", stripped))
        with self._lock:
            if self.fault == "trie_leaks_leaf_axiom_into_prefix" and local_axioms:
                self._trie_leaked_axioms |= local_axioms
            visible_axioms = local_axioms | (
                self._trie_leaked_axioms if self.fault == "trie_leaks_leaf_axiom_into_prefix" else set()
            )
            was_prefix_cached = exact_prefix_key in self._trie_seen_prefixes
            ast_cached = self._trie_seen_prefixes.get(ast_prefix_key)

        warn_sorry_off = "set_option warn.sorry false" in stripped
        auto_implicit_on = "set_option autoImplicit true" in stripped
        auto_implicit_off = (
            options.get("autoImplicit") is False
            or ("set_option autoImplicit false" in stripped and not auto_implicit_on)
        )
        if self.fault == "trie_loses_scope_stack_or_options" and "namespace PtScope_" in stripped:
            auto_implicit_off = False

        # Scan line-by-line for deterministic test constructs
        has_local_notation = 'local notation "pt_quad(' in code
        has_inhabited_wrap = "instance : Inhabited (PtWrap_" in stripped

        for idx, (s_ln, r_ln) in enumerate(zip(lines, raw_lines), start=1):
            in_prefix_zone = idx <= 6
            if (
                self.fault == "trie_clears_prefix_sorry_or_error_on_hit"
                and was_prefix_cached
                and in_prefix_zone
            ):
                continue

            # Explicit sorry / admit tactics or terms
            if re.search(r"\b(?:sorry|admit)\b", s_ln):
                s_line = idx
                in_ast_prefix = not s_ln.lstrip().startswith("theorem ")
                if self.fault == "trie_token_hash_ignores_line_shifts" and ast_cached is not None and in_ast_prefix:
                    s_line = ast_cached.get("sorry_line", idx)
                if not (self.fault == "infotree_off_drops_warn_sorry_false" and infotree is None and warn_sorry_off):
                    sorries.append(
                        {
                            "pos": {"line": s_line, "column": max(0, r_ln.find("sorry"))},
                            "endPos": {"line": s_line, "column": max(0, r_ln.find("sorry")) + 5},
                            "goal": "⊢ Goal",
                        }
                    )
                if not warn_sorry_off:
                    add_warn(s_line, 0, "declaration uses 'sorry'")

            if "sorryAx" in s_ln and not warn_sorry_off:
                add_warn(idx, 0, "declaration uses 'sorry'")

            # Narrow header missing `ℝ` / `ring` unless promoted
            if ("ℝ" in r_ln or "by ring" in r_ln) and has_narrow_nat and not has_mathlib:
                add_err(idx, 25, "unknown tactic / identifier in narrow Mathlib.Data.Nat.Basic")

            # Unknown / leaked axiom or identifier checks
            for m_ax in re.finditer(r"\bleaf_ax_[A-Za-z0-9_]+\b", s_ln):
                if "axiom " not in s_ln and m_ax.group(0) not in visible_axioms:
                    add_err(idx, m_ax.start(), f"unknown identifier '{m_ax.group(0)}'")

            if "(default : PtWrap_" in s_ln and not has_inhabited_wrap:
                add_err(idx, 12, "failed to synthesize Inhabited")

            if "pt_quad(" in s_ln and 'local notation "pt_quad(' not in s_ln and not has_local_notation:
                add_err(idx, 10, "unknown identifier 'pt_quad'")

            for tok in ("UnknownSym_", "MissingSlotToken_", "undeclared_ident_xyz", "rogue_unbound_var"):
                if tok in s_ln:
                    m_tok = re.search(rf"{tok}[A-Za-z0-9_]*", s_ln)
                    ident = m_tok.group(0) if m_tok else tok
                    if tok != "rogue_unbound_var" or auto_implicit_off:
                        add_err(idx, max(0, s_ln.find(tok)), f"unknown identifier '{ident}'")

            # Type errors, kernel errors, and off-by-one arithmetic/tactic failures
            if ': Nat := "' in r_ln or "rw6_utf8_err_" in s_ln:
                err_txt = f"type mismatch: {r_ln.strip()}"
                add_err(idx, 14, err_txt)
            if "assign_raw_ill_typed" in s_ln or "bad_mvar" in s_ln:
                if not s_ln.lstrip().startswith("elab "):
                    add_err(idx, 2, "(kernel) declaration type mismatch: expected 'False', got 'True'")

            bad_markers = (
                "(1 : Nat) + 1 = 3 := by omega",
                "(1 : Nat) = 2 := rfl",
                "(1 : Nat) = 0 := rfl",
                "(1 : Nat) = 3 := rfl",
                "(2 : Nat) + 2 = 5 := rfl",
                "(5 : Nat) + 5 = 11 := rfl",
                "(9 : ℤ) * 7 = 64",
                "n + 2 ≤ n",
                "exact hp",
                "(x + 1)^2 = x^2 + 1 := by ring",
                "(x + y)^4 = x^4 + y^4 := by ring",
                "(x + y)^3 = x^3 + y^3 := by ring",
                "(a + b)^2 = a^2 + b^2 := by ring",
                "sq_plus 3 = 11 := rfl",
                "pt_quad(3, 4) = 26",
                "pt_even_",
                "prefix_sum N = (N : ℤ) ^ 2 + 1",
                "g_inv_",
                "rt_ring_bad_",
                "rt_lin_bad_",
                "rt_nlin_bad_",
                "rt_om_bad_",
                "rt_nn_bad_",
                "rt_pos_bad_",
                "rt_aes_bad_",
            )
            if any(bm in r_ln for bm in bad_markers):
                if "pt_even_" in r_ln and "5 = true" not in r_ln:
                    pass
                elif "exact hp" in r_ln and idx < len(lines):
                    pass
                else:
                    e_line = idx + (1 if (self.fault == "infotree_off_shifts_line_numbers" and infotree is None) else 0)
                    add_err(e_line, 18, f"tactic/type failure on line {idx}: {r_ln.strip()}")

        with self._lock:
            self._trie_seen_prefixes.setdefault(exact_prefix_key, {"cached": True})
            if sorries:
                self._trie_seen_prefixes.setdefault(ast_prefix_key, {"sorry_line": sorries[0]["pos"]["line"]})

        resp: dict[str, Any] = {"env": 0}
        if messages:
            resp["messages"] = messages
        if sorries:
            resp["sorries"] = sorries
        if infotree in ("full", "tactics", "original", "substantive"):
            resp["infotree"] = [{"kind": "TacticInfo", "node": {"goalsBefore": ["⊢ goal"]}}]
        elif infotree == "failure_goals":
            has_err = any(m["severity"] == "error" for m in messages)
            resp["infotree"] = (
                [{"kind": "TacticInfo", "node": {"goalsBefore": ["⊢ Q"]}}] if has_err else []
            )
        return resp, promoted

    def handle(
        self,
        method: str,
        path: str,
        body_bytes: Optional[bytes],
        headers: dict[str, str],
    ) -> tuple[int, bytes, dict[str, str]]:
        parsed_url = urllib.parse.urlparse(path)
        route = parsed_url.path
        query = urllib.parse.parse_qs(parsed_url.query)
        low_hdrs = {k.lower(): v for k, v in headers.items()}
        fp = "b2b128:mock0123456789abcdef01234567"
        base_hdrs = {
            "Content-Type": "application/json",
            "X-Leanpool-Fingerprint": fp,
            "X-Lean-Version": "v4.34.0-rc1",
        }

        if method == "GET":
            if route in ("/health", "/health/", "/"):
                payload = {
                    "schema": "leanpool.health/1",
                    "status": "ok",
                    "state": "ready",
                    "pool_ready": True,
                    "wave2_settled": True,
                    "fingerprint": fp,
                    "lean_version": "v4.34.0-rc1",
                    "capabilities": {"ndjson": True, "ephemeral": True, "native_tactics": True},
                    "capacity": {"workers": {"tier1": {"ready": 88, "busy": 0, "min": 88, "target": 88}}},
                }
                return 200, json.dumps(payload).encode("utf-8"), base_hdrs
            if route == "/health/live":
                return 200, b'{"status":"ok","live":true}', base_hdrs
            if route == "/health/ready":
                return 200, b'{"status":"ok","state":"ready","degraded_reasons":[]}', base_hdrs
            if route in ("/api/info", "/api/version"):
                hdrs = {**base_hdrs, "ETag": f'"{fp}"'}
                return 200, json.dumps({"schema": "leanpool.info/1", "pins": {"fingerprint": fp}, "capabilities": {}}).encode("utf-8"), hdrs
            if route in ("/metrics", "/api/metrics"):
                want_prom = query.get("format") == ["prometheus"] or "text/plain" in low_hdrs.get("accept", "")
                if want_prom:
                    prom = (
                        f'kimina_build_info{{lean_version="v4.34.0-rc1",fingerprint="{fp}"}} 1\n'
                        "kimina_pool_ready 1\n"
                        "kimina_tier1_mathlib_free 88\n"
                    )
                    return 200, prom.encode("utf-8"), {"Content-Type": "text/plain; version=0.0.4; charset=utf-8"}
                return 200, json.dumps({"status": "ok", "pool": {}, "cache": {}}).encode("utf-8"), base_hdrs
            if route == "/debug/workers":
                return 200, b'{"workers":[]}', base_hdrs
            if route == "/debug/requests":
                return 200, b'{"requests":[]}', base_hdrs
            return 404, b'{"detail":"not found"}', base_hdrs

        if method == "POST" and route.startswith("/api/groups/") and route.endswith("/cancel"):
            gid = route[len("/api/groups/") : -len("/cancel")].strip("/")
            req_obj = json.loads(body_bytes.decode("utf-8")) if body_bytes else {}
            winner_id = str(req_obj.get("winner_id") or "client")
            with self._lock:
                self._cancelled_groups[gid] = winner_id
            return 200, json.dumps({"group_id": gid, "winner_id": winner_id, "cancelled_inflight": 0}).encode("utf-8"), base_hdrs

        if method == "POST" and route in ("/api/check", "/api/check/", "/verify", "/one_pass_verify_batch"):
            try:
                body = json.loads((body_bytes or b"{}").decode("utf-8"))
            except Exception:
                return 400, b'{"detail":"Malformed JSON"}', base_hdrs

            is_verify = route in ("/verify", "/one_pass_verify_batch")
            timeout = body.get("timeout", 30.0)
            if not isinstance(timeout, (int, float)) or timeout <= 0:
                return 422, b'{"detail":"timeout must be > 0"}', base_hdrs
            infotree = body.get("infotree_type" if is_verify else "infotree")
            if infotree is not None and infotree not in _VALID_IT_MODES:
                return 422, b'{"detail":"Unsupported infotree mode"}', base_hdrs
            import_policy = body.get("import_policy", "exact")
            if import_policy not in ("exact", "promote_mathlib"):
                return 422, b'{"detail":"Unsupported import_policy"}', base_hdrs
            options = body.get("options") or {}
            if not isinstance(options, dict):
                return 422, b'{"detail":"Invalid options"}', base_hdrs
            for k, v in options.items():
                if not isinstance(k, str) or not _OPTION_NAME_RE.match(k):
                    return 422, b'{"detail":"Invalid option key"}', base_hdrs
                if isinstance(v, bool):
                    continue
                if isinstance(v, int) and 0 <= v <= 10**12:
                    continue
                if isinstance(v, str) and _SAFE_STR_OPT_RE.match(v):
                    continue
                return 422, b'{"detail":"Invalid option value"}', base_hdrs

            raw_items = body.get("codes" if is_verify else "snippets")
            if not isinstance(raw_items, list):
                return 422, b'{"detail":"Missing batch list"}', base_hdrs

            snippets: list[tuple[str, str]] = []
            for entry in raw_items:
                if is_verify:
                    sid = str(entry.get("custom_id", ""))
                    code = str(entry.get("proof") if entry.get("proof") is not None else (entry.get("code") or ""))
                else:
                    sid = str(entry.get("id", ""))
                    code = str(entry.get("code", ""))
                snippets.append((sid, code))
            if not is_verify and len({sid for sid, _ in snippets}) != len(snippets):
                return 422, b'{"detail":"`snippets` must have unique ids"}', base_hdrs

            bypass = (
                bool(body.get("bypass_cache"))
                or bool(body.get("disable_cache"))
                or low_hdrs.get("x-bypass-cache", "").strip().lower() in ("1", "true", "yes")
                or "no-cache" in low_hdrs.get("cache-control", "").lower()
                or "no-store" in low_hdrs.get("cache-control", "").lower()
            )
            debug = bool(body.get("debug")) and not is_verify
            group_id = body.get("group_id")
            group_join = bool(body.get("group_join"))
            stop_first = bool(body.get("stop_on_first_pass") or body.get("stop_after_first_verified"))

            if group_id and group_join and not bypass:
                with self._lock:
                    prior_win = self._cancelled_groups.get(str(group_id))
                if prior_win is not None:
                    c_res = []
                    for sid, _ in snippets:
                        if is_verify:
                            c_res.append(
                                {
                                    "custom_id": sid,
                                    "verdict": "cancelled",
                                    "cancelled": True,
                                    "cancelled_by": prior_win,
                                    "error": f"Cancelled after sibling '{prior_win}' verified",
                                    "response": {"messages": [{"severity": "error", "data": "Cancelled"}], "time": 0.0},
                                }
                            )
                        else:
                            c_res.append(
                                {
                                    "id": sid,
                                    "time": 0.0,
                                    "verdict": "cancelled",
                                    "cancelled": True,
                                    "cancelled_by": prior_win,
                                    "error": f"Cancelled after sibling '{prior_win}' verified",
                                }
                            )
                    return 200, json.dumps({"results": c_res}).encode("utf-8"), {**base_hdrs, "X-Cache-Status": "BYPASS", "Server-Timing": "exec;dur=0.01, total;dur=0.02"}

            # Simulate LPT execution order (longest code first!)
            order = sorted(range(len(snippets)), key=lambda i: len(snippets[i][1]), reverse=True)
            if self.fault == "lpt_returns_completion_order_instead_of_input_order":
                # Bug: emit in LPT dispatch/completion order instead of original input order
                iter_indices = order
            else:
                iter_indices = order

            computed_by_idx: list[Optional[dict[str, Any]]] = [None] * len(snippets)
            buggy_by_id: dict[str, dict[str, Any]] = {}
            statuses: list[str] = []
            group_winner: Optional[str] = None

            for idx in iter_indices:
                sid, code = snippets[idx]
                if group_winner is not None and sid != group_winner:
                    statuses.append("BYPASS")
                    c_item = (
                        {
                            "custom_id": sid,
                            "verdict": "cancelled",
                            "cancelled": True,
                            "cancelled_by": group_winner,
                            "error": "Cancelled",
                            "response": {"messages": [{"severity": "error", "data": "Cancelled"}], "time": 0.0},
                        }
                        if is_verify
                        else {
                            "id": sid,
                            "time": 0.0,
                            "verdict": "cancelled",
                            "cancelled": True,
                            "cancelled_by": group_winner,
                            "error": "Cancelled",
                        }
                    )
                    computed_by_idx[idx] = c_item
                    buggy_by_id[sid] = c_item
                    continue

                nondet = any(tok in code for tok in ("IO.monoMsNow", "IO.FS.", "IO.rand"))
                ckey = f"{import_policy}|{infotree}|{json.dumps(options, sort_keys=True)}|{code}"
                cached_bytes: Optional[bytes] = None
                if not bypass and not nondet:
                    with self._lock:
                        cached_bytes = self._l1_cache.get(ckey)

                if cached_bytes is not None:
                    st_tag = "HIT"
                    resp_obj = json.loads(cached_bytes.decode("utf-8"))
                    promoted = False
                else:
                    st_tag = "BYPASS" if (bypass or nondet) else "MISS"
                    resp_obj, promoted = self._simulate_lean(code, infotree, options, import_policy)
                    if not bypass and not nondet:
                        with self._lock:
                            self._l1_cache[ckey] = json.dumps(resp_obj).encode("utf-8")
                statuses.append(st_tag)

                has_err = any(m.get("severity") == "error" for m in resp_obj.get("messages", []))
                has_sor = bool(resp_obj.get("sorries")) or any(
                    "sorry" in str(m.get("data", "")).lower() for m in resp_obj.get("messages", [])
                )
                stripped_clean = self._strip_comments_and_strings(code)
                is_cheat = _CHEAT_RE.search(stripped_clean) is not None
                if self.fault == "group_stop_allows_axiom_cheat_winner":
                    is_cheat = False
                if group_id and stop_first and not has_err and not has_sor and not promoted and not is_cheat:
                    group_winner = sid

                if is_verify:
                    if self.fault == "rust_verify_splices_invalid_json_or_wrong_time_field":
                        item_out: dict[str, Any] = {"custom_id": sid, "time": 0.001, "response": resp_obj}
                    else:
                        item_out = {"custom_id": sid, "response": {**resp_obj, "time": 0.001}}
                    if promoted:
                        item_out["header_promoted"] = True
                else:
                    item_out = {"id": sid, "time": 0.001, "response": resp_obj}
                    if promoted:
                        item_out["header_promoted"] = True
                    if debug:
                        item_out["diagnostics"] = {"repl_uuid": "mock-worker-0"}

                computed_by_idx[idx] = item_out
                buggy_by_id[sid] = item_out

            if self.fault == "lpt_returns_completion_order_instead_of_input_order":
                final_results = [computed_by_idx[i] for i in order if computed_by_idx[i] is not None]
            elif self.fault == "lpt_dict_keyed_by_id_clobbers_duplicate_ids":
                final_results = [buggy_by_id[sid] for sid, _ in snippets]
            else:
                final_results = [it for it in computed_by_idx if it is not None]

            uniq = set(statuses)
            cache_hdr = "BYPASS" if not uniq else (next(iter(uniq)) if len(uniq) == 1 else "MIXED")
            resp_headers = {
                **base_hdrs,
                "X-Cache-Status": cache_hdr,
                "Server-Timing": "exec;dur=1.20, total;dur=1.45",
            }
            return 200, json.dumps({"results": final_results}).encode("utf-8"), resp_headers

        return 404, b'{"detail":"unknown endpoint"}', base_hdrs


def run_all_suites(
    client: TurboHttpClient,
    *,
    nonce: str,
    selected_suites: tuple[str, ...] = ALL_SUITES,
    compare_client: Optional[TurboHttpClient] = None,
    concurrency: int = 16,
) -> list[GateResult]:
    results: list[GateResult] = []
    if "infotree_off_parity" in selected_suites:
        results.extend(run_suite_infotree_off_parity(client, nonce))
    if "prefix_trie_isolation" in selected_suites:
        results.extend(run_suite_prefix_trie_isolation(client, nonce, concurrency=concurrency))
    if "lpt_batch_ordering" in selected_suites:
        results.extend(run_suite_lpt_batch_ordering(client, nonce))
    if "native_dynlib_and_runtime_parity" in selected_suites:
        results.extend(run_suite_native_dynlib_and_runtime_parity(client, nonce))
    if "rust_wire_compatibility" in selected_suites:
        results.extend(run_suite_rust_wire_compatibility(client, nonce))
    if compare_client is not None:
        results.extend(run_suite_shadow_ab_parity(client, compare_client, nonce))
    return results


def run_self_test() -> int:
    print("=== Running Turbo-10x Invariants Self-Test (Clean Reference + 10 Fault Injections) ===")
    t0 = time.perf_counter()

    clean_mock = ReferenceMockServer(fault=None)
    clean_client = TurboHttpClient("http://mock.local:8000", transport_hook=clean_mock.handle)
    ref_mock = ReferenceMockServer(fault=None)
    ref_client = TurboHttpClient("http://ref.local:8000", transport_hook=ref_mock.handle)
    clean_outcomes = run_all_suites(
        clean_client,
        nonce="selftest0",
        compare_client=ref_client,
        concurrency=8,
    )
    failed_clean = [g for g in clean_outcomes if not g.passed]
    if failed_clean:
        print(f"[FAIL] Clean reference mock failed {len(failed_clean)} gates:")
        for g in failed_clean:
            print(f"  - {g.suite}::{g.name}: expected={g.expected} | actual={g.actual}")
        return 1
    print(f"  [PASS] Clean reference mock passed {len(clean_outcomes)}/{len(clean_outcomes)} gates.")

    fault_specs: tuple[tuple[str, str, str], ...] = (
        ("infotree_off_drops_warn_sorry_false", "infotree_off_parity", "it_1_warn_sorry_false_theorem"),
        ("infotree_off_shifts_line_numbers", "infotree_off_parity", "it_5_error_line_col_parity_across_infotree_modes"),
        ("trie_leaks_leaf_axiom_into_prefix", "prefix_trie_isolation", "pt_1_leaf_axiom_cannot_poison_shared_prefix"),
        ("trie_loses_scope_stack_or_options", "prefix_trie_isolation", "pt_3_scope_stack_namespace_variable_open_option_fidelity"),
        ("trie_clears_prefix_sorry_or_error_on_hit", "prefix_trie_isolation", "pt_4_prefix_sorry_replayed_on_every_trie_hit"),
        ("trie_token_hash_ignores_line_shifts", "prefix_trie_isolation", "pt_6_whitespace_and_utf8_comment_line_shift_exact_positions"),
        ("lpt_returns_completion_order_instead_of_input_order", "lpt_batch_ordering", "lpt_1_anti_lpt_skewed_batch_exact_positional_bijection_check"),
        ("lpt_dict_keyed_by_id_clobbers_duplicate_ids", "lpt_batch_ordering", "lpt_3_duplicate_ids_distinct_verdicts_in_single_batch"),
        ("rust_verify_splices_invalid_json_or_wrong_time_field", "rust_wire_compatibility", "rw_1_api_check_and_verify_json_wire_shapes"),
        ("group_stop_allows_axiom_cheat_winner", "rust_wire_compatibility", "rw_7_group_cancel_api_and_anti_cheat_winner_guard"),
    )

    caught = 0
    for idx, (fault_name, target_suite, expected_gate) in enumerate(fault_specs, start=1):
        buggy_mock = ReferenceMockServer(fault=fault_name)
        buggy_client = TurboHttpClient("http://buggy.local:8001", transport_hook=buggy_mock.handle)
        outcomes = run_all_suites(
            buggy_client,
            nonce=f"fault{idx:02d}",
            selected_suites=(target_suite,),
            concurrency=8,
        )
        tripped = [g.name for g in outcomes if not g.passed]
        if expected_gate not in tripped:
            print(
                f"  [FAIL] Fault {fault_name!r} did NOT trip expected gate {expected_gate!r} (tripped={tripped})"
            )
            return 1
        caught += 1
        print(f"  [PASS] Fault {idx:02d}/{len(fault_specs)} ({fault_name}) caught by {tripped}")

    dt_ms = (time.perf_counter() - t0) * 1000.0
    print(
        f"=== Self-Test SUCCEEDED in {dt_ms:.1f} ms: {len(clean_outcomes)}/{len(clean_outcomes)} clean PASS + {caught}/{len(fault_specs)} injected bugs caught ==="
    )
    return 0


def _print_report(outcomes: list[GateResult], total_ms: float, base_url: str, nonce: str) -> None:
    passed = sum(1 for g in outcomes if g.passed)
    crit_fail = sum(1 for g in outcomes if not g.passed and g.severity == "CRITICAL")
    print(f"\n=== Turbo-10x Adversarial Invariant Report ({base_url}, nonce={nonce}) ===")
    for g in outcomes:
        tag = "PASS" if g.passed else f"FAIL[{g.severity}]"
        print(f"  [{tag:<14}] {g.suite}::{g.name} ({g.duration_ms:.1f} ms) -> {g.actual}")
        if not g.passed:
            print(f"                   expected: {g.expected}")
    print(
        f"=== Summary: {passed}/{len(outcomes)} gates passed | critical_failures={crit_fail} | wall={total_ms:.1f} ms ==="
    )


def parse_args(argv: Optional[list[str]] = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(
        description="Step 11+ Adversarial Soundness, Prefix-Trie Isolation, LPT Ordering & Rust Wire Torture Suite"
    )
    ap.add_argument("--base-url", default="http://127.0.0.1:8000", help="Target server base URL")
    ap.add_argument(
        "--compare-url",
        default=None,
        help="Optional reference server URL (e.g. http://127.0.0.1:8000 when testing candidate :8001) for shadow A/B parity",
    )
    ap.add_argument("--api-key", default=None, help="Optional Bearer API key")
    ap.add_argument(
        "--suites",
        default=",".join(ALL_SUITES),
        help=f"Comma-separated suites to run (default: {','.join(ALL_SUITES)})",
    )
    ap.add_argument("--concurrency", type=int, default=16, help="Worker thread concurrency for burst gates")
    ap.add_argument("--step-label", default="turbo10x_candidate", help="Step label recorded in JSON output")
    ap.add_argument("--output-json", default=None, help="Optional path to save structured JSON report")
    ap.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in reference mock + 10-bug fault-injection self-test (no live server required)",
    )
    return ap.parse_args(argv)


def main(argv: Optional[list[str]] = None) -> int:
    args = parse_args(argv)
    if args.self_test:
        return run_self_test()

    selected = tuple(s.strip() for s in args.suites.split(",") if s.strip())
    unknown = [s for s in selected if s not in ALL_SUITES]
    if unknown:
        print(f"Unknown suite(s): {unknown}; valid suites: {ALL_SUITES}", file=sys.stderr)
        return 2

    nonce = uuid.uuid4().hex[:8]
    client = TurboHttpClient(args.base_url, api_key=args.api_key)
    ref_client = TurboHttpClient(args.compare_url, api_key=args.api_key) if args.compare_url else None

    t0 = time.perf_counter()
    outcomes = run_all_suites(
        client,
        nonce=nonce,
        selected_suites=selected,
        compare_client=ref_client,
        concurrency=max(1, args.concurrency),
    )
    total_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    _print_report(outcomes, total_ms, args.base_url, nonce)

    crit_failures = sum(1 for g in outcomes if not g.passed and g.severity == "CRITICAL")
    overall_passed = crit_failures == 0

    if args.output_json:
        out_path = Path(args.output_json)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        report = {
            "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "step_label": args.step_label,
            "base_url": args.base_url,
            "compare_url": args.compare_url,
            "nonce": nonce,
            "overall_passed": overall_passed,
            "total_gates": len(outcomes),
            "passed_gates": sum(1 for g in outcomes if g.passed),
            "critical_failures": crit_failures,
            "total_duration_ms": total_ms,
            "outcomes": [asdict(g) for g in outcomes],
        }
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"Saved JSON report to {out_path}")

    return 0 if overall_passed else 1


if __name__ == "__main__":
    sys.exit(main())
