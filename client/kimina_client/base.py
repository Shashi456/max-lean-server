"""Shared base configuration, Retry-After backoff, v2/RL payloads, and batch helpers for Kimina clients."""

from __future__ import annotations

import asyncio
from datetime import datetime, timezone
from difflib import get_close_matches
from email.utils import parsedate_to_datetime
import logging
import os
import random
from typing import Any, Iterable, Iterator, Type, TypeVar
import urllib.parse

import httpx
from pydantic import BaseModel

from .models import CheckRequest, CheckResponse, Infotree, ReplResponse, Snippet

T = TypeVar("T", bound=BaseModel)
logger = logging.getLogger("kimina-client")

_CHECK_OPT_KEYS = frozenset({
    "options", "import_policy", "bypass_cache", "group_id", "stop_on_first_pass", "group_join",
    "include_decls", "target_name", "allowed_axioms", "max_heartbeats", "expected_fingerprint", "wall_timeout",
})
_RL_REGISTER_DEFAULTS: dict[str, Any] = {
    "target_kind": "theorem", "allow_negation": False, "allow_opaque": False, "allow_def_holes": False, "overwrite": False,
}
_RL_REGISTER_OPT_KEYS = frozenset({"spec", "targets", "target_name", "locked_defs", "allowed_axioms", "base_imports", "options", *_RL_REGISTER_DEFAULTS})
_RL_CHECK_DEFAULTS: dict[str, Any] = {
    "timeout": 30.0, "tier2_timeout": 10.0, "max_heartbeats": 400000,
    "tier2_max_heartbeats": 400000, "tier2_max_rec_depth": 2048, "include_messages": True, "bypass_cache": False,
}
_RL_CHECK_OPT_KEYS = frozenset({"expected_spec_digest", *_RL_CHECK_DEFAULTS})


def _validate_opts(opts: dict[str, Any], allowed: frozenset[str], fn_name: str) -> None:
    if unknown := set(opts) - allowed:
        raise TypeError(f"{fn_name}() got unexpected keyword argument(s): {', '.join(sorted(unknown))}")


def _is_retryable_exc(exc: BaseException) -> bool:
    if isinstance(exc, (asyncio.CancelledError, KeyboardInterrupt, SystemExit, ValueError)):
        return False
    status = getattr(getattr(exc, "response", None), "status_code", None)
    return not (isinstance(status, int) and 400 <= status < 500 and status not in (408, 429))


def _parse_retry_after_s(exc: BaseException) -> float | None:
    headers = getattr(getattr(exc, "response", None), "headers", None)
    raw = (headers.get("retry-after") or headers.get("Retry-After")) if headers else None
    if not raw:
        return None
    text = str(raw).strip()
    try:
        val = float(text)
        return max(0.05, min(60.0, val)) if val >= 0 else None
    except ValueError:
        pass
    try:
        dt = parsedate_to_datetime(text)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return max(0.05, min(60.0, (dt - datetime.now(timezone.utc)).total_seconds()))
    except (TypeError, ValueError):
        return None


def _compute_retry_delay(exc: BaseException, attempt: int) -> float:
    if (ra := _parse_retry_after_s(exc)) is not None:
        return ra + random.uniform(0.0, min(1.0, 0.25 * ra))
    return min(10.0, float(2 ** max(0, attempt))) * random.uniform(0.5, 1.0)


def _match_column(columns: list[str], target: str, fallbacks: tuple[str, ...]) -> str:
    for cand in (target, *fallbacks):
        if cand in columns:
            return cand
        if m := get_close_matches(cand, columns, n=1, cutoff=0.6):
            return m[0]
    raise ValueError(f"Could not find {target!r} column in {columns}")


class BaseKimina:
    def __init__(self, api_url: str | None = None, api_key: str | None = None, headers: dict[str, str] | None = None, http_timeout: float | None = 60, n_retries: int = 3) -> None:
        self.api_url = (api_url or os.getenv("LEAN_SERVER_API_URL", "http://127.0.0.1:8000")).rstrip("/")
        self.api_key = api_key or os.getenv("LEAN_SERVER_API_KEY") or os.getenv("LEANSERVER_API_KEY")
        self.headers = dict(headers or {})
        if self.api_key:
            self.headers.setdefault("Authorization", f"Bearer {self.api_key}")
        self.http_timeout, self.n_retries = (60.0 if http_timeout is None else float(http_timeout)), max(1, int(n_retries))

    def build_url(self, path: str) -> str: return f"{self.api_url}/{path.lstrip('/')}"
    def handle(self, resp: Any, model: Type[T]) -> T: return model.model_validate(resp)

    def _derive_http_timeout(self, timeout: float | None = None, wall_timeout: float | None = None) -> float:
        floor = max(float(timeout) + 30.0 if timeout is not None else 0.0, float(wall_timeout) + 15.0 if wall_timeout is not None else 0.0)
        return max(self.http_timeout, floor) if floor > 0.0 else self.http_timeout

    @staticmethod
    def _validate_max_workers(max_workers: int, max_inflight_batches: int | None = None) -> int:
        if isinstance(max_workers, bool) or max_workers <= 0:
            raise ValueError("max_workers must be >= 1")
        return max(max_workers, int(max_inflight_batches)) if max_inflight_batches is not None else max(2, max_workers * 2)

    @staticmethod
    def _iter_batches(snips: str | Snippet | Iterable[str | Snippet], batch_size: int) -> Iterator[list[Snippet]]:
        if isinstance(snips, (str, Snippet)):
            yield [Snippet.from_snip(snips)]
            return
        step, buf = max(1, int(batch_size)), []
        for item in snips:
            buf.append(Snippet.from_snip(item))
            if len(buf) >= step:
                yield buf
                buf = []
        if buf:
            yield buf

    def _prepare_request(self, method: str, payload: dict[str, Any] | None, req_timeout: float | None, headers: dict[str, str] | None) -> tuple[str, dict[str, Any]]:
        if (m := method.upper()) not in ("POST", "GET", "DELETE"):
            raise ValueError(f"Unsupported method: {method}")
        kw: dict[str, Any] = {
            **({"json": payload} if m == "POST" else ({"params": payload} if m == "GET" and payload is not None else {})),
            **({"timeout": httpx.Timeout(req_timeout, read=req_timeout)} if req_timeout is not None else {}),
            **({"headers": headers} if headers else {}),
        }
        return m, kw

    def _next_retry_delay(self, url: str, exc: Exception, attempt: int) -> float | None:
        if not _is_retryable_exc(exc):
            raise exc
        if attempt + 1 >= self.n_retries:
            return None
        delay = _compute_retry_delay(exc, attempt)
        logger.warning("Request to %s failed (%s); retrying in %.2fs (%d/%d)", url, exc, delay, attempt + 1, self.n_retries)
        return delay

    def _build_check_payload(self, snippets: list[Snippet], timeout: float, debug: bool, reuse: bool, infotree: Infotree | str | None, **opts: Any) -> tuple[str, dict[str, Any], float]:
        _validate_opts(opts, _CHECK_OPT_KEYS, "api_check")
        req = CheckRequest(snippets=snippets, timeout=timeout, debug=debug, reuse=reuse, infotree=Infotree(infotree) if isinstance(infotree, str) else infotree, **opts)
        return self.build_url("/api/check"), req.model_dump(mode="json", exclude_none=True), self._derive_http_timeout(timeout, opts.get("wall_timeout"))

    def _parse_check_response(self, snippets: list[Snippet], raw: Any) -> CheckResponse:
        resp = self.handle(raw, CheckResponse)
        if len(resp.results) != len(snippets):
            raise ValueError(f"Response count mismatch: sent {len(snippets)} snippets, received {len(resp.results)} results")
        expected_ids, by_id = [s.id for s in snippets], {}
        for item in resp.results:
            if item.id in by_id:
                raise ValueError(f"Duplicate snippet id in server response: {item.id!r}")
            by_id[item.id] = item
        if set(by_id) != set(expected_ids):
            raise ValueError(f"Response ID bijection mismatch: missing={sorted(set(expected_ids) - set(by_id))}, extra={sorted(set(by_id) - set(expected_ids))}")
        return CheckResponse(results=[by_id[sid] for sid in expected_ids]) if [r.id for r in resp.results] != expected_ids else resp

    def _build_rl_register_payload(self, problem_id: str, challenge_code: str | None = None, **opts: Any) -> tuple[str, dict[str, Any]]:
        _validate_opts(opts, _RL_REGISTER_OPT_KEYS, "rl_register")
        payload = {"problem_id": problem_id, **_RL_REGISTER_DEFAULTS, **({"challenge_code": challenge_code} if challenge_code is not None else {}), **{k: v for k, v in opts.items() if v is not None}}
        return self.build_url("/rl/register"), payload

    def _build_rl_check_payload(self, problem_id: str, candidates: list[dict[str, Any] | Snippet], **opts: Any) -> tuple[str, dict[str, Any], float]:
        _validate_opts(opts, _RL_CHECK_OPT_KEYS, "rl_check")
        m = {**_RL_CHECK_DEFAULTS, **{k: v for k, v in opts.items() if v is not None}}
        payload: dict[str, Any] = {
            "problem_id": problem_id, "candidates": [{"id": c.id, "code": c.code} if isinstance(c, Snippet) else dict(c) for c in candidates],
            "timeout": float(m["timeout"]), "tier2_timeout": float(m["tier2_timeout"]), "max_heartbeats": int(m["max_heartbeats"]),
            "tier2_max_heartbeats": int(m["tier2_max_heartbeats"]), "tier2_max_rec_depth": int(m["tier2_max_rec_depth"]),
            "include_messages": bool(m["include_messages"]), "bypass_cache": bool(m["bypass_cache"]),
            **({"expected_spec_digest": m["expected_spec_digest"]} if "expected_spec_digest" in m else {}),
        }
        return self.build_url("/rl/check"), payload, self._derive_http_timeout(payload["timeout"] + payload["tier2_timeout"])

    def _build_rl_delete_url(self, problem_id: str) -> str: return self.build_url(f"/rl/targets/{urllib.parse.quote(problem_id, safe='')}")

    @staticmethod
    def _fallback_error_response(snippets: list[Snippet], err: Exception) -> CheckResponse:
        return CheckResponse(results=[ReplResponse(id=s.id, error=str(err), outcome_kind="worker_crash", retryable=True) for s in snippets])

    @staticmethod
    def _assert_nat_check(res: CheckResponse) -> None:
        response = res.results[0].response
        assert response is not None, "Response should not be None"
        assert response.get("messages") == [{"severity": "info", "pos": {"line": 1, "column": 0}, "endPos": {"line": 1, "column": 6}, "data": "Nat : Type"}]

    @staticmethod
    def _load_benchmark_snippets(dataset_name: str, split: str, n: int, batch_size: int) -> tuple[list[Snippet], int]:
        if n <= 0:
            logger.error("Please specify n > 0")
            return [], batch_size
        eff_bs = batch_size if batch_size > 0 else 8
        logger.info("Running benchmark on %s (n=%d, batch_size=%d)", dataset_name, n, eff_bs)
        try:
            from datasets import load_dataset, load_dataset_builder  # type: ignore[import-not-found]
        except Exception as exc:
            raise ImportError("Install 'datasets' (`pip install datasets`) for run_benchmark.") from exc
        if not (features := load_dataset_builder(dataset_name).info.features):
            logger.error("Dataset has no features")
            return [], eff_bs
        cols = list(features)
        if dataset_name == "Goedel-LM/Lean-workbook-proofs":
            id_col: str | tuple[str, str] = "problem_id"
            code_col = "full_proof"
        elif dataset_name == "AI-MO/math-test-inference-results":
            id_col, code_col = ("uuid", "proof_id"), "proof"
        else:
            id_col, code_col = _match_column(cols, "id", ("uuid", "proof_id", "problem_id")), _match_column(cols, "code", ("proof", "full_proof"))
        ds = load_dataset(dataset_name, split=f"{split}[:{n}]")
        return [Snippet(id=(f"{row[id_col[0]]}_{row[id_col[1]]}" if isinstance(id_col, tuple) else str(row[id_col])), code=str(row[code_col])) for row in ds], eff_bs
