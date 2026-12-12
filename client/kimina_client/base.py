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

from pydantic import BaseModel

from .models import CheckRequest, CheckResponse, Infotree, ReplResponse, Snippet

T = TypeVar("T", bound=BaseModel)
logger = logging.getLogger("kimina-client")


def _is_retryable_exc(exc: BaseException) -> bool:
    if isinstance(exc, (asyncio.CancelledError, KeyboardInterrupt, SystemExit, ValueError)):
        return False
    resp = getattr(exc, "response", None)
    status = getattr(resp, "status_code", None)
    if isinstance(status, int) and 400 <= status < 500 and status not in (408, 429):
        return False
    return True


def _parse_retry_after_s(exc: BaseException) -> float | None:
    resp = getattr(exc, "response", None)
    headers = getattr(resp, "headers", None)
    if not headers:
        return None
    raw = headers.get("retry-after") or headers.get("Retry-After")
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
        delta = (dt - datetime.now(timezone.utc)).total_seconds()
        return max(0.05, min(60.0, delta))
    except (TypeError, ValueError):
        return None


def _compute_retry_delay(exc: BaseException, attempt: int) -> float:
    ra = _parse_retry_after_s(exc)
    if ra is not None:
        return ra + random.uniform(0.0, min(1.0, 0.25 * ra))
    base = min(10.0, float(2 ** max(0, attempt)))
    return base * random.uniform(0.5, 1.0)


def _match_column(columns: list[str], target: str, fallbacks: tuple[str, ...]) -> str:
    for cand in (target, *fallbacks):
        if cand in columns:
            return cand
        if m := get_close_matches(cand, columns, n=1, cutoff=0.6):
            return m[0]
    raise ValueError(f"Could not find {target!r} column in {columns}")


class BaseKimina:
    def __init__(
        self,
        api_url: str | None = None,
        api_key: str | None = None,
        headers: dict[str, str] | None = None,
        http_timeout: float | None = 60,
        n_retries: int = 3,
    ) -> None:
        self.api_url = (api_url or os.getenv("LEAN_SERVER_API_URL", "http://127.0.0.1:8000")).rstrip("/")
        self.api_key = api_key or os.getenv("LEAN_SERVER_API_KEY") or os.getenv("LEANSERVER_API_KEY")
        self.headers = dict(headers or {})
        if self.api_key:
            self.headers.setdefault("Authorization", f"Bearer {self.api_key}")
        self.http_timeout: float = 60.0 if http_timeout is None else float(http_timeout)
        self.n_retries = max(1, int(n_retries))

    def build_url(self, path: str) -> str:
        return f"{self.api_url}/{path.lstrip('/')}"

    def handle(self, resp: Any, model: Type[T]) -> T:
        return model.model_validate(resp)

    def _derive_http_timeout(self, timeout: float | None = None, wall_timeout: float | None = None) -> float:
        floor = 0.0
        if timeout is not None:
            floor = max(floor, float(timeout) + 30.0)
        if wall_timeout is not None:
            floor = max(floor, float(wall_timeout) + 15.0)
        return max(self.http_timeout, floor) if floor > 0.0 else self.http_timeout

    @staticmethod
    def _iter_batches(
        snips: str | Snippet | Iterable[str | Snippet],
        batch_size: int,
    ) -> Iterator[list[Snippet]]:
        step = max(1, int(batch_size))
        if isinstance(snips, (str, Snippet)):
            yield [Snippet.from_snip(snips)]
            return
        buf: list[Snippet] = []
        for item in snips:
            buf.append(Snippet.from_snip(item))
            if len(buf) >= step:
                yield buf
                buf = []
        if buf:
            yield buf

    @staticmethod
    def _prepare_batches(snips: str | list[str] | Snippet | list[Snippet], batch_size: int) -> list[list[Snippet]]:
        return list(BaseKimina._iter_batches(snips, batch_size))

    def _build_check_payload(
        self,
        snippets: list[Snippet],
        timeout: float,
        debug: bool,
        reuse: bool,
        infotree: Infotree | str | None,
        *,
        options: dict[str, Any] | None = None,
        import_policy: str | None = None,
        bypass_cache: bool | None = None,
        group_id: str | None = None,
        stop_on_first_pass: bool | None = None,
        group_join: bool | None = None,
        include_decls: bool | None = None,
        target_name: str | None = None,
        allowed_axioms: list[str] | None = None,
        max_heartbeats: int | None = None,
        expected_fingerprint: str | None = None,
        wall_timeout: float | None = None,
    ) -> tuple[str, dict[str, Any]]:
        req = CheckRequest(
            snippets=snippets,
            timeout=timeout,
            debug=debug,
            reuse=reuse,
            infotree=Infotree(infotree) if isinstance(infotree, str) else infotree,
            options=options,
            import_policy=import_policy,
            bypass_cache=bypass_cache,
            group_id=group_id,
            stop_on_first_pass=stop_on_first_pass,
            group_join=group_join,
            include_decls=include_decls,
            target_name=target_name,
            allowed_axioms=allowed_axioms,
            max_heartbeats=max_heartbeats,
            expected_fingerprint=expected_fingerprint,
            wall_timeout=wall_timeout,
        )
        payload = req.model_dump(mode="json", exclude_none=True)
        return self.build_url("/api/check"), payload

    @staticmethod
    def _verify_bijection(snippets: list[Snippet], resp: CheckResponse) -> CheckResponse:
        if len(resp.results) != len(snippets):
            raise ValueError(f"Response count mismatch: sent {len(snippets)} snippets, received {len(resp.results)} results")
        expected_ids = [s.id for s in snippets]
        by_id: dict[str, ReplResponse] = {}
        for item in resp.results:
            if item.id in by_id:
                raise ValueError(f"Duplicate snippet id in server response: {item.id!r}")
            by_id[item.id] = item
        if set(by_id.keys()) != set(expected_ids):
            missing = set(expected_ids) - set(by_id.keys())
            extra = set(by_id.keys()) - set(expected_ids)
            raise ValueError(f"Response ID bijection mismatch: missing={sorted(missing)}, extra={sorted(extra)}")
        if [r.id for r in resp.results] != expected_ids:
            return CheckResponse(results=[by_id[sid] for sid in expected_ids])
        return resp

    def _build_rl_register_payload(
        self,
        problem_id: str,
        challenge_code: str | None = None,
        *,
        spec: dict[str, Any] | None = None,
        targets: list[dict[str, Any]] | None = None,
        target_name: Any | None = None,
        target_kind: str = "theorem",
        allow_negation: bool = False,
        locked_defs: list[Any] | None = None,
        allowed_axioms: list[Any] | None = None,
        base_imports: list[str] | None = None,
        options: dict[str, Any] | None = None,
        allow_opaque: bool = False,
        allow_def_holes: bool = False,
        overwrite: bool = False,
    ) -> tuple[str, dict[str, Any]]:
        payload: dict[str, Any] = {
            "problem_id": problem_id,
            "target_kind": target_kind,
            "allow_negation": allow_negation,
            "allow_opaque": allow_opaque,
            "allow_def_holes": allow_def_holes,
            "overwrite": overwrite,
        }
        if challenge_code is not None:
            payload["challenge_code"] = challenge_code
        if spec is not None:
            payload["spec"] = spec
        for k, v in (
            ("targets", targets),
            ("target_name", target_name),
            ("locked_defs", locked_defs),
            ("allowed_axioms", allowed_axioms),
            ("base_imports", base_imports),
            ("options", options),
        ):
            if v is not None:
                payload[k] = v
        return self.build_url("/rl/register"), payload

    def _build_rl_check_payload(
        self,
        problem_id: str,
        candidates: list[dict[str, Any] | Snippet],
        *,
        expected_spec_digest: str | None = None,
        timeout: float = 30.0,
        tier2_timeout: float = 10.0,
        max_heartbeats: int = 400000,
        tier2_max_heartbeats: int = 400000,
        tier2_max_rec_depth: int = 2048,
        include_messages: bool = True,
        bypass_cache: bool = False,
    ) -> tuple[str, dict[str, Any]]:
        norm_cands = [
            {"id": c.id, "code": c.code} if isinstance(c, Snippet) else dict(c)
            for c in candidates
        ]
        payload: dict[str, Any] = {
            "problem_id": problem_id,
            "candidates": norm_cands,
            "timeout": float(timeout),
            "tier2_timeout": float(tier2_timeout),
            "max_heartbeats": int(max_heartbeats),
            "tier2_max_heartbeats": int(tier2_max_heartbeats),
            "tier2_max_rec_depth": int(tier2_max_rec_depth),
            "include_messages": bool(include_messages),
            "bypass_cache": bool(bypass_cache),
        }
        if expected_spec_digest is not None:
            payload["expected_spec_digest"] = expected_spec_digest
        return self.build_url("/rl/check"), payload

    def _build_rl_delete_url(self, problem_id: str) -> str:
        return self.build_url(f"/rl/targets/{urllib.parse.quote(problem_id, safe='')}")

    @staticmethod
    def _fallback_error_response(snippets: list[Snippet], err: Exception) -> CheckResponse:
        return CheckResponse(
            results=[
                ReplResponse(id=s.id, error=str(err), outcome_kind="worker_crash", retryable=True)
                for s in snippets
            ]
        )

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
            id_col = _match_column(cols, "id", ("uuid", "proof_id", "problem_id"))
            code_col = _match_column(cols, "code", ("proof", "full_proof"))

        ds = load_dataset(dataset_name, split=f"{split}[:{n}]")
        snips = [
            Snippet(id=(f"{row[id_col[0]]}_{row[id_col[1]]}" if isinstance(id_col, tuple) else str(row[id_col])), code=str(row[code_col]))
            for row in ds
        ]
        return snips, eff_bs
