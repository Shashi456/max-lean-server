"""Shared base configuration and batch/dataset helpers for Kimina HTTP clients."""

from __future__ import annotations

from difflib import get_close_matches
import logging
import os
from typing import Any, Type, TypeVar

from pydantic import BaseModel

from .models import CheckRequest, CheckResponse, Infotree, ReplResponse, Snippet

T = TypeVar("T", bound=BaseModel)
logger = logging.getLogger("kimina-client")


def _match_column(columns: list[str], target: str, fallbacks: tuple[str, ...]) -> str:
    if target in columns:
        return target
    for cand in (target, *fallbacks):
        if cand in columns:
            return cand
        m = get_close_matches(cand, columns, n=1, cutoff=0.6)
        if m:
            return m[0]
    raise ValueError(f"Could not find {target!r} column in {columns}")


class BaseKimina:
    def __init__(
        self,
        api_url: str | None = None,
        api_key: str | None = None,
        headers: dict[str, str] | None = None,
        http_timeout: int = 60,
        n_retries: int = 3,
    ) -> None:
        resolved_url = api_url or os.getenv("LEAN_SERVER_API_URL", "http://localhost:8000")
        self.api_url = resolved_url.rstrip("/")
        self.api_key = api_key or os.getenv("LEAN_SERVER_API_KEY") or os.getenv("LEANSERVER_API_KEY")
        self.headers = dict(headers or {})
        if self.api_key:
            self.headers.setdefault("Authorization", f"Bearer {self.api_key}")
        self.http_timeout = http_timeout
        self.n_retries = n_retries

    def build_url(self, path: str) -> str:
        return f"{self.api_url}/{path.lstrip('/')}"

    def handle(self, resp: Any, model: Type[T]) -> T:
        return model.model_validate(resp)

    @staticmethod
    def _prepare_batches(
        snips: str | list[str] | Snippet | list[Snippet], batch_size: int
    ) -> list[list[Snippet]]:
        items = [snips] if isinstance(snips, (str, Snippet)) else list(snips)
        snippets = [Snippet.from_snip(s) for s in items]
        step = max(1, batch_size)
        return [snippets[i : i + step] for i in range(0, len(snippets), step)]

    def _build_check_payload(
        self,
        snippets: list[Snippet],
        timeout: int,
        debug: bool,
        reuse: bool,
        infotree: Infotree | None,
    ) -> tuple[str, dict[str, Any]]:
        payload = CheckRequest(
            snippets=snippets,
            timeout=timeout,
            debug=debug,
            reuse=reuse,
            infotree=infotree,
        ).model_dump()
        return self.build_url("/api/check"), payload

    @staticmethod
    def _fallback_error_response(snippets: list[Snippet], err: Exception) -> CheckResponse:
        return CheckResponse(results=[ReplResponse(id=s.id, error=str(err)) for s in snippets])

    @staticmethod
    def _assert_nat_check(res: CheckResponse) -> None:
        response = res.results[0].response
        assert response is not None, "Response should not be None"
        expected = [
            {
                "severity": "info",
                "pos": {"line": 1, "column": 0},
                "endPos": {"line": 1, "column": 6},
                "data": "Nat : Type",
            }
        ]
        assert response.get("messages") == expected

    @staticmethod
    def _load_benchmark_snippets(
        dataset_name: str, split: str, n: int, batch_size: int
    ) -> tuple[list[Snippet], int]:
        if n <= 0:
            logger.error("Please specify n > 0")
            return [], batch_size
        eff_bs = batch_size if batch_size > 0 else 8
        logger.info("Running benchmark on %s (n=%d, batch_size=%d)", dataset_name, n, eff_bs)
        try:
            from datasets import load_dataset, load_dataset_builder  # type: ignore[import-not-found]
        except Exception as exc:
            raise ImportError("Install 'datasets' (`pip install datasets`) for run_benchmark.") from exc

        builder = load_dataset_builder(dataset_name)
        if not builder.info.features:
            logger.error("Dataset has no features")
            return [], eff_bs
        cols = list(builder.info.features)
        if dataset_name == "Goedel-LM/Lean-workbook-proofs":
            id_col: str | tuple[str, str] = "problem_id"
            code_col = "full_proof"
        elif dataset_name == "AI-MO/math-test-inference-results":
            id_col = ("uuid", "proof_id")
            code_col = "proof"
        else:
            id_col = _match_column(cols, "id", ("uuid", "proof_id", "problem_id"))
            code_col = _match_column(cols, "code", ("proof", "full_proof"))

        ds = load_dataset(dataset_name, split=f"{split}[:{n}]")
        snips = [
            Snippet(
                id=(f"{row[id_col[0]]}_{row[id_col[1]]}" if isinstance(id_col, tuple) else str(row[id_col])),
                code=str(row[code_col]),
            )
            for row in ds
        ]
        return snips, eff_bs
