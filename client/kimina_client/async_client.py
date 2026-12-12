"""Asynchronous HTTP client for Kimina / Max Lean Server."""

from __future__ import annotations

import asyncio
import logging
import time
from typing import Any

import httpx
from tenacity import RetryError, before_sleep_log, retry, retry_if_exception, stop_after_attempt, wait_exponential
from tqdm.asyncio import tqdm_asyncio

from .base import BaseKimina, _is_retryable_exc
from .models import CheckResponse, Infotree, Snippet

logger = logging.getLogger("kimina-client")


class AsyncKiminaClient(BaseKimina):
    def __init__(
        self, api_url: str | None = None, api_key: str | None = None,
        headers: dict[str, str] | None = None, http_timeout: int = 600, n_retries: int = 3,
    ) -> None:
        super().__init__(api_url, api_key, headers, http_timeout, n_retries)
        self.session = httpx.AsyncClient(headers=self.headers, timeout=httpx.Timeout(self.http_timeout, read=self.http_timeout))

    async def __aenter__(self) -> "AsyncKiminaClient":
        return self

    async def __aexit__(self, *_: Any) -> None:
        await self.close()

    async def check(
        self, snips: str | list[str] | Snippet | list[Snippet], timeout: int = 60, debug: bool = False,
        reuse: bool = True, infotree: Infotree | None = None, batch_size: int = 8, max_workers: int = 5, show_progress: bool = True,
    ) -> CheckResponse:
        if isinstance(max_workers, bool) or max_workers <= 0:
            raise ValueError("max_workers must be >= 1")
        batches = self._prepare_batches(snips, batch_size)
        if not batches:
            return CheckResponse(results=[])
        sem = asyncio.Semaphore(max_workers)

        async def _worker(batch: list[Snippet]) -> CheckResponse:
            async with sem:
                return await self.api_check(batch, timeout, debug, reuse, infotree, safe=True)

        tasks = [_worker(b) for b in batches]
        results = await (tqdm_asyncio.gather(*tasks) if show_progress else asyncio.gather(*tasks))
        return CheckResponse.merge(list(results))

    async def api_check(
        self, snippets: list[Snippet], timeout: int = 30, debug: bool = False,
        reuse: bool = True, infotree: Infotree | None = None, safe: bool = False,
    ) -> CheckResponse:
        try:
            url, payload = self._build_check_payload(snippets, timeout, debug, reuse, infotree)
            return self.handle(await self._query(url, payload), CheckResponse)
        except Exception as exc:
            if safe:
                return self._fallback_error_response(snippets, exc)
            raise

    async def _query(self, url: str, payload: dict[str, Any] | None = None, method: str = "POST") -> Any:
        @retry(retry=retry_if_exception(_is_retryable_exc), stop=stop_after_attempt(self.n_retries), wait=wait_exponential(multiplier=1, min=1, max=10), before_sleep=before_sleep_log(logger, logging.ERROR))
        async def _run() -> Any:
            m = method.upper()
            if m == "POST":
                resp = await self.session.post(url, json=payload)
            elif m == "GET":
                resp = await self.session.get(url, params=payload)
            else:
                raise ValueError(f"Unsupported method: {method}")
            resp.raise_for_status()
            return resp.json()

        try:
            return await _run()
        except RetryError as exc:
            raise RuntimeError(f"Request failed after {self.n_retries} retries") from exc

    async def health(self) -> Any:
        return await self._query(self.build_url("/health"), method="GET")

    async def test(self) -> None:
        self._assert_nat_check(await self.check("#check Nat", show_progress=False))

    async def run_benchmark(
        self, dataset_name: str = "Goedel-LM/Lean-workbook-proofs", split: str = "train",
        n: int = 100, batch_size: int = 8, max_workers: int = 5, timeout: int = 60, reuse: bool = True, show_progress: bool = True,
    ) -> None:
        snips, eff_bs = self._load_benchmark_snippets(dataset_name, split, n, batch_size)
        if snips:
            t0 = time.time()
            res = await self.check(snips=snips, timeout=timeout, reuse=reuse, batch_size=eff_bs, max_workers=max_workers, show_progress=show_progress)
            res.analyze(time.time() - t0)

    async def close(self) -> None:
        await self.session.aclose()
