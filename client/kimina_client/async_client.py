"""Asynchronous HTTP client for Kimina / Max Lean Server."""

from __future__ import annotations

import asyncio
from collections import deque
import time
from typing import Any, AsyncIterator, Iterable

import httpx
from tqdm.asyncio import tqdm_asyncio

from .base import BaseKimina
from .models import CheckResponse, Infotree, Snippet


class AsyncKiminaClient(BaseKimina):
    def __init__(self, api_url: str | None = None, api_key: str | None = None, headers: dict[str, str] | None = None, http_timeout: float | None = 600, n_retries: int = 3) -> None:
        super().__init__(api_url, api_key, headers, http_timeout, n_retries)
        self.session = httpx.AsyncClient(headers=self.headers, timeout=httpx.Timeout(self.http_timeout, read=self.http_timeout))

    async def __aenter__(self) -> "AsyncKiminaClient": return self
    async def __aexit__(self, *_: Any) -> None: await self.close()

    async def check_iter(self, snips: str | Snippet | Iterable[str | Snippet], timeout: float = 60, debug: bool = False, reuse: bool = True, infotree: Infotree | str | None = None, batch_size: int = 8, max_workers: int = 5, *, max_inflight_batches: int | None = None, **opts: Any) -> AsyncIterator[CheckResponse]:
        cap, sem = self._validate_max_workers(max_workers, max_inflight_batches), asyncio.Semaphore(max_workers)

        async def _worker(batch: list[Snippet]) -> CheckResponse:
            async with sem:
                return await self.api_check(batch, timeout, debug, reuse, infotree, safe=True, **opts)

        pending: deque[asyncio.Task[CheckResponse]] = deque()
        try:
            for batch in self._iter_batches(snips, batch_size):
                pending.append(asyncio.create_task(_worker(batch)))
                if len(pending) >= cap:
                    yield await pending.popleft()
            while pending:
                yield await pending.popleft()
        finally:
            for t in pending:
                if not t.done():
                    t.cancel()
            if pending:
                await asyncio.gather(*pending, return_exceptions=True)

    async def check(self, snips: str | list[str] | Snippet | list[Snippet], timeout: float = 60, debug: bool = False, reuse: bool = True, infotree: Infotree | str | None = None, batch_size: int = 8, max_workers: int = 5, show_progress: bool = True, **opts: Any) -> CheckResponse:
        self._validate_max_workers(max_workers)
        if not (batches := list(self._iter_batches(snips, batch_size))):
            return CheckResponse(results=[])
        sem = asyncio.Semaphore(max_workers)

        async def _worker(batch: list[Snippet]) -> CheckResponse:
            async with sem:
                return await self.api_check(batch, timeout, debug, reuse, infotree, safe=True, **opts)

        tasks = [_worker(b) for b in batches]
        return CheckResponse.merge(list(await (tqdm_asyncio.gather(*tasks) if show_progress else asyncio.gather(*tasks))))

    async def api_check(self, snippets: list[Snippet], timeout: float = 30, debug: bool = False, reuse: bool = True, infotree: Infotree | str | None = None, safe: bool = False, **opts: Any) -> CheckResponse:
        try:
            url, payload, req_to = self._build_check_payload(snippets, timeout, debug, reuse, infotree, **opts)
            return self._parse_check_response(snippets, await self._query(url, payload, req_timeout=req_to))
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            if safe:
                return self._fallback_error_response(snippets, exc)
            raise

    async def rl_register(self, problem_id: str, challenge_code: str | None = None, *, headers: dict[str, str] | None = None, **opts: Any) -> Any:
        url, payload = self._build_rl_register_payload(problem_id, challenge_code, **opts)
        return await self._query(url, payload, method="POST", headers=headers)

    async def rl_check(self, problem_id: str, candidates: list[dict[str, Any] | Snippet], *, headers: dict[str, str] | None = None, **opts: Any) -> Any:
        url, payload, req_to = self._build_rl_check_payload(problem_id, candidates, **opts)
        return await self._query(url, payload, method="POST", req_timeout=req_to, headers=headers)

    async def rl_delete(self, problem_id: str, *, headers: dict[str, str] | None = None) -> Any:
        return await self._query(self._build_rl_delete_url(problem_id), method="DELETE", headers=headers)

    async def _query(self, url: str, payload: dict[str, Any] | None = None, method: str = "POST", *, req_timeout: float | None = None, headers: dict[str, str] | None = None) -> Any:
        m, kw = self._prepare_request(method, payload, req_timeout, headers)
        last_exc: Exception | None = None
        for attempt in range(self.n_retries):
            try:
                resp = await self.session.request(m, url, **kw)
                resp.raise_for_status()
                return resp.json()
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                last_exc = exc
                if (delay := self._next_retry_delay(url, exc, attempt)) is None:
                    break
                await asyncio.sleep(delay)
        raise RuntimeError(f"Request failed after {self.n_retries} retries") from last_exc

    async def health(self) -> Any: return await self._query(self.build_url("/health"), method="GET")
    async def test(self) -> None: self._assert_nat_check(await self.check("#check Nat", show_progress=False))
    async def close(self) -> None: await self.session.aclose()

    async def run_benchmark(self, dataset_name: str = "Goedel-LM/Lean-workbook-proofs", split: str = "train", n: int = 100, batch_size: int = 8, max_workers: int = 5, timeout: int = 60, reuse: bool = True, show_progress: bool = True) -> None:
        snips, eff_bs = self._load_benchmark_snippets(dataset_name, split, n, batch_size)
        if snips:
            t0 = time.time()
            (await self.check(snips=snips, timeout=timeout, reuse=reuse, batch_size=eff_bs, max_workers=max_workers, show_progress=show_progress)).analyze(time.time() - t0)
