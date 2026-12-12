"""Asynchronous HTTP client for Kimina / Max Lean Server."""

from __future__ import annotations

import asyncio
from collections import deque
import logging
import time
from typing import Any, AsyncIterator, Iterable

import httpx
from tqdm.asyncio import tqdm_asyncio

from .base import BaseKimina, _compute_retry_delay, _is_retryable_exc
from .models import CheckResponse, Infotree, Snippet

logger = logging.getLogger("kimina-client")


class AsyncKiminaClient(BaseKimina):
    def __init__(
        self,
        api_url: str | None = None,
        api_key: str | None = None,
        headers: dict[str, str] | None = None,
        http_timeout: float | None = 600,
        n_retries: int = 3,
    ) -> None:
        super().__init__(api_url, api_key, headers, http_timeout, n_retries)
        self.session = httpx.AsyncClient(headers=self.headers, timeout=httpx.Timeout(self.http_timeout, read=self.http_timeout))

    async def __aenter__(self) -> "AsyncKiminaClient":
        return self

    async def __aexit__(self, *_: Any) -> None:
        await self.close()

    async def check_iter(
        self,
        snips: str | Snippet | Iterable[str | Snippet],
        timeout: float = 60,
        debug: bool = False,
        reuse: bool = True,
        infotree: Infotree | str | None = None,
        batch_size: int = 8,
        max_workers: int = 5,
        *,
        max_inflight_batches: int | None = None,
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
    ) -> AsyncIterator[CheckResponse]:
        if isinstance(max_workers, bool) or max_workers <= 0:
            raise ValueError("max_workers must be >= 1")
        cap = max(max_workers, int(max_inflight_batches)) if max_inflight_batches is not None else max(2, max_workers * 2)
        sem = asyncio.Semaphore(max_workers)
        v2_kw = dict(
            options=options, import_policy=import_policy, bypass_cache=bypass_cache,
            group_id=group_id, stop_on_first_pass=stop_on_first_pass, group_join=group_join,
            include_decls=include_decls, target_name=target_name, allowed_axioms=allowed_axioms,
            max_heartbeats=max_heartbeats, expected_fingerprint=expected_fingerprint, wall_timeout=wall_timeout,
        )

        async def _worker(batch: list[Snippet]) -> CheckResponse:
            async with sem:
                return await self.api_check(batch, timeout, debug, reuse, infotree, safe=True, **v2_kw)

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

    async def check(
        self,
        snips: str | list[str] | Snippet | list[Snippet],
        timeout: float = 60,
        debug: bool = False,
        reuse: bool = True,
        infotree: Infotree | str | None = None,
        batch_size: int = 8,
        max_workers: int = 5,
        show_progress: bool = True,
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
    ) -> CheckResponse:
        if isinstance(max_workers, bool) or max_workers <= 0:
            raise ValueError("max_workers must be >= 1")
        batches = self._prepare_batches(snips, batch_size)
        if not batches:
            return CheckResponse(results=[])
        sem = asyncio.Semaphore(max_workers)
        v2_kw = dict(
            options=options, import_policy=import_policy, bypass_cache=bypass_cache,
            group_id=group_id, stop_on_first_pass=stop_on_first_pass, group_join=group_join,
            include_decls=include_decls, target_name=target_name, allowed_axioms=allowed_axioms,
            max_heartbeats=max_heartbeats, expected_fingerprint=expected_fingerprint, wall_timeout=wall_timeout,
        )

        async def _worker(batch: list[Snippet]) -> CheckResponse:
            async with sem:
                return await self.api_check(batch, timeout, debug, reuse, infotree, safe=True, **v2_kw)

        tasks = [_worker(b) for b in batches]
        results = await (tqdm_asyncio.gather(*tasks) if show_progress else asyncio.gather(*tasks))
        return CheckResponse.merge(list(results))

    async def api_check(
        self,
        snippets: list[Snippet],
        timeout: float = 30,
        debug: bool = False,
        reuse: bool = True,
        infotree: Infotree | str | None = None,
        safe: bool = False,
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
    ) -> CheckResponse:
        try:
            url, payload = self._build_check_payload(
                snippets, timeout, debug, reuse, infotree,
                options=options, import_policy=import_policy, bypass_cache=bypass_cache,
                group_id=group_id, stop_on_first_pass=stop_on_first_pass, group_join=group_join,
                include_decls=include_decls, target_name=target_name, allowed_axioms=allowed_axioms,
                max_heartbeats=max_heartbeats, expected_fingerprint=expected_fingerprint, wall_timeout=wall_timeout,
            )
            req_to = self._derive_http_timeout(timeout, wall_timeout)
            parsed = self.handle(await self._query(url, payload, req_timeout=req_to), CheckResponse)
            return self._verify_bijection(snippets, parsed)
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            if safe:
                return self._fallback_error_response(snippets, exc)
            raise

    async def rl_register(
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
        headers: dict[str, str] | None = None,
    ) -> Any:
        url, payload = self._build_rl_register_payload(
            problem_id, challenge_code, spec=spec, targets=targets, target_name=target_name,
            target_kind=target_kind, allow_negation=allow_negation, locked_defs=locked_defs,
            allowed_axioms=allowed_axioms, base_imports=base_imports, options=options,
            allow_opaque=allow_opaque, allow_def_holes=allow_def_holes, overwrite=overwrite,
        )
        return await self._query(url, payload, method="POST", headers=headers)

    async def rl_check(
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
        headers: dict[str, str] | None = None,
    ) -> Any:
        url, payload = self._build_rl_check_payload(
            problem_id, candidates, expected_spec_digest=expected_spec_digest,
            timeout=timeout, tier2_timeout=tier2_timeout, max_heartbeats=max_heartbeats,
            tier2_max_heartbeats=tier2_max_heartbeats, tier2_max_rec_depth=tier2_max_rec_depth,
            include_messages=include_messages, bypass_cache=bypass_cache,
        )
        req_to = self._derive_http_timeout(timeout + tier2_timeout)
        return await self._query(url, payload, method="POST", req_timeout=req_to, headers=headers)

    async def rl_delete(self, problem_id: str, *, headers: dict[str, str] | None = None) -> Any:
        return await self._query(self._build_rl_delete_url(problem_id), method="DELETE", headers=headers)

    async def _query(
        self,
        url: str,
        payload: dict[str, Any] | None = None,
        method: str = "POST",
        *,
        req_timeout: float | None = None,
        headers: dict[str, str] | None = None,
    ) -> Any:
        m = method.upper()
        if m not in ("POST", "GET", "DELETE"):
            raise ValueError(f"Unsupported method: {method}")
        kw: dict[str, Any] = {}
        if req_timeout is not None:
            kw["timeout"] = httpx.Timeout(req_timeout, read=req_timeout)
        if headers:
            kw["headers"] = headers

        last_exc: Exception | None = None
        for attempt in range(self.n_retries):
            try:
                if m == "POST":
                    resp = await self.session.post(url, json=payload, **kw)
                elif m == "GET":
                    resp = await self.session.get(url, params=payload, **kw)
                else:
                    resp = await self.session.delete(url, **kw)
                resp.raise_for_status()
                return resp.json()
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                if not _is_retryable_exc(exc):
                    raise
                last_exc = exc
                if attempt + 1 >= self.n_retries:
                    break
                delay = _compute_retry_delay(exc, attempt)
                logger.warning("Request to %s failed (%s); retrying in %.2fs (%d/%d)", url, exc, delay, attempt + 1, self.n_retries)
                await asyncio.sleep(delay)
        raise RuntimeError(f"Request failed after {self.n_retries} retries") from last_exc

    async def health(self) -> Any:
        return await self._query(self.build_url("/health"), method="GET")

    async def test(self) -> None:
        self._assert_nat_check(await self.check("#check Nat", show_progress=False))

    async def run_benchmark(
        self,
        dataset_name: str = "Goedel-LM/Lean-workbook-proofs",
        split: str = "train",
        n: int = 100,
        batch_size: int = 8,
        max_workers: int = 5,
        timeout: int = 60,
        reuse: bool = True,
        show_progress: bool = True,
    ) -> None:
        snips, eff_bs = self._load_benchmark_snippets(dataset_name, split, n, batch_size)
        if snips:
            t0 = time.time()
            res = await self.check(snips=snips, timeout=timeout, reuse=reuse, batch_size=eff_bs, max_workers=max_workers, show_progress=show_progress)
            res.analyze(time.time() - t0)

    async def close(self) -> None:
        await self.session.aclose()
