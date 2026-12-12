"""Synchronous HTTP client for Kimina / Max Lean Server."""

from __future__ import annotations

from collections import deque
from concurrent.futures import Future, ThreadPoolExecutor, as_completed
import time
from typing import Any, Iterable, Iterator

import httpx
from tqdm import tqdm

from .base import BaseKimina
from .models import CheckResponse, Infotree, Snippet


class KiminaClient(BaseKimina):
    def __init__(self, api_url: str | None = None, api_key: str | None = None, headers: dict[str, str] | None = None, http_timeout: float | None = 600, n_retries: int = 3) -> None:
        super().__init__(api_url, api_key, headers, http_timeout, n_retries)
        self.session = httpx.Client(headers=self.headers, timeout=httpx.Timeout(self.http_timeout, read=self.http_timeout))

    def __enter__(self) -> "KiminaClient": return self
    def __exit__(self, *_: Any) -> None: self.close()

    def check_iter(self, snips: str | Snippet | Iterable[str | Snippet], timeout: float = 60, debug: bool = False, reuse: bool = True, infotree: Infotree | str | None = None, batch_size: int = 8, max_workers: int = 5, *, max_inflight_batches: int | None = None, **opts: Any) -> Iterator[CheckResponse]:
        cap = self._validate_max_workers(max_workers, max_inflight_batches)
        pending: deque[Future[CheckResponse]] = deque()
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            for batch in self._iter_batches(snips, batch_size):
                pending.append(pool.submit(self.api_check, batch, timeout, debug, reuse, infotree, True, **opts))
                if len(pending) >= cap:
                    yield pending.popleft().result()
            while pending:
                yield pending.popleft().result()

    def check(self, snips: str | list[str] | Snippet | list[Snippet], timeout: float = 60, debug: bool = False, reuse: bool = True, infotree: Infotree | str | None = None, batch_size: int = 8, max_workers: int = 5, show_progress: bool = True, **opts: Any) -> CheckResponse:
        self._validate_max_workers(max_workers)
        batches = list(self._iter_batches(snips, batch_size))
        if not batches:
            return CheckResponse(results=[])
        ordered: list[CheckResponse | None] = [None] * len(batches)
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            fut_to_idx = {pool.submit(self.api_check, b, timeout, debug, reuse, infotree, True, **opts): i for i, b in enumerate(batches)}
            it = tqdm(as_completed(fut_to_idx), total=len(fut_to_idx), desc="Batches") if show_progress else as_completed(fut_to_idx)
            for fut in it:
                ordered[fut_to_idx[fut]] = fut.result()
        return CheckResponse.merge([r for r in ordered if r is not None])

    def api_check(self, snippets: list[Snippet], timeout: float = 30, debug: bool = False, reuse: bool = True, infotree: Infotree | str | None = None, safe: bool = False, **opts: Any) -> CheckResponse:
        try:
            url, payload, req_to = self._build_check_payload(snippets, timeout, debug, reuse, infotree, **opts)
            return self._parse_check_response(snippets, self._query(url, payload, req_timeout=req_to))
        except Exception as exc:
            if safe:
                return self._fallback_error_response(snippets, exc)
            raise

    def rl_register(self, problem_id: str, challenge_code: str | None = None, *, headers: dict[str, str] | None = None, **opts: Any) -> Any:
        url, payload = self._build_rl_register_payload(problem_id, challenge_code, **opts)
        return self._query(url, payload, method="POST", headers=headers)

    def rl_check(self, problem_id: str, candidates: list[dict[str, Any] | Snippet], *, headers: dict[str, str] | None = None, **opts: Any) -> Any:
        url, payload, req_to = self._build_rl_check_payload(problem_id, candidates, **opts)
        return self._query(url, payload, method="POST", req_timeout=req_to, headers=headers)

    def rl_delete(self, problem_id: str, *, headers: dict[str, str] | None = None) -> Any:
        return self._query(self._build_rl_delete_url(problem_id), method="DELETE", headers=headers)

    def _query(self, url: str, payload: dict[str, Any] | None = None, method: str = "POST", *, req_timeout: float | None = None, headers: dict[str, str] | None = None) -> Any:
        m, kw = self._prepare_request(method, payload, req_timeout, headers)
        last_exc: Exception | None = None
        for attempt in range(self.n_retries):
            try:
                resp = self.session.request(m, url, **kw)
                resp.raise_for_status()
                return resp.json()
            except Exception as exc:
                last_exc = exc
                if (delay := self._next_retry_delay(url, exc, attempt)) is None:
                    break
                time.sleep(delay)
        raise RuntimeError(f"Request failed after {self.n_retries} retries") from last_exc

    def health(self) -> Any: return self._query(self.build_url("/health"), method="GET")
    def test(self) -> None: self._assert_nat_check(self.check("#check Nat", show_progress=False))
    def close(self) -> None: self.session.close()

    def run_benchmark(self, dataset_name: str = "Goedel-LM/Lean-workbook-proofs", split: str = "train", n: int = 100, batch_size: int = 8, max_workers: int = 5, timeout: int = 60, reuse: bool = True, show_progress: bool = True) -> None:
        snips, eff_bs = self._load_benchmark_snippets(dataset_name, split, n, batch_size)
        if snips:
            t0 = time.time()
            self.check(snips=snips, timeout=timeout, reuse=reuse, batch_size=eff_bs, max_workers=max_workers, show_progress=show_progress).analyze(time.time() - t0)
