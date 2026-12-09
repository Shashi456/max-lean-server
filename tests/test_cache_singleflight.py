"""Unit tests for `server/cache_singleflight.py`."""

from __future__ import annotations

import asyncio
import time
import unittest

import _shims
_shims.bootstrap_paths_and_shims()
from server.cache_singleflight import (
    RawVerifyOutcome,
    VerificationCacheSingleflight,
    make_cache_key,
)


class TestCacheSingleflight(unittest.IsolatedAsyncioTestCase):
    async def test_hit_isolation_and_volatile_stripping(self) -> None:
        cache = VerificationCacheSingleflight(max_entries=128)
        calls = 0

        async def compute() -> RawVerifyOutcome:
            nonlocal calls
            calls += 1
            return RawVerifyOutcome(
                payload={
                    "id": "transient_req_id",
                    "time": 0.123,
                    "env": 0,
                    "sorries": [
                        {"pos": {"line": 1, "column": 25}, "endPos": {"line": 1, "column": 30}}
                    ],
                    "messages": [
                        {
                            "severity": "warning",
                            "pos": {"line": 1, "column": 8},
                            "data": "declaration uses 'sorry'",
                        }
                    ],
                },
                is_cacheable=True,
            )

        key = make_cache_key("fp1", "import Mathlib", "\ntheorem t : True := by sorry")

        res1, st1 = await cache.execute(
            key=key,
            header_line_count=1,
            timeout=5.0,
            bypass_cache=False,
            compute_fn=compute,
        )
        self.assertEqual(st1, "MISS")
        self.assertEqual(calls, 1)
        self.assertEqual(res1["sorries"][0]["pos"]["line"], 2)

        res2, st2 = await cache.execute(
            key=key,
            header_line_count=5,
            timeout=5.0,
            bypass_cache=False,
            compute_fn=compute,
        )
        self.assertEqual(st2, "HIT")
        self.assertEqual(calls, 1)
        self.assertEqual(res2["sorries"][0]["pos"]["line"], 6)
        # Volatile fields (`id`, `time`) were stripped from cached bytes!
        self.assertNotIn("id", res2)
        self.assertNotIn("time", res2)
        self.assertEqual(res1["sorries"][0]["pos"]["line"], 2)

    async def test_infotree_rejects_nonzero_post_shift(self) -> None:
        cache = VerificationCacheSingleflight(max_entries=128)

        async def compute() -> RawVerifyOutcome:
            return RawVerifyOutcome(
                payload={"env": 0, "infotree": [{"node": "tactic"}]},
                is_cacheable=True,
            )

        key = make_cache_key("fp1", "import Mathlib", "\ntheorem t : True := trivial", "original")
        # With line_aligned_body (`header_line_count=0`), infotree caches & returns cleanly
        res, st = await cache.execute(
            key=key, header_line_count=0, timeout=1.0, bypass_cache=False, compute_fn=compute
        )
        self.assertEqual(st, "MISS")
        self.assertEqual(len(res["infotree"]), 1)

        # Post-shifting (`header_line_count > 0`) when `infotree` is present is strictly forbidden
        with self.assertRaises(ValueError):
            await cache.execute(
                key=key, header_line_count=2, timeout=1.0, bypass_cache=False, compute_fn=compute
            )

    async def test_byte_cap_and_oversized_entry_guard(self) -> None:
        cache = VerificationCacheSingleflight(
            max_entries=100,
            max_bytes=400,
            max_entry_bytes=250,
        )

        async def huge_compute() -> RawVerifyOutcome:
            return RawVerifyOutcome(
                payload={"env": 0, "blob": "x" * 300}, is_cacheable=True
            )

        k_huge = make_cache_key("fp1", "import Mathlib", "huge")
        await cache.execute(key=k_huge, timeout=1.0, bypass_cache=False, compute_fn=huge_compute)
        self.assertEqual(cache.stats.oversized_skipped, 1)
        self.assertEqual(cache.get_stats()["entries"], 0)

        # Insert 4 medium entries (~120 bytes each) into 400-byte cache -> must evict oldest to stay <= 400B!
        for idx in range(4):
            k = make_cache_key("fp1", "import Mathlib", f"med_{idx}")

            async def med_compute(i: int = idx) -> RawVerifyOutcome:
                return RawVerifyOutcome(
                    payload={"env": 0, "msg": f"{i}_" + ("y" * 90)}, is_cacheable=True
                )

            await cache.execute(key=k, timeout=1.0, bypass_cache=False, compute_fn=med_compute)

        self.assertLessEqual(cache.current_bytes, 400)
        self.assertGreaterEqual(cache.stats.evictions, 1)

    async def test_clear_generation_prevents_stale_flight_repopulation(self) -> None:
        cache = VerificationCacheSingleflight(max_entries=128)
        started = asyncio.Event()
        proceed = asyncio.Event()

        async def slow_compute() -> RawVerifyOutcome:
            started.set()
            await proceed.wait()
            return RawVerifyOutcome(payload={"env": 0, "messages": []}, is_cacheable=True)

        key = make_cache_key("fp1", "import Mathlib", "theorem gen_test : True := trivial")
        task = asyncio.create_task(
            cache.execute(key=key, timeout=2.0, bypass_cache=False, compute_fn=slow_compute)
        )
        await started.wait()
        # Clear cache mid-flight!
        cache.clear()
        self.assertEqual(cache.generation, 1)
        proceed.set()

        res, st = await task
        self.assertEqual(st, "MISS")
        self.assertEqual(res["env"], 0)
        # Pre-clear flight MUST NOT have repopulated the cleared LRU!
        self.assertEqual(cache.get_stats()["entries"], 0)
        self.assertEqual(cache.stats.stale_gen_skipped, 1)

    async def test_pre_coalesce_eligibility_gate_and_hard_server_ceiling(self) -> None:
        cache = VerificationCacheSingleflight(max_entries=128, server_max_timeout=0.04)
        calls = 0

        async def compute() -> RawVerifyOutcome:
            nonlocal calls
            calls += 1
            await asyncio.sleep(0.01)
            return RawVerifyOutcome(payload={"env": 0}, is_cacheable=True)

        key = make_cache_key("fp1", "import Init", "#eval IO.println \"impure\"")
        # Two concurrent `eligible=False` calls MUST NOT coalesce or store!
        r1, r2 = await asyncio.gather(
            cache.execute(
                key=key, timeout=1.0, bypass_cache=False, eligible=False, compute_fn=compute
            ),
            cache.execute(
                key=key, timeout=1.0, bypass_cache=False, eligible=False, compute_fn=compute
            ),
        )
        self.assertEqual(calls, 2)
        self.assertEqual(r1[1], "BYPASS")
        self.assertEqual(r2[1], "BYPASS")
        self.assertEqual(cache.stats.ineligible, 2)
        self.assertEqual(cache.get_stats()["entries"], 0)

        # Even if caller passes timeout=None, server_max_timeout=0.04s aborts runaway task!
        async def hang() -> RawVerifyOutcome:
            await asyncio.sleep(5.0)
            return RawVerifyOutcome(payload={"env": 0}, is_cacheable=True)

        with self.assertRaises(asyncio.TimeoutError):
            await cache.execute(
                key=make_cache_key("fp1", "import Init", "hang"),
                timeout=None,
                bypass_cache=False,
                compute_fn=hang,
            )

    async def test_iso8_impatient_leader_first_does_not_abort_patient_waiter(self) -> None:
        cache = VerificationCacheSingleflight(max_entries=128)
        calls = 0
        cancelled = False

        async def slow_valid_compute() -> RawVerifyOutcome:
            nonlocal calls, cancelled
            calls += 1
            try:
                await asyncio.sleep(0.08)
                return RawVerifyOutcome(
                    payload={"env": 0, "messages": []}, is_cacheable=True
                )
            except asyncio.CancelledError:
                cancelled = True
                raise

        key = make_cache_key(
            "v4.34.0-rc1", "import Init", "\ntheorem iso8_canary : 3 + 3 = 6 := rfl"
        )

        t_impatient_leader = asyncio.create_task(
            cache.execute(
                key=key,
                timeout=0.02,
                bypass_cache=False,
                compute_fn=slow_valid_compute,
            )
        )
        await asyncio.sleep(0.005)
        t_patient_waiter = asyncio.create_task(
            cache.execute(
                key=key,
                timeout=1.0,
                bypass_cache=False,
                compute_fn=slow_valid_compute,
            )
        )
        await asyncio.sleep(0.002)

        with self.assertRaises(asyncio.TimeoutError):
            await t_impatient_leader

        self.assertFalse(cancelled)
        res_b, st_b = await t_patient_waiter
        self.assertEqual(st_b, "COALESCE")
        self.assertEqual(res_b["env"], 0)
        self.assertEqual(calls, 1)

        res_c, st_c = await cache.execute(
            key=key,
            timeout=1.0,
            bypass_cache=False,
            compute_fn=slow_valid_compute,
        )
        self.assertEqual(st_c, "HIT")
        self.assertEqual(res_c["env"], 0)
        self.assertEqual(calls, 1)

    async def test_refcount_zero_cancels_infinite_loop_at_max_waiter_deadline(self) -> None:
        cache = VerificationCacheSingleflight(max_entries=128)
        cancel_event = asyncio.Event()
        t_start = time.perf_counter()
        cancel_elapsed = 0.0

        async def infinite_loop_compute() -> RawVerifyOutcome:
            nonlocal cancel_elapsed
            try:
                await asyncio.sleep(30.0)
                return RawVerifyOutcome(payload={"env": 0}, is_cacheable=True)
            except asyncio.CancelledError:
                cancel_elapsed = time.perf_counter() - t_start
                cancel_event.set()
                raise

        key = make_cache_key("v4.34.0-rc1", "import Mathlib", "run_elab while true do pure ()")

        t_w1 = asyncio.create_task(
            cache.execute(
                key=key,
                timeout=0.02,
                bypass_cache=False,
                compute_fn=infinite_loop_compute,
            )
        )
        await asyncio.sleep(0.005)
        t_w2 = asyncio.create_task(
            cache.execute(
                key=key,
                timeout=0.07,
                bypass_cache=False,
                compute_fn=infinite_loop_compute,
            )
        )

        with self.assertRaises(asyncio.TimeoutError):
            await t_w1
        self.assertFalse(cancel_event.is_set())

        with self.assertRaises(asyncio.TimeoutError):
            await t_w2

        await asyncio.wait_for(cancel_event.wait(), timeout=0.2)
        self.assertGreaterEqual(cancel_elapsed, 0.065)
        self.assertLess(cancel_elapsed, 0.20)
        self.assertEqual(cache.stats.singleflight_cancelled, 1)
        self.assertEqual(cache.get_stats()["inflight_keys"], 0)
        self.assertEqual(cache.get_stats()["entries"], 0)

    async def test_independent_cache_and_singleflight_toggles(self) -> None:
        key = make_cache_key("v4.34.0-rc1", "import Mathlib", "\ntheorem tog : 1 = 1 := rfl")

        # 1. `cache_enabled=False, singleflight_enabled=True`:
        #    Concurrent flights coalesce (`1` call), but completed result is NOT stored (`MISS` on 3rd call)!
        sf_only = VerificationCacheSingleflight(
            cache_enabled=False, singleflight_enabled=True
        )
        sf_calls = 0

        async def sf_compute() -> RawVerifyOutcome:
            nonlocal sf_calls
            sf_calls += 1
            await asyncio.sleep(0.03)
            return RawVerifyOutcome(payload={"env": 0, "messages": []}, is_cacheable=True)

        (_, st1), (_, st2) = await asyncio.gather(
            sf_only.execute(key=key, timeout=1.0, bypass_cache=False, compute_fn=sf_compute),
            sf_only.execute(key=key, timeout=1.0, bypass_cache=False, compute_fn=sf_compute),
        )
        self.assertEqual({st1, st2}, {"MISS", "COALESCE"})
        self.assertEqual(sf_calls, 1)
        self.assertEqual(sf_only.current_bytes, 0)

        _, st3 = await sf_only.execute(
            key=key, timeout=1.0, bypass_cache=False, compute_fn=sf_compute
        )
        self.assertEqual(st3, "MISS")
        self.assertEqual(sf_calls, 2)
        self.assertEqual(sf_only.current_bytes, 0)

        # 2. `cache_enabled=True, singleflight_enabled=False`:
        #    Concurrent flights do NOT coalesce (`2` calls), then subsequent call hits L1 cache (`HIT`)!
        lru_only = VerificationCacheSingleflight(
            cache_enabled=True, singleflight_enabled=False
        )
        lru_calls = 0

        async def lru_compute() -> RawVerifyOutcome:
            nonlocal lru_calls
            lru_calls += 1
            await asyncio.sleep(0.03)
            return RawVerifyOutcome(payload={"env": 0, "messages": []}, is_cacheable=True)

        (_, l1), (_, l2) = await asyncio.gather(
            lru_only.execute(key=key, timeout=1.0, bypass_cache=False, compute_fn=lru_compute),
            lru_only.execute(key=key, timeout=1.0, bypass_cache=False, compute_fn=lru_compute),
        )
        self.assertEqual((l1, l2), ("MISS", "MISS"))
        self.assertEqual(lru_calls, 2)

        _, l3 = await lru_only.execute(
            key=key, timeout=1.0, bypass_cache=False, compute_fn=lru_compute
        )
        self.assertEqual(l3, "HIT")
        self.assertEqual(lru_calls, 2)


if __name__ == "__main__":
    unittest.main()
