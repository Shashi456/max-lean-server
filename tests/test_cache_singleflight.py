"""Unit tests for `server/cache_singleflight.py`."""

from __future__ import annotations

import asyncio
import time
import unittest

import _shims
_shims.bootstrap_paths_and_shims()
from server.cache_singleflight import RawVerifyOutcome, VerificationCacheSingleflight, make_cache_key


class TestCacheSingleflight(unittest.IsolatedAsyncioTestCase):
    async def test_hit_isolation_and_volatile_stripping(self) -> None:
        cache, calls = VerificationCacheSingleflight(max_entries=128), 0

        async def compute() -> RawVerifyOutcome:
            nonlocal calls
            calls += 1
            return RawVerifyOutcome(
                payload={
                    "id": "transient_req_id", "time": 0.123, "env": 0,
                    "sorries": [{"pos": {"line": 1, "column": 25}, "endPos": {"line": 1, "column": 30}}],
                    "messages": [{"severity": "warning", "pos": {"line": 1, "column": 8}, "data": "declaration uses 'sorry'"}],
                },
                is_cacheable=True,
            )

        key = make_cache_key("fp1", "import Mathlib", "\ntheorem t : True := by sorry")
        res1, st1 = await cache.execute(key=key, header_line_count=1, timeout=5.0, bypass_cache=False, compute_fn=compute)
        res2, st2 = await cache.execute(key=key, header_line_count=5, timeout=5.0, bypass_cache=False, compute_fn=compute)
        self.assertEqual((st1, st2, calls), ("MISS", "HIT", 1))
        self.assertEqual((res1["sorries"][0]["pos"]["line"], res2["sorries"][0]["pos"]["line"]), (2, 6))
        self.assertNotIn("id", res2)
        self.assertNotIn("time", res2)

    async def test_infotree_rejects_nonzero_post_shift(self) -> None:
        cache = VerificationCacheSingleflight(max_entries=128)
        compute = lambda: asyncio.sleep(0, result=RawVerifyOutcome(payload={"env": 0, "infotree": [{"node": "tactic"}]}, is_cacheable=True))
        key = make_cache_key("fp1", "import Mathlib", "\ntheorem t : True := trivial", "original")
        res, st = await cache.execute(key=key, header_line_count=0, timeout=1.0, bypass_cache=False, compute_fn=compute)
        self.assertEqual((st, len(res["infotree"])), ("MISS", 1))
        with self.assertRaises(ValueError):
            await cache.execute(key=key, header_line_count=2, timeout=1.0, bypass_cache=False, compute_fn=compute)

    async def test_byte_cap_and_oversized_entry_guard(self) -> None:
        cache = VerificationCacheSingleflight(max_entries=100, max_bytes=400, max_entry_bytes=250)
        await cache.execute(
            key=make_cache_key("fp1", "import Mathlib", "huge"), timeout=1.0, bypass_cache=False,
            compute_fn=lambda: asyncio.sleep(0, result=RawVerifyOutcome(payload={"env": 0, "blob": "x" * 300}, is_cacheable=True)),
        )
        self.assertEqual((cache.stats.oversized_skipped, cache.get_stats()["entries"]), (1, 0))
        for i in range(4):
            await cache.execute(
                key=make_cache_key("fp1", "import Mathlib", f"med_{i}"), timeout=1.0, bypass_cache=False,
                compute_fn=lambda idx=i: asyncio.sleep(0, result=RawVerifyOutcome(payload={"env": 0, "msg": f"{idx}_" + "y" * 90}, is_cacheable=True)),
            )
        self.assertLessEqual(cache.current_bytes, 400)
        self.assertGreaterEqual(cache.stats.evictions, 1)

    async def test_clear_generation_prevents_stale_flight_repopulation(self) -> None:
        cache, started, proceed = VerificationCacheSingleflight(max_entries=128), asyncio.Event(), asyncio.Event()

        async def slow_compute() -> RawVerifyOutcome:
            started.set()
            await proceed.wait()
            return RawVerifyOutcome(payload={"env": 0, "messages": []}, is_cacheable=True)

        key = make_cache_key("fp1", "import Mathlib", "theorem gen_test : True := trivial")
        task = asyncio.create_task(cache.execute(key=key, timeout=2.0, bypass_cache=False, compute_fn=slow_compute))
        await started.wait()
        cache.clear()
        proceed.set()
        res, st = await task
        self.assertEqual((cache.generation, st, res["env"], cache.get_stats()["entries"], cache.stats.stale_gen_skipped), (1, "MISS", 0, 0, 1))

    async def test_pre_coalesce_eligibility_gate_and_hard_server_ceiling(self) -> None:
        cache, calls = VerificationCacheSingleflight(max_entries=128, server_max_timeout=0.04), 0

        async def compute() -> RawVerifyOutcome:
            nonlocal calls
            calls += 1
            await asyncio.sleep(0.01)
            return RawVerifyOutcome(payload={"env": 0}, is_cacheable=True)

        key = make_cache_key("fp1", "import Init", '#eval IO.println "impure"')
        r1, r2 = await asyncio.gather(
            cache.execute(key=key, timeout=1.0, bypass_cache=False, eligible=False, compute_fn=compute),
            cache.execute(key=key, timeout=1.0, bypass_cache=False, eligible=False, compute_fn=compute),
        )
        self.assertEqual((calls, r1[1], r2[1], cache.stats.ineligible, cache.get_stats()["entries"]), (2, "BYPASS", "BYPASS", 2, 0))

        async def hang() -> RawVerifyOutcome:
            await asyncio.sleep(5.0)
            return RawVerifyOutcome(payload={"env": 0}, is_cacheable=True)

        with self.assertRaises(asyncio.TimeoutError):
            await cache.execute(key=make_cache_key("fp1", "import Init", "hang"), timeout=None, bypass_cache=False, compute_fn=hang)

    async def test_iso8_impatient_leader_first_does_not_abort_patient_waiter(self) -> None:
        cache, calls, cancelled = VerificationCacheSingleflight(max_entries=128), 0, False

        async def slow_valid() -> RawVerifyOutcome:
            nonlocal calls, cancelled
            calls += 1
            try:
                await asyncio.sleep(0.08)
                return RawVerifyOutcome(payload={"env": 0, "messages": []}, is_cacheable=True)
            except asyncio.CancelledError:
                cancelled = True
                raise

        key = make_cache_key("v4.34.0-rc1", "import Init", "\ntheorem iso8_canary : 3 + 3 = 6 := rfl")
        t_lead = asyncio.create_task(cache.execute(key=key, timeout=0.02, bypass_cache=False, compute_fn=slow_valid))
        await asyncio.sleep(0.005)
        t_wait = asyncio.create_task(cache.execute(key=key, timeout=1.0, bypass_cache=False, compute_fn=slow_valid))
        await asyncio.sleep(0.002)
        with self.assertRaises(asyncio.TimeoutError):
            await t_lead
        self.assertFalse(cancelled)
        res_b, st_b = await t_wait
        res_c, st_c = await cache.execute(key=key, timeout=1.0, bypass_cache=False, compute_fn=slow_valid)
        self.assertEqual((st_b, res_b["env"], st_c, res_c["env"], calls), ("COALESCE", 0, "HIT", 0, 1))

    async def test_refcount_zero_cancels_infinite_loop_at_max_waiter_deadline(self) -> None:
        cache, cancel_ev, t0, elapsed = VerificationCacheSingleflight(max_entries=128), asyncio.Event(), time.perf_counter(), 0.0

        async def inf_loop() -> RawVerifyOutcome:
            nonlocal elapsed
            try:
                await asyncio.sleep(30.0)
                return RawVerifyOutcome(payload={"env": 0}, is_cacheable=True)
            except asyncio.CancelledError:
                elapsed = time.perf_counter() - t0
                cancel_ev.set()
                raise

        key = make_cache_key("v4.34.0-rc1", "import Mathlib", "run_elab while true do pure ()")
        t1 = asyncio.create_task(cache.execute(key=key, timeout=0.02, bypass_cache=False, compute_fn=inf_loop))
        await asyncio.sleep(0.005)
        t2 = asyncio.create_task(cache.execute(key=key, timeout=0.07, bypass_cache=False, compute_fn=inf_loop))
        with self.assertRaises(asyncio.TimeoutError):
            await t1
        self.assertFalse(cancel_ev.is_set())
        with self.assertRaises(asyncio.TimeoutError):
            await t2
        await asyncio.wait_for(cancel_ev.wait(), timeout=0.2)
        self.assertTrue(0.065 <= elapsed < 0.20)
        self.assertEqual((cache.stats.singleflight_cancelled, cache.get_stats()["inflight_keys"], cache.get_stats()["entries"]), (1, 0, 0))

    async def test_independent_cache_and_singleflight_toggles(self) -> None:
        key = make_cache_key("v4.34.0-rc1", "import Mathlib", "\ntheorem tog : 1 = 1 := rfl")
        for cache_on, sf_on, exp_pair, exp_calls_pair, exp_third, exp_calls_third in (
            (False, True, {"MISS", "COALESCE"}, 1, "MISS", 2),
            (True, False, {"MISS"}, 2, "HIT", 2),
        ):
            inst, calls = VerificationCacheSingleflight(cache_enabled=cache_on, singleflight_enabled=sf_on), 0

            async def run() -> RawVerifyOutcome:
                nonlocal calls
                calls += 1
                await asyncio.sleep(0.03)
                return RawVerifyOutcome(payload={"env": 0, "messages": []}, is_cacheable=True)

            (_, s1), (_, s2) = await asyncio.gather(
                inst.execute(key=key, timeout=1.0, bypass_cache=False, compute_fn=run),
                inst.execute(key=key, timeout=1.0, bypass_cache=False, compute_fn=run),
            )
            self.assertEqual({s1, s2}, exp_pair)
            self.assertEqual(calls, exp_calls_pair)
            _, s3 = await inst.execute(key=key, timeout=1.0, bypass_cache=False, compute_fn=run)
            self.assertEqual((s3, calls), (exp_third, exp_calls_third))
            if not cache_on:
                self.assertEqual(inst.current_bytes, 0)


if __name__ == "__main__":
    unittest.main()
