"""Multi-tier Lean REPL worker pool manager with standby replenishment and aging cost scheduling."""

from __future__ import annotations

import asyncio
import bisect
from collections import OrderedDict, deque
from dataclasses import dataclass
from datetime import datetime
import gc
import heapq
import json
import os
from time import monotonic
from typing import Any, Callable
from uuid import UUID

from loguru import logger

from .errors import NoAvailableReplError, ReplError
from .header_parser import (
    parse_lakefile_lean_options,
    resolve_mathlib_closure_from_disk,
    validate_and_format_lean_options,
)
from .repl import DEFAULT_ANON_RSS_MAX_MB, Repl, close_verbose
from .settings import settings

_HIST_BOUNDS_SEC: tuple[float, ...] = (
    0.002,
    0.005,
    0.010,
    0.025,
    0.050,
    0.100,
    0.250,
    0.500,
    1.000,
    2.500,
    5.000,
    10.00,
    30.00,
    60.00,
    120.0,
    300.0,
)

CANONICAL_MATHLIB_HEADER = "import Mathlib"
EMPTY_INIT_CMD = "section\nend"
_ENV0_HYDRATION_PROBE = (
    "example (x y : ℝ) : (x + y)^2 = x^2 + 2*x*y + y^2 := by ring\n"
    "example (a b : ℝ) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by linarith\n"
    "example (n m : ℕ) (h : n < m) : n + 1 ≤ m := by omega\n"
    "example : (17 : ℚ) / 3 + 25 / 3 = 14 := by norm_num\n"
    "example (xs : List ℕ) : (xs ++ []).length = xs.length := by simp\n"
    "example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by aesop"
)
_MATHLIB_CLOSURE_PROBE = (
    "open Lean Elab Command in\n"
    "#eval show CommandElabM Unit from do\n"
    "  let mods := (← getEnv).header.moduleNames\n"
    '  IO.println ("KIMINA_CLOSURE:" ++ String.intercalate "," (mods.toList.map toString))'
)

_HEAVY_TOKENS = (
    "maxHeartbeats 0",
    "while true",
    "IO.sleep",
    "run_elab",
    "aesop",
    "nlinarith",
    "polyrith",
)


def estimate_snippet_cost(code: str, timeout: float) -> tuple[bool, float]:
    """Return `(is_fast_lane, priority_cost_offset_sec in [0.0, 2.0])`."""
    code_len = len(code)
    has_heavy = any(tok in code for tok in _HEAVY_TOKENS)
    if has_heavy or code_len > 2400:
        offset = 1.5 if has_heavy else 0.8
        if timeout > 30:
            offset = min(2.0, offset + 0.4)
        return False, offset

    offset = min(0.35, (code_len / 4000.0) + (0.05 if timeout > 60 else 0.0))
    return True, offset


def _is_prep_error(resp: Any) -> bool:
    if not isinstance(resp, dict):
        return True
    if "message" in resp:
        return True
    if not isinstance(resp.get("env"), int):
        return True
    messages = resp.get("messages")
    if isinstance(messages, list):
        for msg in messages:
            if isinstance(msg, dict) and msg.get("severity") == "error":
                return True
    return False


@dataclass(slots=True)
class PrepFailure:
    response: dict[str, Any] | None
    error: str | None
    elapsed: float
    repl_uuid: str
    diagnostics: dict[str, Any] | None = None


@dataclass(slots=True)
class ManagerMetrics:
    total_snippets: int = 0
    tier1_closure_hits_total: int = 0
    header_promotions_total: int = 0
    in_batch_dedup_hits: int = 0
    timeouts_total: int = 0
    cancelled_total: int = 0
    kills_total: int = 0
    warmup_failures_total: int = 0
    rss_recycles_total: int = 0
    max_uses_recycles_total: int = 0
    standby_swaps_total: int = 0
    fast_lane_bursts_total: int = 0
    zygote_spawns_total: int = 0
    zygote_fallbacks_total: int = 0
    direct_spawns_total: int = 0
    backpressure_rejects_total: int = 0
    protocol_violations_total: int = 0


class Manager:
    def __init__(
        self,
        *,
        max_repls: int = settings.max_repls,
        max_repl_uses: int = settings.max_repl_uses,
        max_repl_mem: int = settings.max_repl_mem,
        init_repls: dict[str, int] = settings.init_repls,
        max_wait: float | None = None,
        launch_spec: Any | None = None,
        zygote_spawner_override: Callable[..., Any] | None = None,
        mathlib_closure_override: set[str] | frozenset[str] | None = None,
    ) -> None:
        self.max_repls = max_repls
        self.max_repl_uses = max_repl_uses
        self.max_repl_mem = max_repl_mem
        self.init_repls = init_repls
        self.max_wait: float = float(
            max_wait
            if max_wait is not None
            else os.environ.get("LEAN_SERVER_MAX_WAIT", str(getattr(settings, "max_wait", 60)))
        )
        self.launch_spec = launch_spec
        self._zygote_spawner_override = zygote_spawner_override

        raw_profile = os.environ.get("LEAN_SERVER_PROFILE", "throughput").strip().lower()
        self.profile: str = (
            "repro" if raw_profile in ("repro", "reproducible", "physical") else "throughput"
        )
        self.singleflight_enabled: bool = os.environ.get(
            "LEAN_SERVER_SINGLEFLIGHT", "1"
        ).strip().lower() not in ("0", "false", "no", "off")

        topo = getattr(launch_spec, "topology", None) if launch_spec is not None else None
        if topo is not None:
            self.phys_cpus: tuple[int, ...] = tuple(topo.physical_worker_cpus)
            if self.profile == "repro":
                self.smt_cpus: tuple[int, ...] = ()
                self.cpu_pool_order: tuple[int, ...] = self.phys_cpus
            else:
                self.smt_cpus = tuple(topo.smt_worker_cpus)
                self.cpu_pool_order = tuple(topo.cpu_pool_order)
            self.orchestrator_cpu: int | None = int(topo.orchestrator_cpu)
        else:
            n_cpu = os.cpu_count() or 1
            self.phys_cpus = tuple(range(1, n_cpu)) if n_cpu > 1 else (0,)
            self.smt_cpus = ()
            self.cpu_pool_order = self.phys_cpus
            self.orchestrator_cpu = None

        n_phys = max(1, len(self.phys_cpus))
        n_hw = max(1, len(self.cpu_pool_order))

        if max_repls >= 32:
            if self.profile == "repro":
                default_t1 = min(max_repls, n_phys)
                default_standby = min(2, max(1, n_phys // 24))
            else:
                default_t1 = min(max_repls, min(n_hw, max(n_phys, int(round(n_phys * 1.87)))))
                default_standby = 4
            default_t2a = min(8, max(2, max_repls // 16))
            default_t2b = min(24, max(6, max_repls // 4))
            default_fast_reserve = min(4, max(2, default_t1 // 16))
            default_exec = max(n_hw, default_t1 + default_standby)
            default_import_conc = max(1, min(n_phys, 48))
        else:
            default_t1 = max(1, max_repls)
            default_t2a = max(1, min(4, max_repls))
            default_t2b = max(2, max_repls)
            default_standby = 1 if max_repls >= 2 else 0
            default_fast_reserve = 1 if default_t1 >= 4 else 0
            default_exec = max(2, max_repls + default_standby)
            default_import_conc = max(2, max_repls + default_standby)

        self.tier1_max = int(os.environ.get("LEAN_SERVER_TIER1_MAX", str(default_t1)))
        self.tier2a_max = int(os.environ.get("LEAN_SERVER_TIER2A_MAX", str(default_t2a)))
        self.tier2b_max = int(os.environ.get("LEAN_SERVER_TIER2B_MAX", str(default_t2b)))
        self.standby_target = int(
            os.environ.get("LEAN_SERVER_STANDBY_COUNT", str(default_standby))
        )
        self.fast_lane_reserve = int(
            os.environ.get("LEAN_SERVER_FAST_LANE_RESERVE", str(default_fast_reserve))
        )
        self.max_active_exec = int(os.environ.get("LEAN_SERVER_EXEC_SLOTS", str(default_exec)))
        self.import_concurrency = int(
            os.environ.get("LEAN_SERVER_IMPORT_CONCURRENCY", str(default_import_conc))
        )
        anon_rss_mb = int(
            os.environ.get("LEAN_SERVER_ANON_RSS_MAX_MB", str(DEFAULT_ANON_RSS_MAX_MB))
        )
        self.anon_rss_max_kb = anon_rss_mb * 1024
        self.max_queued_snippets = int(os.environ.get("LEAN_SERVER_MAX_QUEUE_DEPTH", "4096"))
        self.max_queued_bytes = int(
            os.environ.get("LEAN_SERVER_MAX_QUEUE_BYTES", str(64 * 1024 * 1024))
        )

        # Admission counters
        self._queued_snippets: int = 0
        self._queued_bytes: int = 0

        # Tier-1 (`import Mathlib`) Min-Rank Priority Pool + Aging Waiter Heap
        self._heap_seq = 0
        self._tier1_free_heap: list[tuple[int, int, Repl]] = []
        self._tier1_free_ranks: list[int] = list(range(self.tier1_max))
        heapq.heapify(self._tier1_free_ranks)
        self._tier1_busy: set[Repl] = set()
        # Aging min-heap: `(priority_score, seq, is_fast_lane, fut)`
        self._tier1_waiter_heap: list[tuple[float, int, bool, asyncio.Future[Repl]]] = []
        self._tier1_fast_waiters_count: int = 0
        self._tier1_warming_futs: deque[asyncio.Future[Repl]] = deque()
        self._tier1_bg_inflight: int = 0
        self._wave2_started: bool = False
        self._wave2_done_event: asyncio.Event | None = None

        self._standby_free: deque[Repl] = deque()
        self._standby_busy_burst: set[Repl] = set()
        self._standby_warming: int = 0

        # Tier-2a (`EMPTY_HEADER` / `Init`) Server-Initialized Pool
        self._tier2a_free: list[Repl] = []
        self._tier2a_busy: set[Repl] = set()
        self._tier2a_warming: int = 0
        self._tier2a_waiters: deque[asyncio.Future[Repl]] = deque()

        # Tier-2b (Exact Non-Mathlib Headers) Bounded LRU Pool + Per-Header Singleflight Init
        self._tier2b_free_by_hdr: dict[str, list[Repl]] = {}
        self._tier2b_idle_lru: OrderedDict[UUID, Repl] = OrderedDict()
        self._tier2b_busy: set[Repl] = set()
        self._tier2b_warming: int = 0
        self._tier2b_inflight_init: dict[str, asyncio.Future[PrepFailure | None]] = {}
        self._tier2b_waiters: deque[tuple[str, asyncio.Future[Repl | None]]] = deque()

        # Telemetry & housekeeping
        self.metrics = ManagerMetrics()
        self._latency_ring_ms: deque[float] = deque(maxlen=2048)
        self._hist_buckets: list[int] = [0] * (len(_HIST_BOUNDS_SEC) + 1)
        self._hist_sum_sec: float = 0.0
        self._hist_count: int = 0
        self._exec_sem: asyncio.Semaphore | None = None
        self._import_sem: asyncio.Semaphore | None = None
        self._oneshot_sem: asyncio.Semaphore | None = None
        self._bg_tasks: set[asyncio.Task[Any]] = set()
        self._shutting_down: bool = False
        self.prewarm_configured: bool = False

        # Header alias policy (`mathlib-first-closure` default; `off` disables)
        self.header_alias_mode: str = (
            os.environ.get("LEAN_SERVER_HEADER_ALIAS", "mathlib-first-closure").strip().lower()
        )
        self.header_alias_enabled: bool = self.header_alias_mode not in (
            "0",
            "off",
            "false",
            "exact",
        )

        # Default Lean options (`LEAN_SERVER_DEFAULT_OPTIONS="from-lakefile"` or JSON object)
        proj_path = (
            getattr(launch_spec, "project_dir", None)
            or getattr(settings, "project_dir", None)
        )
        raw_def_opts = os.environ.get("LEAN_SERVER_DEFAULT_OPTIONS", "").strip()
        resolved_opts: dict[str, Any] = {}
        if raw_def_opts.lower() == "from-lakefile" and proj_path:
            resolved_opts = parse_lakefile_lean_options(proj_path)
        elif raw_def_opts.startswith("{"):
            try:
                parsed_json_opts = json.loads(raw_def_opts)
                if isinstance(parsed_json_opts, dict):
                    validate_and_format_lean_options(parsed_json_opts)
                    resolved_opts = parsed_json_opts
            except Exception as exc:
                logger.warning("Ignoring invalid LEAN_SERVER_DEFAULT_OPTIONS: {}", exc)
        self.default_options: dict[str, Any] = resolved_opts

        seed_closure: set[str] = set()
        if mathlib_closure_override:
            seed_closure.update(mathlib_closure_override)
        extra_env_mods = os.environ.get("LEAN_SERVER_TIER1_CLOSURE_MODULES", "")
        if extra_env_mods.strip():
            seed_closure.update(m.strip() for m in extra_env_mods.split(",") if m.strip())

        if not seed_closure:
            spec_env = getattr(launch_spec, "env", None) or {}
            if proj_path:
                seed_closure.update(
                    resolve_mathlib_closure_from_disk(
                        proj_path,
                        lean_path=spec_env.get("LEAN_PATH"),
                        lean_sysroot=spec_env.get("LEAN_SYSROOT"),
                    )
                )
        self.mathlib_closure_modules: frozenset[str] = frozenset(seed_closure)
        self._mathlib_closure_probed_live: bool = bool(mathlib_closure_override)

        logger.info(
            "Pool Manager: profile={} (smt={}), tier1={} (standby={}, fast_reserve={}, closure_mods={}), "
            "tier2a={}, tier2b={}, max_wait={}s, anon_rss_cap={}MB, protocol={}",
            self.profile,
            bool(self.smt_cpus),
            self.tier1_max,
            self.standby_target,
            self.fast_lane_reserve,
            len(self.mathlib_closure_modules),
            self.tier2a_max,
            self.tier2b_max,
            self.max_wait,
            anon_rss_mb,
            getattr(launch_spec, "protocol", "pretty_double_newline"),
        )

    # ------------------------------------------------------------------
    # Admission Backpressure & Telemetry
    # ------------------------------------------------------------------

    def try_admit_batch(self, n_snippets: int, total_bytes: int) -> None:
        if (
            self._queued_snippets + n_snippets > self.max_queued_snippets
            or self._queued_bytes + total_bytes > self.max_queued_bytes
        ):
            self.metrics.backpressure_rejects_total += 1
            raise NoAvailableReplError("Server admission queue saturated; retry shortly")
        self._queued_snippets += n_snippets
        self._queued_bytes += total_bytes

    def release_admitted_batch(self, n_snippets: int, total_bytes: int) -> None:
        self._queued_snippets = max(0, self._queued_snippets - n_snippets)
        self._queued_bytes = max(0, self._queued_bytes - total_bytes)

    def record_snippet_latency(self, elapsed_sec: float) -> None:
        val = max(0.0, float(elapsed_sec))
        self.metrics.total_snippets += 1
        self._latency_ring_ms.append(val * 1000.0)
        b_idx = bisect.bisect_left(_HIST_BOUNDS_SEC, val)
        self._hist_buckets[b_idx] += 1
        self._hist_sum_sec += val
        self._hist_count += 1

    def _effective_queue_wait(self, timeout: float) -> float:
        """Honor `max(settings.max_wait, request.timeout)` so 120–240s pass@32/BoN bursts never 429 at 60s."""
        return max(self.max_wait, float(timeout))

    @property
    def pool_ready(self) -> bool:
        if self._shutting_down:
            return False
        return (
            len(self._tier1_free_heap) + len(self._tier1_busy) + len(self._standby_free)
        ) > 0 or (len(self._tier2a_free) + len(self._tier2a_busy)) > 0

    @property
    def wave2_settled(self) -> bool:
        return (
            self._tier1_bg_inflight == 0
            and self._standby_warming == 0
            and (self._wave2_done_event is None or self._wave2_done_event.is_set())
        )

    def warm_headers_list(self) -> list[str]:
        headers: list[str] = []
        if len(self._tier1_free_heap) + len(self._tier1_busy) + len(self._standby_free) > 0:
            headers.append(CANONICAL_MATHLIB_HEADER)
        if len(self._tier2a_free) + len(self._tier2a_busy) > 0:
            headers.append("")
        for h in sorted(self._tier2b_free_by_hdr.keys()):
            if self._tier2b_free_by_hdr[h]:
                headers.append(h)
        return headers

    def _ensure_primitives(self) -> None:
        if self._exec_sem is None:
            self._exec_sem = asyncio.Semaphore(self.max_active_exec)
            self._import_sem = asyncio.Semaphore(self.import_concurrency)
            self._oneshot_sem = asyncio.Semaphore(max(2, min(24, self.max_active_exec // 2)))
            self._wave2_done_event = asyncio.Event()
            self._wave2_done_event.set()

    def _spawn_bg(self, coro: Any) -> asyncio.Task[Any]:
        task = asyncio.create_task(coro)
        self._bg_tasks.add(task)
        task.add_done_callback(self._bg_tasks.discard)
        return task

    def _rank_to_cpu(self, rank: int) -> int | None:
        if self.launch_spec is None or not self.cpu_pool_order:
            return None
        if os.environ.get("LEAN_SERVER_PIN_WORKERS", "1") == "0":
            return None
        return self.cpu_pool_order[rank % len(self.cpu_pool_order)]

    def _active_zygote_socket(self) -> str | None:
        if self._zygote_spawner_override is not None:
            return os.environ.get("LEAN_SERVER_ZYGOTE_SOCKET", "/tmp/mock_zygote.sock")
        env_sock = os.environ.get("LEAN_SERVER_ZYGOTE_SOCKET")
        if env_sock and os.path.exists(env_sock):
            return env_sock
        caps = getattr(self.launch_spec, "capabilities", None) if self.launch_spec else None
        spec_sock = getattr(caps, "zygote_socket", None) if caps else None
        if spec_sock and os.path.exists(spec_sock):
            return str(spec_sock)
        return None

    def _tier2a_init_command(self) -> str:
        """Bake workspace `default_options` into `Tier-2a` `base_env_id` for 0-shift `EMPTY_HEADER` checks."""
        cmd_str, _ = validate_and_format_lean_options(self.default_options)
        return f"{cmd_str}\n{EMPTY_INIT_CMD}" if cmd_str else EMPTY_INIT_CMD

    async def initialize_repls(self) -> None:
        self._ensure_primitives()

        if self.init_repls:
            self.prewarm_configured = True
            tasks = []
            for hdr, count in self.init_repls.items():
                norm_hdr = hdr.strip()
                if norm_hdr == CANONICAL_MATHLIB_HEADER:
                    for _ in range(min(count, self.tier1_max)):
                        if self._tier1_free_ranks:
                            rank = heapq.heappop(self._tier1_free_ranks)
                            tasks.append(self._enqueue_bg_warm_tier1_rank(rank))
                elif norm_hdr == "":
                    for _ in range(min(count, self.tier2a_max)):
                        self._tier2a_warming += 1
                        tasks.append(self._bg_warm_tier2a())
            if tasks:
                await asyncio.gather(*tasks, return_exceptions=True)
            self._ensure_standby_replenished()
            return

        if self._active_zygote_socket() is not None:
            self.prewarm_configured = True
            while self._tier1_free_ranks:
                r = heapq.heappop(self._tier1_free_ranks)
                self._enqueue_bg_warm_tier1_rank(r, trigger_wave2=False)
            self._ensure_standby_replenished()
            for _ in range(min(2, self.tier2a_max)):
                self._tier2a_warming += 1
                self._spawn_bg(self._bg_warm_tier2a())
            return

        prewarm_enabled = os.environ.get(
            "LEAN_SERVER_PREWARM_WAVE1",
            "1" if self.max_repls >= 16 else "0",
        )
        if prewarm_enabled == "1":
            self.prewarm_configured = True
            if self._tier1_free_ranks:
                rank0 = heapq.heappop(self._tier1_free_ranks)
                self._enqueue_bg_warm_tier1_rank(rank0, trigger_wave2=True)
            for _ in range(min(2, self.tier2a_max)):
                if (
                    len(self._tier2a_free) + len(self._tier2a_busy) + self._tier2a_warming
                ) < self.tier2a_max:
                    self._tier2a_warming += 1
                    self._spawn_bg(self._bg_warm_tier2a())
        elif self.standby_target > 0:
            self._ensure_standby_replenished()

        # Optional custom project warm headers (e.g. `LEAN_SERVER_WARM_HEADERS="import Dataset.Algebra.Defs;..."`)
        extra_warm_hdrs = os.environ.get("LEAN_SERVER_WARM_HEADERS", "").strip()
        if extra_warm_hdrs:
            for raw_h in extra_warm_hdrs.split(";"):
                h = raw_h.strip()
                if h and h != CANONICAL_MATHLIB_HEADER:
                    self._spawn_bg(self._bg_warm_tier2b_header(h))

    async def _bg_warm_tier2b_header(self, canonical_header: str) -> None:
        if (
            len(self._tier2b_idle_lru) + len(self._tier2b_busy) + self._tier2b_warming
        ) >= self.tier2b_max:
            return
        self._tier2b_warming += 1
        try:
            repl, fail = await self._create_and_prep_worker(
                header=canonical_header,
                init_code=canonical_header,
                tier="fallback",
                timeout=120.0,
                debug=False,
            )
        except Exception as exc:
            logger.warning("Custom warm header '{}' failed: {}", canonical_header, exc)
            return
        finally:
            self._tier2b_warming = max(0, self._tier2b_warming - 1)
        if not self._shutting_down and repl is not None and fail is None:
            if not self._wake_next_tier2b_waiter(repl):
                self._park_tier2b_idle(repl)

    async def _maybe_probe_live_mathlib_closure(self, repl: Repl, timeout: float) -> None:
        """Query `(← getEnv).header.moduleNames` once (<15 ms) on the first warm `import Mathlib` worker."""
        if self._mathlib_closure_probed_live:
            return
        if os.environ.get("LEAN_SERVER_PROBE_CLOSURE", "1") == "0":
            return
        self._mathlib_closure_probed_live = True
        try:
            c_resp, _, _ = await repl.send_raw_dict(
                snippet_id=f"closure-{repl.uuid.hex[:8]}",
                code=_MATHLIB_CLOSURE_PROBE,
                timeout=min(15.0, max(2.0, timeout)),
                is_header=False,
                debug=False,
            )
            if isinstance(c_resp, dict):
                for msg in c_resp.get("messages") or []:
                    if not isinstance(msg, dict):
                        continue
                    data = str(msg.get("data") or "")
                    idx = data.find("KIMINA_CLOSURE:")
                    if idx != -1:
                        raw_list = data[idx + len("KIMINA_CLOSURE:") :].splitlines()[0]
                        mods = {m.strip() for m in raw_list.split(",") if m.strip()}
                        if mods:
                            mods.add("Mathlib")
                            self.mathlib_closure_modules = frozenset(
                                mods | set(self.mathlib_closure_modules)
                            )
                            logger.info(
                                "Resolved live Mathlib transitive closure: {} verified modules",
                                len(self.mathlib_closure_modules),
                            )
                            break
        except (TimeoutError, asyncio.TimeoutError, asyncio.CancelledError) as exc:
            await close_verbose(repl)
            raise ReplError(f"Live Mathlib closure probe interrupted/desynced: {exc}") from exc
        except Exception as exc:
            if not repl.is_running:
                await close_verbose(repl)
                raise ReplError(f"REPL died during closure probe: {exc}") from exc
            logger.debug("Live Mathlib closure probe skipped (using disk/seed set): {}", exc)
        finally:
            repl.user_queries = 0

    async def _create_and_prep_worker(
        self,
        *,
        header: str,
        init_code: str,
        tier: str,
        timeout: float,
        debug: bool = False,
        core_rank: int | None = None,
        cpu_core: int | None = None,
    ) -> tuple[Repl | None, PrepFailure | None]:
        self._ensure_primitives()
        assert self._import_sem is not None

        repl = await Repl.create(
            header=header,
            max_repl_uses=self.max_repl_uses,
            max_repl_mem=self.max_repl_mem,
            launch_spec=self.launch_spec,
            tier=tier,
            core_rank=core_rank,
            cpu_core=cpu_core,
            anon_rss_max_kb=self.anon_rss_max_kb,
        )

        if header == CANONICAL_MATHLIB_HEADER and tier in ("mathlib", "standby"):
            z_sock = self._active_zygote_socket()
            if z_sock is not None:
                try:
                    await repl.start_from_zygote(
                        z_sock, spawner_override=self._zygote_spawner_override
                    )
                    self.metrics.zygote_spawns_total += 1
                    await self._maybe_probe_live_mathlib_closure(repl, timeout)
                    return repl, None
                except asyncio.CancelledError:
                    await close_verbose(repl)
                    raise
                except Exception as exc:
                    await close_verbose(repl)
                    self.metrics.zygote_fallbacks_total += 1
                    logger.warning("Zygote spawn fallback to direct exec: {}", exc)
                    repl = await Repl.create(
                        header=header,
                        max_repl_uses=self.max_repl_uses,
                        max_repl_mem=self.max_repl_mem,
                        launch_spec=self.launch_spec,
                        tier=tier,
                        core_rank=core_rank,
                        cpu_core=cpu_core,
                        anon_rss_max_kb=self.anon_rss_max_kb,
                    )

        try:
            await repl.start()
            self.metrics.direct_spawns_total += 1
        except BaseException as exc:
            await close_verbose(repl)
            if isinstance(exc, asyncio.CancelledError):
                raise
            raise ReplError(f"Failed to start REPL: {exc}") from exc

        try:
            async with self._import_sem:
                resp, elapsed, diag = await repl.send_raw_dict(
                    snippet_id=f"prep-{repl.uuid.hex[:8]}",
                    code=init_code,
                    timeout=timeout,
                    is_header=True,
                    debug=debug,
                )
        except TimeoutError:
            uuid_str = str(repl.uuid)
            await close_verbose(repl)
            return None, PrepFailure(
                response=None,
                error=f"Lean REPL header command timed out in {timeout} seconds",
                elapsed=timeout,
                repl_uuid=uuid_str,
                diagnostics={"repl_uuid": uuid_str},
            )
        except BaseException as exc:
            await close_verbose(repl)
            if isinstance(exc, asyncio.CancelledError):
                raise
            raise ReplError(f"Failed to run header on REPL: {exc}") from exc

        if _is_prep_error(resp):
            uuid_str = str(repl.uuid)
            await close_verbose(repl)
            return None, PrepFailure(
                response=resp if isinstance(resp, dict) else {"message": str(resp)},
                error=None,
                elapsed=elapsed,
                repl_uuid=uuid_str,
                diagnostics=diag if debug else None,
            )

        if header == CANONICAL_MATHLIB_HEADER and tier in ("mathlib", "standby"):
            await self._maybe_probe_live_mathlib_closure(repl, timeout)

        if (
            header == CANONICAL_MATHLIB_HEADER
            and tier in ("mathlib", "standby")
            and repl.supports_ephemeral
            and os.environ.get("LEAN_SERVER_WARMUP_ENV0", "1") != "0"
            and os.environ.get("LEAN_SERVER_HYDRATE_MATHLIB", "1") != "0"
        ):
            try:
                warm_resp, _, _ = await repl.send_raw_dict(
                    snippet_id=f"hydrate-{repl.uuid.hex[:8]}",
                    code=_ENV0_HYDRATION_PROBE,
                    timeout=min(30.0, timeout),
                    is_header=False,
                    debug=False,
                )
                if _is_prep_error(warm_resp):
                    logger.warning("Tier-1 env0 hydration probe warning: {}", warm_resp)
            except (TimeoutError, asyncio.TimeoutError, asyncio.CancelledError) as exc:
                await close_verbose(repl)
                if isinstance(exc, asyncio.CancelledError):
                    raise
                raise ReplError(f"Tier-1 hydration timed out / pipe desynced: {exc}") from exc
            except Exception as exc:
                if not repl.is_running:
                    await close_verbose(repl)
                    raise ReplError(f"REPL died during hydration: {exc}") from exc
                logger.warning("Tier-1 env0 hydration probe skipped: {}", exc)
            finally:
                repl.user_queries = 0

        return repl, None

    # Standby Pool

    def _ensure_standby_replenished(self) -> None:
        if self._shutting_down or self.standby_target <= 0:
            return
        current = (
            len(self._standby_free)
            + len(self._standby_busy_burst)
            + self._standby_warming
        )
        deficit = self.standby_target - current
        for _ in range(max(0, deficit)):
            self._standby_warming += 1
            self._spawn_bg(self._bg_warm_standby())

    async def _bg_warm_standby(self) -> None:
        try:
            repl, fail = await self._create_and_prep_worker(
                header=CANONICAL_MATHLIB_HEADER,
                init_code=CANONICAL_MATHLIB_HEADER,
                tier="standby",
                timeout=120.0,
                debug=False,
            )
        except Exception as exc:
            logger.warning("Standby warmup failed: {}", exc)
            repl, fail = None, None
        finally:
            self._standby_warming = max(0, self._standby_warming - 1)

        if self._shutting_down or repl is None or fail is not None:
            if repl is not None:
                await close_verbose(repl)
            return

        if self._tier1_waiter_heap and self._tier1_free_ranks:
            rank = heapq.heappop(self._tier1_free_ranks)
            repl.tier = "mathlib"
            repl.rebind_cpu(rank, self._rank_to_cpu(rank))
            self.metrics.standby_swaps_total += 1
            self._hand_off_or_park_tier1(repl)
            self._ensure_standby_replenished()
            return

        self._standby_free.append(repl)

    def _try_swap_standby_into_rank(self, rank: int) -> bool:
        """Pop a live pre-warmed standby worker in O(1) (<0.05ms) and bind to `rank`."""
        while self._standby_free:
            standby = self._standby_free.popleft()
            if standby.is_running and not standby.exhausted:
                standby.tier = "mathlib"
                standby.rebind_cpu(rank, self._rank_to_cpu(rank))
                self.metrics.standby_swaps_total += 1
                self._hand_off_or_park_tier1(standby)
                self._ensure_standby_replenished()
                return True
            self._spawn_bg(close_verbose(standby))
        self._ensure_standby_replenished()
        return False

    # ------------------------------------------------------------------
    # Tier-1: Pinned `import Mathlib` Min-Rank Pool & Aging Priority Queue
    # ------------------------------------------------------------------

    def _enqueue_bg_warm_tier1_rank(
        self, rank: int, *, trigger_wave2: bool = False, is_wave2: bool = False
    ) -> asyncio.Future[Repl]:
        loop = asyncio.get_running_loop()
        ready_fut: asyncio.Future[Repl] = loop.create_future()
        setattr(ready_fut, "_is_wave2", is_wave2)
        self._tier1_warming_futs.append(ready_fut)
        self._tier1_bg_inflight += 1
        self._spawn_bg(
            self._bg_warm_tier1_rank(rank, ready_fut=ready_fut, trigger_wave2=trigger_wave2)
        )
        return ready_fut

    def _maybe_start_wave2(self) -> None:
        if self._wave2_started or self._shutting_down:
            return
        self._wave2_started = True
        wave2_target = int(os.environ.get("LEAN_SERVER_PREWARM_TARGET", str(self.tier1_max)))
        allocated = (
            len(self._tier1_free_heap) + len(self._tier1_busy) + self._tier1_bg_inflight
        )
        needed = max(0, min(wave2_target, self.tier1_max) - allocated)
        if needed > 0 and self._wave2_done_event is not None:
            self._wave2_done_event.clear()
        for _ in range(needed):
            if not self._tier1_free_ranks:
                break
            r = heapq.heappop(self._tier1_free_ranks)
            self._enqueue_bg_warm_tier1_rank(r, trigger_wave2=False, is_wave2=True)
        self._ensure_standby_replenished()

    async def _bg_warm_tier1_rank(
        self,
        rank: int,
        *,
        ready_fut: asyncio.Future[Repl] | None = None,
        trigger_wave2: bool = False,
    ) -> None:
        try:
            repl, fail = await self._create_and_prep_worker(
                header=CANONICAL_MATHLIB_HEADER,
                init_code=CANONICAL_MATHLIB_HEADER,
                tier="mathlib",
                timeout=120.0,
                debug=False,
                core_rank=rank,
                cpu_core=self._rank_to_cpu(rank),
            )
        except Exception as exc:
            self.metrics.warmup_failures_total += 1
            logger.warning("Background Tier-1 rank {} warmup failed: {}", rank, exc)
            repl, fail = None, None
        finally:
            self._tier1_bg_inflight = max(0, self._tier1_bg_inflight - 1)
            if self._tier1_bg_inflight == 0 and self._wave2_done_event is not None:
                self._wave2_done_event.set()
                try:
                    gc.set_threshold(50_000, 20, 100)
                except Exception:
                    pass
            if ready_fut is not None:
                try:
                    self._tier1_warming_futs.remove(ready_fut)
                except ValueError:
                    pass

        if self._shutting_down:
            if repl is not None:
                await close_verbose(repl)
            if ready_fut is not None and not ready_fut.done():
                ready_fut.cancel()
            return

        if repl is None or fail is not None:
            self.metrics.warmup_failures_total += 1
            heapq.heappush(self._tier1_free_ranks, rank)
            if ready_fut is not None and not ready_fut.done():
                ready_fut.set_exception(ReplError(f"Tier-1 rank {rank} warmup failed"))
            return

        if trigger_wave2:
            self._maybe_start_wave2()

        if ready_fut is not None and not ready_fut.done():
            if getattr(ready_fut, "_claimed", False):
                repl.busy_since = monotonic()
                self._tier1_busy.add(repl)
                ready_fut.set_result(repl)
                return
            ready_fut.cancel()

        self._hand_off_or_park_tier1(repl)

    def _hand_off_or_park_tier1(self, repl: Repl) -> None:
        while self._tier1_waiter_heap:
            _, _, was_fast, fut = heapq.heappop(self._tier1_waiter_heap)
            if was_fast:
                self._tier1_fast_waiters_count = max(0, self._tier1_fast_waiters_count - 1)
            if not fut.done():
                repl.busy_since = monotonic()
                self._tier1_busy.add(repl)
                fut.set_result(repl)
                return
        repl.busy_since = 0.0
        self._heap_seq += 1
        rank = repl.core_rank if repl.core_rank is not None else 0
        heapq.heappush(self._tier1_free_heap, (rank, self._heap_seq, repl))

    def _all_busy_stalled_over(self, threshold_sec: float = 0.12) -> bool:
        """Return True if every active Tier-1 worker has been continuously busy > `threshold_sec`."""
        if not self._tier1_busy:
            return False
        now = monotonic()
        return all((now - r.busy_since) >= threshold_sec for r in self._tier1_busy if r.busy_since > 0)

    async def acquire_mathlib_repl(
        self,
        timeout: float,
        debug: bool = False,
        *,
        is_fast_lane: bool = True,
        cost_offset_sec: float = 0.0,
    ) -> tuple[Repl | None, PrepFailure | None]:
        self._ensure_primitives()
        q_wait = self._effective_queue_wait(timeout)
        deadline = monotonic() + q_wait

        can_use_free_heap = not (self._tier1_warming_futs and len(self._tier1_busy) >= 1)
        if (
            can_use_free_heap
            and not is_fast_lane
            and self.fast_lane_reserve > 0
            and self._tier1_fast_waiters_count > 0
            and len(self._tier1_free_heap) <= self.fast_lane_reserve
            and not self._tier1_free_ranks
            and not self._tier1_warming_futs
        ):
            can_use_free_heap = False

        if can_use_free_heap:
            while self._tier1_free_heap:
                _, _, repl = heapq.heappop(self._tier1_free_heap)
                if repl.is_running and not repl.exhausted:
                    repl.busy_since = monotonic()
                    self._tier1_busy.add(repl)
                    return repl, None
                if repl.core_rank is not None:
                    r_dead = repl.core_rank
                    repl.core_rank = None
                    if not self._try_swap_standby_into_rank(r_dead):
                        heapq.heappush(self._tier1_free_ranks, r_dead)
                self._spawn_bg(close_verbose(repl))

        # 2. Claim dedicated in-flight background warming rank 1-to-1 if available
        while self._tier1_warming_futs:
            w_fut = self._tier1_warming_futs.popleft()
            if not w_fut.done():
                setattr(w_fut, "_claimed", True)
                rem = max(0.01, deadline - monotonic())
                try:
                    repl = await asyncio.wait_for(asyncio.shield(w_fut), timeout=rem)
                    return repl, None
                except asyncio.TimeoutError:
                    setattr(w_fut, "_claimed", False)
                    if w_fut.done() and not w_fut.cancelled() and w_fut.exception() is None:
                        claimed = w_fut.result()
                        self._tier1_busy.discard(claimed)
                        self._hand_off_or_park_tier1(claimed)
                    raise NoAvailableReplError(
                        f"Timed out after {timeout}s waiting for warming Mathlib REPL"
                    ) from None
                except asyncio.CancelledError:
                    setattr(w_fut, "_claimed", False)
                    if w_fut.done() and not w_fut.cancelled() and w_fut.exception() is None:
                        claimed = w_fut.result()
                        self._tier1_busy.discard(claimed)
                        self._hand_off_or_park_tier1(claimed)
                    raise

        if can_use_free_heap:
            while self._tier1_free_heap:
                _, _, repl = heapq.heappop(self._tier1_free_heap)
                if repl.is_running and not repl.exhausted:
                    repl.busy_since = monotonic()
                    self._tier1_busy.add(repl)
                    return repl, None
                if repl.core_rank is not None:
                    heapq.heappush(self._tier1_free_ranks, repl.core_rank)
                self._spawn_bg(close_verbose(repl))

        if self._tier1_free_ranks:
            rank = heapq.heappop(self._tier1_free_ranks)
            while self._standby_free:
                sb = self._standby_free.popleft()
                if sb.is_running and not sb.exhausted:
                    sb.tier = "mathlib"
                    sb.rebind_cpu(rank, self._rank_to_cpu(rank))
                    sb.busy_since = monotonic()
                    self._tier1_busy.add(sb)
                    self.metrics.standby_swaps_total += 1
                    self._ensure_standby_replenished()
                    return sb, None
                self._spawn_bg(close_verbose(sb))

            rem = max(0.05, deadline - monotonic())
            try:
                repl, fail = await self._create_and_prep_worker(
                    header=CANONICAL_MATHLIB_HEADER,
                    init_code=CANONICAL_MATHLIB_HEADER,
                    tier="mathlib",
                    timeout=rem,
                    debug=debug,
                    core_rank=rank,
                    cpu_core=self._rank_to_cpu(rank),
                )
            except BaseException:
                heapq.heappush(self._tier1_free_ranks, rank)
                raise

            if repl is None or fail is not None:
                heapq.heappush(self._tier1_free_ranks, rank)
                return None, fail

            repl.busy_since = monotonic()
            self._tier1_busy.add(repl)
            self._ensure_standby_replenished()
            return repl, None

        # Lease an idle standby worker when all primary Tier-1 slots have been busy > 120 ms.
        if is_fast_lane and self._standby_free and self._all_busy_stalled_over(0.12):
            while self._standby_free:
                sb = self._standby_free.popleft()
                if sb.is_running and not sb.exhausted:
                    sb.tier = "burst_mathlib"
                    sb.busy_since = monotonic()
                    self._standby_busy_burst.add(sb)
                    self.metrics.fast_lane_bursts_total += 1
                    self._ensure_standby_replenished()
                    return sb, None
                self._spawn_bg(close_verbose(sb))

        # 5. Queue in Aging Cost-Priority Min-Heap (`score = now + cost_offset_sec`)
        now = monotonic()
        rem = deadline - now
        if rem <= 0:
            raise NoAvailableReplError(f"Timed out after {timeout}s")

        fut = asyncio.get_running_loop().create_future()
        self._heap_seq += 1
        score = now + cost_offset_sec
        if is_fast_lane:
            self._tier1_fast_waiters_count += 1
        heapq.heappush(self._tier1_waiter_heap, (score, self._heap_seq, is_fast_lane, fut))
        try:
            repl = await asyncio.wait_for(fut, timeout=rem)
            return repl, None
        except asyncio.TimeoutError:
            if fut.done() and not fut.cancelled():
                claimed = fut.result()
                self._tier1_busy.discard(claimed)
                self._hand_off_or_park_tier1(claimed)
            raise NoAvailableReplError(
                f"Timed out after {q_wait}s while waiting for a Mathlib REPL"
            ) from None
        except asyncio.CancelledError:
            if fut.done() and not fut.cancelled():
                claimed = fut.result()
                self._tier1_busy.discard(claimed)
                self._hand_off_or_park_tier1(claimed)
            raise

    # ------------------------------------------------------------------
    # Tier-2a: Server-Owned Empty-Header (`Init`) Pool
    # ------------------------------------------------------------------

    async def _bg_warm_tier2a(self) -> None:
        try:
            repl, fail = await self._create_and_prep_worker(
                header="",
                init_code=self._tier2a_init_command(),
                tier="init",
                timeout=30.0,
                debug=False,
            )
        except Exception:
            repl, fail = None, None
        finally:
            self._tier2a_warming = max(0, self._tier2a_warming - 1)

        if self._shutting_down:
            if repl is not None:
                await close_verbose(repl)
            return
        if repl is not None and fail is None:
            self._hand_off_or_park_tier2a(repl)

    def _hand_off_or_park_tier2a(self, repl: Repl) -> None:
        while self._tier2a_waiters:
            fut = self._tier2a_waiters.popleft()
            if not fut.done():
                self._tier2a_busy.add(repl)
                fut.set_result(repl)
                return
        self._tier2a_free.append(repl)

    async def acquire_init_repl(
        self, timeout: float, debug: bool = False
    ) -> tuple[Repl | None, PrepFailure | None]:
        self._ensure_primitives()
        q_wait = self._effective_queue_wait(timeout)
        deadline = monotonic() + q_wait

        while self._tier2a_free:
            repl = self._tier2a_free.pop()
            if repl.is_running and not repl.exhausted:
                self._tier2a_busy.add(repl)
                return repl, None
            self._spawn_bg(close_verbose(repl))

        if len(self._tier2a_waiters) < self._tier2a_warming:
            fut: asyncio.Future[Repl] = asyncio.get_running_loop().create_future()
            self._tier2a_waiters.append(fut)
            rem = max(0.01, deadline - monotonic())
            try:
                return await asyncio.wait_for(fut, timeout=rem), None
            except asyncio.TimeoutError:
                if fut.done() and not fut.cancelled():
                    claimed = fut.result()
                    self._tier2a_busy.discard(claimed)
                    self._hand_off_or_park_tier2a(claimed)
                raise NoAvailableReplError(f"Timed out after {timeout}s") from None
            except asyncio.CancelledError:
                if fut.done() and not fut.cancelled():
                    claimed = fut.result()
                    self._tier2a_busy.discard(claimed)
                    self._hand_off_or_park_tier2a(claimed)
                raise

        total_2a = len(self._tier2a_free) + len(self._tier2a_busy) + self._tier2a_warming
        if total_2a < self.tier2a_max:
            self._tier2a_warming += 1
            rem = max(0.05, deadline - monotonic())
            try:
                repl, fail = await self._create_and_prep_worker(
                    header="",
                    init_code=self._tier2a_init_command(),
                    tier="init",
                    timeout=rem,
                    debug=debug,
                )
            finally:
                self._tier2a_warming = max(0, self._tier2a_warming - 1)

            if repl is None or fail is not None:
                return None, fail
            self._tier2a_busy.add(repl)
            return repl, None

        rem = deadline - monotonic()
        if rem <= 0:
            raise NoAvailableReplError(f"Timed out after {timeout}s")
        fut = asyncio.get_running_loop().create_future()
        self._tier2a_waiters.append(fut)
        try:
            return await asyncio.wait_for(fut, timeout=rem), None
        except asyncio.TimeoutError:
            if fut.done() and not fut.cancelled():
                claimed = fut.result()
                self._tier2a_busy.discard(claimed)
                self._hand_off_or_park_tier2a(claimed)
            raise NoAvailableReplError(f"Timed out after {timeout}s waiting for Init REPL") from None
        except asyncio.CancelledError:
            if fut.done() and not fut.cancelled():
                claimed = fut.result()
                self._tier2a_busy.discard(claimed)
                self._hand_off_or_park_tier2a(claimed)
            raise

    # ------------------------------------------------------------------
    # Tier-2b: Exact-Header Fallback Pool with Per-Header Singleflight Warmup
    # ------------------------------------------------------------------

    def _wake_next_tier2b_waiter(self, released_repl: Repl | None) -> bool:
        if not self._tier2b_waiters:
            return False

        if released_repl is not None:
            for idx, (wanted_hdr, fut) in enumerate(self._tier2b_waiters):
                if not fut.done() and wanted_hdr == released_repl.header:
                    del self._tier2b_waiters[idx]
                    self._tier2b_busy.add(released_repl)
                    fut.set_result(released_repl)
                    return True

        while self._tier2b_waiters:
            _, fut = self._tier2b_waiters.popleft()
            if not fut.done():
                if released_repl is not None:
                    self._park_tier2b_idle(released_repl)
                fut.set_result(None)
                return True
        return False

    def _park_tier2b_idle(self, repl: Repl) -> None:
        self._tier2b_free_by_hdr.setdefault(repl.header, []).append(repl)
        self._tier2b_idle_lru[repl.uuid] = repl
        self._tier2b_idle_lru.move_to_end(repl.uuid)

    def _pop_tier2b_idle_matching(self, header: str) -> Repl | None:
        bucket = self._tier2b_free_by_hdr.get(header)
        while bucket:
            repl = bucket.pop()
            self._tier2b_idle_lru.pop(repl.uuid, None)
            if not bucket:
                self._tier2b_free_by_hdr.pop(header, None)
            if repl.is_running and not repl.exhausted:
                return repl
            self._spawn_bg(close_verbose(repl))
        return None

    def _evict_oldest_tier2b_idle(self) -> Repl | None:
        while self._tier2b_idle_lru:
            _, oldest = self._tier2b_idle_lru.popitem(last=False)
            bucket = self._tier2b_free_by_hdr.get(oldest.header)
            if bucket and oldest in bucket:
                bucket.remove(oldest)
                if not bucket:
                    self._tier2b_free_by_hdr.pop(oldest.header, None)
            return oldest
        return None

    async def acquire_fallback_repl(
        self, canonical_header: str, timeout: float, debug: bool = False
    ) -> tuple[Repl | None, PrepFailure | None]:
        self._ensure_primitives()
        q_wait = self._effective_queue_wait(timeout)
        deadline = monotonic() + q_wait

        while True:
            # 1. Exact canonical header hit in Tier-2b idle pool
            hit = self._pop_tier2b_idle_matching(canonical_header)
            if hit is not None:
                self._tier2b_busy.add(hit)
                return hit, None

            # Coalesce concurrent cold imports for the same `canonical_header`.
            inflight_init = self._tier2b_inflight_init.get(canonical_header)
            if inflight_init is not None and not inflight_init.done():
                rem = max(0.01, deadline - monotonic())
                try:
                    init_fail = await asyncio.wait_for(
                        asyncio.shield(inflight_init), timeout=rem
                    )
                except asyncio.TimeoutError:
                    raise NoAvailableReplError(
                        f"Timed out after {timeout}s waiting for header init"
                    ) from None
                if init_fail is not None:
                    return None, init_fail
                hit_after = self._pop_tier2b_idle_matching(canonical_header)
                if hit_after is not None:
                    self._tier2b_busy.add(hit_after)
                    return hit_after, None

                rem_after = deadline - monotonic()
                if rem_after <= 0:
                    raise NoAvailableReplError(f"Timed out after {timeout}s")
                q_fut: asyncio.Future[Repl | None] = asyncio.get_running_loop().create_future()
                self._tier2b_waiters.append((canonical_header, q_fut))
                try:
                    handed_fast = await asyncio.wait_for(q_fut, timeout=min(0.04, rem_after))
                    if handed_fast is not None:
                        return handed_fast, None
                except asyncio.TimeoutError:
                    if q_fut.done() and not q_fut.cancelled():
                        c_fast = q_fut.result()
                        if c_fast is not None:
                            self._tier2b_busy.discard(c_fast)
                            if not self._wake_next_tier2b_waiter(c_fast):
                                self._park_tier2b_idle(c_fast)
                        else:
                            pass
                    else:
                        try:
                            self._tier2b_waiters.remove((canonical_header, q_fut))
                        except ValueError:
                            pass

            total_2b = len(self._tier2b_idle_lru) + len(self._tier2b_busy) + self._tier2b_warming
            if total_2b < self.tier2b_max:
                break

            evicted = self._evict_oldest_tier2b_idle()
            if evicted is not None:
                self._spawn_bg(close_verbose(evicted))
                break

            rem = deadline - monotonic()
            if rem <= 0:
                raise NoAvailableReplError(f"Timed out after {timeout}s")

            fut: asyncio.Future[Repl | None] = asyncio.get_running_loop().create_future()
            self._tier2b_waiters.append((canonical_header, fut))
            try:
                handed = await asyncio.wait_for(fut, timeout=rem)
            except asyncio.TimeoutError:
                if fut.done() and not fut.cancelled():
                    claimed2b = fut.result()
                    if claimed2b is not None:
                        self._tier2b_busy.discard(claimed2b)
                        if not self._wake_next_tier2b_waiter(claimed2b):
                            self._park_tier2b_idle(claimed2b)
                raise NoAvailableReplError(
                    f"Timed out after {timeout}s waiting for fallback REPL"
                ) from None
            except asyncio.CancelledError:
                if fut.done() and not fut.cancelled():
                    claimed2b = fut.result()
                    if claimed2b is not None:
                        self._tier2b_busy.discard(claimed2b)
                        if not self._wake_next_tier2b_waiter(claimed2b):
                            self._park_tier2b_idle(claimed2b)
                raise
            if handed is not None:
                return handed, None

        init_fut: asyncio.Future[PrepFailure | None] | None = None
        if canonical_header not in self._tier2b_inflight_init:
            init_fut = asyncio.get_running_loop().create_future()
            self._tier2b_inflight_init[canonical_header] = init_fut

        self._tier2b_warming += 1
        prep_budget = min(float(timeout), max(0.05, deadline - monotonic()))
        try:
            repl, fail = await self._create_and_prep_worker(
                header=canonical_header,
                init_code=canonical_header,
                tier="fallback",
                timeout=prep_budget,
                debug=debug,
            )
        except BaseException as exc:
            if init_fut is not None and not init_fut.done():
                if isinstance(exc, asyncio.CancelledError):
                    init_fut.cancel()
                else:
                    init_fut.set_exception(exc)
            self._wake_next_tier2b_waiter(None)
            raise
        finally:
            self._tier2b_warming = max(0, self._tier2b_warming - 1)
            if (
                init_fut is not None
                and self._tier2b_inflight_init.get(canonical_header) is init_fut
            ):
                del self._tier2b_inflight_init[canonical_header]

        if init_fut is not None and not init_fut.done():
            init_fut.set_result(fail)

        if repl is None or fail is not None:
            self._wake_next_tier2b_waiter(None)
            return None, fail

        self._tier2b_busy.add(repl)
        return repl, None

    # ------------------------------------------------------------------
    # Whole-File Fresh One-Shot Execution (`WHOLE_FILE_FRESH` & `reuse=False`)
    # ------------------------------------------------------------------

    async def run_whole_file_fresh(
        self,
        *,
        snippet_id: str,
        code: str,
        timeout: float,
        infotree: Any | None = None,
        debug: bool = False,
    ) -> tuple[Any, float, Any]:
        self._ensure_primitives()
        assert self._oneshot_sem is not None and self._exec_sem is not None
        q_wait = self._effective_queue_wait(timeout)
        q_deadline = monotonic() + q_wait

        try:
            await asyncio.wait_for(self._oneshot_sem.acquire(), timeout=max(0.01, q_deadline - monotonic()))
        except asyncio.TimeoutError:
            raise NoAvailableReplError(f"Timed out after {q_wait}s waiting for oneshot slot") from None

        try:
            try:
                await asyncio.wait_for(self._exec_sem.acquire(), timeout=max(0.01, q_deadline - monotonic()))
            except asyncio.TimeoutError:
                raise NoAvailableReplError(f"Timed out after {q_wait}s waiting for exec slot") from None

            try:
                repl = await Repl.create(
                    header="",
                    max_repl_uses=1,
                    max_repl_mem=self.max_repl_mem,
                    launch_spec=self.launch_spec,
                    tier="oneshot",
                    anon_rss_max_kb=self.anon_rss_max_kb,
                )
                try:
                    await repl.start()
                    self.metrics.direct_spawns_total += 1
                    return await repl.send_raw_dict(
                        snippet_id=snippet_id,
                        code=code,
                        timeout=float(timeout),
                        is_header=False,
                        infotree=infotree,
                        debug=debug,
                        force_no_env=True,
                    )
                finally:
                    await close_verbose(repl)
            finally:
                self._exec_sem.release()
        finally:
            self._oneshot_sem.release()

    # Release, Destroy & Cleanup

    async def release_repl(self, repl: Repl) -> None:
        if self._shutting_down or not repl.is_running or repl.exhausted:
            if repl.retire_requested:
                self.metrics.rss_recycles_total += 1
            elif repl.max_repl_uses >= 0 and repl.user_queries >= repl.max_repl_uses:
                self.metrics.max_uses_recycles_total += 1
            await self.destroy_repl(repl, reason="recycle")
            return

        repl.last_check_at = datetime.now()
        repl.busy_since = 0.0
        if repl.tier == "mathlib":
            if repl not in self._tier1_busy:
                return
            self._tier1_busy.remove(repl)
            self._hand_off_or_park_tier1(repl)
        elif repl.tier == "burst_mathlib":
            if repl not in self._standby_busy_burst:
                return
            self._standby_busy_burst.remove(repl)
            repl.tier = "standby"
            if len(self._standby_free) < self.standby_target:
                self._standby_free.append(repl)
            else:
                self._spawn_bg(close_verbose(repl))
        elif repl.tier == "init":
            if repl not in self._tier2a_busy:
                return
            self._tier2a_busy.remove(repl)
            self._hand_off_or_park_tier2a(repl)
        elif repl.tier == "fallback":
            if repl not in self._tier2b_busy:
                return
            self._tier2b_busy.remove(repl)
            if not self._wake_next_tier2b_waiter(repl):
                self._park_tier2b_idle(repl)
        else:
            await close_verbose(repl)

    async def destroy_repl(self, repl: Repl, *, reason: str = "kill") -> None:
        if getattr(repl, "protocol_violation", False):
            self.metrics.protocol_violations_total += 1
        if reason == "timeout":
            self.metrics.timeouts_total += 1
            self.metrics.kills_total += 1
        elif reason == "cancelled":
            self.metrics.cancelled_total += 1
            self.metrics.kills_total += 1
        elif reason == "kill":
            self.metrics.kills_total += 1

        if repl.tier == "mathlib":
            was_busy = repl in self._tier1_busy
            self._tier1_busy.discard(repl)
            if was_busy and repl.core_rank is not None:
                rank = repl.core_rank
                repl.core_rank = None
                if not self._shutting_down:
                    if not self._try_swap_standby_into_rank(rank):
                        if self._tier1_waiter_heap or self.max_repls >= 16:
                            self._enqueue_bg_warm_tier1_rank(rank)
                        else:
                            heapq.heappush(self._tier1_free_ranks, rank)
                else:
                    heapq.heappush(self._tier1_free_ranks, rank)
        elif repl.tier == "burst_mathlib":
            self._standby_busy_burst.discard(repl)
            self._ensure_standby_replenished()
        elif repl.tier == "init":
            self._tier2a_busy.discard(repl)
            if not self._shutting_down and (
                self._tier2a_waiters
                or (
                    self.prewarm_configured
                    and (len(self._tier2a_free) + len(self._tier2a_busy) + self._tier2a_warming) == 0
                )
            ):
                self._tier2a_warming += 1
                self._spawn_bg(self._bg_warm_tier2a())
        elif repl.tier == "fallback":
            self._tier2b_busy.discard(repl)
            self._tier2b_idle_lru.pop(repl.uuid, None)
            bucket = self._tier2b_free_by_hdr.get(repl.header)
            if bucket and repl in bucket:
                bucket.remove(repl)
                if not bucket:
                    self._tier2b_free_by_hdr.pop(repl.header, None)
            if not self._shutting_down:
                self._wake_next_tier2b_waiter(None)

        self._spawn_bg(close_verbose(repl))

    async def cleanup(self) -> None:
        self._shutting_down = True
        to_close: list[Repl] = []

        while self._tier1_free_heap:
            _, _, r = heapq.heappop(self._tier1_free_heap)
            to_close.append(r)
        to_close.extend(self._tier1_busy)
        self._tier1_busy.clear()

        while self._standby_free:
            to_close.append(self._standby_free.popleft())
        to_close.extend(self._standby_busy_burst)
        self._standby_busy_burst.clear()

        to_close.extend(self._tier2a_free)
        self._tier2a_free.clear()
        to_close.extend(self._tier2a_busy)
        self._tier2a_busy.clear()

        to_close.extend(self._tier2b_idle_lru.values())
        self._tier2b_idle_lru.clear()
        self._tier2b_free_by_hdr.clear()
        to_close.extend(self._tier2b_busy)
        self._tier2b_busy.clear()

        while self._tier1_waiter_heap:
            _, _, _, w_fut = heapq.heappop(self._tier1_waiter_heap)
            if not w_fut.done():
                w_fut.cancel()
        self._tier1_fast_waiters_count = 0

        for q in (self._tier1_warming_futs, self._tier2a_waiters):
            while q:
                fut = q.popleft()
                if not fut.done():
                    fut.cancel()
        while self._tier2b_waiters:
            _, fut2 = self._tier2b_waiters.popleft()
            if not fut2.done():
                fut2.cancel()

        if to_close:
            await asyncio.gather(*(close_verbose(r) for r in to_close), return_exceptions=True)
        if self._bg_tasks:
            await asyncio.gather(*list(self._bg_tasks), return_exceptions=True)

    def stats_snapshot(self) -> dict[str, Any]:
        lat_sorted = sorted(self._latency_ring_ms)
        n_lat = len(lat_sorted)

        def _pct(p: float) -> float:
            if n_lat == 0:
                return 0.0
            idx = min(n_lat - 1, max(0, int(round(p * (n_lat - 1)))))
            return round(lat_sorted[idx], 3)

        anon_rss_total_kb = sum(
            r.last_anon_rss_kb
            for group in (
                [x[2] for x in self._tier1_free_heap],
                list(self._tier1_busy),
                list(self._standby_free),
                list(self._standby_busy_burst),
                self._tier2a_free,
                list(self._tier2a_busy),
                list(self._tier2b_idle_lru.values()),
                list(self._tier2b_busy),
            )
            for r in group
        )

        return {
            "profile": self.profile,
            "smt_enabled": bool(self.smt_cpus),
            "tier1_closure_hits_total": self.metrics.tier1_closure_hits_total,
            "tier1_mathlib": {
                "max": self.tier1_max,
                "free": len(self._tier1_free_heap),
                "busy": len(self._tier1_busy),
                "free_ranks": len(self._tier1_free_ranks),
                "bg_warming": self._tier1_bg_inflight,
                "waiters": len(self._tier1_waiter_heap),
            },
            "standby_mathlib": {
                "target": self.standby_target,
                "ready": len(self._standby_free),
                "burst_busy": len(self._standby_busy_burst),
                "warming": self._standby_warming,
            },
            "tier2a_init": {
                "max": self.tier2a_max,
                "free": len(self._tier2a_free),
                "busy": len(self._tier2a_busy),
                "warming": self._tier2a_warming,
                "waiters": len(self._tier2a_waiters),
            },
            "tier2b_fallback": {
                "max": self.tier2b_max,
                "idle": len(self._tier2b_idle_lru),
                "distinct_headers": len(self._tier2b_free_by_hdr),
                "busy": len(self._tier2b_busy),
                "warming": self._tier2b_warming,
                "waiters": len(self._tier2b_waiters),
            },
            "admission": {
                "queued_snippets": self._queued_snippets,
                "queued_bytes": self._queued_bytes,
                "max_queued_snippets": self.max_queued_snippets,
                "max_queued_bytes": self.max_queued_bytes,
            },
            "counters": {
                "total_snippets": self.metrics.total_snippets,
                "tier1_closure_hits_total": self.metrics.tier1_closure_hits_total,
                "header_promotions_total": self.metrics.header_promotions_total,
                "in_batch_dedup_hits": self.metrics.in_batch_dedup_hits,
                "timeouts_total": self.metrics.timeouts_total,
                "cancelled_total": self.metrics.cancelled_total,
                "kills_total": self.metrics.kills_total,
                "warmup_failures_total": self.metrics.warmup_failures_total,
                "rss_recycles_total": self.metrics.rss_recycles_total,
                "max_uses_recycles_total": self.metrics.max_uses_recycles_total,
                "standby_swaps_total": self.metrics.standby_swaps_total,
                "fast_lane_bursts_total": self.metrics.fast_lane_bursts_total,
                "zygote_spawns_total": self.metrics.zygote_spawns_total,
                "zygote_fallbacks_total": self.metrics.zygote_fallbacks_total,
                "direct_spawns_total": self.metrics.direct_spawns_total,
                "backpressure_rejects_total": self.metrics.backpressure_rejects_total,
                "protocol_violations_total": self.metrics.protocol_violations_total,
            },
            "memory": {
                "tracked_anon_rss_mb": round(anon_rss_total_kb / 1024.0, 2),
                "anon_rss_watermark_mb": round(self.anon_rss_max_kb / 1024.0, 2),
            },
            "latency_ms": {
                "samples": n_lat,
                "p50_ms": _pct(0.50),
                "p95_ms": _pct(0.95),
                "p99_ms": _pct(0.99),
            },
            "latency_histogram": self._export_cumulative_histogram(),
        }

    def _export_cumulative_histogram(self) -> dict[str, Any]:
        cum = 0
        buckets: list[tuple[str, int]] = []
        for idx, bound in enumerate(_HIST_BOUNDS_SEC):
            cum += self._hist_buckets[idx]
            buckets.append((str(bound), cum))
        cum += self._hist_buckets[-1]
        buckets.append(("+Inf", cum))
        return {
            "buckets": buckets,
            "sum_seconds": round(self._hist_sum_sec, 6),
            "count": self._hist_count,
        }

    def active_workers_debug(self) -> list[dict[str, Any]]:
        now = monotonic()
        rows: list[dict[str, Any]] = []
        for state_name, group in (
            ("ready", [x[2] for x in self._tier1_free_heap]),
            ("busy", list(self._tier1_busy)),
            ("standby", list(self._standby_free)),
            ("burst_busy", list(self._standby_busy_burst)),
            ("ready", self._tier2a_free),
            ("busy", list(self._tier2a_busy)),
            ("idle", list(self._tier2b_idle_lru.values())),
            ("busy", list(self._tier2b_busy)),
        ):
            for r in group:
                rows.append(
                    {
                        "uuid": r.uuid.hex[:12],
                        "pid": r.pid,
                        "tier": r.tier,
                        "state": state_name,
                        "core_rank": r.core_rank,
                        "cpu_core": r.cpu_core,
                        "uses": r.user_queries,
                        "anon_rss_mb": round(r.last_anon_rss_kb / 1024.0, 2),
                        "busy_ms": round((now - r.busy_since) * 1000.0, 1) if r.busy_since > 0 else 0.0,
                        "header": r.header[:80],
                    }
                )
        return rows
