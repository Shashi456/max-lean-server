"""Multi-tier Lean REPL worker pool manager with sibling-aware LPT placement, prefix affinity, and group cancel."""

from __future__ import annotations

import asyncio
import bisect
from collections import OrderedDict, deque
from dataclasses import dataclass
from enum import Enum
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
from time import monotonic
from types import SimpleNamespace
from typing import Any, Callable

from loguru import logger

from .header_parser import parse_lakefile_lean_options, resolve_mathlib_closure_from_disk, strip_lean_comments_and_strings, validate_and_format_lean_options
from .lean_env import ENV_OFF_TOKENS, is_repro_profile
from .repl import DEFAULT_ANON_RSS_MAX_MB, Repl
from .settings import NoAvailableReplError, QueueTimeoutError, ReplError, ServerDrainingError, get_env, is_valid_env_id, settings


class PoolLifecycle(str, Enum):
    STARTING = "starting"
    WARMING = "warming"
    READY = "ready"
    DEGRADED = "degraded"
    DRAINING = "draining"
    STOPPED = "stopped"


class WorkerRole(str, Enum):
    TIER1 = "mathlib"
    STANDBY = "standby"
    BURST = "burst_mathlib"
    INIT = "init"
    FALLBACK = "fallback"
    ONESHOT = "oneshot"


class WorkerSlotState(str, Enum):
    VACANT = "vacant"
    WARMING_BG = "warming_bg"
    WARMING_FG = "warming_fg"
    IDLE = "idle"
    BUSY = "busy"
    SOFT_CANCELLING = "soft_cancelling"
    CLOSING = "closing"
    CLOSED = "closed"

_HIST_BOUNDS_SEC: tuple[float, ...] = (0.002, 0.005, 0.010, 0.025, 0.050, 0.100, 0.250, 0.500, 1.0, 2.5, 5.0, 10.0, 30.0, 60.0, 120.0, 300.0)
CANONICAL_MATHLIB_HEADER = "import Mathlib"
EMPTY_INIT_CMD = "section\nend"
_ENV0_HYDRATION_PROBE = "\n".join((
    "example (x y : ℝ) : (x + 2 * y) ^ 2 = x ^ 2 + 4 * x * y + 4 * y ^ 2 ∧ 4 * x * y ≤ (x + y) ^ 2 := ⟨by ring, by nlinarith [sq_nonneg (x - y)]⟩\nexample (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 2 = x ∧ 0 ≤ Real.sqrt x := ⟨Real.sq_sqrt hx, Real.sqrt_nonneg x⟩",
    "example (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) : a * c ≤ b * d := by gcongr; linarith\nexample (x : ℝ) (hx : x ≠ 0) : (1 : ℝ) / x + 1 / x = 2 / x ∧ (0 : ℝ) < x ^ 2 + 1 := ⟨by field_simp; ring, by positivity⟩",
    "example (z w : ℂ) : (z + 2 * w) * (z - 2 * w) = z ^ 2 - 4 * w ^ 2 := by ring\nopen Polynomial in example (a : ℝ) (p : ℝ[X]) : (p * (X - C a)).eval a = 0 := by simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]",
    "example : Finset.sum (Finset.range 3) (fun i => i) = 3 ∧ (17 : ℚ) / 3 + 25 / 3 = 14 := ⟨by simp [Finset.sum_range_succ], by norm_num⟩\nexample (n m : ℕ) (h : n < m) (a b : ℤ) : n + 1 ≤ m ∧ (3 • a + b) - (a + b) = 2 • a := ⟨by omega, by abel⟩",
    "example {G : Type*} [Group G] (g a : G) : (g * a * g⁻¹)⁻¹ = g * a⁻¹ * g⁻¹ := by group\nexample {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (a : R) (x : M) (hx : x ∈ LinearMap.ker f) : a • x ∈ LinearMap.ker f := by\n  rw [LinearMap.mem_ker] at hx ⊢\n  simp [map_smul, hx]",
    "open Filter in open scoped Topology in example {α : Type*} [PseudoMetricSpace α] (u v w : α) {l : Filter α} {f : α → ℝ} {r : ℝ} (hf : Tendsto f l (𝓝 r)) : dist u w ≤ dist u v + dist v w ∧ Continuous (fun x : ℝ => x ^ 2 + 1) ∧ Tendsto f l (𝓝 r) := ⟨dist_triangle u v w, (continuous_pow 2).add continuous_const, hf⟩\nexample (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by aesop",
))
_MATHLIB_CLOSURE_PROBE = 'open Lean Elab Command in\n#eval show CommandElabM Unit from do\n  let mods := (← getEnv).header.moduleNames\n  IO.println ("KIMINA_CLOSURE:" ++ String.intercalate "," (mods.toList.map toString))'
_UNBOUNDED_RISK_RE = re.compile(r"(?:maxHeartbeats\s+0\b|\bwhile\s+true\b|\bIO\.sleep\b)")
_COST_TOKEN_RE = re.compile(r"run_elab|polyrith|nlinarith|linarith|Real\.sqrt|√|\bGroup\b|\bgroup\b|induction'?|gcongr|LinearMap|Submodule|Finset\.sum|∑|field_simp|positivity|Continuous|Polynomial|ring(?:_nf)?|\bhave\b|aesop|omega|\brcases\b|\bobtain\b|abel|conv(?:_lhs|_rhs)?|simp(?:_all)?|\brefine\b|norm_num|ℝ")
_COST_WEIGHTS: dict[str, float] = {"run_elab": 400.0, "polyrith": 120.0, "nlinarith": 55.0, "Real.sqrt": 35.0, "√": 35.0, "Group": 30.0, "group": 16.0, "induction": 28.0, "induction'": 28.0, "gcongr": 24.0, "LinearMap": 22.0, "Submodule": 20.0, "Finset.sum": 20.0, "∑": 20.0, "field_simp": 18.0, "positivity": 16.0, "Continuous": 16.0, "Polynomial": 16.0, "ring": 15.0, "ring_nf": 15.0, "linarith": 14.0, "have": 14.0, "aesop": 14.0, "omega": 13.0, "rcases": 12.0, "obtain": 10.0, "abel": 10.0, "conv": 9.0, "conv_lhs": 9.0, "conv_rhs": 9.0, "simp": 8.0, "simp_all": 8.0, "refine": 8.0, "norm_num": 6.0, "ℝ": 6.0}
_TOP_CMD_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|scoped\s+|local\s+)*(?:theorem|lemma|example|def|abbrev|opaque|instance|structure|inductive|class|axiom|open|variable|universe|namespace|section|end|set_option|notation|infix[lr]?|prefix|postfix|macro|syntax|elab|#check|#eval)\b", re.MULTILINE)
_LEAF_DECL_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|example)\b")
_METRIC_KEYS = ("total_snippets", "tier1_closure_hits_total", "header_promotions_total", "in_batch_dedup_hits", "timeouts_total", "cancelled_total", "kills_total", "soft_cancels_succeeded_total", "soft_cancels_escalated_total", "group_cancels_triggered_total", "group_siblings_cancelled_total", "scale_ups_total", "scale_downs_total", "scale_up_failures_total", "memory_pressure_blocks_total", "warmup_failures_total", "rss_recycles_total", "max_uses_recycles_total", "standby_swaps_total", "fast_lane_bursts_total", "direct_spawns_total", "backpressure_rejects_total", "protocol_violations_total")
_env_int = lambda k, d: int(v) if ((v := get_env(k)) is not None and v.strip()) else d
_env_float = lambda k, d: float(v) if ((v := get_env(k)) is not None and v.strip()) else d


def _hash64(*parts: str) -> int:
    h = hashlib.blake2b(digest_size=8)
    for part in parts:
        enc = part.encode("utf-8", errors="surrogatepass")
        h.update(len(enc).to_bytes(4, "little") + enc)
    return int.from_bytes(h.digest(), "little") or 1


def predict_snippet_cost(code: str, timeout: float = 30.0) -> tuple[bool, bool, float]:
    is_unbounded = _UNBOUNDED_RISK_RE.search(code) is not None
    score = 2.0 + 0.015 * len(code) + 0.8 * code.count("\n") + sum(_COST_WEIGHTS.get(m.group(0), 8.0) for m in _COST_TOKEN_RE.finditer(code)) + (2000.0 if is_unbounded else 0.0)
    is_fast_lane = (not is_unbounded) and score < 48.0 and len(code) <= 2400
    return is_unbounded, is_fast_lane, round(score + (5.0 if (timeout > 60.0 and not is_fast_lane) else 0.0), 3)


def cost_offset_from_prediction(pred: tuple[bool, bool, float], timeout: float) -> tuple[bool, float]:
    is_unbounded, is_fast_lane, score = pred
    return (False, 2.0 if timeout > 30 else 1.5) if is_unbounded else ((False, min(0.95, 0.25 + score / 800.0)) if not is_fast_lane else (True, min(0.22, score / 250.0)))


def extract_prefix_hashes(canonical_header: str, opts_key: str, body: str) -> tuple[int, int, float, float]:
    stripped = strip_lean_comments_and_strings(body) if body.count("\n") >= 3 else ""
    starts = [m.start() for m in _TOP_CMD_RE.finditer(stripped)] if stripped else []
    leaf_start = next((pos for pos in reversed(starts) if _LEAF_DECL_RE.match(stripped[pos : pos + 96])), starts[-1]) if len(starts) >= 2 else 0
    if len(starts) < 2 or leaf_start <= starts[0]:
        return 0, 0, 0.0, predict_snippet_cost(body)[2]
    pre_starts = [s for s in starts if s < leaf_start]
    anchor_end = pre_starts[3] if len(pre_starts) > 3 else leaf_start
    preamble_raw, leaf_raw = body[:leaf_start], body[leaf_start:]
    root_h = _hash64(canonical_header, opts_key, body[:anchor_end])
    return root_h, (root_h if anchor_end == leaf_start else _hash64(canonical_header, opts_key, preamble_raw)), predict_snippet_cost(preamble_raw)[2], predict_snippet_cost(leaf_raw)[2]


def _is_prep_error(resp: Any) -> bool:
    if not isinstance(resp, dict) or "message" in resp or not is_valid_env_id(resp.get("env")):
        return True
    return isinstance(msgs := resp.get("messages"), list) and any(not isinstance(m, dict) or str(m.get("severity") or "").strip().lower() not in ("info", "information", "warning", "trace") for m in msgs)


def normalize_group_id(raw_group_id: str | None) -> str:
    g = (raw_group_id or "").strip()
    return g if (not g or len(g) <= 96) else f"{g[:64]}#{hashlib.blake2b(g.encode('utf-8'), digest_size=12).hexdigest()}"


async def _acquire_sem(sem: asyncio.Semaphore, timeout_s: float, label: str) -> None:
    try:
        await asyncio.wait_for(sem.acquire(), timeout=max(0.01, timeout_s))
    except asyncio.TimeoutError:
        raise QueueTimeoutError(f"Timed out after {timeout_s}s waiting for {label}") from None


def _host_mem_pressured() -> bool:
    if get_env("LEAN_SERVER_FORCE_MEM_PRESSURE") == "1":
        return True
    if os.name != "posix":
        return False
    try:
        for ln in Path("/proc/self/cgroup").read_text(encoding="utf-8").splitlines():
            parts = ln.strip().split(":", 2)
            if len(parts) == 3 and parts[0] == "0" and ((cg := Path("/sys/fs/cgroup") / parts[2].lstrip("/")) / "memory.max").is_file():
                if (max_s := (cg / "memory.max").read_text(encoding="utf-8").strip()).isdigit() and (max_v := int(max_s)) > 0 and (cg / "memory.current").is_file():
                    cur_v = int((cg / "memory.current").read_text(encoding="utf-8").strip())
                    inact = next((int(s.split()[1]) for s in (cg / "memory.stat").read_text(encoding="utf-8").splitlines() if s.startswith("inactive_file ")), 0) if (cg / "memory.stat").is_file() else 0
                    if max(0, cur_v - inact) >= int(max_v * 0.92):
                        return True
    except (OSError, ValueError, IndexError):
        pass
    try:
        kv = {ln.split(":", 1)[0]: int(ln.split()[1]) for ln in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines() if ln.startswith(("MemAvailable:", "CommitLimit:", "Committed_AS:"))}
        strict_overcommit = Path("/proc/sys/vm/overcommit_memory").is_file() and Path("/proc/sys/vm/overcommit_memory").read_text(encoding="utf-8").strip() == "2"
        return bool(("MemAvailable" in kv and kv["MemAvailable"] < 4 * 1024 * 1024) or (strict_overcommit and kv.get("CommitLimit", 0) > 0 and kv.get("Committed_AS", 0) >= int(kv["CommitLimit"] * 0.92)))
    except (OSError, ValueError, IndexError):
        return False


@dataclass(slots=True)
class PrepFailure:
    response: dict[str, Any] | None
    error: str | None
    elapsed: float
    repl_uuid: str
    diagnostics: dict[str, Any] | None = None


@dataclass(slots=True)
class GroupFlightState:
    key: tuple[str, str]
    tasks: set[asyncio.Task[Any]]
    winner_id: str | None = None
    winner_uid: tuple[int, int] | None = None
    winner_code: str | None = None
    won_at: float = 0.0
    active_batches: int = 0


class Manager:
    def __init__(self, *, max_repls: int = settings.max_repls, max_repl_uses: int = settings.max_repl_uses, max_repl_mem: int = settings.max_repl_mem, init_repls: dict[str, int] = settings.init_repls, max_wait: float | None = None, launch_spec: Any | None = None, mathlib_closure_override: set[str] | frozenset[str] | None = None) -> None:
        self.max_repls, self.max_repl_uses, self.max_repl_mem, self.init_repls, self.launch_spec = max_repls, max_repl_uses, max_repl_mem, init_repls, launch_spec
        self.max_wait = float(max_wait) if max_wait is not None else _env_float("LEAN_SERVER_MAX_WAIT", getattr(settings, "max_wait", 60))
        self.profile = "repro" if is_repro_profile() else "throughput"
        if (topo := getattr(launch_spec, "topology", None)) is not None:
            self.phys_cpus = tuple(topo.physical_worker_cpus)
            self.smt_cpus = () if self.profile == "repro" else tuple(topo.smt_worker_cpus)
            self.cpu_pool_order = self.phys_cpus if self.profile == "repro" else tuple(topo.cpu_pool_order)
            self.orchestrator_cpu: int | None = int(topo.orchestrator_cpu)
        else:
            n_cpu = os.cpu_count() or 1
            self.phys_cpus = tuple(range(1, n_cpu)) if n_cpu > 1 else (0,)
            self.smt_cpus, self.cpu_pool_order, self.orchestrator_cpu = (), self.phys_cpus, None

        n_phys, n_hw = max(1, len(self.phys_cpus)), max(1, len(self.cpu_pool_order))
        if max_repls >= 32:
            def_t1, def_sb = (min(max_repls, n_phys), min(2, max(1, n_phys // 24))) if self.profile == "repro" else (min(max_repls, min(n_hw, max(n_phys, int(round(n_phys * 1.87))))), 4)
            def_t2a, def_t2b = min(8, max(2, max_repls // 16)), min(24, max(6, max_repls // 4))
            def_fast, def_exec, def_imp = min(4, max(2, def_t1 // 16)), max(n_hw, def_t1 + def_sb), max(1, min(n_phys, 48))
        else:
            def_t1, def_t2a, def_t2b = max(1, max_repls), max(1, min(4, max_repls)), max(2, max_repls)
            def_sb, def_fast = (1 if max_repls >= 2 else 0), (1 if def_t1 >= 4 else 0)
            def_exec = def_imp = max(2, max_repls + def_sb)

        self.tier1_max = _env_int("LEAN_SERVER_TIER1_MAX", def_t1)
        raw_min = get_env("LEAN_SERVER_MIN_REPLS")
        if raw_min is None or not raw_min.strip():
            raw_min = get_env("LEAN_SERVER_TIER1_MIN")
        self.tier1_min = max(0, min(self.tier1_max, int(raw_min))) if (raw_min is not None and raw_min.strip()) else self.tier1_max
        self.idle_ttl_s, self.scale_down_cooldown_s = max(0.0, _env_float("LEAN_SERVER_IDLE_TTL_S", 300)), max(0.0, _env_float("LEAN_SERVER_SCALE_COOLDOWN_S", 45))
        self.saturation_window_s = max(0.05, _env_float("LEAN_SERVER_SATURATION_WINDOW_S", 2.0))
        self.runtime_import_concurrency = max(1, _env_int("LEAN_SERVER_RUNTIME_IMPORT_CONCURRENCY", min(8, max(2, n_phys // 6)) if max_repls >= 32 else def_imp))
        self.cancel_grace_s, self.group_winner_ttl_s = max(0.01, _env_float("LEAN_SERVER_CANCEL_GRACE_MS", 200) / 1000.0), max(0.5, _env_float("LEAN_SERVER_GROUP_TTL_S", 15))
        self.tier2a_max, self.tier2b_max = _env_int("LEAN_SERVER_TIER2A_MAX", def_t2a), _env_int("LEAN_SERVER_TIER2B_MAX", def_t2b)
        raw_sb = get_env("LEAN_SERVER_STANDBY_COUNT")
        self.standby_target = 0 if (raw_min is not None and raw_min.strip() and self.tier1_min == 0 and (raw_sb is None or not raw_sb.strip())) else _env_int("LEAN_SERVER_STANDBY_COUNT", def_sb)
        self.fast_lane_reserve = _env_int("LEAN_SERVER_FAST_LANE_RESERVE", def_fast)
        self.max_active_exec, self.import_concurrency = _env_int("LEAN_SERVER_EXEC_SLOTS", def_exec), _env_int("LEAN_SERVER_IMPORT_CONCURRENCY", def_imp)
        self.anon_rss_max_kb = _env_int("LEAN_SERVER_ANON_RSS_MAX_MB", DEFAULT_ANON_RSS_MAX_MB) * 1024
        self.hard_rss_max_kb = (self.max_repl_mem * 1024) if self.max_repl_mem > 0 else 0
        self.drain_timeout_s = max(1.0, _env_float("LEAN_SERVER_DRAIN_TIMEOUT_S", 90.0))
        self.max_queued_snippets, self.max_queued_bytes = _env_int("LEAN_SERVER_MAX_QUEUE_DEPTH", 4096), _env_int("LEAN_SERVER_MAX_QUEUE_BYTES", 64 * 1024 * 1024)

        self._sibling_rank: dict[int, int] = {}
        for r in (range(min(n_phys, self.tier1_max)) if (self.smt_cpus and len(self.smt_cpus) == len(self.phys_cpus)) else ()):
            if (sib := r + n_phys) < self.tier1_max:
                self._sibling_rank[r] = sib
                self._sibling_rank[sib] = r
        self._busy_ranks, self._busy_heavy_ranks = set(), set()
        caps = getattr(launch_spec, "capabilities", None) if launch_spec is not None else None
        raw_pa = (get_env("LEAN_SERVER_PREFIX_AFFINITY", "auto") or "auto").strip().lower()
        self.prefix_affinity_active = (raw_pa in ("1", "true", "on")) or (raw_pa == "auto" and bool(getattr(caps, "prefix_cache", False)))

        self.lifecycle: PoolLifecycle = PoolLifecycle.STARTING
        self._draining = False
        self._drain_started_at = self._drain_deadline = 0.0
        self._active_batches = 0
        self._all_batches_drained = asyncio.Event()
        self._all_batches_drained.set()
        self._tier1_slots: list[WorkerSlotState] = [WorkerSlotState.VACANT] * max(0, self.tier1_max)
        self._queued_snippets = self._queued_bytes = self._heap_seq = self._group_batch_seq = 0
        self._tier1_free_heap: list[tuple[int, int, Repl]] = []
        self._tier1_free_ranks: list[int] = list(range(self.tier1_max))
        heapq.heapify(self._tier1_free_ranks)
        self._tier1_busy, self._tier1_waiter_heap = set(), []
        self._tier1_fast_waiters_count = self._tier1_bg_inflight = self._tier1_fg_inflight = self._consecutive_tier1_spawn_failures = self._tier2a_consecutive_failures = 0
        self._last_spawn_failure_ts = self._hist_sum_sec = self._last_scale_up_ts = self._saturated_since = self._scale_up_backoff_s = self._scale_up_backoff_until = 0.0
        self._wave2_started = self._wave2_pending = self._shutting_down = self.prewarm_configured = False
        self._standby_free, self._standby_busy_burst = deque(), set()
        self._standby_warming = self._tier2a_warming = self._tier2b_warming = self._hist_count = 0
        self._tier2a_free, self._tier2a_busy, self._tier2a_waiters = [], set(), deque()
        self._tier2b_free_by_hdr, self._tier2b_idle_lru, self._tier2b_busy, self._tier2b_inflight_init, self._tier2b_waiters = {}, OrderedDict(), set(), {}, deque()
        self.metrics: Any = SimpleNamespace(**dict.fromkeys(_METRIC_KEYS, 0))
        self._latency_ring_ms, self._hist_buckets = deque(maxlen=2048), [0] * (len(_HIST_BOUNDS_SEC) + 1)
        self._import_sem = self._runtime_import_sem = self._oneshot_sem = self._reaper_task = None
        self._bg_tasks: set[asyncio.Task[Any]] = set()
        self._cleanup_tasks: set[asyncio.Task[Any]] = set()
        self._soft_cancelling_repls: set[Repl] = set()
        self._ewma_exec_s, self._ewma_import_s = max(0.002, _env_float("LEAN_SERVER_INIT_EWMA_EXEC_S", 0.05)), max(0.01, _env_float("LEAN_SERVER_INIT_EWMA_IMPORT_S", 2.50))
        self._active_groups: dict[tuple[str, str], GroupFlightState] = {}
        self._recent_group_winners: OrderedDict[tuple[str, str], tuple[str, float, str | None]] = OrderedDict()
        self.header_alias_mode = (get_env("LEAN_SERVER_HEADER_ALIAS", "mathlib-first-closure") or "mathlib-first-closure").strip().lower()
        self.header_alias_enabled = self.header_alias_mode not in (*ENV_OFF_TOKENS, "exact")

        proj_path = getattr(launch_spec, "project_dir", None) or getattr(settings, "project_dir", None)
        raw_def_opts, resolved_opts = (get_env("LEAN_SERVER_DEFAULT_OPTIONS", "") or "").strip(), {}
        if raw_def_opts:
            if raw_def_opts.lower() == "from-lakefile":
                if proj_path:
                    resolved_opts = parse_lakefile_lean_options(proj_path)
                    validate_and_format_lean_options(resolved_opts)
            else:
                try:
                    parsed_opts = json.loads(raw_def_opts)
                except json.JSONDecodeError as exc:
                    raise ValueError(f"Invalid LEAN_SERVER_DEFAULT_OPTIONS JSON: {exc}") from exc
                if not isinstance(parsed_opts, dict):
                    raise ValueError("LEAN_SERVER_DEFAULT_OPTIONS must be 'from-lakefile' or a JSON object")
                validate_and_format_lean_options(parsed_opts)
                resolved_opts = parsed_opts
        self.default_options = resolved_opts

        env_filter = frozenset(m.strip() for m in (get_env("LEAN_SERVER_TIER1_CLOSURE_MODULES", "") or "").split(",") if m.strip())
        spec_env = getattr(launch_spec, "env", None) or {}
        disk_closure = resolve_mathlib_closure_from_disk(proj_path, lean_path=spec_env.get("LEAN_PATH"), lean_sysroot=spec_env.get("LEAN_SYSROOT")) if proj_path else frozenset()
        self._closure_filter, self._disk_public_closure = env_filter, disk_closure
        if mathlib_closure_override is not None:
            base_ov = frozenset(mathlib_closure_override)
            self.mathlib_closure_modules = frozenset((base_ov & env_filter) | {"Mathlib"}) if env_filter else base_ov
            self._mathlib_closure_probed_live = True
        else:
            self.mathlib_closure_modules = frozenset()
            self._mathlib_closure_probed_live = False

    def _set_slot_state(self, rank: int | None, state: WorkerSlotState) -> None:
        if rank is not None and 0 <= rank < len(self._tier1_slots):
            self._tier1_slots[rank] = state

    def begin_drain(self, drain_timeout_s: float | None = None) -> None:
        if self._shutting_down or self._draining:
            return
        self._draining = True
        self.lifecycle = PoolLifecycle.DRAINING
        now = monotonic()
        self._drain_started_at = now
        self._drain_deadline = now + (self.drain_timeout_s if drain_timeout_s is None else max(0.1, float(drain_timeout_s)))

    async def wait_for_drain(self, timeout_s: float | None = None) -> bool:
        if self._active_batches <= 0:
            return True
        rem = timeout_s if timeout_s is not None else max(0.0, self._drain_deadline - monotonic())
        if rem <= 0.0:
            return self._active_batches <= 0
        try:
            await asyncio.wait_for(self._all_batches_drained.wait(), timeout=rem)
            return True
        except asyncio.TimeoutError:
            return self._active_batches <= 0

    def try_admit_batch(self, n_snippets: int, total_bytes: int) -> None:
        if self._draining or self._shutting_down:
            raise ServerDrainingError("Server is draining; retry another instance")
        if self._queued_snippets + n_snippets > self.max_queued_snippets or self._queued_bytes + total_bytes > self.max_queued_bytes:
            self.metrics.backpressure_rejects_total += 1
            raise NoAvailableReplError("Server admission queue saturated; retry shortly")
        self._queued_snippets, self._queued_bytes = self._queued_snippets + n_snippets, self._queued_bytes + total_bytes
        self._active_batches += 1
        self._all_batches_drained.clear()

    def release_admitted_batch(self, n_snippets: int, total_bytes: int) -> None:
        self._queued_snippets, self._queued_bytes = max(0, self._queued_snippets - n_snippets), max(0, self._queued_bytes - total_bytes)
        self._active_batches = max(0, self._active_batches - 1)
        if self._active_batches == 0:
            self._all_batches_drained.set()

    def record_snippet_latency(self, elapsed_sec: float, *, is_tier1: bool = False) -> None:
        val = max(0.0, float(elapsed_sec))
        self.metrics.total_snippets += 1
        self._latency_ring_ms.append(val * 1000.0)
        self._hist_buckets[bisect.bisect_left(_HIST_BOUNDS_SEC, val)] += 1
        self._hist_sum_sec, self._hist_count = self._hist_sum_sec + val, self._hist_count + 1
        if is_tier1:
            self._ewma_exec_s = 0.9 * self._ewma_exec_s + 0.1 * min(60.0, max(0.002, val))

    @staticmethod
    def record_worker_prefix(repl: Repl, prefix_anchor: int, full_prefix: int) -> None:
        if prefix_anchor or full_prefix:
            if (cache_od := getattr(repl, "_warm_prefixes", None)) is None:
                setattr(repl, "_warm_prefixes", cache_od := OrderedDict())
            for h in (prefix_anchor, full_prefix):
                if h:
                    cache_od[h] = None
                    cache_od.move_to_end(h)
            while len(cache_od) > 256:
                cache_od.popitem(last=False)

    def _live_tier1_count(self) -> int:
        return len(self._tier1_free_heap) + len(self._tier1_busy) + sum(1 for r in self._soft_cancelling_repls if r.tier == WorkerRole.TIER1)

    def _standby_soft_cancelling(self) -> int:
        return sum(1 for r in self._soft_cancelling_repls if r.tier in (WorkerRole.STANDBY, WorkerRole.BURST))

    def _tier2a_soft_cancelling(self) -> int:
        return sum(1 for r in self._soft_cancelling_repls if r.tier == WorkerRole.INIT)

    def _tier2b_soft_cancelling(self) -> int:
        return sum(1 for r in self._soft_cancelling_repls if r.tier == WorkerRole.FALLBACK)

    def _planned_tier1_count(self) -> int:
        return self._live_tier1_count() + self._tier1_bg_inflight + self._tier1_fg_inflight

    def _mark_t1_busy(self, repl: Repl, *, is_heavy: bool = False) -> Repl:
        repl.busy_since, repl.idle_since = monotonic(), 0.0
        self._tier1_busy.add(repl)
        if repl.core_rank is not None:
            self._busy_ranks.add(repl.core_rank)
            self._busy_heavy_ranks.add(repl.core_rank) if is_heavy else self._busy_heavy_ranks.discard(repl.core_rank)
            self._set_slot_state(repl.core_rank, WorkerSlotState.BUSY)
        return repl

    def _note_t1_spawn_fail(self, rank: int) -> None:
        self._consecutive_tier1_spawn_failures, self._last_spawn_failure_ts = self._consecutive_tier1_spawn_failures + 1, monotonic()
        self._set_slot_state(rank, WorkerSlotState.VACANT)
        heapq.heappush(self._tier1_free_ranks, rank)

    def _note_recycle_reason(self, repl: Repl) -> None:
        if repl.retire_requested:
            if repl.retire_reason in ("rss", "rss_hard"):
                self.metrics.rss_recycles_total += 1
        elif repl.max_repl_uses >= 0 and repl.user_queries >= repl.max_repl_uses:
            self.metrics.max_uses_recycles_total += 1

    def _record_group_winner_lru(self, group_key: tuple[str, str], winner_id: str, now: float, *, overwrite: bool, winner_code: str | None = None) -> None:
        if overwrite or (existing := self._recent_group_winners.get(group_key)) is None or (now - existing[1]) > self.group_winner_ttl_s:
            self._recent_group_winners[group_key] = (winner_id, now, winner_code)
            self._recent_group_winners.move_to_end(group_key)
            while len(self._recent_group_winners) > 4096:
                self._recent_group_winners.popitem(last=False)

    def get_recent_group_winner_info(self, group_key: tuple[str, str], *, allow_historical: bool = True) -> tuple[str | None, str | None, bool]:
        if (active := self._active_groups.get(group_key)) is not None and active.winner_id is not None:
            return active.winner_id, active.winner_code, True
        if not allow_historical or (rec := self._recent_group_winners.get(group_key)) is None:
            return None, None, False
        if (monotonic() - rec[1]) > self.group_winner_ttl_s:
            self._recent_group_winners.pop(group_key, None)
            return None, None, False
        return rec[0], rec[2], False

    def enter_group_batch(self, group_key: tuple[str, str]) -> GroupFlightState:
        if (st := self._active_groups.get(group_key)) is None:
            st = self._active_groups[group_key] = GroupFlightState(key=group_key, tasks=set())
        st.active_batches += 1
        return st

    def exit_group_batch(self, group_state: GroupFlightState, batch_tasks: list[asyncio.Task[Any]]) -> None:
        group_state.tasks.difference_update(batch_tasks)
        group_state.active_batches = max(0, group_state.active_batches - 1)
        if group_state.active_batches == 0 and not group_state.tasks:
            self._active_groups.pop(group_state.key, None)

    def next_group_batch_seq(self) -> int:
        self._group_batch_seq += 1
        return self._group_batch_seq

    def notify_group_verified_winner(self, group_state: GroupFlightState, winner_id: str, winner_task: asyncio.Task[Any] | None = None, winner_uid: tuple[int, int] | None = None, winner_code: str | None = None) -> None:
        if group_state.winner_id is None:
            now = monotonic()
            group_state.winner_id, group_state.winner_uid, group_state.winner_code, group_state.won_at = winner_id, winner_uid, winner_code, now
            self.metrics.group_cancels_triggered_total += 1
            self._record_group_winner_lru(group_state.key, winner_id, now, overwrite=False, winner_code=winner_code)
            for t in list(group_state.tasks):
                if t is not winner_task and not t.done():
                    t.cancel()

    def cancel_group(self, group_key: tuple[str, str], winner_id: str = "client") -> int:
        now = monotonic()
        self._record_group_winner_lru(group_key, winner_id, now, overwrite=True, winner_code=None)
        if (st := self._active_groups.get(group_key)) is None:
            self.metrics.group_cancels_triggered_total += 1
            return 0
        if st.winner_id is None:
            st.winner_id, st.winner_code, st.won_at = winner_id, None, now
            self.metrics.group_cancels_triggered_total += 1
        live = [t for t in list(st.tasks) if not t.done()]
        for t in live:
            t.cancel()
        return len(live)

    @property
    def pool_ready(self) -> bool:
        if self._shutting_down or self._draining:
            return False
        has_tier1 = (self._live_tier1_count() + len(self._standby_free)) > 0
        if self.tier1_min == 0:
            now_p = monotonic()
            latched = self._consecutive_tier1_spawn_failures >= 2 and (now_p - self._last_spawn_failure_ts) < 60.0
            return has_tier1 or not (latched or self._scale_up_backoff_until > now_p)
        if self.init_repls and CANONICAL_MATHLIB_HEADER not in {k.strip() for k in self.init_repls}:
            return has_tier1 or (len(self._tier2a_free) + len(self._tier2a_busy)) > 0
        return has_tier1

    @property
    def wave2_settled(self) -> bool:
        return self._tier1_bg_inflight == 0 and self._tier1_fg_inflight == 0 and self._standby_warming == 0 and (not self._wave2_pending or self._wave2_started)

    def warm_headers_list(self) -> list[str]:
        out = [*([CANONICAL_MATHLIB_HEADER] if (len(self._tier1_free_heap) + len(self._tier1_busy) + len(self._standby_free)) > 0 else []), *([""] if (len(self._tier2a_free) + len(self._tier2a_busy)) > 0 else [])]
        return [*out, *(h for h in sorted(self._tier2b_free_by_hdr) if self._tier2b_free_by_hdr[h])]

    def _ensure_primitives(self) -> None:
        if self._import_sem is None:
            self._import_sem, self._runtime_import_sem = asyncio.Semaphore(self.import_concurrency), asyncio.Semaphore(self.runtime_import_concurrency)
            self._oneshot_sem = asyncio.Semaphore(max(1, min(self.max_active_exec, max(2, min(24, self.max_active_exec // 2)))))
        if self._reaper_task is None and not self._shutting_down:
            self._reaper_task = asyncio.create_task(self._elastic_reaper_loop())

    def _prune_done_tier1_waiters(self) -> None:
        if not self._tier1_waiter_heap:
            self._tier1_fast_waiters_count = 0
            self._saturated_since = 0.0
            return
        if any(entry[3].done() for entry in self._tier1_waiter_heap):
            self._tier1_waiter_heap = [entry for entry in self._tier1_waiter_heap if not entry[3].done()]
            heapq.heapify(self._tier1_waiter_heap)
        self._tier1_fast_waiters_count = sum(1 for _, _, was_fast, _ in self._tier1_waiter_heap if was_fast)
        if not self._tier1_waiter_heap:
            self._saturated_since = 0.0

    def _prune_tier2a_waiters(self) -> None:
        if self._tier2a_waiters and any(f.done() for f in self._tier2a_waiters):
            self._tier2a_waiters = deque(f for f in self._tier2a_waiters if not f.done())

    def _prune_tier2b_waiters(self) -> None:
        if self._tier2b_waiters and any(f.done() for _, f in self._tier2b_waiters):
            self._tier2b_waiters = deque((h, f) for h, f in self._tier2b_waiters if not f.done())

    def _fill_tier1_rank(self, rank: int, *, elastic: bool = False) -> bool:
        if self._try_swap_standby_into_rank(rank):
            return True
        self._enqueue_bg_warm_tier1_rank(rank, startup_phase=False, is_elastic_scale_up=elastic)
        return False

    def _maybe_spawn_bg_2a(self, *, startup: bool = False) -> None:
        if not self._shutting_down and not self._draining and (len(self._tier2a_free) + len(self._tier2a_busy) + self._tier2a_soft_cancelling() + self._tier2a_warming) < self.tier2a_max:
            self._tier2a_warming += 1
            self._spawn_bg(self._bg_warm_tier2a(startup_phase=startup))

    def _maybe_trigger_scale_up(self, *, extra_arriving: int = 0, max_batch_spawns: int = 1) -> int:
        if self._shutting_down or self._draining or not self._tier1_free_ranks:
            return 0
        self._prune_done_tier1_waiters()
        planned_t1, now = self._planned_tier1_count(), monotonic()
        if planned_t1 >= self.tier1_max or now < self._scale_up_backoff_until:
            return 0
        live_waiters = [f for _, _, _, f in self._tier1_waiter_heap if not f.done()]
        if not live_waiters:
            self._saturated_since = 0.0
        elif not self._tier1_free_heap and self._saturated_since == 0.0:
            self._saturated_since = now

        total_demand = len(live_waiters) + extra_arriving
        uncovered = total_demand - self._tier1_bg_inflight - self._tier1_fg_inflight
        if total_demand <= 0 or (planned_t1 > 0 and uncovered <= 0):
            return 0
        sat_th = max(self.saturation_window_s, self._ewma_import_s)
        drain_trig = ((total_demand * self._ewma_exec_s) / max(1, planned_t1)) > (1.5 * self._ewma_import_s)
        age_trig = bool(live_waiters) and max((now - getattr(f, "_enqueued_at", now) for f in live_waiters), default=0.0) >= sat_th
        sat_trig = bool(live_waiters) and not self._tier1_free_heap and self._saturated_since > 0.0 and (now - self._saturated_since) >= sat_th
        if not (planned_t1 == 0 or drain_trig or age_trig or sat_trig):
            return 0
        if planned_t1 > 0 and _host_mem_pressured():
            self.metrics.memory_pressure_blocks_total += 1
            return 0

        to_spawn = min(max(1, max_batch_spawns), max(1, uncovered), self.tier1_max - planned_t1, len(self._tier1_free_ranks))
        for _ in range(to_spawn):
            self.metrics.scale_ups_total += 1
            self._last_scale_up_ts = now
            self._fill_tier1_rank(heapq.heappop(self._tier1_free_ranks), elastic=True)
        if to_spawn > 0 and self._saturated_since > 0.0:
            self._saturated_since = now
        return to_spawn

    def _sweep_dead_idle_workers(self) -> int:
        dead_t1 = 0
        if self._tier1_free_heap:
            alive_t1, dead_ranks = [], []
            for rank, seq, hr in self._tier1_free_heap:
                if hr.is_running and not hr.exhausted:
                    alive_t1.append((rank, seq, hr))
                else:
                    dead_t1 += 1
                    r_dead = hr.core_rank
                    hr.core_rank = None
                    if r_dead is not None:
                        self._set_slot_state(r_dead, WorkerSlotState.VACANT)
                        dead_ranks.append(r_dead)
                    self._spawn_cleanup(hr.close())
            if dead_t1:
                self._tier1_free_heap = alive_t1
                heapq.heapify(self._tier1_free_heap)
                for r_dead in dead_ranks:
                    if not self._draining and not self._shutting_down and self._try_swap_standby_into_rank(r_dead):
                        continue
                    heapq.heappush(self._tier1_free_ranks, r_dead)

        dead_sb = 0
        if self._standby_free:
            alive_sb: deque[Repl] = deque()
            while self._standby_free:
                sb = self._standby_free.popleft()
                if sb.is_running and not sb.exhausted:
                    alive_sb.append(sb)
                else:
                    dead_sb += 1
                    self._spawn_cleanup(sb.close())
            self._standby_free = alive_sb

        if self._tier2a_free:
            alive_2a = []
            for r2a in self._tier2a_free:
                if r2a.is_running and not r2a.exhausted:
                    alive_2a.append(r2a)
                else:
                    self._spawn_cleanup(r2a.close())
            self._tier2a_free = alive_2a

        if self._tier2b_idle_lru:
            for r2b in list(self._tier2b_idle_lru.values()):
                if not (r2b.is_running and not r2b.exhausted):
                    self._unlink_tier2b_idle(r2b)
                    self._spawn_cleanup(r2b.close())

        if not self._draining and not self._shutting_down and self._consecutive_tier1_spawn_failures < 3:
            if (dead_t1 > 0 or self.prewarm_configured) and self._planned_tier1_count() < self.tier1_min and self._tier1_free_ranks and not _host_mem_pressured():
                deficit = min(4, self.tier1_min - self._planned_tier1_count(), len(self._tier1_free_ranks))
                for _ in range(deficit):
                    self._fill_tier1_rank(heapq.heappop(self._tier1_free_ranks))
            if (dead_sb > 0 or (self.standby_target > 0 and self.wave2_settled)) and not _host_mem_pressured():
                self._ensure_standby_replenished()
        return dead_t1 + dead_sb

    async def _elastic_reaper_loop(self) -> None:
        interval = min(0.5, max(0.05, min(self.idle_ttl_s * 0.5 if self.idle_ttl_s > 0 else 0.5, self.saturation_window_s * 0.25)))
        try:
            while not self._shutting_down:
                await asyncio.sleep(interval)
                if self._shutting_down:
                    break
                try:
                    self._prune_done_tier1_waiters()
                    self._prune_tier2a_waiters()
                    self._prune_tier2b_waiters()
                    self._sweep_dead_idle_workers()
                    if self._draining:
                        continue
                    if self._tier1_waiter_heap:
                        if self.tier1_min < self.tier1_max:
                            self._maybe_trigger_scale_up(max_batch_spawns=4)
                        continue
                    if self.tier1_min >= self.tier1_max:
                        continue
                    now = monotonic()
                    if self.idle_ttl_s <= 0 or (now - self._last_scale_up_ts) < self.scale_down_cooldown_s or (surplus := self._live_tier1_count() - self.tier1_min) <= 0 or not self._tier1_free_heap:
                        continue
                    changed, retired, kept = False, 0, []
                    for rank, seq, hr in sorted(self._tier1_free_heap, key=lambda x: x[0], reverse=True):
                        if rank >= self.tier1_min and hr.is_running and self._tier1_free_ranks and self._tier1_free_ranks[0] < self.tier1_min:
                            low_rank = heapq.heappop(self._tier1_free_ranks)
                            self._set_slot_state(rank, WorkerSlotState.VACANT)
                            hr.rebind_cpu(low_rank, self._rank_to_cpu(low_rank))
                            self._set_slot_state(low_rank, WorkerSlotState.IDLE)
                            heapq.heappush(self._tier1_free_ranks, rank)
                            kept.append((low_rank, seq, hr))
                            changed = True
                        elif rank >= self.tier1_min and retired < min(4, surplus) and hr.idle_since > 0 and (now - hr.idle_since) >= self.idle_ttl_s:
                            if hr.core_rank is not None:
                                self._set_slot_state(hr.core_rank, WorkerSlotState.VACANT)
                                heapq.heappush(self._tier1_free_ranks, hr.core_rank)
                                hr.core_rank = None
                            self.metrics.scale_downs_total += 1
                            retired, changed = retired + 1, True
                            self._spawn_cleanup(hr.close())
                        else:
                            kept.append((rank, seq, hr))
                    if changed:
                        self._tier1_free_heap = kept
                        heapq.heapify(self._tier1_free_heap)
                except asyncio.CancelledError:
                    raise
                except Exception as exc:
                    logger.warning("Elastic pool maintenance warning: {}", exc)
        except asyncio.CancelledError:
            pass

    def _spawn_bg(self, coro: Any) -> asyncio.Task[Any]:
        task = asyncio.create_task(coro)
        self._bg_tasks.add(task)
        task.add_done_callback(self._bg_tasks.discard)
        return task

    def _spawn_cleanup(self, coro: Any) -> asyncio.Task[Any]:
        task = asyncio.create_task(coro)
        self._cleanup_tasks.add(task)
        task.add_done_callback(self._cleanup_tasks.discard)
        return task

    def _rank_to_cpu(self, rank: int) -> int | None:
        return None if (self.launch_spec is None or not self.cpu_pool_order or get_env("LEAN_SERVER_PIN_WORKERS", "1") == "0") else self.cpu_pool_order[rank % len(self.cpu_pool_order)]

    def _tier2a_init_command(self) -> str:
        cmd_str, _ = validate_and_format_lean_options(self.default_options)
        return f"{cmd_str}\n{EMPTY_INIT_CMD}" if cmd_str else EMPTY_INIT_CMD

    async def initialize_repls(self) -> None:
        self._ensure_primitives()
        if self.init_repls:
            self.prewarm_configured = True
            tasks: list[Any] = []
            for hdr, count in self.init_repls.items():
                norm = hdr.strip()
                if norm == CANONICAL_MATHLIB_HEADER:
                    tasks.extend(self._enqueue_bg_warm_tier1_rank(heapq.heappop(self._tier1_free_ranks), startup_phase=True) for _ in range(min(count, self.tier1_max)) if self._tier1_free_ranks)
                elif norm == "":
                    for _ in range(min(count, self.tier2a_max)):
                        self._tier2a_warming += 1
                        tasks.append(self._bg_warm_tier2a(startup_phase=True))
            if tasks:
                await asyncio.gather(*tasks, return_exceptions=True)
            self._ensure_standby_replenished()
            return

        if get_env("LEAN_SERVER_PREWARM_WAVE1", "1" if (self.max_repls >= 16 or self.tier1_min < self.tier1_max) else "0") == "1":
            self.prewarm_configured = True
            if self.tier1_min >= 1 and self._tier1_free_ranks:
                self._wave2_pending = self.tier1_min > 1
                self._enqueue_bg_warm_tier1_rank(heapq.heappop(self._tier1_free_ranks), trigger_wave2=(self.tier1_min > 1), startup_phase=True)
            elif self.standby_target > 0:
                self._ensure_standby_replenished()
            for _ in range(min(2, self.tier2a_max) if self.tier1_min > 0 else 0):
                self._maybe_spawn_bg_2a(startup=True)
        elif self.standby_target > 0:
            self._ensure_standby_replenished()

        for raw_h in (get_env("LEAN_SERVER_WARM_HEADERS", "") or "").split(";"):
            if (h := raw_h.strip()) and h != CANONICAL_MATHLIB_HEADER and (len(self._tier2b_idle_lru) + len(self._tier2b_busy) + self._tier2b_soft_cancelling() + self._tier2b_warming) < self.tier2b_max:
                self._tier2b_warming += 1
                self._spawn_bg(self._warm_and_park_2b(h))

    def _maybe_launch_wave2(self) -> None:
        if not self._wave2_pending or self._wave2_started or self._shutting_down or self._draining:
            return
        self._wave2_started = True
        self._wave2_pending = False
        target = min(_env_int("LEAN_SERVER_PREWARM_TARGET", self.tier1_min), self.tier1_max)
        for _ in range(max(0, target - self._planned_tier1_count())):
            if not self._tier1_free_ranks:
                break
            self._enqueue_bg_warm_tier1_rank(heapq.heappop(self._tier1_free_ranks), startup_phase=True)

    async def _warm_aux(self, header: str, init_code: str, tier: str, timeout: float, counter_attr: str, startup_phase: bool = False) -> Repl | None:
        try:
            repl, fail = await self._create_and_prep_worker(header=header, init_code=init_code, tier=tier, timeout=timeout, startup_phase=startup_phase)
        except Exception:
            repl, fail = None, None
        finally:
            setattr(self, counter_attr, max(0, getattr(self, counter_attr) - 1))
        if self._shutting_down or self._draining or repl is None or fail is not None:
            if repl is not None:
                await repl.close()
            return None
        return repl

    async def _warm_and_park_2b(self, canonical_header: str) -> None:
        if (repl := await self._warm_aux(canonical_header, canonical_header, WorkerRole.FALLBACK, 120.0, "_tier2b_warming")) is not None and not self._wake_next_tier2b_waiter(repl):
            self._park_tier2b_idle(repl)

    async def _run_warmup_probe(self, repl: Repl, tag: str, code: str, timeout: float) -> Any:
        try:
            resp = (await repl.send_raw_dict(f"{tag}-{repl.uuid.hex[:8]}", code, timeout))[0]
        except (TimeoutError, asyncio.TimeoutError, asyncio.CancelledError) as exc:
            await repl.close()
            if isinstance(exc, asyncio.CancelledError):
                raise
            raise ReplError(f"Tier-1 {tag} probe timed out / desynced: {exc}") from exc
        except Exception as exc:
            await repl.close()
            raise ReplError(f"REPL failed during {tag} probe: {exc}") from exc
        finally:
            repl.user_queries = 0
        if not repl.is_running or repl.protocol_violation or repl.retire_requested:
            await repl.close()
            raise ReplError(f"REPL unhealthy after {tag} probe")
        return resp

    async def _create_and_prep_worker(self, *, header: str, init_code: str, tier: str, timeout: float, debug: bool = False, core_rank: int | None = None, cpu_core: int | None = None, startup_phase: bool = False) -> tuple[Repl | None, PrepFailure | None]:
        self._ensure_primitives()
        imp_sem = self._import_sem if (startup_phase or tier == "init") else self._runtime_import_sem
        assert imp_sem is not None
        await (imp_sem.acquire() if startup_phase else _acquire_sem(imp_sem, max(0.05, float(timeout)), "runtime import slot"))
        try:
            t_prep0 = monotonic()
            repl = Repl(header=header, max_repl_uses=self.max_repl_uses, launch_spec=self.launch_spec, tier=tier, core_rank=core_rank, cpu_core=cpu_core, anon_rss_max_kb=self.anon_rss_max_kb, hard_rss_max_kb=self.hard_rss_max_kb)
            uid = str(repl.uuid)
            try:
                await repl.start()
                self.metrics.direct_spawns_total += 1
                resp, elapsed, diag = await repl.send_raw_dict(f"prep-{repl.uuid.hex[:8]}", init_code, timeout, is_header=True, debug=debug)
            except TimeoutError:
                await repl.close()
                return None, PrepFailure(None, f"Lean REPL header command timed out in {timeout} seconds", timeout, uid, {"repl_uuid": uid})
            except BaseException as exc:
                await repl.close()
                if isinstance(exc, asyncio.CancelledError):
                    raise
                raise ReplError(f"Failed to initialize REPL: {exc}") from exc

            if _is_prep_error(resp):
                await repl.close()
                return None, PrepFailure(resp if isinstance(resp, dict) else {"message": str(resp)}, None, elapsed, uid, diag if debug else None)

            if header == CANONICAL_MATHLIB_HEADER and tier in ("mathlib", "standby"):
                try:
                    if not self._mathlib_closure_probed_live and get_env("LEAN_SERVER_PROBE_CLOSURE", "1") != "0":
                        c_resp = await self._run_warmup_probe(repl, "closure", _MATHLIB_CLOSURE_PROBE, min(15.0, max(2.0, timeout)))
                        for msg in (c_resp.get("messages") or [] if isinstance(c_resp, dict) else ()):
                            if isinstance(msg, dict) and "KIMINA_CLOSURE:" in (data := str(msg.get("data") or "")):
                                if mods := {m.strip() for m in data.split("KIMINA_CLOSURE:", 1)[1].split("\n", 1)[0].split(",") if m.strip()}:
                                    verified = (mods & self._disk_public_closure) if self._disk_public_closure else mods
                                    verified = (verified & self._closure_filter) if self._closure_filter else (verified | {"Mathlib", "Init"})
                                    self.mathlib_closure_modules, self._mathlib_closure_probed_live = frozenset(verified | {"Mathlib"}), True
                                    break
                    if repl.supports_ephemeral and get_env("LEAN_SERVER_WARMUP_ENV0", "1") != "0" and get_env("LEAN_SERVER_HYDRATE_MATHLIB", "1") != "0":
                        h_resp = await self._run_warmup_probe(repl, "hydrate", _ENV0_HYDRATION_PROBE, min(30.0, timeout))
                        if _is_prep_error(h_resp):
                            logger.warning("Warmup env:0 hydration probe reported Lean error on {}: {}", uid[:8], h_resp)
                    self._ewma_import_s = 0.8 * self._ewma_import_s + 0.2 * min(60.0, max(0.01, monotonic() - t_prep0))
                except BaseException:
                    await repl.close()
                    raise
            return repl, None
        finally:
            imp_sem.release()

    def _pop_live_standby(self) -> Repl | None:
        while self._standby_free:
            sb = self._standby_free.popleft()
            if sb.is_running and not sb.exhausted:
                return sb
            self._spawn_cleanup(sb.close())
        return None

    def _promote_standby(self, sb: Repl, rank: int, *, as_busy: bool, is_heavy: bool = False) -> Repl:
        self._consecutive_tier1_spawn_failures, sb.tier = 0, WorkerRole.TIER1
        sb.rebind_cpu(rank, self._rank_to_cpu(rank))
        self.metrics.standby_swaps_total += 1
        self._mark_t1_busy(sb, is_heavy=is_heavy) if as_busy else self._hand_off_or_park_tier1(sb)
        self._maybe_launch_wave2()
        self._ensure_standby_replenished()
        return sb

    def _ensure_standby_replenished(self) -> None:
        if not self._shutting_down and not self._draining and self.standby_target > 0:
            async def _warm_sb() -> None:
                if (repl := await self._warm_aux(CANONICAL_MATHLIB_HEADER, CANONICAL_MATHLIB_HEADER, WorkerRole.STANDBY, 120.0, "_standby_warming")) is not None:
                    if self._shutting_down or self._draining:
                        self._spawn_cleanup(repl.close())
                    elif self._tier1_waiter_heap and self._tier1_free_ranks and self._planned_tier1_count() < self.tier1_min:
                        self._promote_standby(repl, heapq.heappop(self._tier1_free_ranks), as_busy=False)
                    elif len(self._standby_free) < self.standby_target:
                        self._standby_free.append(repl)
                    else:
                        self._spawn_cleanup(repl.close())

            cur_sb = len(self._standby_free) + len(self._standby_busy_burst) + self._standby_soft_cancelling() + self._standby_warming
            for _ in range(max(0, self.standby_target - cur_sb)):
                self._standby_warming += 1
                self._spawn_bg(_warm_sb())

    def _try_swap_standby_into_rank(self, rank: int) -> bool:
        if (sb := self._pop_live_standby()) is None:
            self._ensure_standby_replenished()
            return False
        self._promote_standby(sb, rank, as_busy=False)
        return True

    def _enqueue_bg_warm_tier1_rank(self, rank: int, *, trigger_wave2: bool = False, startup_phase: bool = False, is_elastic_scale_up: bool = False) -> asyncio.Task[None]:
        self._tier1_bg_inflight += 1
        self._set_slot_state(rank, WorkerSlotState.WARMING_BG)
        return self._spawn_bg(self._bg_warm_tier1_rank(rank, trigger_wave2=trigger_wave2, startup_phase=startup_phase, is_elastic_scale_up=is_elastic_scale_up))

    def _dispatch_tier1_waiters_after_spawn_release(self, *, failed: bool = False) -> None:
        if self._shutting_down or self._draining:
            return
        self._prune_done_tier1_waiters()
        if not self._tier1_waiter_heap:
            return
        planned_t1 = self._planned_tier1_count()
        if failed and planned_t1 == 0 and self._consecutive_tier1_spawn_failures >= 3:
            self._scale_up_backoff_until = max(self._scale_up_backoff_until, monotonic() + 5.0)
            err = NoAvailableReplError("Tier-1 Mathlib REPL failed to start after 3 consecutive attempts")
            while self._tier1_waiter_heap:
                _, _, was_fast, w_fut = heapq.heappop(self._tier1_waiter_heap)
                if was_fast:
                    self._tier1_fast_waiters_count = max(0, self._tier1_fast_waiters_count - 1)
                if not w_fut.done():
                    w_fut.set_exception(err)
            return
        need_spawn = planned_t1 == 0 or (not failed and planned_t1 < self.tier1_min and len(self._tier1_waiter_heap) > self._tier1_bg_inflight + self._tier1_fg_inflight)
        if not need_spawn or not self._tier1_free_ranks:
            return
        if failed:
            delay_s = min(1.0, 0.15 * max(1, self._consecutive_tier1_spawn_failures))

            async def _retry() -> None:
                await asyncio.sleep(delay_s)
                if not self._shutting_down and not self._draining:
                    self._prune_done_tier1_waiters()
                    if self._tier1_waiter_heap and self._planned_tier1_count() == 0 and self._tier1_free_ranks:
                        self._fill_tier1_rank(heapq.heappop(self._tier1_free_ranks))

            self._spawn_bg(_retry())
        else:
            self._fill_tier1_rank(heapq.heappop(self._tier1_free_ranks))

    async def _bg_warm_tier1_rank(self, rank: int, *, trigger_wave2: bool = False, startup_phase: bool = False, is_elastic_scale_up: bool = False) -> None:
        cancelled_exc = False
        try:
            repl, fail = await self._create_and_prep_worker(header=CANONICAL_MATHLIB_HEADER, init_code=CANONICAL_MATHLIB_HEADER, tier=WorkerRole.TIER1, timeout=120.0, core_rank=rank, cpu_core=self._rank_to_cpu(rank), startup_phase=startup_phase)
        except Exception:
            repl, fail = None, None
        except BaseException:
            cancelled_exc = True
            self._set_slot_state(rank, WorkerSlotState.VACANT)
            heapq.heappush(self._tier1_free_ranks, rank)
            raise
        finally:
            self._tier1_bg_inflight = max(0, self._tier1_bg_inflight - 1)
            if cancelled_exc:
                self._dispatch_tier1_waiters_after_spawn_release(failed=False)

        if self._shutting_down or self._draining:
            self._set_slot_state(rank, WorkerSlotState.VACANT)
            if repl is not None:
                await repl.close()
            return

        if repl is None or fail is not None:
            self.metrics.warmup_failures_total += 1
            self._note_t1_spawn_fail(rank)
            if is_elastic_scale_up:
                self.metrics.scale_up_failures_total += 1
                self._scale_up_backoff_s = min(30.0, self._scale_up_backoff_s * 2.0) if self._scale_up_backoff_s > 0 else 5.0
                self._scale_up_backoff_until = monotonic() + self._scale_up_backoff_s
            if trigger_wave2 and self._wave2_pending and not self._wave2_started:
                if self._consecutive_tier1_spawn_failures < 3 and self._tier1_free_ranks:
                    delay_w1 = min(1.0, 0.2 * max(1, self._consecutive_tier1_spawn_failures))

                    async def _retry_wave1() -> None:
                        await asyncio.sleep(delay_w1)
                        if not self._shutting_down and not self._draining and self._wave2_pending and not self._wave2_started and self._tier1_free_ranks:
                            self._enqueue_bg_warm_tier1_rank(heapq.heappop(self._tier1_free_ranks), trigger_wave2=True, startup_phase=True)

                    self._spawn_bg(_retry_wave1())
                else:
                    self._wave2_pending = False
            self._dispatch_tier1_waiters_after_spawn_release(failed=True)
            return

        self._consecutive_tier1_spawn_failures = 0
        if is_elastic_scale_up:
            self._scale_up_backoff_s = self._scale_up_backoff_until = 0.0
        self._hand_off_or_park_tier1(repl)
        if trigger_wave2 or self._wave2_pending:
            self._maybe_launch_wave2()
        if startup_phase and not self._shutting_down and not self._draining:
            self._ensure_standby_replenished()

    def _retire_dead_free_worker(self, repl: Repl) -> None:
        if repl.core_rank is not None:
            r_dead, repl.core_rank = repl.core_rank, None
            self._set_slot_state(r_dead, WorkerSlotState.VACANT)
            if self._draining or self._shutting_down or not self._try_swap_standby_into_rank(r_dead):
                heapq.heappush(self._tier1_free_ranks, r_dead)
        self._spawn_cleanup(repl.close())

    def _try_pop_free_tier1(self, *, is_heavy: bool = False, prefix_anchor: int = 0, full_prefix: int = 0, preamble_ms: float = 0.0, leaf_ms: float = 0.0) -> Repl | None:
        use_prefix = self.prefix_affinity_active and prefix_anchor != 0
        while self._tier1_free_heap:
            top_rank, _, top_repl = self._tier1_free_heap[0]
            if not (top_repl.is_running and not top_repl.exhausted):
                heapq.heappop(self._tier1_free_heap)
                self._retire_dead_free_worker(top_repl)
                continue
            top_sib = self._sibling_rank.get(top_rank)
            if not use_prefix and (top_sib is None or top_sib not in self._busy_ranks):
                heapq.heappop(self._tier1_free_heap)
                return self._mark_t1_busy(top_repl, is_heavy=is_heavy)
            break
        if not self._tier1_free_heap:
            return None

        n_phys, best_idx, best_key, dead_indices = max(1, len(self.phys_cpus)), -1, None, []
        for idx, (rank, seq, repl) in enumerate(self._tier1_free_heap):
            if not (repl.is_running and not repl.exhausted):
                dead_indices.append(idx)
                continue
            sib = self._sibling_rank.get(rank)
            sib_tier = 0 if (sib is None or sib not in self._busy_ranks) else (1 if sib not in self._busy_heavy_ranks else 2)
            if use_prefix:
                warm_od = getattr(repl, "_warm_prefixes", None)
                alpha = 0.0 if (warm_od and full_prefix and full_prefix in warm_od) else (0.20 if (warm_od and prefix_anchor in warm_od) else 1.0)
                smt_pen = (0.18 * leaf_ms) if (rank >= n_phys and sib_tier > 0) else (0.08 * leaf_ms if sib_tier > 0 else 0.0)
                z = ((prefix_anchor ^ ((rank + 1) * 0x9E3779B97F4A7C15)) + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
                z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
                z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
                cand_key: tuple[Any, ...] = (round(alpha * preamble_ms + smt_pen, 3), -((z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF), sib_tier, rank, seq)
            else:
                cand_key = (sib_tier, rank, seq)
            if best_key is None or cand_key < best_key:
                best_key, best_idx = cand_key, idx

        if dead_indices:
            dead_set, dead_repls = set(dead_indices), [self._tier1_free_heap[i][2] for i in dead_indices]
            chosen = self._tier1_free_heap[best_idx][2] if best_idx >= 0 else None
            self._tier1_free_heap = [e for i, e in enumerate(self._tier1_free_heap) if i not in dead_set and e[2] is not chosen]
            heapq.heapify(self._tier1_free_heap)
            for dr in dead_repls:
                self._retire_dead_free_worker(dr)
            return self._mark_t1_busy(chosen, is_heavy=is_heavy) if chosen is not None else None

        if best_idx <= 0:
            return self._mark_t1_busy(heapq.heappop(self._tier1_free_heap)[2], is_heavy=is_heavy)
        chosen_repl, last_entry = self._tier1_free_heap[best_idx][2], self._tier1_free_heap.pop()
        if best_idx < len(self._tier1_free_heap):
            self._tier1_free_heap[best_idx] = last_entry
            heapq.heapify(self._tier1_free_heap)
        return self._mark_t1_busy(chosen_repl, is_heavy=is_heavy)

    def _hand_off_or_park_tier1(self, repl: Repl) -> None:
        if self._shutting_down:
            self._spawn_cleanup(repl.close())
            return
        while self._tier1_waiter_heap:
            _, _, was_fast, fut = heapq.heappop(self._tier1_waiter_heap)
            if was_fast:
                self._tier1_fast_waiters_count = max(0, self._tier1_fast_waiters_count - 1)
            if not fut.done():
                fut.set_result(self._mark_t1_busy(repl, is_heavy=not was_fast))
                if not self._tier1_waiter_heap:
                    self._saturated_since = 0.0
                return
        if repl.core_rank is None:
            if self._tier1_free_ranks:
                new_rank = heapq.heappop(self._tier1_free_ranks)
                repl.rebind_cpu(new_rank, self._rank_to_cpu(new_rank))
            else:
                self._spawn_cleanup(repl.close())
                return
        self._saturated_since = repl.busy_since = 0.0
        repl.idle_since, self._heap_seq = monotonic(), self._heap_seq + 1
        self._set_slot_state(repl.core_rank, WorkerSlotState.IDLE)
        heapq.heappush(self._tier1_free_heap, (repl.core_rank, self._heap_seq, repl))

    def _new_waiter(self, deadline: float, timeout: float) -> tuple[asyncio.Future[Any], float, float]:
        now = monotonic()
        if (rem := deadline - now) <= 0:
            raise QueueTimeoutError(f"Timed out after {timeout}s")
        return asyncio.get_running_loop().create_future(), rem, now

    async def _await_waiter(self, fut: asyncio.Future[Any], rem: float, on_orphan: Callable[[Any], None], timeout_msg: str) -> Any:
        try:
            return await asyncio.wait_for(fut, timeout=rem)
        except (asyncio.TimeoutError, asyncio.CancelledError) as exc:
            if fut.done() and not fut.cancelled() and fut.exception() is None:
                on_orphan(fut.result())
            if isinstance(exc, asyncio.CancelledError):
                raise
            raise QueueTimeoutError(timeout_msg) from None

    async def acquire_mathlib_repl(self, timeout: float, debug: bool = False, *, is_fast_lane: bool = True, cost_offset_sec: float = 0.0, prefix_anchor: int = 0, full_prefix: int = 0, preamble_ms: float = 0.0, leaf_ms: float = 0.0, queue_timeout: float | None = None) -> tuple[Repl | None, PrepFailure | None]:
        self._ensure_primitives()
        if self._shutting_down:
            raise ServerDrainingError("Server shutting down")
        self._prune_done_tier1_waiters()
        is_heavy = not is_fast_lane
        q_wait = float(queue_timeout) if queue_timeout is not None else max(self.max_wait, float(timeout))
        deadline = monotonic() + max(0.01, q_wait)
        pop_free = lambda: self._try_pop_free_tier1(is_heavy=is_heavy, prefix_anchor=prefix_anchor, full_prefix=full_prefix, preamble_ms=preamble_ms, leaf_ms=leaf_ms)
        can_use_free = not (is_heavy and self.fast_lane_reserve > 0 and self._tier1_fast_waiters_count > 0 and len(self._tier1_free_heap) <= self.fast_lane_reserve and not self._tier1_free_ranks and self._tier1_bg_inflight == 0)
        if can_use_free and (hit := pop_free()) is not None:
            return hit, None

        if self._tier1_free_ranks and not self._draining:
            planned_t1 = self._planned_tier1_count()
            if planned_t1 == 0 or (not self.prewarm_configured and planned_t1 < self.tier1_min):
                rank = heapq.heappop(self._tier1_free_ranks)
                self._set_slot_state(rank, WorkerSlotState.WARMING_FG)
                if planned_t1 >= self.tier1_min:
                    self.metrics.scale_ups_total += 1
                    self._last_scale_up_ts = monotonic()
                if (sb := self._pop_live_standby()) is not None:
                    return self._promote_standby(sb, rank, as_busy=True, is_heavy=is_heavy), None
                self._tier1_fg_inflight += 1
                spawn_released, spawn_failed = False, False
                try:
                    repl, fail = await self._create_and_prep_worker(header=CANONICAL_MATHLIB_HEADER, init_code=CANONICAL_MATHLIB_HEADER, tier=WorkerRole.TIER1, timeout=max(0.05, deadline - monotonic()), debug=debug, core_rank=rank, cpu_core=self._rank_to_cpu(rank))
                    if repl is None or fail is not None:
                        self._note_t1_spawn_fail(rank)
                        spawn_released = spawn_failed = True
                except BaseException as exc:
                    spawn_released = True
                    if isinstance(exc, Exception) and not isinstance(exc, NoAvailableReplError):
                        self._note_t1_spawn_fail(rank)
                        spawn_failed = True
                    else:
                        self._set_slot_state(rank, WorkerSlotState.VACANT)
                        heapq.heappush(self._tier1_free_ranks, rank)
                    raise
                finally:
                    self._tier1_fg_inflight = max(0, self._tier1_fg_inflight - 1)
                    if spawn_released:
                        self._dispatch_tier1_waiters_after_spawn_release(failed=spawn_failed)
                if repl is None or fail is not None:
                    return None, fail
                self._consecutive_tier1_spawn_failures = 0
                self._ensure_standby_replenished()
                return self._mark_t1_busy(repl, is_heavy=is_heavy), None

            if planned_t1 < self.tier1_min:
                if self._fill_tier1_rank(heapq.heappop(self._tier1_free_ranks)) and can_use_free and (hit := pop_free()) is not None:
                    return hit, None
            elif planned_t1 < self.tier1_max and self._maybe_trigger_scale_up(extra_arriving=1, max_batch_spawns=1) > 0 and can_use_free and (hit := pop_free()) is not None:
                return hit, None

        now_s = monotonic()
        if is_fast_lane and self._standby_free and self._tier1_busy and all((now_s - r.busy_since) >= 0.12 for r in self._tier1_busy if r.busy_since > 0):
            if (sb := self._pop_live_standby()) is not None:
                sb.tier, sb.busy_since = WorkerRole.BURST, monotonic()
                self._standby_busy_burst.add(sb)
                self.metrics.fast_lane_bursts_total += 1
                self._ensure_standby_replenished()
                return sb, None

        fut, rem, now = self._new_waiter(deadline, q_wait)
        setattr(fut, "_enqueued_at", now)
        if not self._tier1_free_heap and self._saturated_since == 0.0:
            self._saturated_since = now
        self._heap_seq, self._tier1_fast_waiters_count = self._heap_seq + 1, self._tier1_fast_waiters_count + int(is_fast_lane)
        heapq.heappush(self._tier1_waiter_heap, (now + cost_offset_sec, self._heap_seq, is_fast_lane, fut))
        return await self._await_waiter(fut, rem, lambda c: (self._pop_from_busy(c), self._hand_off_or_park_tier1(c)), f"Timed out after {q_wait}s while waiting for a Mathlib REPL"), None

    async def _bg_warm_tier2a(self, *, startup_phase: bool = False) -> None:
        repl = await self._warm_aux("", self._tier2a_init_command(), WorkerRole.INIT, 30.0, "_tier2a_warming", startup_phase=startup_phase)
        if repl is not None:
            self._tier2a_consecutive_failures = 0
            self._hand_off_or_park_tier2a(repl)
            return
        if self._shutting_down or self._draining:
            return
        self._prune_tier2a_waiters()
        if self._tier2a_waiters and (len(self._tier2a_free) + len(self._tier2a_busy) + self._tier2a_soft_cancelling() + self._tier2a_warming) == 0:
            self._tier2a_consecutive_failures += 1
            if self._tier2a_consecutive_failures >= 3:
                err = NoAvailableReplError("Tier-2a Init REPL failed to start after 3 consecutive attempts")
                while self._tier2a_waiters:
                    fut = self._tier2a_waiters.popleft()
                    if not fut.done():
                        fut.set_exception(err)
            else:
                self._maybe_spawn_bg_2a()

    def _hand_off_or_park_tier2a(self, repl: Repl) -> None:
        if self._shutting_down:
            self._spawn_cleanup(repl.close())
            return
        while self._tier2a_waiters:
            if not (fut := self._tier2a_waiters.popleft()).done():
                self._tier2a_busy.add(repl)
                fut.set_result(repl)
                return
        self._tier2a_free.append(repl)

    async def acquire_init_repl(self, timeout: float, debug: bool = False, *, queue_timeout: float | None = None) -> tuple[Repl | None, PrepFailure | None]:
        self._ensure_primitives()
        if self._shutting_down:
            raise ServerDrainingError("Server shutting down")
        q_wait = float(queue_timeout) if queue_timeout is not None else max(self.max_wait, float(timeout))
        deadline = monotonic() + max(0.01, q_wait)
        while self._tier2a_free:
            repl = self._tier2a_free.pop()
            if repl.is_running and not repl.exhausted:
                self._tier2a_busy.add(repl)
                return repl, None
            self._spawn_cleanup(repl.close())
        self._prune_tier2a_waiters()
        cur_2a = len(self._tier2a_free) + len(self._tier2a_busy) + self._tier2a_soft_cancelling() + self._tier2a_warming
        if not self._draining and len(self._tier2a_waiters) >= self._tier2a_warming and cur_2a < self.tier2a_max:
            self._tier2a_warming, ok_2a = self._tier2a_warming + 1, False
            try:
                repl, fail = await self._create_and_prep_worker(header="", init_code=self._tier2a_init_command(), tier=WorkerRole.INIT, timeout=max(0.05, deadline - monotonic()), debug=debug)
                ok_2a = repl is not None and fail is None
            finally:
                self._tier2a_warming = max(0, self._tier2a_warming - 1)
                self._prune_tier2a_waiters()
                if not ok_2a and not self._shutting_down and not self._draining and self._tier2a_waiters:
                    self._maybe_spawn_bg_2a()
            if repl is None or fail is not None:
                return None, fail
            self._tier2a_consecutive_failures = 0
            self._tier2a_busy.add(repl)
            return repl, None
        fut, rem, _ = self._new_waiter(deadline, q_wait)
        self._tier2a_waiters.append(fut)
        return await self._await_waiter(fut, rem, lambda c: (self._tier2a_busy.discard(c), self._hand_off_or_park_tier2a(c)), f"Timed out after {q_wait}s waiting for Init REPL"), None

    def _wake_next_tier2b_waiter(self, released_repl: Repl | None) -> bool:
        self._prune_tier2b_waiters()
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
        if self._shutting_down:
            self._spawn_cleanup(repl.close())
            return
        self._tier2b_free_by_hdr.setdefault(repl.header, []).append(repl)
        self._tier2b_idle_lru[repl.uuid] = repl
        self._tier2b_idle_lru.move_to_end(repl.uuid)

    def _unlink_tier2b_idle(self, repl: Repl) -> None:
        self._tier2b_idle_lru.pop(repl.uuid, None)
        if (bucket := self._tier2b_free_by_hdr.get(repl.header)) and repl in bucket:
            bucket.remove(repl)
            if not bucket:
                self._tier2b_free_by_hdr.pop(repl.header, None)

    def _pop_tier2b_idle_matching(self, header: str) -> Repl | None:
        bucket = self._tier2b_free_by_hdr.get(header)
        while bucket:
            repl = bucket.pop()
            self._tier2b_idle_lru.pop(repl.uuid, None)
            if not bucket:
                self._tier2b_free_by_hdr.pop(header, None)
            if repl.is_running and not repl.exhausted:
                return repl
            self._spawn_cleanup(repl.close())
        return None

    async def acquire_fallback_repl(self, canonical_header: str, timeout: float, debug: bool = False, *, queue_timeout: float | None = None) -> tuple[Repl | None, PrepFailure | None]:
        self._ensure_primitives()
        if self._shutting_down:
            raise ServerDrainingError("Server shutting down")
        q_wait = float(queue_timeout) if queue_timeout is not None else max(self.max_wait, float(timeout))
        deadline = monotonic() + max(0.01, q_wait)
        while True:
            if (hit := self._pop_tier2b_idle_matching(canonical_header)) is not None:
                self._tier2b_busy.add(hit)
                return hit, None
            if (inflight_init := self._tier2b_inflight_init.get(canonical_header)) is not None and not inflight_init.done():
                try:
                    init_fail = await asyncio.wait_for(asyncio.shield(inflight_init), timeout=max(0.01, deadline - monotonic()))
                except asyncio.TimeoutError:
                    raise QueueTimeoutError(f"Timed out after {q_wait}s waiting for header init") from None
                if init_fail is not None:
                    return None, init_fail
                continue
            cur_2b = len(self._tier2b_idle_lru) + len(self._tier2b_busy) + self._tier2b_soft_cancelling() + self._tier2b_warming
            if cur_2b < self.tier2b_max:
                break
            if self._tier2b_idle_lru:
                _, oldest = self._tier2b_idle_lru.popitem(last=False)
                self._unlink_tier2b_idle(oldest)
                self._spawn_cleanup(oldest.close())
                break
            fut, rem, _ = self._new_waiter(deadline, q_wait)
            self._tier2b_waiters.append((canonical_header, fut))

            def _reclaim_2b(c: Any) -> None:
                if c is not None:
                    self._tier2b_busy.discard(c)
                    if not self._wake_next_tier2b_waiter(c):
                        self._park_tier2b_idle(c)
                else:
                    self._wake_next_tier2b_waiter(None)

            if (handed := await self._await_waiter(fut, rem, _reclaim_2b, f"Timed out after {q_wait}s waiting for fallback REPL")) is not None:
                return handed, None

        init_fut: asyncio.Future[PrepFailure | None] | None = None
        if canonical_header not in self._tier2b_inflight_init:
            init_fut = self._tier2b_inflight_init[canonical_header] = asyncio.get_running_loop().create_future()
            init_fut.add_done_callback(lambda f: None if f.cancelled() else f.exception() and None)
        self._tier2b_warming += 1
        try:
            repl, fail = await self._create_and_prep_worker(header=canonical_header, init_code=canonical_header, tier=WorkerRole.FALLBACK, timeout=min(float(timeout), max(0.05, deadline - monotonic())), debug=debug)
        except BaseException as exc:
            if init_fut is not None and not init_fut.done():
                init_fut.set_result(None) if isinstance(exc, asyncio.CancelledError) else init_fut.set_exception(exc)
            self._wake_next_tier2b_waiter(None)
            raise
        finally:
            self._tier2b_warming = max(0, self._tier2b_warming - 1)
            if init_fut is not None and self._tier2b_inflight_init.get(canonical_header) is init_fut:
                del self._tier2b_inflight_init[canonical_header]
        if init_fut is not None and not init_fut.done():
            init_fut.set_result(fail)
        if repl is None or fail is not None:
            self._wake_next_tier2b_waiter(None)
            return None, fail
        self._tier2b_busy.add(repl)
        return repl, None

    async def run_whole_file_fresh(self, *, snippet_id: str, code: str, timeout: float, infotree: Any | None = None, debug: bool = False, include_decls: bool = False, max_heartbeats: int | None = None, queue_timeout: float | None = None, on_exec_start: Callable[[], None] | None = None) -> tuple[Any, float, Any]:
        self._ensure_primitives()
        if self._shutting_down:
            raise ServerDrainingError("Server shutting down")
        assert self._oneshot_sem is not None
        q_wait = float(queue_timeout) if queue_timeout is not None else max(self.max_wait, float(timeout))
        await _acquire_sem(self._oneshot_sem, q_wait, "oneshot slot")
        try:
            if on_exec_start is not None:
                on_exec_start()
            repl = Repl(header="", max_repl_uses=1, launch_spec=self.launch_spec, tier=WorkerRole.ONESHOT, anon_rss_max_kb=self.anon_rss_max_kb, hard_rss_max_kb=self.hard_rss_max_kb)
            try:
                await repl.start()
                self.metrics.direct_spawns_total += 1
                return await repl.send_raw_dict(snippet_id, code, float(timeout), infotree=infotree, debug=debug, force_no_env=True, include_decls=include_decls, max_heartbeats=max_heartbeats)
            finally:
                await repl.close()
        finally:
            self._oneshot_sem.release()

    def _pop_from_busy(self, repl: Repl) -> bool:
        s = {WorkerRole.TIER1: self._tier1_busy, WorkerRole.BURST: self._standby_busy_burst, WorkerRole.INIT: self._tier2a_busy, WorkerRole.FALLBACK: self._tier2b_busy}.get(repl.tier)
        if s is None or repl not in s:
            return False
        s.discard(repl)
        if repl.tier == WorkerRole.TIER1 and repl.core_rank is not None:
            self._busy_ranks.discard(repl.core_rank)
            self._busy_heavy_ranks.discard(repl.core_rank)
        return True

    def _park_repl(self, repl: Repl) -> None:
        repl.busy_since = 0.0
        if repl.tier == WorkerRole.TIER1:
            self._hand_off_or_park_tier1(repl)
        elif repl.tier == WorkerRole.BURST:
            repl.tier = WorkerRole.STANDBY
            if not self._shutting_down and not self._draining and len(self._standby_free) < self.standby_target:
                self._standby_free.append(repl)
            else:
                self._spawn_cleanup(repl.close())
        elif repl.tier == WorkerRole.INIT:
            self._hand_off_or_park_tier2a(repl)
        elif repl.tier == WorkerRole.FALLBACK:
            if not self._wake_next_tier2b_waiter(repl):
                self._park_tier2b_idle(repl)
        else:
            self._spawn_cleanup(repl.close())

    async def release_repl(self, repl: Repl) -> None:
        has_unread = repl.has_unread_stdout_bytes()
        if has_unread:
            repl.request_retire("protocol")
            self.metrics.protocol_violations_total += 1
        if self._shutting_down or not repl.is_running or repl.exhausted or has_unread:
            self._note_recycle_reason(repl)
            await self.destroy_repl(repl, reason="recycle")
        elif repl.tier not in (WorkerRole.TIER1, WorkerRole.BURST, WorkerRole.INIT, WorkerRole.FALLBACK):
            await repl.close()
        elif self._pop_from_busy(repl):
            self._park_repl(repl)

    def _release_destroyed_slot(self, repl: Repl, *, was_active: bool) -> None:
        if repl.tier == WorkerRole.TIER1 and was_active and repl.core_rank is not None:
            rank, repl.core_rank = repl.core_rank, None
            self._busy_ranks.discard(rank)
            self._busy_heavy_ranks.discard(rank)
            self._set_slot_state(rank, WorkerSlotState.VACANT)
            if not self._shutting_down and not self._draining and (bool(self._tier1_waiter_heap) or (self.prewarm_configured and self._planned_tier1_count() < self.tier1_min)):
                self._fill_tier1_rank(rank)
            else:
                heapq.heappush(self._tier1_free_ranks, rank)
        elif repl.tier == WorkerRole.BURST:
            self._ensure_standby_replenished()
        elif repl.tier == WorkerRole.INIT:
            self._prune_tier2a_waiters()
            if not self._shutting_down and not self._draining and (self._tier2a_waiters or (self.prewarm_configured and (len(self._tier2a_free) + len(self._tier2a_busy) + self._tier2a_soft_cancelling() + self._tier2a_warming) == 0)):
                self._maybe_spawn_bg_2a()
        elif repl.tier == WorkerRole.FALLBACK:
            self._unlink_tier2b_idle(repl)
            if not self._shutting_down:
                self._wake_next_tier2b_waiter(None)

    def _record_abort_reason(self, reason: str) -> None:
        self.metrics.timeouts_total += int(reason == "timeout")
        self.metrics.cancelled_total += int(reason == "cancelled")

    async def abort_inflight_repl(self, repl: Repl, *, reason: str = "timeout") -> None:
        if self._shutting_down or not repl.can_attempt_soft_cancel():
            await self.destroy_repl(repl, reason=reason)
            return
        self._record_abort_reason(reason)
        was_active = self._pop_from_busy(repl)
        if not was_active or not repl.send_cancel_signal():
            self.metrics.soft_cancels_escalated_total += 1
            self.metrics.kills_total += 1
            self._release_destroyed_slot(repl, was_active=was_active)
            self._spawn_cleanup(repl.close())
            return
        if repl.tier == WorkerRole.TIER1:
            self._set_slot_state(repl.core_rank, WorkerSlotState.SOFT_CANCELLING)
        self._soft_cancelling_repls.add(repl)

        async def _finish() -> None:
            try:
                recovered = await repl.await_soft_cancel_drain(self.cancel_grace_s)
            except BaseException:
                recovered = False
            finally:
                self._soft_cancelling_repls.discard(repl)
            if self._shutting_down:
                self._set_slot_state(repl.core_rank, WorkerSlotState.CLOSED)
                self._spawn_cleanup(repl.close())
                return
            if recovered:
                self.metrics.soft_cancels_succeeded_total += 1
                if repl.is_running and not repl.exhausted:
                    self._park_repl(repl)
                    return
                self._note_recycle_reason(repl)
            else:
                self.metrics.protocol_violations_total += int(bool(repl.protocol_violation))
                self.metrics.soft_cancels_escalated_total += 1
                self.metrics.kills_total += 1
            self._release_destroyed_slot(repl, was_active=True)
            self._spawn_cleanup(repl.close())

        self._spawn_bg(_finish())

    async def destroy_repl(self, repl: Repl, *, reason: str = "kill") -> None:
        self.metrics.protocol_violations_total += int(bool(repl.protocol_violation))
        self._record_abort_reason(reason)
        self.metrics.kills_total += int(reason in ("timeout", "cancelled", "kill"))
        self._release_destroyed_slot(repl, was_active=self._pop_from_busy(repl))
        self._spawn_cleanup(repl.close())

    async def cleanup(self) -> None:
        self._draining = True
        self._shutting_down = True
        self.lifecycle = PoolLifecycle.STOPPED
        if self._reaper_task is not None:
            self._reaper_task.cancel()
            try:
                await self._reaper_task
            except asyncio.CancelledError:
                pass
            self._reaper_task = None

        to_close: list[Repl] = [*(x[2] for x in self._tier1_free_heap), *self._tier2b_idle_lru.values()]
        for coll in (self._tier1_busy, self._soft_cancelling_repls, self._standby_free, self._standby_busy_burst, self._tier2a_free, self._tier2a_busy, self._tier2b_busy):
            to_close.extend(coll)
            coll.clear()
        for coll in (self._tier1_free_heap, self._busy_ranks, self._busy_heavy_ranks, self._tier2b_idle_lru, self._tier2b_free_by_hdr):
            coll.clear()
        for r_idx in range(len(self._tier1_slots)):
            self._tier1_slots[r_idx] = WorkerSlotState.CLOSED
        drain_err = ServerDrainingError("Server shutting down")
        for fut in [*(w[3] for w in self._tier1_waiter_heap), *self._tier2a_waiters, *(w[1] for w in self._tier2b_waiters)]:
            if not fut.done():
                fut.add_done_callback(lambda f: None if f.cancelled() else f.exception() and None)
                fut.set_exception(drain_err)
        for q in (self._tier1_waiter_heap, self._tier2a_waiters, self._tier2b_waiters):
            q.clear()
        for init_fut in list(self._tier2b_inflight_init.values()):
            if not init_fut.done():
                init_fut.set_exception(drain_err)
        self._tier2b_inflight_init.clear()
        self._tier1_fast_waiters_count = 0
        if bg := list(self._bg_tasks):
            for t in bg:
                if not t.done():
                    t.cancel()
            await asyncio.gather(*bg, return_exceptions=True)
        if to_close:
            await asyncio.gather(*(r.close() for r in to_close), return_exceptions=True)
        deadline = monotonic() + 10.0
        while self._cleanup_tasks:
            pending = list(self._cleanup_tasks)
            rem = max(0.1, deadline - monotonic())
            try:
                await asyncio.wait_for(asyncio.gather(*pending, return_exceptions=True), timeout=rem)
            except asyncio.TimeoutError:
                break
            if monotonic() >= deadline:
                break

    def _all_live_groups(self) -> tuple[tuple[str, list[Repl]], ...]:
        return (("ready", [x[2] for x in self._tier1_free_heap]), ("busy", list(self._tier1_busy)), ("soft_cancelling", list(self._soft_cancelling_repls)), ("standby", list(self._standby_free)), ("burst_busy", list(self._standby_busy_burst)), ("ready", list(self._tier2a_free)), ("busy", list(self._tier2a_busy)), ("idle", list(self._tier2b_idle_lru.values())), ("busy", list(self._tier2b_busy)))

    def stats_snapshot(self) -> dict[str, Any]:
        lat_sorted = sorted(self._latency_ring_ms)
        n_lat = len(lat_sorted)
        pct = lambda p: round(lat_sorted[min(n_lat - 1, max(0, int(round(p * (n_lat - 1)))))], 3) if n_lat else 0.0
        anon_rss_kb = sum(r.last_anon_rss_kb for st_name, grp in self._all_live_groups() if st_name != "soft_cancelling" for r in grp)
        cum, buckets = 0, []
        for idx, bound in enumerate(_HIST_BOUNDS_SEC):
            cum += self._hist_buckets[idx]
            buckets.append((str(bound), cum))
        buckets.append(("+Inf", cum + self._hist_buckets[-1]))
        return {
            "profile": self.profile, "smt_enabled": bool(self.smt_cpus), "lifecycle": self.lifecycle.value, "draining": bool(self._draining), "cleanup_tasks": len(self._cleanup_tasks), "tier1_closure_hits_total": self.metrics.tier1_closure_hits_total,
            "tier1_mathlib": {"min": self.tier1_min, "max": self.tier1_max, "free": len(self._tier1_free_heap), "busy": len(self._tier1_busy), "soft_cancelling": sum(1 for r in self._soft_cancelling_repls if r.tier == WorkerRole.TIER1), "free_ranks": len(self._tier1_free_ranks), "bg_warming": self._tier1_bg_inflight, "fg_warming": self._tier1_fg_inflight, "waiters": len(self._tier1_waiter_heap), "ewma_exec_ms": round(self._ewma_exec_s * 1000.0, 2), "ewma_import_ms": round(self._ewma_import_s * 1000.0, 2), "idle_ttl_s": self.idle_ttl_s},
            "standby_mathlib": {"target": self.standby_target, "ready": len(self._standby_free), "burst_busy": len(self._standby_busy_burst), "warming": self._standby_warming},
            "tier2a_init": {"max": self.tier2a_max, "free": len(self._tier2a_free), "busy": len(self._tier2a_busy), "warming": self._tier2a_warming, "waiters": len(self._tier2a_waiters)},
            "tier2b_fallback": {"max": self.tier2b_max, "idle": len(self._tier2b_idle_lru), "distinct_headers": len(self._tier2b_free_by_hdr), "busy": len(self._tier2b_busy), "warming": self._tier2b_warming, "waiters": len(self._tier2b_waiters)},
            "admission": {"queued_snippets": self._queued_snippets, "queued_bytes": self._queued_bytes, "max_queued_snippets": self.max_queued_snippets, "max_queued_bytes": self.max_queued_bytes, "active_batches": self._active_batches},
            "counters": dict(vars(self.metrics)),
            "memory": {"tracked_anon_rss_mb": round(anon_rss_kb / 1024.0, 2), "anon_rss_watermark_mb": round(self.anon_rss_max_kb / 1024.0, 2), "hard_rss_max_mb": round(self.hard_rss_max_kb / 1024.0, 2)},
            "latency_ms": {"samples": n_lat, "p50_ms": pct(0.50), "p95_ms": pct(0.95), "p99_ms": pct(0.99)},
            "latency_histogram": {"buckets": buckets, "sum_seconds": round(self._hist_sum_sec, 6), "count": self._hist_count},
        }

    def active_workers_debug(self) -> list[dict[str, Any]]:
        now = monotonic()
        return [
            {"uuid": r.uuid.hex[:12], "pid": r.pid, "tier": getattr(r.tier, "value", str(r.tier)), "state": st_name, "repl_state": getattr(getattr(r, "state", None), "value", "unknown"), "core_rank": r.core_rank, "cpu_core": r.cpu_core, "uses": r.user_queries, "anon_rss_mb": round(r.last_anon_rss_kb / 1024.0, 2), "busy_ms": round((now - r.busy_since) * 1000.0, 1) if r.busy_since > 0 else 0.0, "header": r.header[:80]}
            for st_name, grp in self._all_live_groups() for r in grp
        ]
