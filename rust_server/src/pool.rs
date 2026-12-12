use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap, HashMap, HashSet, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use parking_lot::{Mutex, RwLock};
use serde::Serialize;
use tokio::sync::{oneshot, watch, Semaphore};
use tracing::warn;

use crate::cache::{summarize_lean_payload, InflightFlight};
use crate::env_probe::{set_process_tree_affinity, CpuTopology, ReplLaunchSpec, Settings};
use crate::lexer::{
    resolve_mathlib_closure_from_disk, validate_and_format_lean_options, OptionValue,
    PreambleHashes, CANONICAL_MATHLIB_HEADER,
};
use crate::repl::{ReplError, ReplWorker};

const HIST_BOUNDS_SEC: [f64; 16] = [
    0.002, 0.005, 0.01, 0.025, 0.05, 0.1, 0.25, 0.5, 1.0, 2.5, 5.0, 10.0, 30.0, 60.0, 120.0, 300.0,
];

const HYDRATION_PROBE_CMD: &str = concat!(
    "example (x y : ℝ) : (x + 2 * y) ^ 2 = x ^ 2 + 4 * x * y + 4 * y ^ 2 ∧ 4 * x * y ≤ (x + y) ^ 2 := ⟨by ring, by nlinarith [sq_nonneg (x - y)]⟩\n",
    "example (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 2 = x ∧ 0 ≤ Real.sqrt x := ⟨Real.sq_sqrt hx, Real.sqrt_nonneg x⟩\n",
    "example (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) : a * c ≤ b * d := by gcongr\n",
    "example (x : ℝ) (hx : x ≠ 0) : (1 : ℝ) / x + 1 / x = 2 / x ∧ (0 : ℝ) < x ^ 2 + 1 := ⟨by field_simp <;> ring, by positivity⟩\n",
    "example (z w : ℂ) : (z + 2 * w) * (z - 2 * w) = z ^ 2 - 4 * w ^ 2 := by ring\n",
    "open Polynomial in example (a : ℝ) (p : ℝ[X]) : (p * (X - C a)).eval a = 0 := by simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]\n",
    "example : Finset.sum (Finset.range 3) (fun i => i) = 3 ∧ (17 : ℚ) / 3 + 25 / 3 = 14 := ⟨by simp [Finset.sum_range_succ], by norm_num⟩\n",
    "example (n m : ℕ) (h : n < m) (a b : ℤ) : n + 1 ≤ m ∧ (3 • a + b) - (a + b) = 2 • a := ⟨by omega, by abel⟩\n",
    "example {G : Type*} [Group G] (g a : G) : (g * a * g⁻¹)⁻¹ = g * a⁻¹ * g⁻¹ := by group\n",
    "example {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (a : R) (x : M) (hx : x ∈ LinearMap.ker f) : a • x ∈ LinearMap.ker f := by\n  rw [LinearMap.mem_ker] at hx ⊢\n  simp [map_smul, hx]\n",
    "open Filter in open scoped Topology in example {α : Type*} [PseudoMetricSpace α] (u v w : α) {l : Filter α} {f : α → ℝ} {r : ℝ} (hf : Tendsto f l (𝓝 r)) : dist u w ≤ dist u v + dist v w ∧ Continuous (fun x : ℝ => x ^ 2 + 1) ∧ Tendsto f l (𝓝 r) := ⟨dist_triangle u v w, (continuous_pow 2).add continuous_const, hf⟩\n",
    "example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by aesop"
);

const CLOSURE_PROBE_CMD: &str = r#"
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let mods := env.header.moduleNames.map (·.toString)
  IO.println s!"KIMINA_CLOSURE:{String.intercalate "," mods.toList}"
"#;

#[inline]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e3779b97f4a7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

#[inline]
fn hrw_score(key_hash: u64, rank: usize) -> u64 {
    splitmix64(key_hash ^ splitmix64((rank as u64).wrapping_add(1)))
}

struct ScopeGuard<F: FnOnce()>(Option<F>);
impl<F: FnOnce()> ScopeGuard<F> {
    fn new(f: F) -> Self { Self(Some(f)) }
    fn disarm(&mut self) { self.0 = None; }
}
impl<F: FnOnce()> Drop for ScopeGuard<F> {
    fn drop(&mut self) { if let Some(f) = self.0.take() { f(); } }
}

struct OneshotGuard<T, F: FnOnce(T)> {
    rx: Option<oneshot::Receiver<T>>,
    on_orphan: Option<F>,
}
impl<T, F: FnOnce(T)> OneshotGuard<T, F> {
    fn new(rx: oneshot::Receiver<T>, on_orphan: F) -> Self {
        Self { rx: Some(rx), on_orphan: Some(on_orphan) }
    }
    async fn recv_timeout(mut self, dur: Duration) -> Option<T> {
        if dur.is_zero() {
            return None;
        }
        match tokio::time::timeout(dur, self.rx.as_mut().unwrap()).await {
            Ok(Ok(val)) => { self.rx = None; Some(val) }
            _ => None,
        }
    }
}
impl<T, F: FnOnce(T)> Drop for OneshotGuard<T, F> {
    fn drop(&mut self) {
        if let Some(mut rx) = self.rx.take() {
            rx.close();
            if let Ok(orphan) = rx.try_recv() {
                if let Some(f) = self.on_orphan.take() { f(orphan); }
            }
        }
    }
}

#[derive(Debug, Clone, Default, Serialize)]
struct PoolCounters {
    spawns_total: u64,
    spawn_failures_total: u64,
    direct_spawns_total: u64,
    kills_total: u64,
    timeouts_total: u64,
    cancelled_total: u64,
    soft_cancels_succeeded_total: u64,
    soft_cancels_escalated_total: u64,
    protocol_violations_total: u64,
    rss_recycles_total: u64,
    max_uses_recycles_total: u64,
    scale_ups_total: u64,
    idle_reaps_total: u64,
    standby_swaps_total: u64,
    fast_lane_bursts_total: u64,
    admission_rejects_total: u64,
    tier1_closure_hits_total: u64,
    prefix_affinity_hits_total: u64,
    group_cancels_total: u64,
    client_disconnects_total: u64,
}

#[derive(Debug, Clone)]
pub struct PrepFailure {
    pub raw_response: Option<Arc<Vec<u8>>>,
    pub error: String,
    pub elapsed_s: f64,
}
impl PrepFailure {
    fn err(error: impl Into<String>, elapsed_s: f64) -> Self {
        Self { raw_response: None, error: error.into(), elapsed_s }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct WorkerDebugInfo {
    pub uuid: String,
    pub pid: Option<u32>,
    pub tier: String,
    pub state: String,
    pub core_rank: Option<usize>,
    pub cpu_core: Option<usize>,
    pub uses: i64,
    pub anon_rss_mb: f64,
    pub busy_ms: f64,
    pub header: String,
}

#[derive(Debug, Clone)]
struct WorkerMeta {
    uuid: String,
    pid: Option<u32>,
    tier: String,
    state: &'static str,
    core_rank: Option<usize>,
    cpu_core: Option<usize>,
    uses: i64,
    anon_rss_kb: usize,
    busy_since: Option<Instant>,
    header: String,
}
impl WorkerMeta {
    fn from_worker(w: &ReplWorker, state: &'static str) -> Self {
        Self {
            uuid: w.uuid.clone(), pid: w.pid, tier: w.tier.clone(), state,
            core_rank: w.core_rank, cpu_core: w.cpu_core, uses: w.user_queries,
            anon_rss_kb: w.last_anon_rss_kb, busy_since: w.busy_since,
            header: w.header.chars().take(80).collect(),
        }
    }
}

struct Tier1Waiter {
    priority_key_us: u64,
    seq: u64,
    is_fast_lane: bool,
    tx: oneshot::Sender<Box<ReplWorker>>,
}
impl PartialEq for Tier1Waiter {
    fn eq(&self, other: &Self) -> bool { self.priority_key_us == other.priority_key_us && self.seq == other.seq }
}
impl Eq for Tier1Waiter {}
impl PartialOrd for Tier1Waiter {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(other)) }
}
impl Ord for Tier1Waiter {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        other.priority_key_us.cmp(&self.priority_key_us).then_with(|| other.seq.cmp(&self.seq))
    }
}

struct Tier2bWaiter {
    header: String,
    tx: oneshot::Sender<Option<Box<ReplWorker>>>,
}

pub struct AdmissionGuard {
    manager: Arc<PoolManager>,
    snippets: usize,
    bytes: usize,
}
impl Drop for AdmissionGuard {
    fn drop(&mut self) {
        let mut g = self.manager.state.lock();
        g.queued_snippets = g.queued_snippets.saturating_sub(self.snippets);
        g.queued_bytes = g.queued_bytes.saturating_sub(self.bytes);
    }
}

pub struct ActiveWorkerGuard {
    worker: Option<Box<ReplWorker>>,
    manager: Arc<PoolManager>,
    abort_reason: &'static str,
}
impl ActiveWorkerGuard {
    pub fn new(worker: Box<ReplWorker>, manager: Arc<PoolManager>) -> Self {
        Self { worker: Some(worker), manager, abort_reason: "cancelled" }
    }
    pub fn worker_mut(&mut self) -> Option<&mut ReplWorker> { self.worker.as_deref_mut() }
    pub fn worker_ref(&self) -> Option<&ReplWorker> { self.worker.as_deref() }
    pub fn set_abort_reason(&mut self, reason: &'static str) { self.abort_reason = reason; }
    pub fn take(mut self) -> Option<Box<ReplWorker>> { self.worker.take() }
}
impl Drop for ActiveWorkerGuard {
    fn drop(&mut self) {
        if let Some(w) = self.worker.take() {
            let (mgr, reason) = (Arc::clone(&self.manager), self.abort_reason);
            if let Ok(handle) = tokio::runtime::Handle::try_current() {
                handle.spawn(async move { mgr.abort_inflight_repl(w, reason).await; });
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GroupWinner {
    pub display_id: String,
    pub member_token: Option<u64>,
}

struct GroupEntry {
    cancel_tx: watch::Sender<Option<GroupWinner>>,
    active_count: usize,
}

#[derive(Default)]
struct GroupFlightState {
    active: HashMap<(String, String), GroupEntry>,
    recent_winners: HashMap<(String, String), (GroupWinner, Instant)>,
}
impl GroupFlightState {
    fn prune_recent(&mut self) {
        let now = Instant::now();
        self.recent_winners.retain(|_, (_, ts)| now.duration_since(*ts) < Duration::from_secs(15));
    }
}

pub struct GroupTicket {
    manager: Arc<PoolManager>,
    key: (String, String),
    pub rx: watch::Receiver<Option<GroupWinner>>,
    pub prior_winner: Option<String>,
}
impl Drop for GroupTicket {
    fn drop(&mut self) {
        let mut g = self.manager.groups.lock();
        if let Some(entry) = g.active.get_mut(&self.key) {
            entry.active_count = entry.active_count.saturating_sub(1);
            if entry.active_count == 0 { g.active.remove(&self.key); }
        }
    }
}

#[derive(Default)]
struct PoolInner {
    shutting_down: bool,
    wave2_settled: bool,

    tier1_free: Vec<Box<ReplWorker>>,
    tier1_busy_count: usize,
    busy_ranks: HashSet<usize>,
    busy_heavy_ranks: HashSet<usize>,
    tier1_free_ranks: BinaryHeap<Reverse<usize>>,
    tier1_bg_inflight: usize,
    tier1_fg_inflight: usize,
    tier1_waiters: BinaryHeap<Tier1Waiter>,
    tier1_fast_waiters: usize,
    heap_seq: u64,
    consecutive_spawn_failures: usize,

    standby_free: Vec<Box<ReplWorker>>,
    standby_busy_count: usize,
    standby_warming: usize,

    tier2a_free: Vec<Box<ReplWorker>>,
    tier2a_busy_count: usize,
    tier2a_warming: usize,
    tier2a_waiters: VecDeque<oneshot::Sender<Box<ReplWorker>>>,

    tier2b_idle: Vec<Box<ReplWorker>>,
    tier2b_busy_count: usize,
    tier2b_warming: usize,
    tier2b_waiters: VecDeque<Tier2bWaiter>,
    tier2b_inflight_init: HashMap<String, watch::Sender<Option<Result<(), PrepFailure>>>>,

    worker_meta: HashMap<String, WorkerMeta>,
    queued_snippets: usize,
    queued_bytes: usize,
    ewma_exec_s: f64,
    ewma_import_s: f64,
    latency_ring_ms: VecDeque<f64>,
    hist_buckets: [u64; 17],
    hist_sum_sec: f64,
    hist_count: u64,
    counters: PoolCounters,
}

impl PoolInner {
    fn set_meta(&mut self, w: &ReplWorker, state: &'static str) {
        self.worker_meta.insert(w.uuid.clone(), WorkerMeta::from_worker(w, state));
    }
    fn planned_tier1(&self) -> usize {
        self.tier1_free.len() + self.tier1_busy_count + self.tier1_bg_inflight + self.tier1_fg_inflight
    }
    fn mark_tier1_busy(&mut self, w: &mut ReplWorker, is_fast_lane: bool) {
        w.busy_since = Some(Instant::now());
        self.tier1_busy_count += 1;
        if let Some(r) = w.core_rank {
            self.busy_ranks.insert(r);
            if !is_fast_lane { self.busy_heavy_ranks.insert(r); }
        }
        self.set_meta(w, "busy");
    }
    fn pop_live_standby(&mut self, dead: &mut Vec<Box<ReplWorker>>) -> Option<Box<ReplWorker>> {
        while let Some(mut sb) = self.standby_free.pop() {
            if sb.is_running() && !sb.is_exhausted() { return Some(sb); }
            self.worker_meta.remove(&sb.uuid);
            dead.push(sb);
        }
        None
    }
    fn start_t2b_init(&mut self, header: &str) {
        self.tier2b_warming += 1;
        self.tier2b_inflight_init.insert(header.to_string(), watch::channel(None).0);
    }

    fn hand_off_or_park_tier1(&mut self, mut w: Box<ReplWorker>) {
        w.busy_since = None;
        if let Some(r) = w.core_rank {
            self.busy_ranks.remove(&r);
            self.busy_heavy_ranks.remove(&r);
        }
        while let Some(waiter) = self.tier1_waiters.pop() {
            if waiter.is_fast_lane { self.tier1_fast_waiters = self.tier1_fast_waiters.saturating_sub(1); }
            w.busy_since = Some(Instant::now());
            let (rank, meta) = (w.core_rank, WorkerMeta::from_worker(&w, "busy"));
            match waiter.tx.send(w) {
                Ok(()) => {
                    self.tier1_busy_count += 1;
                    if let Some(r) = rank {
                        self.busy_ranks.insert(r);
                        if !waiter.is_fast_lane { self.busy_heavy_ranks.insert(r); }
                    }
                    self.worker_meta.insert(meta.uuid.clone(), meta);
                    return;
                }
                Err(ret) => { w = ret; w.busy_since = None; }
            }
        }
        self.set_meta(&w, "ready");
        self.tier1_free.push(w);
    }

    fn hand_off_or_park_tier2a(&mut self, mut w: Box<ReplWorker>) {
        w.busy_since = None;
        while let Some(tx) = self.tier2a_waiters.pop_front() {
            w.busy_since = Some(Instant::now());
            let meta = WorkerMeta::from_worker(&w, "busy");
            match tx.send(w) {
                Ok(()) => {
                    self.tier2a_busy_count += 1;
                    self.worker_meta.insert(meta.uuid.clone(), meta);
                    return;
                }
                Err(ret) => { w = ret; w.busy_since = None; }
            }
        }
        self.set_meta(&w, "ready");
        self.tier2a_free.push(w);
    }

    fn pop_tier2b_matching(&mut self, header: &str, dead: &mut Vec<Box<ReplWorker>>) -> Option<Box<ReplWorker>> {
        let mut idx = self.tier2b_idle.len();
        while idx > 0 {
            idx -= 1;
            if self.tier2b_idle[idx].header == header {
                let mut w = self.tier2b_idle.remove(idx);
                if w.is_running() && !w.is_exhausted() {
                    w.busy_since = Some(Instant::now());
                    self.tier2b_busy_count += 1;
                    self.set_meta(&w, "busy");
                    return Some(w);
                }
                self.worker_meta.remove(&w.uuid);
                dead.push(w);
            }
        }
        None
    }

    fn wake_next_tier2b_waiter(&mut self, mut released: Option<Box<ReplWorker>>) {
        if let Some(mut w) = released.take() {
            w.busy_since = None;
            if let Some(waiter) = self.tier2b_waiters.iter().position(|wt| wt.header == w.header).and_then(|i| self.tier2b_waiters.remove(i)) {
                w.busy_since = Some(Instant::now());
                let meta = WorkerMeta::from_worker(&w, "busy");
                match waiter.tx.send(Some(w)) {
                    Ok(()) => { self.tier2b_busy_count += 1; self.worker_meta.insert(meta.uuid.clone(), meta); return; }
                    Err(Some(ret)) => { w = ret; w.busy_since = None; }
                    Err(None) => return,
                }
            }
            self.set_meta(&w, "idle");
            self.tier2b_idle.push(w);
        }
        while let Some(waiter) = self.tier2b_waiters.pop_front() {
            if waiter.tx.send(None).is_ok() { return; }
        }
    }

    fn pop_best_tier1_free(
        &mut self,
        n_phys: usize,
        is_fast_lane: bool,
        preamble: PreambleHashes,
        dead: &mut Vec<Box<ReplWorker>>,
    ) -> Option<Box<ReplWorker>> {
        let mut i = 0;
        while i < self.tier1_free.len() {
            if self.tier1_free[i].is_running() && !self.tier1_free[i].is_exhausted() {
                i += 1;
            } else {
                let w = self.tier1_free.swap_remove(i);
                self.worker_meta.remove(&w.uuid);
                if let Some(r) = w.core_rank {
                    self.busy_ranks.remove(&r);
                    self.busy_heavy_ranks.remove(&r);
                    self.tier1_free_ranks.push(Reverse(r));
                }
                dead.push(w);
            }
        }
        if self.tier1_free.is_empty() { return None; }

        let sibling_tier = |rank: usize| -> u8 {
            let sib = if rank < n_phys { rank + n_phys } else { rank - n_phys };
            if !self.busy_ranks.contains(&sib) { 0 } else if !self.busy_heavy_ranks.contains(&sib) { 1 } else { 2 }
        };
        let rank_key = |idx: usize| {
            let r = self.tier1_free[idx].core_rank.unwrap_or(usize::MAX);
            (sibling_tier(r), r)
        };

        let pick_idx = if preamble.root_anchor == 0 {
            (0..self.tier1_free.len()).min_by_key(|&i| rank_key(i)).unwrap_or(0)
        } else {
            let warm_pick = |hash: u64| {
                self.tier1_free
                    .iter()
                    .enumerate()
                    .filter(|(_, w)| w.has_warm_prefix(hash))
                    .max_by_key(|(_, w)| hrw_score(preamble.root_anchor, w.core_rank.unwrap_or(0)))
                    .map(|(idx, _)| idx)
            };
            if let Some(idx) = warm_pick(preamble.full_prefix).or_else(|| warm_pick(preamble.root_anchor)) {
                self.counters.prefix_affinity_hits_total += 1;
                idx
            } else {
                let k_max = 1 + ((preamble.leaf_cost_ms as usize) / (preamble.prefix_cost_ms.max(1) as usize)).min(7);
                let hrw_key = if preamble.prefix_cmds <= 25 { preamble.full_prefix } else { preamble.root_anchor };
                let mut indices: Vec<usize> = (0..self.tier1_free.len()).collect();
                indices.sort_by_key(|&idx| Reverse(hrw_score(hrw_key, self.tier1_free[idx].core_rank.unwrap_or(0))));
                indices[..k_max.min(indices.len())].iter().copied().min_by_key(|&i| rank_key(i)).unwrap_or(0)
            }
        };

        let mut w = self.tier1_free.swap_remove(pick_idx);
        self.mark_tier1_busy(&mut w, is_fast_lane);
        Some(w)
    }
}

pub struct PoolManager {
    pub settings: Settings,
    pub launch_spec: Arc<ReplLaunchSpec>,
    topology: CpuTopology,
    pub default_options: BTreeMap<String, OptionValue>,
    boot_instant: Instant,
    n_phys_workers: usize,
    tier1_min: usize,
    tier1_max: usize,
    standby_target: usize,
    tier2a_max: usize,
    tier2b_max: usize,
    fast_lane_reserve: usize,
    anon_rss_max_kb: usize,
    cancel_grace: Duration,
    prewarm_configured: bool,

    state: Mutex<PoolInner>,
    groups: Mutex<GroupFlightState>,
    group_token_seq: AtomicU64,
    disk_public_closure: HashSet<String>,
    mathlib_closure: RwLock<Arc<HashSet<String>>>,
    closure_probed: AtomicBool,
    warm_sem: Arc<Semaphore>,
    oneshot_sem: Arc<Semaphore>,
    exec_sem: Arc<Semaphore>,
}

impl PoolManager {
    pub fn new(
        settings: Settings,
        launch_spec: Arc<ReplLaunchSpec>,
        topology: CpuTopology,
        default_options: BTreeMap<String, OptionValue>,
    ) -> Arc<Self> {
        let phys_n = topology.physical_cpus.len().max(1);
        let total_avail = if settings.allow_smt { (topology.physical_cpus.len() + topology.smt_cpus.len()).max(1) } else { phys_n };
        let init_mathlib = settings.init_repls.get(CANONICAL_MATHLIB_HEADER).copied().unwrap_or(0);
        let default_t1_max = if settings.allow_smt && phys_n >= 16 {
            (((phys_n as f64) * 1.87).round() as usize).min(total_avail)
        } else if phys_n >= 16 {
            phys_n
        } else {
            total_avail.min(32)
        };
        let tier1_max = settings
            .tier1_max
            .filter(|&v| v > 0)
            .unwrap_or_else(|| {
                if settings.max_repls > 0 {
                    settings.max_repls.max(init_mathlib)
                } else {
                    default_t1_max.max(init_mathlib)
                }
            })
            .max(1);
        let tier1_min = match settings.tier1_min {
            Some(explicit) => explicit.min(tier1_max),
            None if init_mathlib > 0 => init_mathlib.min(tier1_max),
            None => tier1_max,
        };
        let standby_target = if settings.standby_count >= 0 {
            settings.standby_count as usize
        } else if settings.disable_prewarm || tier1_min == 0 {
            0
        } else {
            (tier1_min / 16).clamp(1, 4)
        };
        let (tier2a_max, tier2b_max) = ((tier1_max / 8).clamp(2, 8), (tier1_max / 4).clamp(4, 16));
        let prewarm_conc = if settings.prewarm_concurrency > 0 { settings.prewarm_concurrency } else { phys_n.clamp(2, 48) };
        let disk_closure = resolve_mathlib_closure_from_disk(
            &settings.project_dir,
            launch_spec.env.get("LEAN_PATH").map(String::as_str),
            launch_spec.env.get("LEAN_SYSROOT").map(String::as_str),
        );

        let inner = PoolInner {
            wave2_settled: settings.disable_prewarm || tier1_min == 0,
            tier1_free: Vec::with_capacity(tier1_max),
            busy_ranks: HashSet::with_capacity(tier1_max),
            busy_heavy_ranks: HashSet::with_capacity(tier1_max),
            tier1_free_ranks: (0..tier1_max).map(Reverse).collect(),
            standby_free: Vec::with_capacity(standby_target),
            tier2a_free: Vec::with_capacity(tier2a_max),
            tier2b_idle: Vec::with_capacity(tier2b_max),
            ewma_exec_s: 0.25,
            ewma_import_s: 4.5,
            latency_ring_ms: VecDeque::with_capacity(4096),
            ..Default::default()
        };

        let anon_rss_max_kb = settings.anon_rss_max_mb * 1024;
        let cancel_grace = Duration::from_millis(settings.cancel_grace_ms.max(50));
        let fast_lane_reserve = settings.fast_lane_reserve;
        let prewarm_configured = !settings.disable_prewarm;

        Arc::new(Self {
            settings, launch_spec, topology, default_options,
            boot_instant: Instant::now(), n_phys_workers: phys_n,
            tier1_min, tier1_max, standby_target, tier2a_max, tier2b_max,
            fast_lane_reserve, anon_rss_max_kb, cancel_grace, prewarm_configured,
            state: Mutex::new(inner),
            groups: Mutex::new(GroupFlightState::default()),
            group_token_seq: AtomicU64::new(1),
            disk_public_closure: disk_closure,
            mathlib_closure: RwLock::new(Arc::new(HashSet::new())),
            closure_probed: AtomicBool::new(false),
            warm_sem: Arc::new(Semaphore::new(prewarm_conc)),
            oneshot_sem: Arc::new(Semaphore::new(8)),
            exec_sem: Arc::new(Semaphore::new(tier1_max.max(8))),
        })
    }

    fn rank_to_cpu(&self, rank: usize) -> Option<usize> {
        if let Some(&c) = self.topology.physical_cpus.get(rank) { return Some(c); }
        if self.settings.allow_smt {
            if let Some(&c) = self.topology.smt_cpus.get(rank.saturating_sub(self.topology.physical_cpus.len())) {
                return Some(c);
            }
        }
        (!self.topology.physical_cpus.is_empty()).then(|| self.topology.physical_cpus[rank % self.topology.physical_cpus.len()])
    }

    fn promote_standby(&self, sb: &mut ReplWorker, rank: usize) {
        sb.tier = "mathlib".to_string();
        sb.core_rank = Some(rank);
        sb.cpu_core = self.rank_to_cpu(rank);
        if let (Some(pid), Some(core)) = (sb.pid, sb.cpu_core) {
            set_process_tree_affinity(pid, &[core]);
        }
    }

    fn spawn_bg_t1(self: &Arc<Self>, rank: usize) -> tokio::task::JoinHandle<()> {
        let m = Arc::clone(self);
        tokio::spawn(async move { m.bg_warm_tier1_rank(rank).await; })
    }
    fn spawn_bg_t2a(self: &Arc<Self>) {
        let m = Arc::clone(self);
        tokio::spawn(async move { m.bg_warm_tier2a().await; });
    }
    fn spawn_close(mut w: Box<ReplWorker>) {
        if let Ok(h) = tokio::runtime::Handle::try_current() {
            h.spawn(async move { w.close().await; });
        }
    }
    fn spawn_close_batch(workers: Vec<Box<ReplWorker>>) {
        for w in workers { Self::spawn_close(w); }
    }

    pub fn mathlib_closure_snapshot(&self) -> Arc<HashSet<String>> { Arc::clone(&self.mathlib_closure.read()) }
    pub fn mathlib_closure_len(&self) -> usize { self.mathlib_closure.read().len() }
    pub fn uptime_s(&self) -> f64 { (self.boot_instant.elapsed().as_secs_f64() * 1000.0).round() / 1000.0 }
    pub fn is_pool_ready(&self) -> bool {
        let g = self.state.lock();
        if g.shutting_down {
            return false;
        }
        if !self.prewarm_configured || self.tier1_min == 0 {
            return true;
        }
        (g.tier1_free.len() + g.tier1_busy_count + g.standby_free.len() + g.standby_busy_count) > 0
    }
    pub fn is_shutting_down(&self) -> bool { self.state.lock().shutting_down }
    pub fn is_wave2_settled(&self) -> bool { self.state.lock().wave2_settled }
    pub fn note_tier1_closure_hit(&self) { self.state.lock().counters.tier1_closure_hits_total += 1; }
    pub fn note_client_disconnect(&self) { self.state.lock().counters.client_disconnects_total += 1; }
    pub fn next_group_member_token(&self) -> u64 { self.group_token_seq.fetch_add(1, Ordering::Relaxed) }

    pub fn warm_headers_list(&self) -> Vec<String> {
        let g = self.state.lock();
        let mut set: HashSet<String> = g.tier2b_idle.iter().filter(|w| !w.header.is_empty()).map(|w| w.header.clone()).collect();
        if !g.tier1_free.is_empty() || g.tier1_busy_count > 0 {
            set.insert(CANONICAL_MATHLIB_HEADER.to_string());
        }
        let mut out: Vec<String> = set.into_iter().collect();
        out.sort();
        out
    }

    pub fn degraded_reasons(&self) -> Vec<String> {
        let g = self.state.lock();
        let mut reasons = Vec::new();
        let live_t1 = g.tier1_free.len() + g.tier1_busy_count + g.standby_free.len() + g.standby_busy_count;
        if self.prewarm_configured && self.tier1_min > 0 && live_t1 == 0 && g.wave2_settled {
            reasons.push("tier1_unavailable".to_string());
        }
        if self.standby_target > 0 && g.standby_free.is_empty() && g.wave2_settled {
            reasons.push("standby_empty".to_string());
        }
        if g.queued_snippets >= (self.settings.max_queued_snippets * 9 / 10).max(1) {
            reasons.push("queue_saturated".to_string());
        }
        reasons
    }

    pub fn record_latency_s(&self, elapsed_s: f64) {
        let sec = if elapsed_s.is_finite() && elapsed_s >= 0.0 { elapsed_s } else { 0.0 };
        let mut g = self.state.lock();
        g.ewma_exec_s = 0.85 * g.ewma_exec_s + 0.15 * sec;
        if g.latency_ring_ms.len() >= 4096 { g.latency_ring_ms.pop_front(); }
        g.latency_ring_ms.push_back(sec * 1000.0);
        g.hist_sum_sec += sec;
        g.hist_count += 1;
        let idx = HIST_BOUNDS_SEC.iter().position(|&b| sec <= b).unwrap_or(16);
        g.hist_buckets[idx] += 1;
    }

    pub fn try_admit(self: &Arc<Self>, snippets: usize, bytes: usize) -> Result<AdmissionGuard, String> {
        let mut g = self.state.lock();
        if g.shutting_down {
            g.counters.admission_rejects_total += 1;
            return Err("Server is shutting down".to_string());
        }
        if g.queued_snippets + snippets > self.settings.max_queued_snippets
            || g.queued_bytes + bytes > self.settings.max_queued_bytes
        {
            g.counters.admission_rejects_total += 1;
            return Err("Server overloaded; retry shortly".to_string());
        }
        g.queued_snippets += snippets;
        g.queued_bytes += bytes;
        Ok(AdmissionGuard { manager: Arc::clone(self), snippets, bytes })
    }

    pub fn register_group_member(self: &Arc<Self>, tenant_scope: &str, group_id: &str, group_join: bool) -> GroupTicket {
        let key = (tenant_scope.to_string(), group_id.to_string());
        let mut g = self.groups.lock();
        g.prune_recent();
        let prior = group_join.then(|| g.recent_winners.get(&key).map(|(w, _)| w.clone())).flatten();
        let entry = g.active.entry(key.clone()).or_insert_with(|| GroupEntry {
            cancel_tx: watch::channel(prior.clone()).0,
            active_count: 0,
        });
        entry.active_count += 1;
        let rx = entry.cancel_tx.subscribe();
        let prior_winner = rx.borrow().clone().or(prior).map(|w| w.display_id);
        GroupTicket { manager: Arc::clone(self), key, rx, prior_winner }
    }

    pub fn cancel_group(
        &self,
        tenant_scope: &str,
        group_id: &str,
        winner_id: &str,
        member_token: Option<u64>,
        overwrite: bool,
    ) -> usize {
        let key = (tenant_scope.to_string(), group_id.to_string());
        let win = GroupWinner { display_id: winner_id.to_string(), member_token };
        let mut g = self.groups.lock();
        g.prune_recent();
        if overwrite {
            g.recent_winners.insert(key.clone(), (win.clone(), Instant::now()));
        } else {
            g.recent_winners.entry(key.clone()).or_insert_with(|| (win.clone(), Instant::now()));
        }
        let cancelled = if let Some(entry) = g.active.get(&key) {
            if overwrite {
                let _ = entry.cancel_tx.send(Some(win));
            } else {
                entry.cancel_tx.send_if_modified(|cur| if cur.is_none() { *cur = Some(win); true } else { false });
            }
            entry.active_count
        } else {
            0
        };
        drop(g);
        self.state.lock().counters.group_cancels_total += 1;
        cancelled
    }

    pub async fn start_prewarm(self: &Arc<Self>) {
        let mgr_reaper = Arc::clone(self);
        tokio::spawn(async move { mgr_reaper.reaper_loop().await; });

        if self.settings.disable_prewarm || self.tier1_min == 0 {
            self.state.lock().wave2_settled = true;
            if !self.settings.disable_prewarm {
                self.ensure_standby_replenished();
            }
            return;
        }
        let wave1_target = if self.settings.wave1_ready > 0 {
            self.settings.wave1_ready.min(self.tier1_min)
        } else {
            (self.tier1_min / 2).clamp(1, 8).min(self.tier1_min)
        };
        let pop_ranks = |g: &mut PoolInner, count: usize| -> Vec<usize> {
            let mut out = Vec::with_capacity(count);
            for _ in 0..count {
                if let Some(Reverse(r)) = g.tier1_free_ranks.pop() {
                    g.tier1_bg_inflight += 1;
                    out.push(r);
                }
            }
            out
        };

        let (wave1_ranks, warm_t2a) = {
            let mut g = self.state.lock();
            let ranks = pop_ranks(&mut g, wave1_target);
            let t2a = g.tier2a_warming == 0 && g.tier2a_free.is_empty();
            if t2a { g.tier2a_warming += 1; }
            (ranks, t2a)
        };
        if warm_t2a { self.spawn_bg_t2a(); }

        let handles: Vec<_> = wave1_ranks.into_iter().map(|r| self.spawn_bg_t1(r)).collect();
        for h in handles { let _ = h.await; }

        let wave2_ranks = {
            let mut g = self.state.lock();
            let rem = self.tier1_min.saturating_sub(g.planned_tier1());
            pop_ranks(&mut g, rem)
        };

        let mgr_w2 = Arc::clone(self);
        tokio::spawn(async move {
            let hs: Vec<_> = wave2_ranks.into_iter().map(|r| mgr_w2.spawn_bg_t1(r)).collect();
            for h in hs { let _ = h.await; }
            mgr_w2.ensure_standby_replenished();
            mgr_w2.state.lock().wave2_settled = true;
        });
    }

    fn tier2a_init_command(&self) -> String {
        let opts = validate_and_format_lean_options(&self.default_options).unwrap_or_default();
        if opts.is_empty() { "section\nend".to_string() } else { format!("{opts}\nsection\nend") }
    }

    async fn create_and_prep_worker(
        self: &Arc<Self>,
        header: &str,
        init_code: &str,
        tier: &str,
        timeout_s: f64,
        core_rank: Option<usize>,
        cpu_core: Option<usize>,
        acquire_warm_permit: bool,
    ) -> Result<Box<ReplWorker>, PrepFailure> {
        let _permit = if acquire_warm_permit { self.warm_sem.acquire().await.ok() } else { None };
        let t0 = Instant::now();
        let mut worker = Box::new(ReplWorker::new(
            header.to_string(), tier.to_string(), Arc::clone(&self.launch_spec),
            self.settings.max_repl_uses, self.anon_rss_max_kb, core_rank, cpu_core, self.settings.coop_cancel,
        ));
        if let Err(e) = worker.start().await {
            self.state.lock().counters.spawn_failures_total += 1;
            return Err(PrepFailure::err(e.to_string(), t0.elapsed().as_secs_f64()));
        }
        self.state.lock().counters.spawns_total += 1;

        let has_init = !init_code.trim().is_empty();
        if let Some(code) = has_init.then_some(init_code).or_else(|| (tier == "init").then_some("example : True := trivial")) {
            match worker.send_command(code, timeout_s.max(5.0), None, false, false).await {
                Ok((raw, dt, _)) => {
                    let sum = summarize_lean_payload(&raw);
                    if sum.has_error || !sum.has_env || worker.base_env_id.is_none() {
                        worker.close().await;
                        return Err(PrepFailure {
                            raw_response: (has_init && (sum.has_env || sum.has_error)).then(|| Arc::new(raw)),
                            error: if !has_init { "Init worker initialization failed: missing env" }
                            else if !sum.has_env || worker.base_env_id.is_none() { "Header initialization failed: missing env" }
                            else { "Header initialization failed" }.to_string(),
                            elapsed_s: dt,
                        });
                    }
                    if tier == "mathlib" || tier == "standby" {
                        let mut g = self.state.lock();
                        g.ewma_import_s = 0.8 * g.ewma_import_s + 0.2 * dt;
                    }
                }
                Err(e) => {
                    worker.close().await;
                    if has_init { self.state.lock().counters.spawn_failures_total += 1; }
                    return Err(PrepFailure::err(e.to_string(), t0.elapsed().as_secs_f64()));
                }
            }
        }

        if (tier == "mathlib" || tier == "standby") && self.launch_spec.caps.ephemeral {
            if !self.closure_probed.swap(true, Ordering::AcqRel) {
                match worker.send_internal_probe(CLOSURE_PROBE_CMD, 15.0).await {
                    Ok((raw, _, _)) => {
                        if let Some(set) = parse_closure_probe(&raw, &self.disk_public_closure) {
                            *self.mathlib_closure.write() = Arc::new(set);
                        } else {
                            self.closure_probed.store(false, Ordering::Release);
                        }
                    }
                    Err(e) => {
                        self.closure_probed.store(false, Ordering::Release);
                        worker.close().await;
                        return Err(PrepFailure::err(format!("Closure probe failed: {e}"), t0.elapsed().as_secs_f64()));
                    }
                }
            }
            if !self.settings.is_repro_profile() {
                match worker.send_internal_probe(HYDRATION_PROBE_CMD, 20.0).await {
                    Ok((h_raw, _, _)) => {
                        if summarize_lean_payload(&h_raw).has_error {
                            warn!(uuid = %worker.uuid, "env:0 hydration probe reported Lean error");
                        }
                    }
                    Err(e) => {
                        warn!(uuid = %worker.uuid, error = %e, "env:0 hydration probe failed; closing worker");
                        worker.close().await;
                        return Err(PrepFailure::err(format!("Hydration probe failed: {e}"), t0.elapsed().as_secs_f64()));
                    }
                }
            }
        }
        worker.sample_anon_rss_kb();
        Ok(worker)
    }

    async fn bg_warm_tier1_rank(self: Arc<Self>, rank: usize) {
        loop {
            let res = self.create_and_prep_worker(
                CANONICAL_MATHLIB_HEADER, CANONICAL_MATHLIB_HEADER, "mathlib",
                90.0, Some(rank), self.rank_to_cpu(rank), true,
            ).await;
            let (mut drop_w, mut retry) = (None, false);
            {
                let mut g = self.state.lock();
                g.tier1_bg_inflight = g.tier1_bg_inflight.saturating_sub(1);
                match res {
                    Ok(w) => {
                        g.consecutive_spawn_failures = 0;
                        if g.shutting_down { drop_w = Some(w); } else { g.hand_off_or_park_tier1(w); }
                    }
                    Err(_) => {
                        g.consecutive_spawn_failures += 1;
                        if !g.shutting_down && !g.tier1_waiters.is_empty() && g.planned_tier1() == 0 {
                            if g.consecutive_spawn_failures < 3 {
                                g.tier1_bg_inflight += 1;
                                retry = true;
                            } else {
                                g.tier1_free_ranks.push(Reverse(rank));
                                g.tier1_waiters.clear();
                                g.tier1_fast_waiters = 0;
                            }
                        } else {
                            g.tier1_free_ranks.push(Reverse(rank));
                        }
                    }
                }
            }
            if let Some(mut w) = drop_w { w.close().await; }
            if !retry { break; }
        }
    }

    async fn bg_warm_standby(self: Arc<Self>) {
        let res = self.create_and_prep_worker(
            CANONICAL_MATHLIB_HEADER, CANONICAL_MATHLIB_HEADER, "standby", 90.0, None, None, true,
        ).await;
        let mut drop_w = None;
        {
            let mut g = self.state.lock();
            g.standby_warming = g.standby_warming.saturating_sub(1);
            if let Ok(w) = res {
                if g.shutting_down || g.standby_free.len() >= self.standby_target {
                    drop_w = Some(w);
                } else {
                    g.set_meta(&w, "standby");
                    g.standby_free.push(w);
                }
            }
        }
        if let Some(mut w) = drop_w { w.close().await; }
    }

    fn ensure_standby_replenished(self: &Arc<Self>) {
        if self.standby_target == 0 { return; }
        let Ok(handle) = tokio::runtime::Handle::try_current() else { return };
        let need = {
            let mut g = self.state.lock();
            if g.shutting_down { return; }
            let n = self.standby_target.saturating_sub(g.standby_free.len() + g.standby_warming);
            g.standby_warming += n;
            n
        };
        for _ in 0..need {
            let mgr = Arc::clone(self);
            handle.spawn(async move { mgr.bg_warm_standby().await; });
        }
    }

    fn release_tier1_rank_and_reconcile(self: &Arc<Self>, rank: usize, from_fg: bool, is_failure: bool) {
        let (mut bg_rank, mut replenish_sb, mut dead) = (None, false, Vec::new());
        {
            let mut g = self.state.lock();
            if from_fg {
                g.tier1_fg_inflight = g.tier1_fg_inflight.saturating_sub(1);
            }
            if is_failure {
                g.consecutive_spawn_failures += 1;
            }
            g.busy_ranks.remove(&rank);
            g.busy_heavy_ranks.remove(&rank);
            let need_for_waiters = !g.shutting_down && !g.tier1_waiters.is_empty();
            let need_for_floor = !g.shutting_down && self.prewarm_configured && g.planned_tier1() < self.tier1_min;
            if need_for_waiters || need_for_floor {
                if let Some(mut sb) = g.pop_live_standby(&mut dead) {
                    self.promote_standby(&mut sb, rank);
                    g.counters.standby_swaps_total += 1;
                    g.hand_off_or_park_tier1(sb);
                    replenish_sb = true;
                } else if is_failure && g.consecutive_spawn_failures >= 3 && g.planned_tier1() == 0 {
                    g.tier1_free_ranks.push(Reverse(rank));
                    g.tier1_waiters.clear();
                    g.tier1_fast_waiters = 0;
                } else if g.planned_tier1() < self.tier1_max {
                    g.tier1_bg_inflight += 1;
                    bg_rank = Some(rank);
                } else {
                    g.tier1_free_ranks.push(Reverse(rank));
                }
            } else {
                g.tier1_free_ranks.push(Reverse(rank));
            }
        }
        Self::spawn_close_batch(dead);
        if let Some(r) = bg_rank {
            if let Ok(h) = tokio::runtime::Handle::try_current() {
                let m = Arc::clone(self);
                h.spawn(async move { m.bg_warm_tier1_rank(r).await; });
            } else {
                let mut g = self.state.lock();
                g.tier1_bg_inflight = g.tier1_bg_inflight.saturating_sub(1);
                g.tier1_free_ranks.push(Reverse(r));
            }
        }
        if replenish_sb {
            self.ensure_standby_replenished();
        }
    }

    fn release_tier2a_warming_and_reconcile(self: &Arc<Self>, is_failure: bool) {
        let mut bg_t2a = false;
        {
            let mut g = self.state.lock();
            g.tier2a_warming = g.tier2a_warming.saturating_sub(1);
            let total = g.tier2a_free.len() + g.tier2a_busy_count + g.tier2a_warming;
            if !g.shutting_down && !g.tier2a_waiters.is_empty() && total < self.tier2a_max {
                if is_failure && total == 0 {
                    g.tier2a_waiters.clear();
                } else {
                    g.tier2a_warming += 1;
                    bg_t2a = true;
                }
            }
        }
        if bg_t2a {
            if let Ok(h) = tokio::runtime::Handle::try_current() {
                let m = Arc::clone(self);
                h.spawn(async move { m.bg_warm_tier2a().await; });
            } else {
                let mut g = self.state.lock();
                g.tier2a_warming = g.tier2a_warming.saturating_sub(1);
            }
        }
    }

    async fn bg_warm_tier2a(self: Arc<Self>) {
        let res = self.create_and_prep_worker("", &self.tier2a_init_command(), "init", 30.0, None, None, true).await;
        let mut drop_w = None;
        {
            let mut g = self.state.lock();
            g.tier2a_warming = g.tier2a_warming.saturating_sub(1);
            if let Ok(w) = res {
                if g.shutting_down { drop_w = Some(w); } else { g.hand_off_or_park_tier2a(w); }
            }
        }
        if let Some(mut w) = drop_w { w.close().await; }
    }

    pub async fn acquire_mathlib_repl(
        self: &Arc<Self>,
        timeout_s: f64,
        is_fast_lane: bool,
        cost_offset_s: f64,
        preamble: PreambleHashes,
    ) -> Result<Box<ReplWorker>, PrepFailure> {
        let q_wait = self.settings.max_wait_s.max(timeout_s);
        let deadline = Instant::now() + Duration::from_secs_f64(q_wait);
        let (mut dead, mut fg_rank, mut bg_rank, mut waiter_guard) = (Vec::new(), None, None, None);

        {
            let mut g = self.state.lock();
            let reserved = !is_fast_lane
                && self.fast_lane_reserve > 0
                && g.tier1_fast_waiters > 0
                && g.tier1_free.len() <= self.fast_lane_reserve
                && g.tier1_free_ranks.is_empty();

            if !reserved {
                if let Some(w) = g.pop_best_tier1_free(self.n_phys_workers, is_fast_lane, preamble, &mut dead) {
                    drop(g);
                    Self::spawn_close_batch(dead);
                    return Ok(w);
                }
            }

            let planned = g.planned_tier1();
            if let Some(Reverse(rank)) = g.tier1_free_ranks.pop() {
                if let Some(mut sb) = g.pop_live_standby(&mut dead) {
                    self.promote_standby(&mut sb, rank);
                    g.mark_tier1_busy(&mut sb, is_fast_lane);
                    g.counters.standby_swaps_total += 1;
                    if planned >= self.tier1_min { g.counters.scale_ups_total += 1; }
                    drop(g);
                    Self::spawn_close_batch(dead);
                    self.ensure_standby_replenished();
                    return Ok(sb);
                }
                if planned == 0 || (!self.prewarm_configured && planned < self.tier1_min) {
                    g.tier1_fg_inflight += 1;
                    if planned >= self.tier1_min { g.counters.scale_ups_total += 1; }
                    fg_rank = Some(rank);
                } else if planned < self.tier1_max {
                    g.tier1_bg_inflight += 1;
                    if planned >= self.tier1_min { g.counters.scale_ups_total += 1; }
                    bg_rank = Some(rank);
                } else {
                    g.tier1_free_ranks.push(Reverse(rank));
                }
            }

            if fg_rank.is_none() && is_fast_lane && !g.standby_free.is_empty() && g.tier1_busy_count > 0 {
                let all_busy_long = g.worker_meta.values()
                    .filter(|m| m.tier == "mathlib" && m.state == "busy")
                    .all(|m| m.busy_since.map_or(false, |t| t.elapsed() >= Duration::from_millis(120)));
                if all_busy_long {
                    if let Some(mut sb) = g.pop_live_standby(&mut dead) {
                        sb.tier = "burst_mathlib".to_string();
                        sb.busy_since = Some(Instant::now());
                        g.standby_busy_count += 1;
                        g.counters.fast_lane_bursts_total += 1;
                        g.set_meta(&sb, "burst_busy");
                        drop(g);
                        Self::spawn_close_batch(dead);
                        if let Some(br) = bg_rank { self.spawn_bg_t1(br); }
                        self.ensure_standby_replenished();
                        return Ok(sb);
                    }
                }
            }

            if fg_rank.is_none() {
                let (tx, rx) = oneshot::channel();
                let now_us = self.boot_instant.elapsed().as_micros() as u64;
                let off_us = (cost_offset_s.max(0.0) * 1_000_000.0) as u64;
                g.heap_seq = g.heap_seq.wrapping_add(1);
                let seq = g.heap_seq;
                if is_fast_lane { g.tier1_fast_waiters += 1; }
                g.tier1_waiters.push(Tier1Waiter { priority_key_us: now_us.saturating_add(off_us), seq, is_fast_lane, tx });
                let m = Arc::clone(self);
                waiter_guard = Some(OneshotGuard::new(rx, move |orphan: Box<ReplWorker>| {
                    let mut g = m.state.lock();
                    g.tier1_busy_count = g.tier1_busy_count.saturating_sub(1);
                    g.hand_off_or_park_tier1(orphan);
                }));
            }
        }

        Self::spawn_close_batch(dead);
        if let Some(br) = bg_rank { self.spawn_bg_t1(br); }

        if let Some(rank) = fg_rank {
            let mut guard = ScopeGuard::new({
                let m = Arc::clone(self);
                move || {
                    m.release_tier1_rank_and_reconcile(rank, true, false);
                }
            });
            let rem_s = deadline.saturating_duration_since(Instant::now()).as_secs_f64().max(5.0);
            let res = self.create_and_prep_worker(
                CANONICAL_MATHLIB_HEADER, CANONICAL_MATHLIB_HEADER, "mathlib",
                rem_s, Some(rank), self.rank_to_cpu(rank), false,
            ).await;
            guard.disarm();
            return match res {
                Ok(mut w) => {
                    {
                        let mut g = self.state.lock();
                        g.tier1_fg_inflight = g.tier1_fg_inflight.saturating_sub(1);
                        g.consecutive_spawn_failures = 0;
                        g.mark_tier1_busy(&mut w, is_fast_lane);
                    }
                    self.ensure_standby_replenished();
                    Ok(w)
                }
                Err(fail) => {
                    self.release_tier1_rank_and_reconcile(rank, true, true);
                    Err(fail)
                }
            };
        }

        let guard = waiter_guard.ok_or_else(|| PrepFailure::err("Internal waiter registration failure", 0.0))?;
        guard
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .await
            .ok_or_else(|| PrepFailure::err(format!("Timed out after {q_wait:.1}s waiting for a Mathlib REPL"), q_wait))
    }

    pub async fn acquire_init_repl(self: &Arc<Self>, timeout_s: f64) -> Result<Box<ReplWorker>, PrepFailure> {
        let q_wait = self.settings.max_wait_s.max(timeout_s);
        let deadline = Instant::now() + Duration::from_secs_f64(q_wait);
        let (mut dead, mut spawn_fg, mut waiter_guard) = (Vec::new(), false, None);

        {
            let mut g = self.state.lock();
            while let Some(mut w) = g.tier2a_free.pop() {
                if w.is_running() && !w.is_exhausted() {
                    w.busy_since = Some(Instant::now());
                    g.tier2a_busy_count += 1;
                    g.set_meta(&w, "busy");
                    drop(g);
                    Self::spawn_close_batch(dead);
                    return Ok(w);
                }
                g.worker_meta.remove(&w.uuid);
                dead.push(w);
            }
            if g.tier2a_free.len() + g.tier2a_busy_count + g.tier2a_warming < self.tier2a_max {
                g.tier2a_warming += 1;
                spawn_fg = true;
            } else {
                let (tx, rx) = oneshot::channel();
                g.tier2a_waiters.push_back(tx);
                let m = Arc::clone(self);
                waiter_guard = Some(OneshotGuard::new(rx, move |orphan: Box<ReplWorker>| {
                    let mut g = m.state.lock();
                    g.tier2a_busy_count = g.tier2a_busy_count.saturating_sub(1);
                    g.hand_off_or_park_tier2a(orphan);
                }));
            }
        }
        Self::spawn_close_batch(dead);

        if spawn_fg {
            let mut guard = ScopeGuard::new({
                let m = Arc::clone(self);
                move || { m.release_tier2a_warming_and_reconcile(false); }
            });
            let rem_s = deadline.saturating_duration_since(Instant::now()).as_secs_f64().max(5.0);
            let res = self.create_and_prep_worker("", &self.tier2a_init_command(), "init", rem_s, None, None, false).await;
            guard.disarm();
            return match res {
                Ok(mut w) => {
                    let mut g = self.state.lock();
                    g.tier2a_warming = g.tier2a_warming.saturating_sub(1);
                    w.busy_since = Some(Instant::now());
                    g.tier2a_busy_count += 1;
                    g.set_meta(&w, "busy");
                    Ok(w)
                }
                Err(fail) => {
                    self.release_tier2a_warming_and_reconcile(true);
                    Err(fail)
                }
            };
        }

        let guard = waiter_guard.ok_or_else(|| PrepFailure::err("Internal Init waiter failure", 0.0))?;
        guard
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .await
            .ok_or_else(|| PrepFailure::err(format!("Timed out after {timeout_s}s waiting for Init REPL"), q_wait))
    }

    pub async fn acquire_fallback_repl(self: &Arc<Self>, canonical_header: &str, timeout_s: f64) -> Result<Box<ReplWorker>, PrepFailure> {
        let q_wait = self.settings.max_wait_s.max(timeout_s);
        let deadline = Instant::now() + Duration::from_secs_f64(q_wait);
        let orphan_t2b = |m: Arc<PoolManager>| move |opt: Option<Box<ReplWorker>>| {
            let mut g = m.state.lock();
            if opt.is_some() { g.tier2b_busy_count = g.tier2b_busy_count.saturating_sub(1); }
            g.wake_next_tier2b_waiter(opt);
        };

        loop {
            let (mut dead, mut inflight_rx, mut wait_slot_guard, mut evicted, mut can_spawn) =
                (Vec::new(), None, None, None, false);
            {
                let mut g = self.state.lock();
                if let Some(hit) = g.pop_tier2b_matching(canonical_header, &mut dead) {
                    drop(g);
                    Self::spawn_close_batch(dead);
                    return Ok(hit);
                }
                if let Some(tx) = g.tier2b_inflight_init.get(canonical_header) {
                    inflight_rx = Some(tx.subscribe());
                } else if g.tier2b_idle.len() + g.tier2b_busy_count + g.tier2b_warming < self.tier2b_max || !g.tier2b_idle.is_empty() {
                    if g.tier2b_idle.len() + g.tier2b_busy_count + g.tier2b_warming >= self.tier2b_max {
                        let old = g.tier2b_idle.remove(0);
                        g.worker_meta.remove(&old.uuid);
                        evicted = Some(old);
                    }
                    g.start_t2b_init(canonical_header);
                    can_spawn = true;
                } else {
                    let (tx, rx) = oneshot::channel();
                    g.tier2b_waiters.push_back(Tier2bWaiter { header: canonical_header.to_string(), tx });
                    wait_slot_guard = Some(OneshotGuard::new(rx, orphan_t2b(Arc::clone(self))));
                }
            }
            Self::spawn_close_batch(dead);
            if let Some(ev) = evicted { Self::spawn_close(ev); }

            if let Some(mut rx) = inflight_rx {
                let rem = deadline.saturating_duration_since(Instant::now());
                if rem.is_zero() {
                    return Err(PrepFailure::err(format!("Timed out after {timeout_s}s waiting for header init"), q_wait));
                }
                let _ = tokio::time::timeout(rem, rx.wait_for(Option::is_some)).await;
                if let Some(Err(fail)) = rx.borrow().clone() { return Err(fail); }
                let fast_guard = {
                    let mut g = self.state.lock();
                    let mut dead2 = Vec::new();
                    if let Some(hit) = g.pop_tier2b_matching(canonical_header, &mut dead2) {
                        drop(g);
                        Self::spawn_close_batch(dead2);
                        return Ok(hit);
                    }
                    let (tx, fast_rx) = oneshot::channel();
                    g.tier2b_waiters.push_back(Tier2bWaiter { header: canonical_header.to_string(), tx });
                    OneshotGuard::new(fast_rx, orphan_t2b(Arc::clone(self)))
                };
                let wait = Duration::from_millis(40).min(deadline.saturating_duration_since(Instant::now()));
                if let Some(Some(handed)) = fast_guard.recv_timeout(wait).await {
                    return Ok(handed);
                }
                continue;
            }

            if let Some(guard) = wait_slot_guard {
                let rem = deadline.saturating_duration_since(Instant::now());
                match guard.recv_timeout(rem).await {
                    Some(Some(handed)) => return Ok(handed),
                    Some(None) => continue,
                    None => return Err(PrepFailure::err(format!("Timed out after {timeout_s}s waiting for fallback REPL"), q_wait)),
                }
            }

            if can_spawn {
                let mut guard = ScopeGuard::new({
                    let (m, h) = (Arc::clone(self), canonical_header.to_string());
                    move || {
                        let mut g = m.state.lock();
                        g.tier2b_warming = g.tier2b_warming.saturating_sub(1);
                        if let Some(tx) = g.tier2b_inflight_init.remove(&h) { let _ = tx.send(Some(Ok(()))); }
                        g.wake_next_tier2b_waiter(None);
                    }
                });
                let rem_s = deadline.saturating_duration_since(Instant::now()).as_secs_f64().min(timeout_s).max(5.0);
                let res = self.create_and_prep_worker(canonical_header, canonical_header, "fallback", rem_s, None, None, false).await;
                guard.disarm();
                let mut g = self.state.lock();
                g.tier2b_warming = g.tier2b_warming.saturating_sub(1);
                let init_tx = g.tier2b_inflight_init.remove(canonical_header);
                return match res {
                    Ok(mut w) => {
                        if let Some(tx) = init_tx { let _ = tx.send(Some(Ok(()))); }
                        w.busy_since = Some(Instant::now());
                        g.tier2b_busy_count += 1;
                        g.set_meta(&w, "busy");
                        Ok(w)
                    }
                    Err(fail) => {
                        if let Some(tx) = init_tx { let _ = tx.send(Some(Err(fail.clone()))); }
                        g.wake_next_tier2b_waiter(None);
                        Err(fail)
                    }
                };
            }
        }
    }

    pub async fn run_whole_file_fresh(
        self: &Arc<Self>,
        code: &str,
        timeout_s: f64,
        infotree: Option<&str>,
        flight: Option<&InflightFlight>,
    ) -> Result<(Vec<u8>, f64), ReplError> {
        let q_wait = self.settings.max_wait_s.max(timeout_s);
        let deadline = Instant::now() + Duration::from_secs_f64(q_wait);
        let _oneshot = tokio::time::timeout(deadline.saturating_duration_since(Instant::now()), self.oneshot_sem.acquire())
            .await
            .map_err(|_| ReplError::Timeout(format!("Timed out waiting for oneshot slot ({q_wait}s)")))?
            .map_err(|_| ReplError::Io("Oneshot semaphore closed".to_string()))?;
        let _exec = tokio::time::timeout(deadline.saturating_duration_since(Instant::now()), self.exec_sem.acquire())
            .await
            .map_err(|_| ReplError::Timeout(format!("Timed out waiting for exec slot ({q_wait}s)")))?
            .map_err(|_| ReplError::Io("Exec semaphore closed".to_string()))?;

        let mut worker = ReplWorker::new(
            String::new(), "oneshot".to_string(), Arc::clone(&self.launch_spec),
            1, self.anon_rss_max_kb, None, None, false,
        );
        worker.start().await?;
        self.state.lock().counters.direct_spawns_total += 1;
        if let Some(f) = flight {
            f.mark_exec_started();
        }
        let res = worker.send_command(code, timeout_s, infotree, true, true).await;
        worker.close().await;
        res.map(|(raw, dt, _)| (raw, dt))
    }

    pub async fn release_repl(self: &Arc<Self>, mut worker: Box<ReplWorker>) {
        let shutting_down = self.state.lock().shutting_down;
        let has_unread = worker.has_unread_stdout_bytes();
        if has_unread {
            worker.retire_requested = true;
            worker.protocol_violation = true;
        }
        if shutting_down || !worker.is_running() || worker.is_exhausted() || has_unread {
            {
                let mut g = self.state.lock();
                if worker.retired_for_rss { g.counters.rss_recycles_total += 1; }
                else if worker.max_repl_uses >= 0 && worker.user_queries >= worker.max_repl_uses {
                    g.counters.max_uses_recycles_total += 1;
                }
            }
            self.destroy_repl(worker, "recycle").await;
            return;
        }

        let mut close_excess = None;
        {
            let mut g = self.state.lock();
            match worker.tier.as_str() {
                "mathlib" => { g.tier1_busy_count = g.tier1_busy_count.saturating_sub(1); g.hand_off_or_park_tier1(worker); }
                "burst_mathlib" => {
                    g.standby_busy_count = g.standby_busy_count.saturating_sub(1);
                    worker.tier = "standby".to_string();
                    worker.busy_since = None;
                    if g.standby_free.len() < self.standby_target {
                        g.set_meta(&worker, "standby");
                        g.standby_free.push(worker);
                    } else {
                        g.worker_meta.remove(&worker.uuid);
                        close_excess = Some(worker);
                    }
                }
                "init" => { g.tier2a_busy_count = g.tier2a_busy_count.saturating_sub(1); g.hand_off_or_park_tier2a(worker); }
                "fallback" => { g.tier2b_busy_count = g.tier2b_busy_count.saturating_sub(1); g.wake_next_tier2b_waiter(Some(worker)); }
                _ => { g.worker_meta.remove(&worker.uuid); close_excess = Some(worker); }
            }
        }
        if let Some(mut w) = close_excess { w.close().await; }
    }

    fn release_destroyed_slot(self: &Arc<Self>, worker: &mut ReplWorker) {
        let (mut bg_t1, mut bg_t2a, mut replenish_sb, mut dead) = (None, false, false, Vec::new());
        {
            let mut g = self.state.lock();
            g.worker_meta.remove(&worker.uuid);
            match worker.tier.as_str() {
                "mathlib" => {
                    g.tier1_busy_count = g.tier1_busy_count.saturating_sub(1);
                    if let Some(rank) = worker.core_rank.take() {
                        g.busy_ranks.remove(&rank);
                        g.busy_heavy_ranks.remove(&rank);
                        let need = !g.shutting_down && (!g.tier1_waiters.is_empty() || (self.prewarm_configured && g.planned_tier1() < self.tier1_min));
                        if need {
                            if let Some(mut sb) = g.pop_live_standby(&mut dead) {
                                self.promote_standby(&mut sb, rank);
                                g.counters.standby_swaps_total += 1;
                                g.hand_off_or_park_tier1(sb);
                                replenish_sb = true;
                            } else {
                                g.tier1_bg_inflight += 1;
                                bg_t1 = Some(rank);
                            }
                        } else {
                            g.tier1_free_ranks.push(Reverse(rank));
                        }
                    }
                }
                "burst_mathlib" => { g.standby_busy_count = g.standby_busy_count.saturating_sub(1); replenish_sb = true; }
                "init" => {
                    g.tier2a_busy_count = g.tier2a_busy_count.saturating_sub(1);
                    let total = g.tier2a_free.len() + g.tier2a_busy_count + g.tier2a_warming;
                    if !g.shutting_down && (!g.tier2a_waiters.is_empty() || (self.prewarm_configured && total == 0)) {
                        g.tier2a_warming += 1;
                        bg_t2a = true;
                    }
                }
                "fallback" => {
                    g.tier2b_busy_count = g.tier2b_busy_count.saturating_sub(1);
                    if !g.shutting_down { g.wake_next_tier2b_waiter(None); }
                }
                _ => {}
            }
        }
        Self::spawn_close_batch(dead);
        if let Some(r) = bg_t1 { self.spawn_bg_t1(r); }
        if bg_t2a { self.spawn_bg_t2a(); }
        if replenish_sb { self.ensure_standby_replenished(); }
    }

    pub async fn destroy_repl(self: &Arc<Self>, mut worker: Box<ReplWorker>, reason: &str) {
        {
            let mut g = self.state.lock();
            if worker.protocol_violation { g.counters.protocol_violations_total += 1; }
            match reason {
                "timeout" => { g.counters.timeouts_total += 1; g.counters.kills_total += 1; }
                "cancelled" => { g.counters.cancelled_total += 1; g.counters.kills_total += 1; }
                "kill" => g.counters.kills_total += 1,
                _ => {}
            }
        }
        self.release_destroyed_slot(&mut worker);
        Self::spawn_close(worker);
    }

    pub async fn abort_inflight_repl(self: &Arc<Self>, mut worker: Box<ReplWorker>, reason: &str) {
        if self.state.lock().shutting_down || !worker.can_attempt_soft_cancel() {
            self.destroy_repl(worker, reason).await;
            return;
        }
        {
            let mut g = self.state.lock();
            if reason == "timeout" { g.counters.timeouts_total += 1; }
            else if reason == "cancelled" { g.counters.cancelled_total += 1; }
        }
        if !worker.send_cancel_signal() {
            {
                let mut g = self.state.lock();
                g.counters.soft_cancels_escalated_total += 1;
                g.counters.kills_total += 1;
            }
            self.release_destroyed_slot(&mut worker);
            worker.close().await;
            return;
        }
        self.state.lock().set_meta(&worker, "soft_cancelling");

        let mgr = Arc::clone(self);
        tokio::spawn(async move {
            let recovered = worker.await_soft_cancel_drain(mgr.cancel_grace).await;
            let shutting_down = {
                let mut g = mgr.state.lock();
                if g.shutting_down { g.worker_meta.remove(&worker.uuid); }
                g.shutting_down
            };
            if shutting_down {
                worker.close().await;
                return;
            }
            if recovered && worker.is_running() && !worker.is_exhausted() {
                mgr.state.lock().counters.soft_cancels_succeeded_total += 1;
                mgr.release_repl(worker).await;
            } else {
                {
                    let mut g = mgr.state.lock();
                    if worker.protocol_violation { g.counters.protocol_violations_total += 1; }
                    g.counters.soft_cancels_escalated_total += 1;
                    g.counters.kills_total += 1;
                }
                mgr.release_destroyed_slot(&mut worker);
                worker.close().await;
            }
        });
    }

    async fn reaper_loop(self: Arc<Self>) {
        let sleep_dur = Duration::from_secs_f64((self.settings.idle_ttl_s / 2.0).clamp(0.5, 5.0));
        loop {
            tokio::time::sleep(sleep_dur).await;
            let (pressured, mut to_close) = (is_memory_pressured(), Vec::new());
            {
                let mut g = self.state.lock();
                if g.shutting_down { break; }
                let idle_ttl = Duration::from_secs_f64(self.settings.idle_ttl_s.max(1.0));
                let excess = (g.tier1_free.len() + g.tier1_busy_count).saturating_sub(self.tier1_min);
                for _ in 0..excess {
                    let victim = (0..g.tier1_free.len())
                        .filter(|&idx| pressured || g.tier1_free[idx].last_used.elapsed() >= idle_ttl)
                        .max_by_key(|&idx| g.tier1_free[idx].core_rank.unwrap_or(0));
                    let Some(idx) = victim else { break };
                    let w = g.tier1_free.swap_remove(idx);
                    g.worker_meta.remove(&w.uuid);
                    if let Some(r) = w.core_rank { g.tier1_free_ranks.push(Reverse(r)); }
                    g.counters.idle_reaps_total += 1;
                    to_close.push(w);
                }
                if pressured && !g.tier2b_idle.is_empty() {
                    let old = g.tier2b_idle.remove(0);
                    g.worker_meta.remove(&old.uuid);
                    g.counters.idle_reaps_total += 1;
                    to_close.push(old);
                }
            }
            Self::spawn_close_batch(to_close);
        }
    }

    pub async fn cleanup(&self) {
        let to_close: Vec<Box<ReplWorker>> = {
            let mut g = self.state.lock();
            g.shutting_down = true;
            let mut all = Vec::new();
            all.append(&mut g.tier1_free);
            all.append(&mut g.standby_free);
            all.append(&mut g.tier2a_free);
            all.append(&mut g.tier2b_idle);
            g.tier1_waiters.clear();
            g.tier2a_waiters.clear();
            g.tier2b_waiters.clear();
            g.busy_ranks.clear();
            g.busy_heavy_ranks.clear();
            g.worker_meta.clear();
            all
        };
        let handles: Vec<_> = to_close.into_iter().map(|mut w| tokio::spawn(async move { w.close().await; })).collect();
        for h in handles { let _ = h.await; }
    }

    pub fn stats_snapshot(&self) -> serde_json::Value {
        let g = self.state.lock();
        let mut lat: Vec<f64> = g.latency_ring_ms.iter().copied().collect();
        lat.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        let pct = |p: f64| {
            if lat.is_empty() { return 0.0; }
            (lat[((p * (lat.len() - 1) as f64).round() as usize).min(lat.len() - 1)] * 1000.0).round() / 1000.0
        };
        let anon_rss_kb: usize = g.worker_meta.values().filter(|m| m.state != "soft_cancelling").map(|m| m.anon_rss_kb).sum();
        let soft_t1 = g.worker_meta.values().filter(|m| m.tier == "mathlib" && m.state == "soft_cancelling").count();
        let distinct_2b: HashSet<&str> = g.tier2b_idle.iter().map(|w| w.header.as_str()).collect();
        let mut cum = 0u64;
        let mut buckets: Vec<serde_json::Value> = HIST_BOUNDS_SEC.iter().enumerate().map(|(i, &b)| {
            cum += g.hist_buckets[i];
            let le = if b.fract() == 0.0 { format!("{b:.1}") } else { b.to_string() };
            serde_json::json!([le, cum])
        }).collect();
        buckets.push(serde_json::json!(["+Inf", cum + g.hist_buckets[16]]));

        serde_json::json!({
            "profile": self.settings.profile,
            "smt_enabled": self.settings.allow_smt && !self.topology.smt_cpus.is_empty(),
            "tier1_closure_hits_total": g.counters.tier1_closure_hits_total,
            "tier1_mathlib": {
                "min": self.tier1_min, "max": self.tier1_max,
                "free": g.tier1_free.len(), "busy": g.tier1_busy_count,
                "soft_cancelling": soft_t1, "free_ranks": g.tier1_free_ranks.len(),
                "bg_warming": g.tier1_bg_inflight, "fg_warming": g.tier1_fg_inflight,
                "waiters": g.tier1_waiters.len(),
                "ewma_exec_ms": (g.ewma_exec_s * 100_000.0).round() / 100.0,
                "ewma_import_ms": (g.ewma_import_s * 100_000.0).round() / 100.0,
                "idle_ttl_s": self.settings.idle_ttl_s,
            },
            "standby_mathlib": { "target": self.standby_target, "ready": g.standby_free.len(), "burst_busy": g.standby_busy_count, "warming": g.standby_warming },
            "tier2a_init": { "max": self.tier2a_max, "free": g.tier2a_free.len(), "busy": g.tier2a_busy_count, "warming": g.tier2a_warming, "waiters": g.tier2a_waiters.len() },
            "tier2b_fallback": { "max": self.tier2b_max, "idle": g.tier2b_idle.len(), "distinct_headers": distinct_2b.len(), "busy": g.tier2b_busy_count, "warming": g.tier2b_warming, "waiters": g.tier2b_waiters.len() },
            "admission": { "queued_snippets": g.queued_snippets, "queued_bytes": g.queued_bytes, "max_queued_snippets": self.settings.max_queued_snippets, "max_queued_bytes": self.settings.max_queued_bytes },
            "counters": g.counters,
            "memory": {
                "tracked_anon_rss_mb": ((anon_rss_kb as f64 / 1024.0) * 100.0).round() / 100.0,
                "anon_rss_watermark_mb": ((self.anon_rss_max_kb as f64 / 1024.0) * 100.0).round() / 100.0,
            },
            "latency_ms": { "samples": lat.len(), "p50_ms": pct(0.50), "p95_ms": pct(0.95), "p99_ms": pct(0.99) },
            "latency_histogram": { "buckets": buckets, "sum_seconds": (g.hist_sum_sec * 1_000_000.0).round() / 1_000_000.0, "count": g.hist_count },
        })
    }

    pub fn active_workers_debug(&self) -> Vec<WorkerDebugInfo> {
        self.state.lock().worker_meta.values().map(|m| WorkerDebugInfo {
            uuid: m.uuid.clone(), pid: m.pid, tier: m.tier.clone(), state: m.state.to_string(),
            core_rank: m.core_rank, cpu_core: m.cpu_core, uses: m.uses,
            anon_rss_mb: ((m.anon_rss_kb as f64 / 1024.0) * 100.0).round() / 100.0,
            busy_ms: m.busy_since.map_or(0.0, |t| (t.elapsed().as_secs_f64() * 10_000.0).round() / 10.0),
            header: m.header.clone(),
        }).collect()
    }
}

fn parse_closure_probe(raw: &[u8], disk_public_closure: &HashSet<String>) -> Option<HashSet<String>> {
    let val: serde_json::Value = serde_json::from_slice(raw).ok()?;
    for m in val.get("messages")?.as_array()? {
        let Some(rest) = m.get("data").and_then(serde_json::Value::as_str).and_then(|d| d.trim().strip_prefix("KIMINA_CLOSURE:")) else {
            continue;
        };
        let mut set: HashSet<String> = rest.split('\n').next().unwrap_or(rest).split(',').map(str::trim)
            .filter(|n| !n.is_empty() && (disk_public_closure.is_empty() || disk_public_closure.contains(*n)))
            .map(str::to_string).collect();
        set.insert("Mathlib".to_string());
        set.insert("Init".to_string());
        return Some(set);
    }
    None
}

fn is_memory_pressured() -> bool {
    #[cfg(target_os = "linux")]
    {
        if let (Ok(cur_s), Ok(max_s)) = (
            std::fs::read_to_string("/sys/fs/cgroup/memory.current"),
            std::fs::read_to_string("/sys/fs/cgroup/memory.max"),
        ) {
            if let (Ok(cur), Ok(max)) = (cur_s.trim().parse::<u64>(), max_s.trim().parse::<u64>()) {
                if max > 0 && (cur as f64) / (max as f64) >= 0.88 { return true; }
            }
        }
        if let Ok(txt) = std::fs::read_to_string("/proc/meminfo") {
            let (mut total, mut avail) = (0u64, 0u64);
            for line in txt.lines() {
                if let Some(rest) = line.strip_prefix("MemTotal:") {
                    total = rest.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
                } else if let Some(rest) = line.strip_prefix("MemAvailable:") {
                    avail = rest.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
                }
            }
            if total > 0 && (avail as f64) / (total as f64) < 0.12 { return true; }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use std::sync::atomic::AtomicUsize;
    use crate::env_probe::ReplCapabilities;

    fn test_pool(tier1_min: Option<usize>, tier1_max: Option<usize>, disable_prewarm: bool) -> Arc<PoolManager> {
        let mut settings = Settings::load();
        settings.tier1_min = tier1_min;
        settings.tier1_max = tier1_max;
        settings.standby_count = -1;
        settings.disable_prewarm = disable_prewarm;
        settings.project_dir = PathBuf::from("/nonexistent_test_proj");
        let spec = Arc::new(ReplLaunchSpec {
            repl_path: PathBuf::from("/bin/false"),
            canonical_repl_path: PathBuf::from("/bin/false"),
            project_dir: PathBuf::from("/nonexistent_test_proj"),
            env: HashMap::new(),
            dynlib_paths: Vec::new(),
            bwrap_prefix: Vec::new(),
            caps: ReplCapabilities::default(),
            protocol: "ndjson",
            worker_cpus: vec![0, 1, 2],
            use_taskset: false,
            use_prefix_cache: false,
        });
        let topo = CpuTopology { physical_cpus: vec![0, 1, 2], smt_cpus: Vec::new(), orchestrator_cpus: Vec::new() };
        PoolManager::new(settings, spec, topo, BTreeMap::new())
    }

    #[tokio::test]
    async fn test_oneshot_guard_reclaims_concurrent_handoff_on_zero_deadline() {
        let (tx, rx) = oneshot::channel::<usize>();
        let orphans = Arc::new(AtomicUsize::new(0));
        let guard = OneshotGuard::new(rx, {
            let o = Arc::clone(&orphans);
            move |v| { o.fetch_add(v, Ordering::SeqCst); }
        });
        tx.send(42).unwrap();
        assert!(guard.recv_timeout(Duration::ZERO).await.is_none());
        assert_eq!(orphans.load(Ordering::SeqCst), 42);
    }

    #[test]
    fn test_tier1_min_zero_and_live_readiness() {
        let p_zero = test_pool(Some(0), Some(3), false);
        assert_eq!((p_zero.tier1_min, p_zero.tier1_max, p_zero.standby_target), (0, 3, 0));
        assert!(p_zero.is_pool_ready());

        let p_absent = test_pool(None, Some(3), false);
        assert_eq!((p_absent.tier1_min, p_absent.tier1_max), (3, 3));
        assert!(!p_absent.is_pool_ready());
        p_absent.state.lock().wave2_settled = true;
        assert!(p_absent.degraded_reasons().contains(&"tier1_unavailable".to_string()));
        p_absent.state.lock().tier1_busy_count = 1;
        assert!(p_absent.is_pool_ready());
        assert!(!p_absent.degraded_reasons().contains(&"tier1_unavailable".to_string()));
        p_absent.state.lock().tier1_busy_count = 0;
        assert!(!p_absent.is_pool_ready());
    }

    #[tokio::test]
    async fn test_fg_cancel_reconciles_waiters_and_bypass_suppresses_group_history() {
        let p = test_pool(Some(1), Some(1), true);
        let (tx, _rx) = oneshot::channel();
        let rank = {
            let mut g = p.state.lock();
            let Reverse(r) = g.tier1_free_ranks.pop().unwrap();
            g.tier1_fg_inflight += 1;
            g.tier1_waiters.push(Tier1Waiter { priority_key_us: 0, seq: 1, is_fast_lane: false, tx });
            r
        };
        p.release_tier1_rank_and_reconcile(rank, true, false);
        {
            let g = p.state.lock();
            assert_eq!(g.tier1_fg_inflight, 0);
            assert!(g.tier1_free_ranks.is_empty() || g.tier1_waiters.is_empty());
            assert!(g.tier1_bg_inflight >= 1 || g.tier1_waiters.is_empty());
        }
        p.cleanup().await;

        p.cancel_group("local", "G1", "winner1", None, false);
        let joined = p.register_group_member("local", "G1", true);
        assert_eq!(joined.prior_winner.as_deref(), Some("winner1"));
        drop(joined);
        let bypassed = p.register_group_member("local", "G1", false);
        assert!(bypassed.prior_winner.is_none());
        assert!(bypassed.rx.borrow().is_none());
    }
}
