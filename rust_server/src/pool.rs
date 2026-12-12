use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap, HashMap, HashSet, VecDeque};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use axum::http::StatusCode;
use parking_lot::{Mutex, RwLock};
use serde::Serialize;
use tokio::sync::{oneshot, watch, Semaphore};
use tokio::task::JoinSet;
use tracing::warn;

use crate::cache::{summarize_lean_payload, InflightFlight, OutcomeKind};
use crate::env_probe::{set_process_tree_affinity, CpuTopology, ReplLaunchSpec, Settings};
use crate::lexer::{
    resolve_mathlib_closure_from_disk, validate_and_format_lean_options, OptionValue,
    PreambleHashes, CANONICAL_MATHLIB_HEADER,
};
use crate::repl::{ReplCmdOpts, ReplCommandOutput, ReplError, ReplWorker, RetireReason, WorkerRole};

const HIST_BOUNDS_SEC: [f64; 16] = [
    0.002, 0.005, 0.01, 0.025, 0.05, 0.1, 0.25, 0.5, 1.0, 2.5, 5.0, 10.0, 30.0, 60.0, 120.0, 300.0,
];

const HYDRATION_PROBE_CMD: &str = concat!(
    "example (x y : ℝ) : (x + 2 * y) ^ 2 = x ^ 2 + 4 * x * y + 4 * y ^ 2 ∧ 4 * x * y ≤ (x + y) ^ 2 := ⟨by ring, by nlinarith [sq_nonneg (x - y)]⟩\n",
    "example (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 2 = x ∧ 0 ≤ Real.sqrt x := ⟨Real.sq_sqrt hx, Real.sqrt_nonneg x⟩\n",
    "example (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) : a * c ≤ b * d := by gcongr; linarith\n",
    "example (x : ℝ) (hx : x ≠ 0) : (1 : ℝ) / x + 1 / x = 2 / x ∧ (0 : ℝ) < x ^ 2 + 1 := ⟨by field_simp; ring, by positivity⟩\n",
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

const MAX_CLOSED_GROUPS: usize = 4096;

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
    fn new(f: F) -> Self {
        Self(Some(f))
    }
    fn disarm(&mut self) {
        self.0 = None;
    }
}
impl<F: FnOnce()> Drop for ScopeGuard<F> {
    fn drop(&mut self) {
        if let Some(f) = self.0.take() {
            f();
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PoolLifecycle {
    BootingWave1,
    WarmingWave2,
    Serving,
    Draining { started_at: Instant, deadline: Instant },
    Stopped,
}

impl PoolLifecycle {
    pub fn is_draining(self) -> bool {
        matches!(self, Self::Draining { .. })
    }
    pub fn is_stopped(self) -> bool {
        matches!(self, Self::Stopped)
    }
    pub fn accepts_new_requests(self) -> bool {
        !matches!(self, Self::Draining { .. } | Self::Stopped)
    }
    pub fn is_wave2_settled(self) -> bool {
        matches!(self, Self::Serving | Self::Draining { .. } | Self::Stopped)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WaitCloseReason {
    ShuttingDown,
    SpawnCircuitOpen,
    ChannelClosed,
}

#[derive(Debug)]
pub enum WaitResult<T> {
    Handed(T),
    Closed(WaitCloseReason),
    TimedOut,
}

struct OneshotGuard<T, F: FnOnce(T)> {
    rx: Option<oneshot::Receiver<Result<T, WaitCloseReason>>>,
    on_orphan: Option<F>,
}

impl<T, F: FnOnce(T)> OneshotGuard<T, F> {
    fn new(rx: oneshot::Receiver<Result<T, WaitCloseReason>>, on_orphan: F) -> Self {
        Self { rx: Some(rx), on_orphan: Some(on_orphan) }
    }

    async fn recv_timeout(mut self, dur: Duration) -> WaitResult<T> {
        if dur.is_zero() {
            return WaitResult::TimedOut;
        }
        match tokio::time::timeout(dur, self.rx.as_mut().unwrap()).await {
            Ok(Ok(Ok(val))) => {
                self.rx = None;
                WaitResult::Handed(val)
            }
            Ok(Ok(Err(reason))) => {
                self.rx = None;
                WaitResult::Closed(reason)
            }
            Ok(Err(_)) => {
                self.rx = None;
                WaitResult::Closed(WaitCloseReason::ChannelClosed)
            }
            Err(_) => WaitResult::TimedOut,
        }
    }
}

impl<T, F: FnOnce(T)> Drop for OneshotGuard<T, F> {
    fn drop(&mut self) {
        if let Some(mut rx) = self.rx.take() {
            rx.close();
            if let Ok(Ok(orphan)) = rx.try_recv() {
                if let Some(f) = self.on_orphan.take() {
                    f(orphan);
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WorkerSlotState {
    Ready,
    Busy,
    BurstBusy,
    Standby,
    Idle,
    SoftCancelling,
}

impl WorkerSlotState {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Ready => "ready",
            Self::Busy => "busy",
            Self::BurstBusy => "burst_busy",
            Self::Standby => "standby",
            Self::Idle => "idle",
            Self::SoftCancelling => "soft_cancelling",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BusyLane {
    Fast,
    Heavy,
}

#[derive(Debug, Clone)]
struct WorkerMeta {
    uuid: String,
    pid: Option<u32>,
    role: WorkerRole,
    state: WorkerSlotState,
    core_rank: Option<usize>,
    cpu_core: Option<usize>,
    uses: i64,
    anon_rss_kb: usize,
    busy_since: Option<Instant>,
    header: String,
}

impl WorkerMeta {
    fn from_worker(w: &ReplWorker, state: WorkerSlotState) -> Self {
        Self {
            uuid: w.uuid.clone(),
            pid: w.pid,
            role: w.role,
            state,
            core_rank: w.core_rank,
            cpu_core: w.cpu_core,
            uses: w.user_queries,
            anon_rss_kb: w.last_anon_rss_kb,
            busy_since: w.busy_since,
            header: w.header.chars().take(80).collect(),
        }
    }
}

enum Tier1Slot {
    Vacant,
    WarmingBg { started_at: Instant },
    WarmingFg { started_at: Instant },
    Ready(Box<ReplWorker>),
    Busy { meta: WorkerMeta, lane: BusyLane },
    SoftCancelling { meta: WorkerMeta, since: Instant },
    Backoff { until: Instant, failures: u32 },
}

impl Tier1Slot {
    fn is_allocatable(&self, now: Instant) -> bool {
        match self {
            Self::Vacant => true,
            Self::Backoff { until, .. } => now >= *until,
            _ => false,
        }
    }

    fn is_busy_or_cancelling(&self) -> bool {
        matches!(self, Self::Busy { .. } | Self::SoftCancelling { .. })
    }

    fn is_busy_heavy(&self) -> bool {
        matches!(self, Self::Busy { lane: BusyLane::Heavy, .. })
    }

    fn is_live(&self) -> bool {
        matches!(
            self,
            Self::Ready(_) | Self::Busy { .. } | Self::SoftCancelling { .. }
        )
    }

    fn is_planned(&self) -> bool {
        matches!(
            self,
            Self::Ready(_)
                | Self::Busy { .. }
                | Self::SoftCancelling { .. }
                | Self::WarmingBg { .. }
                | Self::WarmingFg { .. }
        )
    }
}

#[derive(Debug, Clone, Default)]
struct SpawnHealth {
    consecutive_failures: u32,
    backoff_until: Option<Instant>,
    circuit_open_until: Option<Instant>,
    last_failure_at: Option<Instant>,
    last_error: Option<String>,
}

impl SpawnHealth {
    fn record_success(&mut self) {
        self.consecutive_failures = 0;
        self.backoff_until = None;
        self.circuit_open_until = None;
        self.last_error = None;
    }

    fn record_failure(&mut self, now: Instant, err: String) -> Duration {
        self.consecutive_failures = self.consecutive_failures.saturating_add(1);
        self.last_failure_at = Some(now);
        self.last_error = Some(err);
        let exp = (self.consecutive_failures.saturating_sub(1)).min(6) as i32;
        let delay_s = (0.5 * 2.0f64.powi(exp)).min(30.0);
        let delay = Duration::from_secs_f64(delay_s);
        self.backoff_until = Some(now + delay);
        if self.consecutive_failures >= 3 {
            self.circuit_open_until = Some(now + Duration::from_secs_f64(delay_s.max(5.0)));
        }
        delay
    }

    fn is_backoff_active(&self, now: Instant) -> bool {
        self.backoff_until.map_or(false, |u| now < u)
    }

    fn is_circuit_open(&self, now: Instant) -> bool {
        self.circuit_open_until.map_or(false, |u| now < u)
    }
}

enum ClosureProbeState {
    Unprobed,
    Probing,
    Ready(Arc<HashSet<String>>),
    Failed { retry_after: Instant },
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
    memory_pressure_blocks_total: u64,
    standby_swaps_total: u64,
    fast_lane_bursts_total: u64,
    admission_rejects_total: u64,
    tier1_closure_hits_total: u64,
    prefix_affinity_hits_total: u64,
    group_cancels_total: u64,
    client_disconnects_total: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrepFailureKind {
    HeaderLeanError,
    HeaderTimeout,
    QueueTimeout,
    SpawnCircuitOpen,
    ShuttingDown,
    WorkerCrash,
    Internal,
}

impl PrepFailureKind {
    pub fn to_outcome_kind(self) -> OutcomeKind {
        match self {
            Self::HeaderLeanError => OutcomeKind::LeanError,
            Self::HeaderTimeout => OutcomeKind::LeanTimeout,
            Self::QueueTimeout => OutcomeKind::QueueTimeout,
            Self::SpawnCircuitOpen | Self::WorkerCrash | Self::Internal => OutcomeKind::WorkerCrash,
            Self::ShuttingDown => OutcomeKind::ShuttingDown,
        }
    }
}

#[derive(Debug, Clone)]
pub struct PrepFailure {
    pub raw_response: Option<Arc<Vec<u8>>>,
    pub error: String,
    pub elapsed_s: f64,
    pub kind: PrepFailureKind,
}

impl PrepFailure {
    fn err(error: impl Into<String>, elapsed_s: f64, kind: PrepFailureKind) -> Self {
        Self { raw_response: None, error: error.into(), elapsed_s, kind }
    }
    fn shutting_down() -> Self {
        Self::err("Server is shutting down", 0.0, PrepFailureKind::ShuttingDown)
    }
    fn queue_timeout(msg: impl Into<String>, elapsed_s: f64) -> Self {
        Self::err(msg, elapsed_s, PrepFailureKind::QueueTimeout)
    }
    fn from_close(reason: WaitCloseReason, is_stopped: bool) -> Self {
        match reason {
            WaitCloseReason::ShuttingDown => Self::shutting_down(),
            WaitCloseReason::SpawnCircuitOpen => Self::err(
                "REPL worker spawn circuit breaker open after repeated failures",
                0.0,
                PrepFailureKind::SpawnCircuitOpen,
            ),
            WaitCloseReason::ChannelClosed => {
                if is_stopped {
                    Self::shutting_down()
                } else {
                    Self::err("Worker wait queue closed", 0.0, PrepFailureKind::WorkerCrash)
                }
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdmitError {
    Draining { retry_after_s: u64 },
    TooLarge { detail: String },
    Overloaded { detail: String, retry_after_s: u64 },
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

pub struct HealthSnapshot {
    pub lifecycle: PoolLifecycle,
    pub status_str: &'static str,
    pub state_label: &'static str,
    pub http_status: StatusCode,
    pub retry_after_s: Option<u64>,
    pub pool_ready: bool,
    pub wave2_settled: bool,
    pub degraded_reasons: Vec<String>,
    pub warm_headers: Vec<String>,
    pub tier1_closure_modules_count: usize,
    pub uptime_s: f64,
    pub stats_json: serde_json::Value,
}

struct Tier1Waiter {
    priority_key_us: u64,
    seq: u64,
    enqueued_at: Instant,
    is_fast_lane: bool,
    tx: oneshot::Sender<Result<Box<ReplWorker>, WaitCloseReason>>,
}

impl PartialEq for Tier1Waiter {
    fn eq(&self, other: &Self) -> bool {
        self.priority_key_us == other.priority_key_us && self.seq == other.seq
    }
}
impl Eq for Tier1Waiter {}
impl PartialOrd for Tier1Waiter {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Tier1Waiter {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        other
            .priority_key_us
            .cmp(&self.priority_key_us)
            .then_with(|| other.seq.cmp(&self.seq))
    }
}

struct Tier2bWaiter {
    header: String,
    tx: oneshot::Sender<Result<Option<Box<ReplWorker>>, WaitCloseReason>>,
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
    pub fn worker_mut(&mut self) -> Option<&mut ReplWorker> {
        self.worker.as_deref_mut()
    }
    pub fn worker_ref(&self) -> Option<&ReplWorker> {
        self.worker.as_deref()
    }
    pub fn set_abort_reason(&mut self, reason: &'static str) {
        self.abort_reason = reason;
    }
    pub fn take(mut self) -> Option<Box<ReplWorker>> {
        self.worker.take()
    }
}
impl Drop for ActiveWorkerGuard {
    fn drop(&mut self) {
        if let Some(w) = self.worker.take() {
            let (mgr, reason) = (Arc::clone(&self.manager), self.abort_reason);
            self.manager.track_cleanup(async move {
                mgr.abort_inflight_repl(w, reason).await;
            });
        }
    }
}

struct WholeFileWorkerGuard {
    worker: Option<Box<ReplWorker>>,
    manager: Arc<PoolManager>,
}
impl WholeFileWorkerGuard {
    fn new(worker: Box<ReplWorker>, manager: Arc<PoolManager>) -> Self {
        Self { worker: Some(worker), manager }
    }
    fn worker_mut(&mut self) -> &mut ReplWorker {
        self.worker.as_deref_mut().expect("worker present")
    }
    async fn finish(mut self) {
        if let Some(mut w) = self.worker.take() {
            w.close().await;
        }
    }
}
impl Drop for WholeFileWorkerGuard {
    fn drop(&mut self) {
        if let Some(w) = self.worker.take() {
            self.manager.track_close(w);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GroupWinner {
    pub display_id: String,
    pub member_token: Option<u64>,
    pub winner_code: Option<String>,
}

enum GroupPhase {
    Open {
        wave: u64,
        active_snippets: usize,
        cancel_tx: watch::Sender<Option<GroupWinner>>,
    },
    Won {
        wave: u64,
        active_snippets: usize,
        win: GroupWinner,
        cancel_tx: watch::Sender<Option<GroupWinner>>,
        won_at: Instant,
    },
    Closed {
        wave: u64,
        win: GroupWinner,
        expires: Instant,
    },
}

struct GroupFlightState {
    phases: HashMap<(String, String), GroupPhase>,
    closed_fifo: VecDeque<((String, String), u64)>,
    next_wave: u64,
    winner_ttl: Duration,
}

impl GroupFlightState {
    fn new(winner_ttl: Duration) -> Self {
        Self {
            phases: HashMap::new(),
            closed_fifo: VecDeque::new(),
            next_wave: 1,
            winner_ttl,
        }
    }

    fn alloc_wave(&mut self) -> u64 {
        let w = self.next_wave;
        self.next_wave = self.next_wave.wrapping_add(1).max(1);
        w
    }

    fn push_closed_fifo(&mut self, key: (String, String), wave: u64) {
        self.closed_fifo.push_back((key, wave));
        while self.closed_fifo.len() > MAX_CLOSED_GROUPS {
            if let Some((old_k, old_w)) = self.closed_fifo.pop_front() {
                if matches!(self.phases.get(&old_k), Some(GroupPhase::Closed { wave, .. }) if *wave == old_w) {
                    self.phases.remove(&old_k);
                }
            }
        }
    }

    fn prune_expired(&mut self, now: Instant) {
        while let Some((k, w)) = self.closed_fifo.front() {
            let remove_front = match self.phases.get(k) {
                Some(GroupPhase::Closed { wave, expires, .. }) if *wave == *w => now >= *expires,
                _ => true,
            };
            if remove_front {
                if let Some((old_k, old_w)) = self.closed_fifo.pop_front() {
                    if matches!(self.phases.get(&old_k), Some(GroupPhase::Closed { wave, expires, .. }) if *wave == old_w && now >= *expires) {
                        self.phases.remove(&old_k);
                    }
                }
            } else {
                break;
            }
        }
    }
}

pub struct GroupTicket {
    manager: Arc<PoolManager>,
    key: (String, String),
    pub wave: u64,
    remaining_snippets: Mutex<usize>,
    pub rx: watch::Receiver<Option<GroupWinner>>,
    pub prior_winner: Option<GroupWinner>,
    pub prior_is_active: bool,
}

impl GroupTicket {
    pub fn release_one_snippet(&self) {
        let dec = {
            let mut rem = self.remaining_snippets.lock();
            if *rem > 0 {
                *rem -= 1;
                true
            } else {
                false
            }
        };
        if dec {
            self.manager.decrement_group_snippets(&self.key, self.wave, 1);
        }
    }
}

impl Drop for GroupTicket {
    fn drop(&mut self) {
        let leftover = {
            let mut rem = self.remaining_snippets.lock();
            std::mem::replace(&mut *rem, 0)
        };
        if leftover > 0 {
            self.manager.decrement_group_snippets(&self.key, self.wave, leftover);
        }
    }
}

struct PoolInner {
    lifecycle: PoolLifecycle,
    tier1_slots: Vec<Tier1Slot>,
    tier1_waiters: BinaryHeap<Tier1Waiter>,
    heap_seq: u64,
    spawn_health: SpawnHealth,
    last_scale_up_at: Option<Instant>,
    saturated_since: Option<Instant>,

    standby_free: Vec<Box<ReplWorker>>,
    standby_busy_count: usize,
    standby_soft_cancelling: usize,
    standby_warming: usize,

    tier2a_free: Vec<Box<ReplWorker>>,
    tier2a_busy_count: usize,
    tier2a_soft_cancelling: usize,
    tier2a_warming: usize,
    tier2a_waiters: VecDeque<oneshot::Sender<Result<Box<ReplWorker>, WaitCloseReason>>>,

    tier2b_idle: Vec<Box<ReplWorker>>,
    tier2b_busy_count: usize,
    tier2b_soft_cancelling: usize,
    tier2b_warming: usize,
    tier2b_waiters: VecDeque<Tier2bWaiter>,
    tier2b_inflight_init: HashMap<String, watch::Sender<Option<Result<(), PrepFailure>>>>,

    aux_worker_meta: HashMap<String, WorkerMeta>,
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
    fn set_aux_meta(&mut self, w: &ReplWorker, state: WorkerSlotState) {
        self.aux_worker_meta
            .insert(w.uuid.clone(), WorkerMeta::from_worker(w, state));
    }

    fn ready_tier1_count(&self) -> usize {
        self.tier1_slots
            .iter()
            .filter(|s| matches!(s, Tier1Slot::Ready(_)))
            .count()
    }

    fn busy_tier1_count(&self) -> usize {
        self.tier1_slots
            .iter()
            .filter(|s| matches!(s, Tier1Slot::Busy { .. }))
            .count()
    }

    fn soft_cancelling_tier1_count(&self) -> usize {
        self.tier1_slots
            .iter()
            .filter(|s| matches!(s, Tier1Slot::SoftCancelling { .. }))
            .count()
    }

    fn bg_warming_tier1_count(&self) -> usize {
        self.tier1_slots
            .iter()
            .filter(|s| matches!(s, Tier1Slot::WarmingBg { .. }))
            .count()
    }

    fn fg_warming_tier1_count(&self) -> usize {
        self.tier1_slots
            .iter()
            .filter(|s| matches!(s, Tier1Slot::WarmingFg { .. }))
            .count()
    }

    fn live_tier1_count(&self) -> usize {
        self.tier1_slots.iter().filter(|s| s.is_live()).count()
    }

    fn planned_tier1_count(&self) -> usize {
        self.tier1_slots.iter().filter(|s| s.is_planned()).count()
    }

    fn free_tier1_rank_count(&self, now: Instant) -> usize {
        self.tier1_slots
            .iter()
            .filter(|s| s.is_allocatable(now))
            .count()
    }

    fn pop_allocatable_rank(&self, now: Instant) -> Option<usize> {
        self.tier1_slots
            .iter()
            .position(|s| s.is_allocatable(now))
    }

    fn prune_closed_tier1_waiters(&mut self) {
        if self.tier1_waiters.is_empty() {
            self.saturated_since = None;
            return;
        }
        let mut kept = BinaryHeap::with_capacity(self.tier1_waiters.len());
        while let Some(w) = self.tier1_waiters.pop() {
            if !w.tx.is_closed() {
                kept.push(w);
            }
        }
        self.tier1_waiters = kept;
        if self.tier1_waiters.is_empty() {
            self.saturated_since = None;
        }
    }

    fn fail_all_tier1_waiters(&mut self, reason: WaitCloseReason) {
        while let Some(w) = self.tier1_waiters.pop() {
            let _ = w.tx.send(Err(reason));
        }
        self.saturated_since = None;
    }

    fn fail_all_tier2a_waiters(&mut self, reason: WaitCloseReason) {
        while let Some(tx) = self.tier2a_waiters.pop_front() {
            let _ = tx.send(Err(reason));
        }
    }

    fn fail_all_tier2b_waiters(&mut self, reason: WaitCloseReason) {
        while let Some(wt) = self.tier2b_waiters.pop_front() {
            let _ = wt.tx.send(Err(reason));
        }
    }

    fn mark_tier1_slot_busy(&mut self, w: &mut ReplWorker, is_fast_lane: bool) {
        w.busy_since = Some(Instant::now());
        let lane = if is_fast_lane { BusyLane::Fast } else { BusyLane::Heavy };
        let meta = WorkerMeta::from_worker(w, WorkerSlotState::Busy);
        if let Some(rank) = w.core_rank {
            if let Some(slot) = self.tier1_slots.get_mut(rank) {
                *slot = Tier1Slot::Busy { meta, lane };
                return;
            }
        }
        self.aux_worker_meta.insert(meta.uuid.clone(), meta);
    }

    fn pop_live_standby(&mut self, dead: &mut Vec<Box<ReplWorker>>) -> Option<Box<ReplWorker>> {
        while let Some(mut sb) = self.standby_free.pop() {
            if sb.is_running() && !sb.is_exhausted() {
                self.aux_worker_meta.remove(&sb.uuid);
                return Some(sb);
            }
            self.aux_worker_meta.remove(&sb.uuid);
            dead.push(sb);
        }
        None
    }

    fn hand_off_or_park_tier1(
        &mut self,
        mut w: Box<ReplWorker>,
        fast_lane_reserve: usize,
        dead: &mut Vec<Box<ReplWorker>>,
    ) {
        if self.lifecycle.is_stopped() {
            if let Some(r) = w.core_rank {
                if let Some(slot) = self.tier1_slots.get_mut(r) {
                    *slot = Tier1Slot::Vacant;
                }
            }
            dead.push(w);
            return;
        }
        w.busy_since = None;
        let ready_excluding_w = self.ready_tier1_count();
        let live_including_w = self.live_tier1_count()
            + usize::from(!w.core_rank.map_or(false, |r| {
                self.tier1_slots.get(r).map_or(false, Tier1Slot::is_live)
            }));
        let eff_reserve = fast_lane_reserve.min(live_including_w.saturating_sub(1));
        let preserve_for_fast = eff_reserve > 0 && ready_excluding_w < eff_reserve;

        let mut deferred_heavy = Vec::new();
        while let Some(waiter) = self.tier1_waiters.pop() {
            if waiter.tx.is_closed() {
                continue;
            }
            if preserve_for_fast && !waiter.is_fast_lane {
                deferred_heavy.push(waiter);
                continue;
            }
            w.busy_since = Some(Instant::now());
            let rank = w.core_rank;
            let lane = if waiter.is_fast_lane { BusyLane::Fast } else { BusyLane::Heavy };
            let meta = WorkerMeta::from_worker(&w, WorkerSlotState::Busy);
            match waiter.tx.send(Ok(w)) {
                Ok(()) => {
                    for hw in deferred_heavy {
                        self.tier1_waiters.push(hw);
                    }
                    if let Some(r) = rank {
                        if let Some(slot) = self.tier1_slots.get_mut(r) {
                            *slot = Tier1Slot::Busy { meta, lane };
                        }
                    } else {
                        self.aux_worker_meta.insert(meta.uuid.clone(), meta);
                    }
                    if self.tier1_waiters.is_empty() {
                        self.saturated_since = None;
                    }
                    return;
                }
                Err(Ok(ret)) => {
                    w = ret;
                    w.busy_since = None;
                }
                Err(Err(_)) => {
                    for hw in deferred_heavy {
                        self.tier1_waiters.push(hw);
                    }
                    return;
                }
            }
        }
        for hw in deferred_heavy {
            self.tier1_waiters.push(hw);
        }

        if let Some(r) = w.core_rank {
            if let Some(slot) = self.tier1_slots.get_mut(r) {
                *slot = Tier1Slot::Ready(w);
                return;
            }
        }
        dead.push(w);
    }

    fn hand_off_or_park_tier2a(&mut self, mut w: Box<ReplWorker>, dead: &mut Vec<Box<ReplWorker>>) {
        if self.lifecycle.is_stopped() {
            self.aux_worker_meta.remove(&w.uuid);
            dead.push(w);
            return;
        }
        w.busy_since = None;
        while let Some(tx) = self.tier2a_waiters.pop_front() {
            if tx.is_closed() {
                continue;
            }
            w.busy_since = Some(Instant::now());
            let meta = WorkerMeta::from_worker(&w, WorkerSlotState::Busy);
            match tx.send(Ok(w)) {
                Ok(()) => {
                    self.tier2a_busy_count += 1;
                    self.aux_worker_meta.insert(meta.uuid.clone(), meta);
                    return;
                }
                Err(Ok(ret)) => {
                    w = ret;
                    w.busy_since = None;
                }
                Err(Err(_)) => return,
            }
        }
        self.set_aux_meta(&w, WorkerSlotState::Ready);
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
                    self.set_aux_meta(&w, WorkerSlotState::Busy);
                    return Some(w);
                }
                self.aux_worker_meta.remove(&w.uuid);
                dead.push(w);
            }
        }
        None
    }

    fn wake_next_tier2b_waiter(
        &mut self,
        mut released: Option<Box<ReplWorker>>,
        dead: &mut Vec<Box<ReplWorker>>,
    ) {
        if let Some(mut w) = released.take() {
            if self.lifecycle.is_stopped() {
                self.aux_worker_meta.remove(&w.uuid);
                dead.push(w);
                return;
            }
            w.busy_since = None;
            while let Some(pos) = self.tier2b_waiters.iter().position(|wt| wt.header == w.header) {
                let waiter = self.tier2b_waiters.remove(pos).unwrap();
                if waiter.tx.is_closed() {
                    continue;
                }
                w.busy_since = Some(Instant::now());
                let meta = WorkerMeta::from_worker(&w, WorkerSlotState::Busy);
                match waiter.tx.send(Ok(Some(w))) {
                    Ok(()) => {
                        self.tier2b_busy_count += 1;
                        self.aux_worker_meta.insert(meta.uuid.clone(), meta);
                        return;
                    }
                    Err(Ok(Some(ret))) => {
                        w = ret;
                        w.busy_since = None;
                    }
                    Err(_) => return,
                }
            }
            self.set_aux_meta(&w, WorkerSlotState::Idle);
            self.tier2b_idle.push(w);
        }
        while let Some(waiter) = self.tier2b_waiters.pop_front() {
            if waiter.tx.is_closed() {
                continue;
            }
            if waiter.tx.send(Ok(None)).is_ok() {
                return;
            }
        }
    }

    fn pop_best_tier1_free(
        &mut self,
        n_phys: usize,
        is_fast_lane: bool,
        preamble: PreambleHashes,
        dead: &mut Vec<Box<ReplWorker>>,
    ) -> Option<Box<ReplWorker>> {
        let mut ready_ranks = Vec::new();
        for rank in 0..self.tier1_slots.len() {
            let dead_worker = match self.tier1_slots.get_mut(rank) {
                Some(Tier1Slot::Ready(w)) => {
                    if w.is_running() && !w.is_exhausted() {
                        ready_ranks.push(rank);
                        false
                    } else {
                        true
                    }
                }
                _ => false,
            };
            if dead_worker {
                if let Tier1Slot::Ready(w) = std::mem::replace(&mut self.tier1_slots[rank], Tier1Slot::Vacant) {
                    dead.push(w);
                }
            }
        }
        if ready_ranks.is_empty() {
            return None;
        }

        let sibling_tier = |rank: usize| -> u8 {
            let sib = if rank < n_phys { rank + n_phys } else { rank - n_phys };
            match self.tier1_slots.get(sib) {
                Some(s) if s.is_busy_heavy() => 2,
                Some(s) if s.is_busy_or_cancelling() => 1,
                _ => 0,
            }
        };
        let rank_key = |rank: usize| (sibling_tier(rank), rank);

        let pick_rank = if preamble.root_anchor == 0 {
            ready_ranks.into_iter().min_by_key(|&r| rank_key(r)).unwrap_or(0)
        } else {
            let warm_pick = |hash: u64| {
                ready_ranks
                    .iter()
                    .copied()
                    .filter(|&r| match &self.tier1_slots[r] {
                        Tier1Slot::Ready(w) => w.has_warm_prefix(hash),
                        _ => false,
                    })
                    .max_by_key(|&r| hrw_score(preamble.root_anchor, r))
            };
            if let Some(r) = warm_pick(preamble.full_prefix).or_else(|| warm_pick(preamble.root_anchor)) {
                self.counters.prefix_affinity_hits_total += 1;
                r
            } else {
                let k_max = 1 + ((preamble.leaf_cost_ms as usize) / (preamble.prefix_cost_ms.max(1) as usize)).min(7);
                let hrw_key = if preamble.prefix_cmds <= 25 { preamble.full_prefix } else { preamble.root_anchor };
                ready_ranks.sort_by_key(|&r| Reverse(hrw_score(hrw_key, r)));
                ready_ranks[..k_max.min(ready_ranks.len())]
                    .iter()
                    .copied()
                    .min_by_key(|&r| rank_key(r))
                    .unwrap_or(0)
            }
        };

        if let Tier1Slot::Ready(mut w) = std::mem::replace(&mut self.tier1_slots[pick_rank], Tier1Slot::Vacant) {
            self.mark_tier1_slot_busy(&mut w, is_fast_lane);
            Some(w)
        } else {
            None
        }
    }

    fn all_tier1_busy_long(&self, min_busy: Duration) -> bool {
        let mut any_busy = false;
        for slot in &self.tier1_slots {
            if let Tier1Slot::Busy { meta, .. } = slot {
                any_busy = true;
                if !meta.busy_since.map_or(false, |t| t.elapsed() >= min_busy) {
                    return false;
                }
            }
        }
        any_busy
    }

    fn oldest_waiter_age(&self, now: Instant) -> Duration {
        self.tier1_waiters
            .iter()
            .filter(|w| !w.tx.is_closed())
            .map(|w| now.saturating_duration_since(w.enqueued_at))
            .max()
            .unwrap_or(Duration::ZERO)
    }

    fn live_tier1_waiters_count(&self) -> usize {
        self.tier1_waiters.iter().filter(|w| !w.tx.is_closed()).count()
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
    scale_down_cooldown: Duration,
    saturation_window_s: f64,
    prewarm_configured: bool,

    state: Mutex<PoolInner>,
    groups: Mutex<GroupFlightState>,
    group_token_seq: AtomicU64,
    disk_public_closure: HashSet<String>,
    closure_state: RwLock<ClosureProbeState>,
    empty_closure: Arc<HashSet<String>>,
    warm_sem: Arc<Semaphore>,
    oneshot_sem: Arc<Semaphore>,
    exec_sem: Arc<Semaphore>,
    cleanup_tasks: Mutex<JoinSet<()>>,
    bg_tasks: Mutex<JoinSet<()>>,
}

impl PoolManager {
    pub fn new(
        settings: Settings,
        launch_spec: Arc<ReplLaunchSpec>,
        topology: CpuTopology,
        default_options: BTreeMap<String, OptionValue>,
    ) -> Arc<Self> {
        let phys_n = topology.physical_cpus.len().max(1);
        let total_avail = if settings.allow_smt {
            (topology.physical_cpus.len() + topology.smt_cpus.len()).max(1)
        } else {
            phys_n
        };
        let init_mathlib = settings
            .init_repls
            .get(CANONICAL_MATHLIB_HEADER)
            .copied()
            .unwrap_or(0);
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
        let prewarm_conc = if settings.prewarm_concurrency > 0 {
            settings.prewarm_concurrency
        } else {
            phys_n.clamp(2, 48)
        };
        let disk_closure = resolve_mathlib_closure_from_disk(
            &settings.project_dir,
            launch_spec.env.get("LEAN_PATH").map(String::as_str),
            launch_spec.env.get("LEAN_SYSROOT").map(String::as_str),
        );

        let initial_lifecycle = if settings.disable_prewarm || tier1_min == 0 {
            PoolLifecycle::Serving
        } else {
            PoolLifecycle::BootingWave1
        };

        let tier1_slots: Vec<Tier1Slot> = (0..tier1_max).map(|_| Tier1Slot::Vacant).collect();
        let inner = PoolInner {
            lifecycle: initial_lifecycle,
            tier1_slots,
            tier1_waiters: BinaryHeap::new(),
            heap_seq: 0,
            spawn_health: SpawnHealth::default(),
            last_scale_up_at: None,
            saturated_since: None,
            standby_free: Vec::with_capacity(standby_target),
            standby_busy_count: 0,
            standby_soft_cancelling: 0,
            standby_warming: 0,
            tier2a_free: Vec::with_capacity(tier2a_max),
            tier2a_busy_count: 0,
            tier2a_soft_cancelling: 0,
            tier2a_warming: 0,
            tier2a_waiters: VecDeque::new(),
            tier2b_idle: Vec::with_capacity(tier2b_max),
            tier2b_busy_count: 0,
            tier2b_soft_cancelling: 0,
            tier2b_warming: 0,
            tier2b_waiters: VecDeque::new(),
            tier2b_inflight_init: HashMap::new(),
            aux_worker_meta: HashMap::new(),
            queued_snippets: 0,
            queued_bytes: 0,
            ewma_exec_s: 0.25,
            ewma_import_s: 4.5,
            latency_ring_ms: VecDeque::with_capacity(4096),
            hist_buckets: [0; 17],
            hist_sum_sec: 0.0,
            hist_count: 0,
            counters: PoolCounters::default(),
        };

        let anon_rss_max_kb = settings.anon_rss_max_mb * 1024;
        let cancel_grace = Duration::from_millis(settings.cancel_grace_ms.max(50));
        let scale_down_cooldown = Duration::from_secs_f64(settings.scale_down_cooldown_s);
        let saturation_window_s = settings.saturation_window_s;
        let group_ttl = Duration::from_secs_f64(settings.group_winner_ttl_s);
        let fast_lane_reserve = settings.fast_lane_reserve;
        let prewarm_configured = !settings.disable_prewarm;

        Arc::new(Self {
            settings,
            launch_spec,
            topology,
            default_options,
            boot_instant: Instant::now(),
            n_phys_workers: phys_n,
            tier1_min,
            tier1_max,
            standby_target,
            tier2a_max,
            tier2b_max,
            fast_lane_reserve,
            anon_rss_max_kb,
            cancel_grace,
            scale_down_cooldown,
            saturation_window_s,
            prewarm_configured,
            state: Mutex::new(inner),
            groups: Mutex::new(GroupFlightState::new(group_ttl)),
            group_token_seq: AtomicU64::new(1),
            disk_public_closure: disk_closure,
            closure_state: RwLock::new(ClosureProbeState::Unprobed),
            empty_closure: Arc::new(HashSet::new()),
            warm_sem: Arc::new(Semaphore::new(prewarm_conc)),
            oneshot_sem: Arc::new(Semaphore::new(8)),
            exec_sem: Arc::new(Semaphore::new(tier1_max.max(8))),
            cleanup_tasks: Mutex::new(JoinSet::new()),
            bg_tasks: Mutex::new(JoinSet::new()),
        })
    }

    fn track_cleanup(&self, fut: impl std::future::Future<Output = ()> + Send + 'static) {
        if tokio::runtime::Handle::try_current().is_ok() {
            let mut set = self.cleanup_tasks.lock();
            while set.try_join_next().is_some() {}
            set.spawn(fut);
        }
    }

    fn track_bg(&self, fut: impl std::future::Future<Output = ()> + Send + 'static) {
        if tokio::runtime::Handle::try_current().is_ok() {
            let mut set = self.bg_tasks.lock();
            while set.try_join_next().is_some() {}
            set.spawn(fut);
        }
    }

    fn track_close(&self, mut w: Box<ReplWorker>) {
        self.track_cleanup(async move {
            w.close().await;
        });
    }

    fn track_close_batch(&self, workers: Vec<Box<ReplWorker>>) {
        for w in workers {
            self.track_close(w);
        }
    }

    fn rank_to_cpu(&self, rank: usize) -> Option<usize> {
        if let Some(&c) = self.topology.physical_cpus.get(rank) {
            return Some(c);
        }
        if self.settings.allow_smt {
            if let Some(&c) = self
                .topology
                .smt_cpus
                .get(rank.saturating_sub(self.topology.physical_cpus.len()))
            {
                return Some(c);
            }
        }
        (!self.topology.physical_cpus.is_empty())
            .then(|| self.topology.physical_cpus[rank % self.topology.physical_cpus.len()])
    }

    fn promote_standby(&self, sb: &mut ReplWorker, rank: usize) {
        sb.role = WorkerRole::Mathlib;
        sb.core_rank = Some(rank);
        sb.cpu_core = self.rank_to_cpu(rank);
        if let (Some(pid), Some(core)) = (sb.pid, sb.cpu_core) {
            set_process_tree_affinity(pid, &[core]);
        }
    }

    fn spawn_bg_t1(self: &Arc<Self>, rank: usize) {
        let m = Arc::clone(self);
        self.track_bg(async move {
            m.bg_warm_tier1_rank(rank).await;
        });
    }

    fn spawn_bg_t2a(self: &Arc<Self>) {
        let m = Arc::clone(self);
        self.track_bg(async move {
            m.bg_warm_tier2a().await;
        });
    }

    pub fn mathlib_closure_snapshot(&self) -> Arc<HashSet<String>> {
        match &*self.closure_state.read() {
            ClosureProbeState::Ready(set) => Arc::clone(set),
            _ => Arc::clone(&self.empty_closure),
        }
    }

    pub fn mathlib_closure_len(&self) -> usize {
        match &*self.closure_state.read() {
            ClosureProbeState::Ready(set) => set.len(),
            _ => 0,
        }
    }

    pub fn uptime_s(&self) -> f64 {
        (self.boot_instant.elapsed().as_secs_f64() * 1000.0).round() / 1000.0
    }

    #[cfg(test)]
    pub fn lifecycle(&self) -> PoolLifecycle {
        self.state.lock().lifecycle
    }

    pub fn begin_drain(&self, drain_timeout: Duration) {
        let now = Instant::now();
        let mut g = self.state.lock();
        if !g.lifecycle.is_stopped() {
            g.lifecycle = PoolLifecycle::Draining {
                started_at: now,
                deadline: now + drain_timeout,
            };
        }
    }

    pub fn note_tier1_closure_hit(&self) {
        self.state.lock().counters.tier1_closure_hits_total += 1;
    }

    pub fn note_client_disconnect(&self) {
        self.state.lock().counters.client_disconnects_total += 1;
    }

    pub fn next_group_member_token(&self) -> u64 {
        self.group_token_seq.fetch_add(1, Ordering::Relaxed)
    }

    pub fn record_latency_s(&self, elapsed_s: f64) {
        let sec = if elapsed_s.is_finite() && elapsed_s >= 0.0 {
            elapsed_s
        } else {
            0.0
        };
        let mut g = self.state.lock();
        g.ewma_exec_s = 0.85 * g.ewma_exec_s + 0.15 * sec;
        if g.latency_ring_ms.len() >= 4096 {
            g.latency_ring_ms.pop_front();
        }
        g.latency_ring_ms.push_back(sec * 1000.0);
        g.hist_sum_sec += sec;
        g.hist_count += 1;
        let idx = HIST_BOUNDS_SEC.iter().position(|&b| sec <= b).unwrap_or(16);
        g.hist_buckets[idx] += 1;
    }

    pub fn try_admit(
        self: &Arc<Self>,
        snippets: usize,
        bytes: usize,
        req_timeout_s: f64,
    ) -> Result<AdmissionGuard, AdmitError> {
        let mut g = self.state.lock();
        if !g.lifecycle.accepts_new_requests() {
            g.counters.admission_rejects_total += 1;
            return Err(AdmitError::Draining { retry_after_s: 5 });
        }
        if snippets > self.settings.max_queued_snippets || bytes > self.settings.max_queued_bytes {
            g.counters.admission_rejects_total += 1;
            return Err(AdmitError::TooLarge {
                detail: format!(
                    "Request batch ({snippets} items, {bytes} bytes) exceeds server limits ({} items, {} bytes)",
                    self.settings.max_queued_snippets, self.settings.max_queued_bytes
                ),
            });
        }

        let workers = g.live_tier1_count().max(self.tier1_min).max(1) as f64;
        let est_wait_s = ((g.queued_snippets as f64) * g.ewma_exec_s.max(0.01)) / workers;
        let retry_after_s = (est_wait_s.ceil() as u64).clamp(1, 30);

        if g.queued_snippets + snippets > self.settings.max_queued_snippets
            || g.queued_bytes + bytes > self.settings.max_queued_bytes
        {
            g.counters.admission_rejects_total += 1;
            return Err(AdmitError::Overloaded {
                detail: "Server admission queue saturated; retry shortly".to_string(),
                retry_after_s,
            });
        }
        let budget_s = self.settings.max_wait_s.max(req_timeout_s);
        if g.queued_snippets > self.tier1_max.saturating_mul(2).max(16)
            && est_wait_s > budget_s * 1.25
        {
            g.counters.admission_rejects_total += 1;
            return Err(AdmitError::Overloaded {
                detail: format!(
                    "Predicted queue wait ({est_wait_s:.1}s) exceeds request budget; retry shortly"
                ),
                retry_after_s,
            });
        }

        g.queued_snippets += snippets;
        g.queued_bytes += bytes;
        Ok(AdmissionGuard { manager: Arc::clone(self), snippets, bytes })
    }

    pub fn register_group_member(
        self: &Arc<Self>,
        tenant_scope: &str,
        group_id: &str,
        group_join: bool,
        bypass_cache: bool,
        snippet_count: usize,
    ) -> GroupTicket {
        let key = (tenant_scope.to_string(), group_id.to_string());
        let now = Instant::now();
        let n_snips = snippet_count.max(1);
        let mut g = self.groups.lock();
        g.prune_expired(now);

        let allow_hist = group_join && !bypass_cache;
        let existing = g.phases.remove(&key);
        let (phase, wave, rx, prior_winner, prior_is_active) = match existing {
            Some(GroupPhase::Open { wave, active_snippets, cancel_tx }) if !bypass_cache => {
                let rx = cancel_tx.subscribe();
                let next = GroupPhase::Open {
                    wave,
                    active_snippets: active_snippets.saturating_add(n_snips),
                    cancel_tx,
                };
                (next, wave, rx, None, false)
            }
            Some(GroupPhase::Won { wave, active_snippets, win, cancel_tx, won_at }) if !bypass_cache => {
                let rx = cancel_tx.subscribe();
                let next = GroupPhase::Won {
                    wave,
                    active_snippets: active_snippets.saturating_add(n_snips),
                    win: win.clone(),
                    cancel_tx,
                    won_at,
                };
                (next, wave, rx, Some(win), true)
            }
            Some(GroupPhase::Closed { wave, win, expires }) if allow_hist && now < expires => {
                let (cancel_tx, rx) = watch::channel(Some(win.clone()));
                // Keep Closed phase intact so historical TTL and winner retry exemption remain intact.
                drop(cancel_tx);
                let next = GroupPhase::Closed { wave, win: win.clone(), expires };
                g.phases.insert(key.clone(), next);
                return GroupTicket {
                    manager: Arc::clone(self),
                    key,
                    wave,
                    remaining_snippets: Mutex::new(0),
                    rx,
                    prior_winner: Some(win),
                    prior_is_active: false,
                };
            }
            other => {
                // Fresh wave (either no prior group, expired Closed, group_join=false, or bypass_cache=true).
                let wave = g.alloc_wave();
                let (cancel_tx, rx) = watch::channel(None);
                // If an active wave was running and this request has bypass_cache=true, restore the active wave
                // and run this bypass batch on an isolated local wave.
                if bypass_cache {
                    if let Some(prev @ (GroupPhase::Open { .. } | GroupPhase::Won { .. })) = other {
                        g.phases.insert(key.clone(), prev);
                        return GroupTicket {
                            manager: Arc::clone(self),
                            key,
                            wave,
                            remaining_snippets: Mutex::new(0),
                            rx,
                            prior_winner: None,
                            prior_is_active: false,
                        };
                    }
                }
                let next = GroupPhase::Open {
                    wave,
                    active_snippets: n_snips,
                    cancel_tx,
                };
                (next, wave, rx, None, false)
            }
        };

        g.phases.insert(key.clone(), phase);
        GroupTicket {
            manager: Arc::clone(self),
            key,
            wave,
            remaining_snippets: Mutex::new(n_snips),
            rx,
            prior_winner,
            prior_is_active,
        }
    }

    fn decrement_group_snippets(&self, key: &(String, String), wave: u64, count: usize) {
        let now = Instant::now();
        let mut g = self.groups.lock();
        let ttl = g.winner_ttl;
        let transition = match g.phases.get_mut(key) {
            Some(GroupPhase::Open { wave: w, active_snippets, .. }) if *w == wave => {
                *active_snippets = active_snippets.saturating_sub(count);
                if *active_snippets == 0 { Some(None) } else { None }
            }
            Some(GroupPhase::Won { wave: w, active_snippets, win, won_at, .. }) if *w == wave => {
                *active_snippets = active_snippets.saturating_sub(count);
                if *active_snippets == 0 {
                    Some(Some((win.clone(), *won_at + ttl)))
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(next_opt) = transition {
            match next_opt {
                None => {
                    g.phases.remove(key);
                }
                Some((win, expires)) => {
                    g.phases.insert(
                        key.clone(),
                        GroupPhase::Closed { wave, win, expires },
                    );
                    g.push_closed_fifo(key.clone(), wave);
                }
            }
        }
        g.prune_expired(now);
    }

    pub fn cancel_group(
        &self,
        tenant_scope: &str,
        group_id: &str,
        winner_id: &str,
        member_token: Option<u64>,
        winner_code: Option<String>,
        expected_wave: Option<u64>,
        overwrite: bool,
    ) -> usize {
        let key = (tenant_scope.to_string(), group_id.to_string());
        let win = GroupWinner {
            display_id: winner_id.to_string(),
            member_token,
            winner_code,
        };
        let now = Instant::now();
        let mut g = self.groups.lock();
        g.prune_expired(now);
        let ttl = g.winner_ttl;

        let cancelled_inflight = match g.phases.remove(&key) {
            Some(GroupPhase::Open { wave, active_snippets, cancel_tx }) => {
                if expected_wave.map_or(false, |ew| ew != wave) {
                    g.phases.insert(key, GroupPhase::Open { wave, active_snippets, cancel_tx });
                    return 0;
                }
                let _ = cancel_tx.send(Some(win.clone()));
                let inflight = if member_token.is_some() {
                    active_snippets.saturating_sub(1)
                } else {
                    active_snippets
                };
                g.phases.insert(
                    key,
                    GroupPhase::Won {
                        wave,
                        active_snippets,
                        win,
                        cancel_tx,
                        won_at: now,
                    },
                );
                inflight
            }
            Some(GroupPhase::Won { wave, active_snippets, win: prev_win, cancel_tx, won_at }) => {
                if expected_wave.map_or(false, |ew| ew != wave) {
                    g.phases.insert(
                        key,
                        GroupPhase::Won { wave, active_snippets, win: prev_win, cancel_tx, won_at },
                    );
                    return 0;
                }
                let next_win = if overwrite {
                    let _ = cancel_tx.send(Some(win.clone()));
                    win
                } else {
                    prev_win
                };
                g.phases.insert(
                    key,
                    GroupPhase::Won {
                        wave,
                        active_snippets,
                        win: next_win,
                        cancel_tx,
                        won_at: if overwrite { now } else { won_at },
                    },
                );
                if overwrite { active_snippets } else { 0 }
            }
            Some(GroupPhase::Closed { wave, win: prev_win, expires }) => {
                if overwrite || now >= expires {
                    let new_wave = g.alloc_wave();
                    g.phases.insert(
                        key.clone(),
                        GroupPhase::Closed { wave: new_wave, win, expires: now + ttl },
                    );
                    g.push_closed_fifo(key, new_wave);
                } else {
                    g.phases.insert(key, GroupPhase::Closed { wave, win: prev_win, expires });
                }
                0
            }
            None => {
                let new_wave = g.alloc_wave();
                g.phases.insert(
                    key.clone(),
                    GroupPhase::Closed { wave: new_wave, win, expires: now + ttl },
                );
                g.push_closed_fifo(key, new_wave);
                0
            }
        };

        drop(g);
        self.state.lock().counters.group_cancels_total += 1;
        cancelled_inflight
    }

    pub async fn start_prewarm(self: &Arc<Self>) {
        let mgr_reaper = Arc::clone(self);
        self.track_bg(async move {
            mgr_reaper.reaper_loop().await;
        });

        if self.settings.disable_prewarm || self.tier1_min == 0 {
            {
                let mut g = self.state.lock();
                if matches!(g.lifecycle, PoolLifecycle::BootingWave1 | PoolLifecycle::WarmingWave2) {
                    g.lifecycle = PoolLifecycle::Serving;
                }
            }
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

        let now = Instant::now();
        let (wave1_ranks, warm_t2a) = {
            let mut g = self.state.lock();
            if !g.lifecycle.accepts_new_requests() {
                return;
            }
            let mut ranks = Vec::with_capacity(wave1_target);
            for _ in 0..wave1_target {
                if let Some(r) = g.pop_allocatable_rank(now) {
                    g.tier1_slots[r] = Tier1Slot::WarmingBg { started_at: now };
                    ranks.push(r);
                }
            }
            let t2a = g.tier2a_warming == 0 && g.tier2a_free.is_empty();
            if t2a {
                g.tier2a_warming += 1;
            }
            (ranks, t2a)
        };
        if warm_t2a {
            self.spawn_bg_t2a();
        }

        let mut w1_set = JoinSet::new();
        for r in wave1_ranks {
            let m = Arc::clone(self);
            w1_set.spawn(async move {
                m.bg_warm_tier1_rank(r).await;
            });
        }
        while w1_set.join_next().await.is_some() {}

        let now2 = Instant::now();
        let wave2_ranks = {
            let mut g = self.state.lock();
            if !g.lifecycle.accepts_new_requests() {
                return;
            }
            if g.lifecycle == PoolLifecycle::BootingWave1 {
                g.lifecycle = PoolLifecycle::WarmingWave2;
            }
            let rem = self.tier1_min.saturating_sub(g.planned_tier1_count());
            let mut ranks = Vec::with_capacity(rem);
            for _ in 0..rem {
                if let Some(r) = g.pop_allocatable_rank(now2) {
                    g.tier1_slots[r] = Tier1Slot::WarmingBg { started_at: now2 };
                    ranks.push(r);
                }
            }
            ranks
        };

        let mgr_w2 = Arc::clone(self);
        self.track_bg(async move {
            let mut w2_set = JoinSet::new();
            for r in wave2_ranks {
                let m = Arc::clone(&mgr_w2);
                w2_set.spawn(async move {
                    m.bg_warm_tier1_rank(r).await;
                });
            }
            while w2_set.join_next().await.is_some() {}
            mgr_w2.ensure_standby_replenished();
            let mut g = mgr_w2.state.lock();
            if g.lifecycle == PoolLifecycle::WarmingWave2 {
                g.lifecycle = PoolLifecycle::Serving;
            }
        });
    }

    fn tier2a_init_command(&self) -> String {
        let opts = validate_and_format_lean_options(&self.default_options).unwrap_or_default();
        if opts.is_empty() {
            "section\nend".to_string()
        } else {
            format!("{opts}\nsection\nend")
        }
    }

    async fn create_and_prep_worker(
        self: &Arc<Self>,
        header: &str,
        init_code: &str,
        role: WorkerRole,
        timeout_s: f64,
        core_rank: Option<usize>,
        cpu_core: Option<usize>,
        acquire_warm_permit: bool,
    ) -> Result<Box<ReplWorker>, PrepFailure> {
        let _permit = if acquire_warm_permit {
            self.warm_sem.acquire().await.ok()
        } else {
            None
        };
        if self.state.lock().lifecycle.is_stopped() {
            return Err(PrepFailure::shutting_down());
        }
        let t0 = Instant::now();
        let mut worker = Box::new(ReplWorker::new(
            header.to_string(),
            role,
            Arc::clone(&self.launch_spec),
            self.settings.max_repl_uses,
            self.anon_rss_max_kb,
            core_rank,
            cpu_core,
            self.settings.coop_cancel,
        ));
        if let Err(e) = worker.start().await {
            self.state.lock().counters.spawn_failures_total += 1;
            return Err(PrepFailure::err(
                e.to_string(),
                t0.elapsed().as_secs_f64(),
                PrepFailureKind::WorkerCrash,
            ));
        }
        self.state.lock().counters.spawns_total += 1;

        let has_init = !init_code.trim().is_empty();
        if let Some(code) = has_init
            .then_some(init_code)
            .or_else(|| (role == WorkerRole::Init).then_some("example : True := trivial"))
        {
            match worker
                .send_command(
                    code,
                    timeout_s.max(0.5),
                    ReplCmdOpts {
                        infotree: None,
                        include_decls: false,
                        max_heartbeats: None,
                        force_no_env: false,
                        is_user_query: false,
                    },
                )
                .await
            {
                Ok(out) => {
                    let sum = summarize_lean_payload(&out.raw_json);
                    if sum.has_error || !sum.has_env || worker.base_env_id.is_none() {
                        worker.close().await;
                        return Err(PrepFailure {
                            raw_response: (has_init && (sum.has_env || sum.has_error))
                                .then(|| Arc::new(out.raw_json)),
                            error: if !has_init {
                                "Init worker initialization failed: missing env"
                            } else if !sum.has_env || worker.base_env_id.is_none() {
                                "Header initialization failed: missing env"
                            } else {
                                "Header initialization failed"
                            }
                            .to_string(),
                            elapsed_s: out.elapsed_s,
                            kind: PrepFailureKind::HeaderLeanError,
                        });
                    }
                    if matches!(role, WorkerRole::Mathlib | WorkerRole::Standby) {
                        let mut g = self.state.lock();
                        g.ewma_import_s = 0.8 * g.ewma_import_s + 0.2 * out.elapsed_s;
                    }
                }
                Err(e) => {
                    worker.close().await;
                    if has_init {
                        self.state.lock().counters.spawn_failures_total += 1;
                    }
                    let kind = match e {
                        ReplError::Timeout(_) => PrepFailureKind::HeaderTimeout,
                        _ => PrepFailureKind::WorkerCrash,
                    };
                    return Err(PrepFailure::err(e.to_string(), t0.elapsed().as_secs_f64(), kind));
                }
            }
        }

        if matches!(role, WorkerRole::Mathlib | WorkerRole::Standby)
            && self.launch_spec.caps.ephemeral
        {
            let should_probe = {
                let mut cs = self.closure_state.write();
                let now = Instant::now();
                match *cs {
                    ClosureProbeState::Unprobed => {
                        *cs = ClosureProbeState::Probing;
                        true
                    }
                    ClosureProbeState::Failed { retry_after } if now >= retry_after => {
                        *cs = ClosureProbeState::Probing;
                        true
                    }
                    _ => false,
                }
            };
            if should_probe {
                let mut probe_guard = ScopeGuard::new({
                    let mgr = Arc::clone(self);
                    move || {
                        let mut cs = mgr.closure_state.write();
                        if matches!(*cs, ClosureProbeState::Probing) {
                            *cs = ClosureProbeState::Unprobed;
                        }
                    }
                });
                match worker.send_internal_probe(CLOSURE_PROBE_CMD, 15.0).await {
                    Ok(out) => {
                        probe_guard.disarm();
                        let mut cs = self.closure_state.write();
                        if let Some(set) = parse_closure_probe(&out.raw_json, &self.disk_public_closure) {
                            *cs = ClosureProbeState::Ready(Arc::new(set));
                        } else {
                            *cs = ClosureProbeState::Failed {
                                retry_after: Instant::now() + Duration::from_secs(10),
                            };
                        }
                    }
                    Err(e) => {
                        probe_guard.disarm();
                        *self.closure_state.write() = ClosureProbeState::Failed {
                            retry_after: Instant::now() + Duration::from_secs(10),
                        };
                        worker.close().await;
                        return Err(PrepFailure::err(
                            format!("Closure probe failed: {e}"),
                            t0.elapsed().as_secs_f64(),
                            PrepFailureKind::WorkerCrash,
                        ));
                    }
                }
            }
            if !self.settings.is_repro_profile() {
                match worker.send_internal_probe(HYDRATION_PROBE_CMD, 20.0).await {
                    Ok(h_out) => {
                        if summarize_lean_payload(&h_out.raw_json).has_error {
                            warn!(uuid = %worker.uuid, "env:0 hydration probe reported Lean error");
                        }
                    }
                    Err(e) => {
                        warn!(uuid = %worker.uuid, error = %e, "env:0 hydration probe failed; closing worker");
                        worker.close().await;
                        return Err(PrepFailure::err(
                            format!("Hydration probe failed: {e}"),
                            t0.elapsed().as_secs_f64(),
                            PrepFailureKind::WorkerCrash,
                        ));
                    }
                }
            }
        }
        worker.sample_anon_rss_kb();
        Ok(worker)
    }

    async fn bg_warm_tier1_rank(self: Arc<Self>, rank: usize) {
        let mut cancel_guard = ScopeGuard::new({
            let m = Arc::clone(&self);
            move || {
                let mut g = m.state.lock();
                if matches!(g.tier1_slots.get(rank), Some(Tier1Slot::WarmingBg { .. })) {
                    g.tier1_slots[rank] = Tier1Slot::Vacant;
                }
            }
        });

        loop {
            let res = self
                .create_and_prep_worker(
                    CANONICAL_MATHLIB_HEADER,
                    CANONICAL_MATHLIB_HEADER,
                    WorkerRole::Mathlib,
                    90.0,
                    Some(rank),
                    self.rank_to_cpu(rank),
                    true,
                )
                .await;
            let (mut dead, mut retry_delay) = (Vec::new(), None);
            {
                let mut g = self.state.lock();
                match res {
                    Ok(w) => {
                        g.spawn_health.record_success();
                        if g.lifecycle.is_stopped() {
                            if let Some(slot) = g.tier1_slots.get_mut(rank) {
                                *slot = Tier1Slot::Vacant;
                            }
                            dead.push(w);
                        } else {
                            g.hand_off_or_park_tier1(w, self.fast_lane_reserve, &mut dead);
                        }
                    }
                    Err(fail) => {
                        let now = Instant::now();
                        let delay = g.spawn_health.record_failure(now, fail.error);
                        let failures = g.spawn_health.consecutive_failures;
                        let still_planned = g.planned_tier1_count().saturating_sub(1);
                        if !g.lifecycle.is_stopped()
                            && g.live_tier1_waiters_count() > 0
                            && still_planned == 0
                            && failures < 3
                        {
                            g.tier1_slots[rank] = Tier1Slot::WarmingBg { started_at: now };
                            retry_delay = Some(delay.min(Duration::from_secs(2)));
                        } else {
                            g.tier1_slots[rank] = Tier1Slot::Backoff {
                                until: now + delay,
                                failures,
                            };
                            if !g.lifecycle.is_stopped() && failures >= 3 && g.planned_tier1_count() == 0 {
                                g.fail_all_tier1_waiters(WaitCloseReason::SpawnCircuitOpen);
                            }
                        }
                    }
                }
            }
            self.track_close_batch(dead);
            if let Some(delay) = retry_delay {
                tokio::time::sleep(delay).await;
                if self.state.lock().lifecycle.is_stopped() {
                    cancel_guard.disarm();
                    break;
                }
                continue;
            }
            cancel_guard.disarm();
            break;
        }
    }

    async fn bg_warm_standby(self: Arc<Self>) {
        let mut cancel_guard = ScopeGuard::new({
            let m = Arc::clone(&self);
            move || {
                let mut g = m.state.lock();
                g.standby_warming = g.standby_warming.saturating_sub(1);
            }
        });
        let res = self
            .create_and_prep_worker(
                CANONICAL_MATHLIB_HEADER,
                CANONICAL_MATHLIB_HEADER,
                WorkerRole::Standby,
                90.0,
                None,
                None,
                true,
            )
            .await;
        cancel_guard.disarm();
        let (mut dead, mut replenish_more) = (Vec::new(), false);
        {
            let mut g = self.state.lock();
            g.standby_warming = g.standby_warming.saturating_sub(1);
            if let Ok(mut w) = res {
                let now = Instant::now();
                if g.lifecycle.is_stopped() {
                    dead.push(w);
                } else if g.live_tier1_waiters_count() > 0 && g.planned_tier1_count() < self.tier1_max {
                    if let Some(rank) = g.pop_allocatable_rank(now) {
                        self.promote_standby(&mut w, rank);
                        g.counters.standby_swaps_total += 1;
                        g.hand_off_or_park_tier1(w, self.fast_lane_reserve, &mut dead);
                        replenish_more = g.lifecycle.accepts_new_requests();
                    } else if g.standby_free.len() < self.standby_target {
                        g.set_aux_meta(&w, WorkerSlotState::Standby);
                        g.standby_free.push(w);
                    } else {
                        dead.push(w);
                    }
                } else if g.standby_free.len() < self.standby_target {
                    g.set_aux_meta(&w, WorkerSlotState::Standby);
                    g.standby_free.push(w);
                } else {
                    dead.push(w);
                }
            }
        }
        self.track_close_batch(dead);
        if replenish_more {
            self.ensure_standby_replenished();
        }
    }

    fn ensure_standby_replenished(self: &Arc<Self>) {
        if self.standby_target == 0 {
            return;
        }
        if tokio::runtime::Handle::try_current().is_err() {
            return;
        }
        let need = {
            let mut g = self.state.lock();
            let now = Instant::now();
            if !g.lifecycle.accepts_new_requests() || g.spawn_health.is_backoff_active(now) {
                return;
            }
            let current = g.standby_free.len()
                + g.standby_warming
                + g.standby_busy_count
                + g.standby_soft_cancelling;
            let n = self.standby_target.saturating_sub(current);
            g.standby_warming += n;
            n
        };
        for _ in 0..need {
            let mgr = Arc::clone(self);
            self.track_bg(async move {
                mgr.bg_warm_standby().await;
            });
        }
    }

    fn release_tier1_rank_and_reconcile(
        self: &Arc<Self>,
        rank: usize,
        is_failure: bool,
        fail_msg: Option<String>,
    ) {
        let (mut bg_rank, mut replenish_sb, mut dead) = (None, false, Vec::new());
        {
            let mut g = self.state.lock();
            let now = Instant::now();
            if is_failure {
                let delay = g
                    .spawn_health
                    .record_failure(now, fail_msg.unwrap_or_else(|| "spawn failed".to_string()));
                let failures = g.spawn_health.consecutive_failures;
                if let Some(slot) = g.tier1_slots.get_mut(rank) {
                    *slot = Tier1Slot::Backoff {
                        until: now + delay,
                        failures,
                    };
                }
            } else if let Some(slot) = g.tier1_slots.get_mut(rank) {
                *slot = Tier1Slot::Vacant;
            }

            let need_for_waiters = !g.lifecycle.is_stopped() && g.live_tier1_waiters_count() > 0;
            let need_for_floor = g.lifecycle.accepts_new_requests()
                && self.prewarm_configured
                && g.planned_tier1_count() < self.tier1_min;

            if need_for_waiters || need_for_floor {
                if let Some(mut sb) = g.pop_live_standby(&mut dead) {
                    self.promote_standby(&mut sb, rank);
                    g.counters.standby_swaps_total += 1;
                    g.hand_off_or_park_tier1(sb, self.fast_lane_reserve, &mut dead);
                    replenish_sb = g.lifecycle.accepts_new_requests();
                } else if is_failure
                    && g.spawn_health.consecutive_failures >= 3
                    && g.planned_tier1_count() == 0
                {
                    g.fail_all_tier1_waiters(WaitCloseReason::SpawnCircuitOpen);
                } else if !is_failure && g.planned_tier1_count() < self.tier1_max {
                    g.tier1_slots[rank] = Tier1Slot::WarmingBg { started_at: now };
                    bg_rank = Some(rank);
                }
            }
        }
        self.track_close_batch(dead);
        if let Some(r) = bg_rank {
            if tokio::runtime::Handle::try_current().is_ok() {
                self.spawn_bg_t1(r);
            } else {
                let mut g = self.state.lock();
                if matches!(g.tier1_slots.get(r), Some(Tier1Slot::WarmingBg { .. })) {
                    g.tier1_slots[r] = Tier1Slot::Vacant;
                }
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
            let total = g.tier2a_free.len()
                + g.tier2a_busy_count
                + g.tier2a_soft_cancelling
                + g.tier2a_warming;
            if !g.lifecycle.is_stopped() && !g.tier2a_waiters.is_empty() && total < self.tier2a_max {
                if is_failure && total == 0 {
                    g.fail_all_tier2a_waiters(WaitCloseReason::SpawnCircuitOpen);
                } else if !is_failure {
                    g.tier2a_warming += 1;
                    bg_t2a = true;
                }
            }
        }
        if bg_t2a {
            if tokio::runtime::Handle::try_current().is_ok() {
                self.spawn_bg_t2a();
            } else {
                let mut g = self.state.lock();
                g.tier2a_warming = g.tier2a_warming.saturating_sub(1);
            }
        }
    }

    async fn bg_warm_tier2a(self: Arc<Self>) {
        let mut cancel_guard = ScopeGuard::new({
            let m = Arc::clone(&self);
            move || {
                m.release_tier2a_warming_and_reconcile(false);
            }
        });
        let res = self
            .create_and_prep_worker("", &self.tier2a_init_command(), WorkerRole::Init, 30.0, None, None, true)
            .await;
        cancel_guard.disarm();
        match res {
            Ok(w) => {
                let mut dead = Vec::new();
                {
                    let mut g = self.state.lock();
                    g.tier2a_warming = g.tier2a_warming.saturating_sub(1);
                    if g.lifecycle.is_stopped() {
                        dead.push(w);
                    } else {
                        g.hand_off_or_park_tier2a(w, &mut dead);
                    }
                }
                self.track_close_batch(dead);
            }
            Err(_) => {
                self.release_tier2a_warming_and_reconcile(true);
            }
        }
    }

    fn should_elastic_scale_up(&self, g: &mut PoolInner, now: Instant, extra_demand: usize) -> bool {
        if !g.lifecycle.accepts_new_requests() || g.spawn_health.is_backoff_active(now) {
            return false;
        }
        let planned = g.planned_tier1_count();
        if planned >= self.tier1_max || g.free_tier1_rank_count(now) == 0 {
            return false;
        }
        let live_waiters = g.live_tier1_waiters_count();
        let total_demand = live_waiters + extra_demand;
        let inflight = g.bg_warming_tier1_count() + g.fg_warming_tier1_count();
        if total_demand == 0 || (planned > 0 && total_demand <= inflight) {
            return false;
        }
        let sat_th = self.saturation_window_s.max(g.ewma_import_s);
        let drain_trig = ((total_demand as f64) * g.ewma_exec_s) / (planned.max(1) as f64)
            > 1.5 * g.ewma_import_s;
        let age_trig = live_waiters > 0 && g.oldest_waiter_age(now).as_secs_f64() >= sat_th;
        let sat_trig = live_waiters > 0
            && g.ready_tier1_count() == 0
            && g.saturated_since
                .map_or(false, |t| now.saturating_duration_since(t).as_secs_f64() >= sat_th);
        if !(planned == 0 || drain_trig || age_trig || sat_trig) {
            return false;
        }
        if planned > 0 && is_memory_pressured() {
            g.counters.memory_pressure_blocks_total += 1;
            return false;
        }
        true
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
            if g.lifecycle.is_stopped() {
                return Err(PrepFailure::shutting_down());
            }
            let now = Instant::now();
            let live_t1 = g.live_tier1_count();
            let ready_t1 = g.ready_tier1_count();
            let free_ranks = g.free_tier1_rank_count(now);
            let eff_reserve = self.fast_lane_reserve.min(live_t1.saturating_sub(1));
            let reserved = !is_fast_lane && eff_reserve > 0 && ready_t1 <= eff_reserve && free_ranks == 0;

            if !reserved {
                if let Some(w) = g.pop_best_tier1_free(self.n_phys_workers, is_fast_lane, preamble, &mut dead) {
                    drop(g);
                    self.track_close_batch(dead);
                    return Ok(w);
                }
            }

            let planned = g.planned_tier1_count();
            if g.spawn_health.is_circuit_open(now) && planned == 0 && g.standby_free.is_empty() {
                drop(g);
                self.track_close_batch(dead);
                return Err(PrepFailure::from_close(WaitCloseReason::SpawnCircuitOpen, false));
            }

            if let Some(rank) = g.pop_allocatable_rank(now) {
                if let Some(mut sb) = g.pop_live_standby(&mut dead) {
                    self.promote_standby(&mut sb, rank);
                    g.mark_tier1_slot_busy(&mut sb, is_fast_lane);
                    g.counters.standby_swaps_total += 1;
                    if planned >= self.tier1_min {
                        g.counters.scale_ups_total += 1;
                        g.last_scale_up_at = Some(now);
                    }
                    drop(g);
                    self.track_close_batch(dead);
                    self.ensure_standby_replenished();
                    return Ok(sb);
                }
                if planned == 0 || (!self.prewarm_configured && planned < self.tier1_min) {
                    if !g.spawn_health.is_backoff_active(now) || planned == 0 {
                        g.tier1_slots[rank] = Tier1Slot::WarmingFg { started_at: now };
                        if planned >= self.tier1_min {
                            g.counters.scale_ups_total += 1;
                            g.last_scale_up_at = Some(now);
                        }
                        fg_rank = Some(rank);
                    }
                } else if planned < self.tier1_min && g.lifecycle.accepts_new_requests() && !g.spawn_health.is_backoff_active(now) {
                    g.tier1_slots[rank] = Tier1Slot::WarmingBg { started_at: now };
                    bg_rank = Some(rank);
                } else if planned < self.tier1_max && self.should_elastic_scale_up(&mut g, now, 1) {
                    g.tier1_slots[rank] = Tier1Slot::WarmingBg { started_at: now };
                    g.counters.scale_ups_total += 1;
                    g.last_scale_up_at = Some(now);
                    bg_rank = Some(rank);
                }
            }

            if fg_rank.is_none()
                && is_fast_lane
                && !g.standby_free.is_empty()
                && g.all_tier1_busy_long(Duration::from_millis(120))
            {
                if let Some(mut sb) = g.pop_live_standby(&mut dead) {
                    sb.role = WorkerRole::BurstMathlib;
                    sb.busy_since = Some(now);
                    g.standby_busy_count += 1;
                    g.counters.fast_lane_bursts_total += 1;
                    g.set_aux_meta(&sb, WorkerSlotState::BurstBusy);
                    drop(g);
                    self.track_close_batch(dead);
                    if let Some(br) = bg_rank {
                        self.spawn_bg_t1(br);
                    }
                    self.ensure_standby_replenished();
                    return Ok(sb);
                }
            }

            if fg_rank.is_none() {
                let (tx, rx) = oneshot::channel();
                let now_us = self.boot_instant.elapsed().as_micros() as u64;
                let off_us = (cost_offset_s.max(0.0) * 1_000_000.0) as u64;
                g.heap_seq = g.heap_seq.wrapping_add(1);
                let seq = g.heap_seq;
                if g.ready_tier1_count() == 0 && g.saturated_since.is_none() {
                    g.saturated_since = Some(now);
                }
                g.tier1_waiters.push(Tier1Waiter {
                    priority_key_us: now_us.saturating_add(off_us),
                    seq,
                    enqueued_at: now,
                    is_fast_lane,
                    tx,
                });
                let m = Arc::clone(self);
                waiter_guard = Some(OneshotGuard::new(rx, move |orphan: Box<ReplWorker>| {
                    let mut dead_o = Vec::new();
                    {
                        let mut g = m.state.lock();
                        if let Some(r) = orphan.core_rank {
                            if matches!(g.tier1_slots.get(r), Some(Tier1Slot::Busy { .. })) {
                                g.tier1_slots[r] = Tier1Slot::Vacant;
                            }
                        }
                        if g.lifecycle.is_stopped() {
                            dead_o.push(orphan);
                        } else {
                            g.hand_off_or_park_tier1(orphan, m.fast_lane_reserve, &mut dead_o);
                        }
                    }
                    m.track_close_batch(dead_o);
                }));
            }
        }

        self.track_close_batch(dead);
        if let Some(br) = bg_rank {
            self.spawn_bg_t1(br);
        }

        if let Some(rank) = fg_rank {
            let mut guard = ScopeGuard::new({
                let m = Arc::clone(self);
                move || {
                    m.release_tier1_rank_and_reconcile(rank, false, None);
                }
            });
            let rem_s = deadline.saturating_duration_since(Instant::now()).as_secs_f64().max(1.0);
            let res = self
                .create_and_prep_worker(
                    CANONICAL_MATHLIB_HEADER,
                    CANONICAL_MATHLIB_HEADER,
                    WorkerRole::Mathlib,
                    rem_s,
                    Some(rank),
                    self.rank_to_cpu(rank),
                    false,
                )
                .await;
            guard.disarm();
            return match res {
                Ok(mut w) => {
                    let stopped = {
                        let mut g = self.state.lock();
                        if g.lifecycle.is_stopped() {
                            g.tier1_slots[rank] = Tier1Slot::Vacant;
                            true
                        } else {
                            g.spawn_health.record_success();
                            g.mark_tier1_slot_busy(&mut w, is_fast_lane);
                            false
                        }
                    };
                    if stopped {
                        w.close().await;
                        return Err(PrepFailure::shutting_down());
                    }
                    self.ensure_standby_replenished();
                    Ok(w)
                }
                Err(fail) => {
                    self.release_tier1_rank_and_reconcile(rank, true, Some(fail.error.clone()));
                    Err(fail)
                }
            };
        }

        let guard = waiter_guard
            .ok_or_else(|| PrepFailure::err("Internal waiter registration failure", 0.0, PrepFailureKind::Internal))?;
        match guard.recv_timeout(deadline.saturating_duration_since(Instant::now())).await {
            WaitResult::Handed(w) => Ok(w),
            WaitResult::Closed(reason) => Err(PrepFailure::from_close(reason, self.state.lock().lifecycle.is_stopped())),
            WaitResult::TimedOut => Err(PrepFailure::queue_timeout(
                format!("Timed out after {q_wait:.1}s waiting for a Mathlib REPL"),
                q_wait,
            )),
        }
    }

    pub async fn acquire_init_repl(self: &Arc<Self>, timeout_s: f64) -> Result<Box<ReplWorker>, PrepFailure> {
        let q_wait = self.settings.max_wait_s.max(timeout_s);
        let deadline = Instant::now() + Duration::from_secs_f64(q_wait);
        let (mut dead, mut spawn_fg, mut waiter_guard) = (Vec::new(), false, None);

        {
            let mut g = self.state.lock();
            if g.lifecycle.is_stopped() {
                return Err(PrepFailure::shutting_down());
            }
            while let Some(mut w) = g.tier2a_free.pop() {
                if w.is_running() && !w.is_exhausted() {
                    w.busy_since = Some(Instant::now());
                    g.tier2a_busy_count += 1;
                    g.set_aux_meta(&w, WorkerSlotState::Busy);
                    drop(g);
                    self.track_close_batch(dead);
                    return Ok(w);
                }
                g.aux_worker_meta.remove(&w.uuid);
                dead.push(w);
            }
            let total = g.tier2a_free.len()
                + g.tier2a_busy_count
                + g.tier2a_soft_cancelling
                + g.tier2a_warming;
            if total < self.tier2a_max {
                g.tier2a_warming += 1;
                spawn_fg = true;
            } else {
                let (tx, rx) = oneshot::channel();
                g.tier2a_waiters.push_back(tx);
                let m = Arc::clone(self);
                waiter_guard = Some(OneshotGuard::new(rx, move |orphan: Box<ReplWorker>| {
                    let mut dead_o = Vec::new();
                    {
                        let mut g = m.state.lock();
                        g.tier2a_busy_count = g.tier2a_busy_count.saturating_sub(1);
                        g.hand_off_or_park_tier2a(orphan, &mut dead_o);
                    }
                    m.track_close_batch(dead_o);
                }));
            }
        }
        self.track_close_batch(dead);

        if spawn_fg {
            let mut guard = ScopeGuard::new({
                let m = Arc::clone(self);
                move || {
                    m.release_tier2a_warming_and_reconcile(false);
                }
            });
            let rem_s = deadline.saturating_duration_since(Instant::now()).as_secs_f64().max(1.0);
            let res = self
                .create_and_prep_worker("", &self.tier2a_init_command(), WorkerRole::Init, rem_s, None, None, false)
                .await;
            guard.disarm();
            return match res {
                Ok(mut w) => {
                    let stopped = {
                        let mut g = self.state.lock();
                        g.tier2a_warming = g.tier2a_warming.saturating_sub(1);
                        if g.lifecycle.is_stopped() {
                            true
                        } else {
                            w.busy_since = Some(Instant::now());
                            g.tier2a_busy_count += 1;
                            g.set_aux_meta(&w, WorkerSlotState::Busy);
                            false
                        }
                    };
                    if stopped {
                        w.close().await;
                        return Err(PrepFailure::shutting_down());
                    }
                    Ok(w)
                }
                Err(fail) => {
                    self.release_tier2a_warming_and_reconcile(true);
                    Err(fail)
                }
            };
        }

        let guard = waiter_guard
            .ok_or_else(|| PrepFailure::err("Internal Init waiter failure", 0.0, PrepFailureKind::Internal))?;
        match guard.recv_timeout(deadline.saturating_duration_since(Instant::now())).await {
            WaitResult::Handed(w) => Ok(w),
            WaitResult::Closed(reason) => Err(PrepFailure::from_close(reason, self.state.lock().lifecycle.is_stopped())),
            WaitResult::TimedOut => Err(PrepFailure::queue_timeout(
                format!("Timed out after {q_wait:.1}s waiting for Init REPL"),
                q_wait,
            )),
        }
    }

    pub async fn acquire_fallback_repl(
        self: &Arc<Self>,
        canonical_header: &str,
        timeout_s: f64,
    ) -> Result<Box<ReplWorker>, PrepFailure> {
        let q_wait = self.settings.max_wait_s.max(timeout_s);
        let deadline = Instant::now() + Duration::from_secs_f64(q_wait);
        let orphan_t2b = |m: Arc<PoolManager>| move |opt: Option<Box<ReplWorker>>| {
            let mut dead_o = Vec::new();
            {
                let mut g = m.state.lock();
                if opt.is_some() {
                    g.tier2b_busy_count = g.tier2b_busy_count.saturating_sub(1);
                }
                g.wake_next_tier2b_waiter(opt, &mut dead_o);
            }
            m.track_close_batch(dead_o);
        };

        loop {
            let (mut dead, mut inflight_rx, mut wait_slot_guard, mut evicted, mut spawn_leader) =
                (Vec::new(), None, None, None, false);
            {
                let mut g = self.state.lock();
                if g.lifecycle.is_stopped() {
                    return Err(PrepFailure::shutting_down());
                }
                if let Some(hit) = g.pop_tier2b_matching(canonical_header, &mut dead) {
                    drop(g);
                    self.track_close_batch(dead);
                    return Ok(hit);
                }
                if let Some(tx) = g.tier2b_inflight_init.get(canonical_header) {
                    inflight_rx = Some(tx.subscribe());
                } else {
                    let total = g.tier2b_idle.len()
                        + g.tier2b_busy_count
                        + g.tier2b_soft_cancelling
                        + g.tier2b_warming;
                    if total < self.tier2b_max || !g.tier2b_idle.is_empty() {
                        if total >= self.tier2b_max {
                            let old = g.tier2b_idle.remove(0);
                            g.aux_worker_meta.remove(&old.uuid);
                            evicted = Some(old);
                        }
                        g.tier2b_warming += 1;
                        let (tx, rx) = watch::channel(None);
                        g.tier2b_inflight_init.insert(canonical_header.to_string(), tx);
                        inflight_rx = Some(rx);
                        spawn_leader = true;
                    } else {
                        let (tx, rx) = oneshot::channel();
                        g.tier2b_waiters.push_back(Tier2bWaiter {
                            header: canonical_header.to_string(),
                            tx,
                        });
                        wait_slot_guard = Some(OneshotGuard::new(rx, orphan_t2b(Arc::clone(self))));
                    }
                }
            }
            self.track_close_batch(dead);
            if let Some(ev) = evicted {
                self.track_close(ev);
            }

            if spawn_leader {
                // Spawn leader init using hard_max_timeout_s so a short caller cannot poison followers.
                let mgr = Arc::clone(self);
                let hdr = canonical_header.to_string();
                let leader_timeout_s = self.settings.hard_max_timeout_s.max(timeout_s);
                self.track_bg(async move {
                    let mut guard = ScopeGuard::new({
                        let (m, h) = (Arc::clone(&mgr), hdr.clone());
                        move || {
                            let mut dead_c = Vec::new();
                            {
                                let mut g = m.state.lock();
                                g.tier2b_warming = g.tier2b_warming.saturating_sub(1);
                                if let Some(tx) = g.tier2b_inflight_init.remove(&h) {
                                    let _ = tx.send(Some(if g.lifecycle.is_stopped() {
                                        Err(PrepFailure::shutting_down())
                                    } else {
                                        Ok(())
                                    }));
                                }
                                g.wake_next_tier2b_waiter(None, &mut dead_c);
                            }
                            m.track_close_batch(dead_c);
                        }
                    });
                    let res = mgr
                        .create_and_prep_worker(&hdr, &hdr, WorkerRole::Fallback, leader_timeout_s, None, None, false)
                        .await;
                    guard.disarm();
                    let mut dead_l = Vec::new();
                    {
                        let mut g = mgr.state.lock();
                        g.tier2b_warming = g.tier2b_warming.saturating_sub(1);
                        let init_tx = g.tier2b_inflight_init.remove(&hdr);
                        match res {
                            Ok(w) => {
                                if g.lifecycle.is_stopped() {
                                    if let Some(tx) = init_tx {
                                        let _ = tx.send(Some(Err(PrepFailure::shutting_down())));
                                    }
                                    dead_l.push(w);
                                } else {
                                    g.wake_next_tier2b_waiter(Some(w), &mut dead_l);
                                    if let Some(tx) = init_tx {
                                        let _ = tx.send(Some(Ok(())));
                                    }
                                }
                            }
                            Err(fail) => {
                                if let Some(tx) = init_tx {
                                    let _ = tx.send(Some(Err(fail)));
                                }
                                g.wake_next_tier2b_waiter(None, &mut dead_l);
                            }
                        }
                    }
                    mgr.track_close_batch(dead_l);
                });
            }

            if let Some(mut rx) = inflight_rx {
                let rem = deadline.saturating_duration_since(Instant::now());
                if rem.is_zero() {
                    return Err(PrepFailure::queue_timeout(
                        format!("Timed out after {q_wait:.1}s waiting for header init"),
                        q_wait,
                    ));
                }
                match tokio::time::timeout(rem, rx.wait_for(Option::is_some)).await {
                    Err(_) => {
                        return Err(PrepFailure::queue_timeout(
                            format!("Timed out after {q_wait:.1}s waiting for header init"),
                            q_wait,
                        ));
                    }
                    Ok(Err(_)) => {
                        if self.state.lock().lifecycle.is_stopped() {
                            return Err(PrepFailure::shutting_down());
                        }
                        continue;
                    }
                    Ok(Ok(val_ref)) => {
                        if let Some(Err(fail)) = val_ref.clone() {
                            return Err(fail);
                        }
                    }
                }
                let fast_guard = {
                    let mut g = self.state.lock();
                    if g.lifecycle.is_stopped() {
                        return Err(PrepFailure::shutting_down());
                    }
                    let mut dead2 = Vec::new();
                    if let Some(hit) = g.pop_tier2b_matching(canonical_header, &mut dead2) {
                        drop(g);
                        self.track_close_batch(dead2);
                        return Ok(hit);
                    }
                    let (tx, fast_rx) = oneshot::channel();
                    g.tier2b_waiters.push_back(Tier2bWaiter {
                        header: canonical_header.to_string(),
                        tx,
                    });
                    OneshotGuard::new(fast_rx, orphan_t2b(Arc::clone(self)))
                };
                let wait = Duration::from_millis(40).min(deadline.saturating_duration_since(Instant::now()));
                match fast_guard.recv_timeout(wait).await {
                    WaitResult::Handed(Some(handed)) => return Ok(handed),
                    WaitResult::Closed(reason) => {
                        return Err(PrepFailure::from_close(reason, self.state.lock().lifecycle.is_stopped()));
                    }
                    _ => continue,
                }
            }

            if let Some(guard) = wait_slot_guard {
                let rem = deadline.saturating_duration_since(Instant::now());
                match guard.recv_timeout(rem).await {
                    WaitResult::Handed(Some(handed)) => return Ok(handed),
                    WaitResult::Handed(None) => continue,
                    WaitResult::Closed(reason) => {
                        return Err(PrepFailure::from_close(reason, self.state.lock().lifecycle.is_stopped()));
                    }
                    WaitResult::TimedOut => {
                        return Err(PrepFailure::queue_timeout(
                            format!("Timed out after {q_wait:.1}s waiting for fallback REPL"),
                            q_wait,
                        ));
                    }
                }
            }
        }
    }

    pub async fn run_whole_file_fresh(
        self: &Arc<Self>,
        code: &str,
        timeout_s: f64,
        cmd_opts: ReplCmdOpts<'_>,
        flight: Option<&InflightFlight>,
    ) -> Result<ReplCommandOutput, (ReplError, OutcomeKind)> {
        if self.state.lock().lifecycle.is_stopped() {
            return Err((
                ReplError::Io("Server is shutting down".to_string()),
                OutcomeKind::ShuttingDown,
            ));
        }
        let q_wait = self.settings.max_wait_s.max(timeout_s);
        let deadline = Instant::now() + Duration::from_secs_f64(q_wait);
        let _oneshot = tokio::time::timeout(
            deadline.saturating_duration_since(Instant::now()),
            self.oneshot_sem.acquire(),
        )
        .await
        .map_err(|_| {
            (
                ReplError::Timeout(format!("Timed out waiting for oneshot slot ({q_wait:.1}s)")),
                OutcomeKind::QueueTimeout,
            )
        })?
        .map_err(|_| (ReplError::Io("Oneshot semaphore closed".to_string()), OutcomeKind::ShuttingDown))?;
        let _exec = tokio::time::timeout(
            deadline.saturating_duration_since(Instant::now()),
            self.exec_sem.acquire(),
        )
        .await
        .map_err(|_| {
            (
                ReplError::Timeout(format!("Timed out waiting for exec slot ({q_wait:.1}s)")),
                OutcomeKind::QueueTimeout,
            )
        })?
        .map_err(|_| (ReplError::Io("Exec semaphore closed".to_string()), OutcomeKind::ShuttingDown))?;

        let worker = Box::new(ReplWorker::new(
            String::new(),
            WorkerRole::Oneshot,
            Arc::clone(&self.launch_spec),
            1,
            self.anon_rss_max_kb,
            None,
            None,
            false,
        ));
        let mut guard = WholeFileWorkerGuard::new(worker, Arc::clone(self));
        guard
            .worker_mut()
            .start()
            .await
            .map_err(|e| (e, OutcomeKind::WorkerCrash))?;
        self.state.lock().counters.direct_spawns_total += 1;
        if let Some(f) = flight {
            f.mark_exec_started();
        }
        let res = guard
            .worker_mut()
            .send_command(
                code,
                timeout_s,
                ReplCmdOpts {
                    force_no_env: true,
                    is_user_query: true,
                    ..cmd_opts
                },
            )
            .await;
        let has_unread = guard.worker_mut().has_unread_stdout_bytes();
        guard.finish().await;
        match res {
            Ok(_) if has_unread => Err((
                ReplError::ProtocolViolation("REPL protocol violation: trailing unread frame bytes".to_string()),
                OutcomeKind::ProtocolError,
            )),
            Ok(out) => Ok(out),
            Err(e) => {
                let kind = match e {
                    ReplError::Timeout(_) => OutcomeKind::LeanTimeout,
                    ReplError::ProtocolViolation(_) | ReplError::StaleFrame(_) | ReplError::LimitOverrun(_) => {
                        OutcomeKind::ProtocolError
                    }
                    ReplError::ProcessDied(_) | ReplError::Io(_) => OutcomeKind::WorkerCrash,
                };
                Err((e, kind))
            }
        }
    }

    pub async fn release_repl(self: &Arc<Self>, mut worker: Box<ReplWorker>) {
        let stopped = self.state.lock().lifecycle.is_stopped();
        let has_unread = worker.has_unread_stdout_bytes();
        if has_unread {
            worker.mark_poisoned(RetireReason::UnreadStdout);
        }
        if stopped || !worker.is_running() || worker.is_exhausted() || has_unread {
            if stopped {
                worker.request_retire(RetireReason::Shutdown);
            }
            {
                let mut g = self.state.lock();
                if worker.retired_for_rss() {
                    g.counters.rss_recycles_total += 1;
                } else if worker.max_repl_uses >= 0 && worker.user_queries >= worker.max_repl_uses {
                    g.counters.max_uses_recycles_total += 1;
                }
            }
            self.destroy_repl(worker, "recycle").await;
            return;
        }

        let mut dead = Vec::new();
        {
            let mut g = self.state.lock();
            match worker.role {
                WorkerRole::Mathlib => {
                    if let Some(r) = worker.core_rank {
                        if matches!(g.tier1_slots.get(r), Some(Tier1Slot::Busy { .. })) {
                            g.tier1_slots[r] = Tier1Slot::Vacant;
                        }
                    }
                    g.hand_off_or_park_tier1(worker, self.fast_lane_reserve, &mut dead);
                }
                WorkerRole::BurstMathlib => {
                    g.standby_busy_count = g.standby_busy_count.saturating_sub(1);
                    worker.role = WorkerRole::Standby;
                    worker.busy_since = None;
                    if !g.lifecycle.is_stopped() && g.standby_free.len() < self.standby_target {
                        g.set_aux_meta(&worker, WorkerSlotState::Standby);
                        g.standby_free.push(worker);
                    } else {
                        g.aux_worker_meta.remove(&worker.uuid);
                        dead.push(worker);
                    }
                }
                WorkerRole::Init => {
                    g.tier2a_busy_count = g.tier2a_busy_count.saturating_sub(1);
                    g.hand_off_or_park_tier2a(worker, &mut dead);
                }
                WorkerRole::Fallback => {
                    g.tier2b_busy_count = g.tier2b_busy_count.saturating_sub(1);
                    g.wake_next_tier2b_waiter(Some(worker), &mut dead);
                }
                WorkerRole::Standby | WorkerRole::Oneshot => {
                    g.aux_worker_meta.remove(&worker.uuid);
                    dead.push(worker);
                }
            }
        }
        self.track_close_batch(dead);
    }

    fn release_worker_slot(self: &Arc<Self>, worker: &mut ReplWorker, from_soft_cancel: bool) {
        let (mut bg_t1, mut bg_t2a, mut replenish_sb, mut dead) = (None, false, false, Vec::new());
        {
            let mut g = self.state.lock();
            let now = Instant::now();
            g.aux_worker_meta.remove(&worker.uuid);
            match worker.role {
                WorkerRole::Mathlib => {
                    if let Some(rank) = worker.core_rank.take() {
                        if let Some(slot) = g.tier1_slots.get_mut(rank) {
                            *slot = Tier1Slot::Vacant;
                        }
                        let need_waiters = !g.lifecycle.is_stopped() && g.live_tier1_waiters_count() > 0;
                        let need_floor = g.lifecycle.accepts_new_requests()
                            && self.prewarm_configured
                            && g.planned_tier1_count() < self.tier1_min;
                        if need_waiters || need_floor {
                            if let Some(mut sb) = g.pop_live_standby(&mut dead) {
                                self.promote_standby(&mut sb, rank);
                                g.counters.standby_swaps_total += 1;
                                g.hand_off_or_park_tier1(sb, self.fast_lane_reserve, &mut dead);
                                replenish_sb = g.lifecycle.accepts_new_requests();
                            } else if !g.spawn_health.is_backoff_active(now) {
                                g.tier1_slots[rank] = Tier1Slot::WarmingBg { started_at: now };
                                bg_t1 = Some(rank);
                            }
                        }
                    }
                }
                WorkerRole::BurstMathlib => {
                    if from_soft_cancel {
                        g.standby_soft_cancelling = g.standby_soft_cancelling.saturating_sub(1);
                    } else {
                        g.standby_busy_count = g.standby_busy_count.saturating_sub(1);
                    }
                    replenish_sb = g.lifecycle.accepts_new_requests();
                }
                WorkerRole::Init => {
                    if from_soft_cancel {
                        g.tier2a_soft_cancelling = g.tier2a_soft_cancelling.saturating_sub(1);
                    } else {
                        g.tier2a_busy_count = g.tier2a_busy_count.saturating_sub(1);
                    }
                    let total = g.tier2a_free.len()
                        + g.tier2a_busy_count
                        + g.tier2a_soft_cancelling
                        + g.tier2a_warming;
                    if !g.lifecycle.is_stopped()
                        && (!g.tier2a_waiters.is_empty()
                            || (g.lifecycle.accepts_new_requests() && self.prewarm_configured && total == 0))
                    {
                        g.tier2a_warming += 1;
                        bg_t2a = true;
                    }
                }
                WorkerRole::Fallback => {
                    if from_soft_cancel {
                        g.tier2b_soft_cancelling = g.tier2b_soft_cancelling.saturating_sub(1);
                    } else {
                        g.tier2b_busy_count = g.tier2b_busy_count.saturating_sub(1);
                    }
                    if !g.lifecycle.is_stopped() {
                        g.wake_next_tier2b_waiter(None, &mut dead);
                    }
                }
                WorkerRole::Standby | WorkerRole::Oneshot => {}
            }
        }
        self.track_close_batch(dead);
        if let Some(r) = bg_t1 {
            self.spawn_bg_t1(r);
        }
        if bg_t2a {
            self.spawn_bg_t2a();
        }
        if replenish_sb {
            self.ensure_standby_replenished();
        }
    }

    pub async fn destroy_repl(self: &Arc<Self>, mut worker: Box<ReplWorker>, reason: &str) {
        {
            let mut g = self.state.lock();
            if worker.protocol_violation() {
                g.counters.protocol_violations_total += 1;
            }
            match reason {
                "timeout" => {
                    g.counters.timeouts_total += 1;
                    g.counters.kills_total += 1;
                }
                "cancelled" => {
                    g.counters.cancelled_total += 1;
                    g.counters.kills_total += 1;
                }
                "kill" => g.counters.kills_total += 1,
                _ => {}
            }
        }
        self.release_worker_slot(&mut worker, false);
        self.track_close(worker);
    }

    pub async fn abort_inflight_repl(self: &Arc<Self>, mut worker: Box<ReplWorker>, reason: &str) {
        if self.state.lock().lifecycle.is_stopped() || !worker.can_attempt_soft_cancel() {
            self.destroy_repl(worker, reason).await;
            return;
        }
        {
            let mut g = self.state.lock();
            if reason == "timeout" {
                g.counters.timeouts_total += 1;
            } else if reason == "cancelled" {
                g.counters.cancelled_total += 1;
            }
        }
        if !worker.send_cancel_signal() {
            {
                let mut g = self.state.lock();
                g.counters.soft_cancels_escalated_total += 1;
                g.counters.kills_total += 1;
            }
            self.release_worker_slot(&mut worker, false);
            worker.close().await;
            return;
        }

        // Transition slot from Busy -> SoftCancelling so it is never double-counted as busy.
        {
            let mut g = self.state.lock();
            let now = Instant::now();
            let meta = WorkerMeta::from_worker(&worker, WorkerSlotState::SoftCancelling);
            match worker.role {
                WorkerRole::Mathlib => {
                    if let Some(rank) = worker.core_rank {
                        if let Some(slot) = g.tier1_slots.get_mut(rank) {
                            *slot = Tier1Slot::SoftCancelling { meta, since: now };
                        }
                    }
                }
                WorkerRole::BurstMathlib => {
                    g.standby_busy_count = g.standby_busy_count.saturating_sub(1);
                    g.standby_soft_cancelling += 1;
                    g.aux_worker_meta.insert(meta.uuid.clone(), meta);
                }
                WorkerRole::Init => {
                    g.tier2a_busy_count = g.tier2a_busy_count.saturating_sub(1);
                    g.tier2a_soft_cancelling += 1;
                    g.aux_worker_meta.insert(meta.uuid.clone(), meta);
                }
                WorkerRole::Fallback => {
                    g.tier2b_busy_count = g.tier2b_busy_count.saturating_sub(1);
                    g.tier2b_soft_cancelling += 1;
                    g.aux_worker_meta.insert(meta.uuid.clone(), meta);
                }
                WorkerRole::Standby | WorkerRole::Oneshot => {}
            }
        }

        let mgr = Arc::clone(self);
        self.track_cleanup(async move {
            let recovered = worker.await_soft_cancel_drain(mgr.cancel_grace).await;
            let stopped = mgr.state.lock().lifecycle.is_stopped();
            if stopped {
                mgr.release_worker_slot(&mut worker, true);
                worker.close().await;
                return;
            }

            if recovered && worker.is_running() {
                // Clean soft-cancel drain succeeded; never miscount post-drain exhaustion as escalated SIGKILL.
                {
                    let mut g = mgr.state.lock();
                    g.counters.soft_cancels_succeeded_total += 1;
                }
                if !worker.is_exhausted() && !worker.has_unread_stdout_bytes() {
                    let mut dead = Vec::new();
                    {
                        let mut g = mgr.state.lock();
                        match worker.role {
                            WorkerRole::Mathlib => {
                                if let Some(rank) = worker.core_rank {
                                    if matches!(g.tier1_slots.get(rank), Some(Tier1Slot::SoftCancelling { .. })) {
                                        g.tier1_slots[rank] = Tier1Slot::Vacant;
                                    }
                                }
                                g.hand_off_or_park_tier1(worker, mgr.fast_lane_reserve, &mut dead);
                            }
                            WorkerRole::BurstMathlib => {
                                g.standby_soft_cancelling = g.standby_soft_cancelling.saturating_sub(1);
                                worker.role = WorkerRole::Standby;
                                worker.busy_since = None;
                                if g.standby_free.len() < mgr.standby_target {
                                    g.set_aux_meta(&worker, WorkerSlotState::Standby);
                                    g.standby_free.push(worker);
                                } else {
                                    g.aux_worker_meta.remove(&worker.uuid);
                                    dead.push(worker);
                                }
                            }
                            WorkerRole::Init => {
                                g.tier2a_soft_cancelling = g.tier2a_soft_cancelling.saturating_sub(1);
                                g.hand_off_or_park_tier2a(worker, &mut dead);
                            }
                            WorkerRole::Fallback => {
                                g.tier2b_soft_cancelling = g.tier2b_soft_cancelling.saturating_sub(1);
                                g.wake_next_tier2b_waiter(Some(worker), &mut dead);
                            }
                            WorkerRole::Standby | WorkerRole::Oneshot => {
                                g.aux_worker_meta.remove(&worker.uuid);
                                dead.push(worker);
                            }
                        }
                    }
                    mgr.track_close_batch(dead);
                } else {
                    {
                        let mut g = mgr.state.lock();
                        if worker.retired_for_rss() {
                            g.counters.rss_recycles_total += 1;
                        } else if worker.max_repl_uses >= 0 && worker.user_queries >= worker.max_repl_uses {
                            g.counters.max_uses_recycles_total += 1;
                        }
                    }
                    mgr.release_worker_slot(&mut worker, true);
                    worker.close().await;
                }
            } else {
                {
                    let mut g = mgr.state.lock();
                    if worker.protocol_violation() {
                        g.counters.protocol_violations_total += 1;
                    }
                    g.counters.soft_cancels_escalated_total += 1;
                    g.counters.kills_total += 1;
                }
                mgr.release_worker_slot(&mut worker, true);
                worker.close().await;
            }
        });
    }

    async fn reaper_loop(self: Arc<Self>) {
        let sleep_dur = Duration::from_secs_f64(
            (self.settings.idle_ttl_s / 4.0)
                .min(self.saturation_window_s * 0.25)
                .clamp(0.25, 2.0),
        );
        loop {
            tokio::time::sleep(sleep_dur).await;
            let pressured = is_memory_pressured();
            let (mut to_close, mut bg_ranks_to_spawn, mut replenish_sb) = (Vec::new(), Vec::new(), false);
            {
                let mut g = self.state.lock();
                if g.lifecycle.is_stopped() {
                    break;
                }
                let now = Instant::now();
                let idle_ttl = Duration::from_secs_f64(self.settings.idle_ttl_s.max(1.0));

                g.prune_closed_tier1_waiters();
                g.tier2a_waiters.retain(|tx| !tx.is_closed());
                g.tier2b_waiters.retain(|wt| !wt.tx.is_closed());

                // 1. Sweep dead idle workers across all tiers even without incoming traffic.
                for rank in 0..g.tier1_slots.len() {
                    let is_dead = match g.tier1_slots.get_mut(rank) {
                        Some(Tier1Slot::Ready(w)) => !w.is_running() || w.is_exhausted(),
                        _ => false,
                    };
                    if is_dead {
                        if let Tier1Slot::Ready(w) = std::mem::replace(&mut g.tier1_slots[rank], Tier1Slot::Vacant) {
                            to_close.push(w);
                        }
                    }
                }
                let mut i = 0;
                while i < g.standby_free.len() {
                    if !g.standby_free[i].is_running() || g.standby_free[i].is_exhausted() {
                        let w = g.standby_free.swap_remove(i);
                        g.aux_worker_meta.remove(&w.uuid);
                        to_close.push(w);
                    } else {
                        i += 1;
                    }
                }
                let mut j = 0;
                while j < g.tier2a_free.len() {
                    let expired = g.tier2a_free.len() > 1 && g.tier2a_free[j].last_used.elapsed() >= idle_ttl;
                    if !g.tier2a_free[j].is_running() || g.tier2a_free[j].is_exhausted() || expired {
                        let w = g.tier2a_free.swap_remove(j);
                        g.aux_worker_meta.remove(&w.uuid);
                        if expired {
                            g.counters.idle_reaps_total += 1;
                        }
                        to_close.push(w);
                    } else {
                        j += 1;
                    }
                }
                let mut k = 0;
                while k < g.tier2b_idle.len() {
                    let expired = g.tier2b_idle[k].last_used.elapsed() >= idle_ttl;
                    if !g.tier2b_idle[k].is_running() || g.tier2b_idle[k].is_exhausted() || expired {
                        let w = g.tier2b_idle.remove(k);
                        g.aux_worker_meta.remove(&w.uuid);
                        if expired {
                            g.counters.idle_reaps_total += 1;
                        }
                        to_close.push(w);
                    } else {
                        k += 1;
                    }
                }

                // 2. Check elastic scale-up when live waiters are queued.
                if g.live_tier1_waiters_count() > 0 && self.should_elastic_scale_up(&mut g, now, 0) {
                    let demand = g.live_tier1_waiters_count();
                    let inflight = g.bg_warming_tier1_count() + g.fg_warming_tier1_count();
                    let want = demand
                        .saturating_sub(inflight)
                        .clamp(1, 4)
                        .min(self.tier1_max.saturating_sub(g.planned_tier1_count()));
                    for _ in 0..want {
                        if let Some(rank) = g.pop_allocatable_rank(now) {
                            if let Some(mut sb) = g.pop_live_standby(&mut to_close) {
                                self.promote_standby(&mut sb, rank);
                                g.counters.standby_swaps_total += 1;
                                g.counters.scale_ups_total += 1;
                                g.last_scale_up_at = Some(now);
                                g.hand_off_or_park_tier1(sb, self.fast_lane_reserve, &mut to_close);
                                replenish_sb = true;
                            } else {
                                g.tier1_slots[rank] = Tier1Slot::WarmingBg { started_at: now };
                                g.counters.scale_ups_total += 1;
                                g.last_scale_up_at = Some(now);
                                bg_ranks_to_spawn.push(rank);
                            }
                        }
                    }
                    if g.saturated_since.is_some() && !bg_ranks_to_spawn.is_empty() {
                        g.saturated_since = Some(now);
                    }
                } else {
                    // 3. Replenish below tier1_min / standby_target without waiting for incoming traffic.
                    if g.lifecycle == PoolLifecycle::Serving
                        && self.prewarm_configured
                        && !g.spawn_health.is_backoff_active(now)
                        && !pressured
                    {
                        let deficit = self.tier1_min.saturating_sub(g.planned_tier1_count());
                        for _ in 0..deficit.min(4) {
                            if let Some(rank) = g.pop_allocatable_rank(now) {
                                if let Some(mut sb) = g.pop_live_standby(&mut to_close) {
                                    self.promote_standby(&mut sb, rank);
                                    g.counters.standby_swaps_total += 1;
                                    g.hand_off_or_park_tier1(sb, self.fast_lane_reserve, &mut to_close);
                                    replenish_sb = true;
                                } else {
                                    g.tier1_slots[rank] = Tier1Slot::WarmingBg { started_at: now };
                                    bg_ranks_to_spawn.push(rank);
                                }
                            }
                        }
                        if self.standby_target > 0 {
                            let cur_sb = g.standby_free.len()
                                + g.standby_warming
                                + g.standby_busy_count
                                + g.standby_soft_cancelling;
                            if cur_sb < self.standby_target {
                                replenish_sb = true;
                            }
                        }
                    }

                    // 4. Scale down idle Tier-1 surplus (honoring scale_down_cooldown unless memory pressured).
                    let in_cooldown = g
                        .last_scale_up_at
                        .map_or(false, |t| now.saturating_duration_since(t) < self.scale_down_cooldown);
                    if pressured || !in_cooldown {
                        let excess = g.live_tier1_count().saturating_sub(self.tier1_min);
                        let mut reaped = 0usize;
                        for rank in (0..g.tier1_slots.len()).rev() {
                            if reaped >= excess.min(4) {
                                break;
                            }
                            let should_reap = match &g.tier1_slots[rank] {
                                Tier1Slot::Ready(w) => pressured || w.last_used.elapsed() >= idle_ttl,
                                _ => false,
                            };
                            if should_reap {
                                if let Tier1Slot::Ready(w) = std::mem::replace(&mut g.tier1_slots[rank], Tier1Slot::Vacant) {
                                    g.counters.idle_reaps_total += 1;
                                    to_close.push(w);
                                    reaped += 1;
                                }
                            }
                        }
                    }
                    if pressured && !g.tier2b_idle.is_empty() {
                        let old = g.tier2b_idle.remove(0);
                        g.aux_worker_meta.remove(&old.uuid);
                        g.counters.idle_reaps_total += 1;
                        to_close.push(old);
                    }
                }
            }

            self.track_close_batch(to_close);
            for r in bg_ranks_to_spawn {
                self.spawn_bg_t1(r);
            }
            if replenish_sb {
                self.ensure_standby_replenished();
            }
        }
    }

    pub async fn cleanup(&self) {
        let to_close: Vec<Box<ReplWorker>> = {
            let mut g = self.state.lock();
            g.lifecycle = PoolLifecycle::Stopped;
            let mut all = Vec::new();
            for slot in &mut g.tier1_slots {
                if let Tier1Slot::Ready(w) = std::mem::replace(slot, Tier1Slot::Vacant) {
                    all.push(w);
                }
            }
            all.append(&mut g.standby_free);
            all.append(&mut g.tier2a_free);
            all.append(&mut g.tier2b_idle);
            g.fail_all_tier1_waiters(WaitCloseReason::ShuttingDown);
            g.fail_all_tier2a_waiters(WaitCloseReason::ShuttingDown);
            g.fail_all_tier2b_waiters(WaitCloseReason::ShuttingDown);
            for (_, tx) in g.tier2b_inflight_init.drain() {
                let _ = tx.send(Some(Err(PrepFailure::shutting_down())));
            }
            g.aux_worker_meta.clear();
            all
        };

        {
            let mut bg = self.bg_tasks.lock();
            bg.abort_all();
        }

        let mut pending_cleanups = {
            let mut set = self.cleanup_tasks.lock();
            std::mem::take(&mut *set)
        };
        for mut w in to_close {
            w.request_retire(RetireReason::Shutdown);
            pending_cleanups.spawn(async move {
                w.close().await;
            });
        }
        let _ = tokio::time::timeout(Duration::from_secs(10), async {
            while pending_cleanups.join_next().await.is_some() {}
        })
        .await;
    }

    pub fn health_snapshot(&self) -> HealthSnapshot {
        let closure_len = self.mathlib_closure_len();
        let uptime_s = self.uptime_s();
        let g = self.state.lock();
        let now = Instant::now();

        let ready_t1 = g.ready_tier1_count();
        let busy_t1 = g.busy_tier1_count();
        let soft_t1 = g.soft_cancelling_tier1_count();
        let bg_warm_t1 = g.bg_warming_tier1_count();
        let fg_warm_t1 = g.fg_warming_tier1_count();
        let free_ranks = g.free_tier1_rank_count(now);
        let live_t1 = ready_t1 + busy_t1 + soft_t1 + g.standby_free.len() + g.standby_busy_count;
        let wave2_settled = g.lifecycle.is_wave2_settled();

        let pool_ready = if !g.lifecycle.accepts_new_requests() {
            false
        } else if !self.prewarm_configured || self.tier1_min == 0 {
            !g.spawn_health.is_circuit_open(now) || live_t1 > 0
        } else {
            live_t1 > 0
        };

        let mut degraded_reasons = Vec::new();
        if self.prewarm_configured && self.tier1_min > 0 && live_t1 == 0 && wave2_settled {
            degraded_reasons.push("tier1_unavailable".to_string());
        }
        if g.spawn_health.is_circuit_open(now) {
            degraded_reasons.push("spawn_circuit_open".to_string());
        }
        if self.standby_target > 0 && g.standby_free.is_empty() && wave2_settled {
            degraded_reasons.push("standby_empty".to_string());
        }
        if g.queued_snippets >= (self.settings.max_queued_snippets * 9 / 10).max(1) {
            degraded_reasons.push("queue_saturated".to_string());
        }

        let (status_str, state_label, http_status, retry_after_s) = match g.lifecycle {
            PoolLifecycle::Draining { .. } => ("draining", "draining", StatusCode::SERVICE_UNAVAILABLE, Some(5)),
            PoolLifecycle::Stopped => ("stopped", "stopped", StatusCode::SERVICE_UNAVAILABLE, Some(5)),
            _ if !pool_ready => {
                if wave2_settled {
                    ("unhealthy", "unhealthy", StatusCode::SERVICE_UNAVAILABLE, Some(1))
                } else {
                    ("starting", "starting", StatusCode::SERVICE_UNAVAILABLE, Some(1))
                }
            }
            PoolLifecycle::BootingWave1 | PoolLifecycle::WarmingWave2 => ("ok", "warming", StatusCode::OK, None),
            PoolLifecycle::Serving if !degraded_reasons.is_empty() => ("ok", "degraded", StatusCode::OK, None),
            PoolLifecycle::Serving => ("ok", "ready", StatusCode::OK, None),
        };

        let mut warm_set: HashSet<String> = g
            .tier2b_idle
            .iter()
            .filter(|w| !w.header.is_empty())
            .map(|w| w.header.clone())
            .collect();
        if ready_t1 > 0 || busy_t1 > 0 || !g.standby_free.is_empty() {
            warm_set.insert(CANONICAL_MATHLIB_HEADER.to_string());
        }
        let mut warm_headers: Vec<String> = warm_set.into_iter().collect();
        warm_headers.sort();

        let mut lat: Vec<f64> = g.latency_ring_ms.iter().copied().collect();
        lat.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        let pct = |p: f64| {
            if lat.is_empty() {
                return 0.0;
            }
            (lat[((p * (lat.len() - 1) as f64).round() as usize).min(lat.len() - 1)] * 1000.0).round() / 1000.0
        };

        let mut anon_rss_kb: usize = 0;
        let (mut oldest_warming_ms, mut oldest_soft_cancel_ms, mut backoff_slots, mut max_slot_failures) =
            (0.0f64, 0.0f64, 0usize, 0u32);
        for slot in &g.tier1_slots {
            match slot {
                Tier1Slot::Ready(w) => anon_rss_kb += w.last_anon_rss_kb,
                Tier1Slot::Busy { meta, .. } => anon_rss_kb += meta.anon_rss_kb,
                Tier1Slot::WarmingBg { started_at } | Tier1Slot::WarmingFg { started_at } => {
                    let ms = now.saturating_duration_since(*started_at).as_secs_f64() * 1000.0;
                    if ms > oldest_warming_ms {
                        oldest_warming_ms = ms;
                    }
                }
                Tier1Slot::SoftCancelling { since, .. } => {
                    let ms = now.saturating_duration_since(*since).as_secs_f64() * 1000.0;
                    if ms > oldest_soft_cancel_ms {
                        oldest_soft_cancel_ms = ms;
                    }
                }
                Tier1Slot::Backoff { until, failures } => {
                    if now < *until {
                        backoff_slots += 1;
                        if *failures > max_slot_failures {
                            max_slot_failures = *failures;
                        }
                    }
                }
                Tier1Slot::Vacant => {}
            }
        }
        let (drain_elapsed_s, drain_remaining_s) = match g.lifecycle {
            PoolLifecycle::Draining { started_at, deadline } => (
                Some((now.saturating_duration_since(started_at).as_secs_f64() * 1000.0).round() / 1000.0),
                Some((deadline.saturating_duration_since(now).as_secs_f64() * 1000.0).round() / 1000.0),
            ),
            _ => (None, None),
        };
        anon_rss_kb += g
            .aux_worker_meta
            .values()
            .filter(|m| m.state != WorkerSlotState::SoftCancelling)
            .map(|m| m.anon_rss_kb)
            .sum::<usize>();

        let distinct_2b: HashSet<&str> = g.tier2b_idle.iter().map(|w| w.header.as_str()).collect();
        let mut cum = 0u64;
        let mut buckets: Vec<serde_json::Value> = HIST_BOUNDS_SEC
            .iter()
            .enumerate()
            .map(|(i, &b)| {
                cum += g.hist_buckets[i];
                let le = if b.fract() == 0.0 { format!("{b:.1}") } else { b.to_string() };
                serde_json::json!([le, cum])
            })
            .collect();
        buckets.push(serde_json::json!(["+Inf", cum + g.hist_buckets[16]]));

        let stats_json = serde_json::json!({
            "profile": self.settings.profile,
            "smt_enabled": self.settings.allow_smt && !self.topology.smt_cpus.is_empty(),
            "tier1_closure_hits_total": g.counters.tier1_closure_hits_total,
            "tier1_mathlib": {
                "min": self.tier1_min, "max": self.tier1_max,
                "free": ready_t1, "busy": busy_t1,
                "soft_cancelling": soft_t1, "free_ranks": free_ranks,
                "bg_warming": bg_warm_t1, "fg_warming": fg_warm_t1,
                "backoff_slots": backoff_slots, "max_slot_failures": max_slot_failures,
                "oldest_warming_ms": (oldest_warming_ms * 10.0).round() / 10.0,
                "oldest_soft_cancel_ms": (oldest_soft_cancel_ms * 10.0).round() / 10.0,
                "waiters": g.live_tier1_waiters_count(),
                "ewma_exec_ms": (g.ewma_exec_s * 100_000.0).round() / 100.0,
                "ewma_import_ms": (g.ewma_import_s * 100_000.0).round() / 100.0,
                "idle_ttl_s": self.settings.idle_ttl_s,
            },
            "drain": {
                "active": g.lifecycle.is_draining(),
                "elapsed_s": drain_elapsed_s,
                "remaining_s": drain_remaining_s,
            },
            "standby_mathlib": {
                "target": self.standby_target,
                "ready": g.standby_free.len(),
                "burst_busy": g.standby_busy_count,
                "soft_cancelling": g.standby_soft_cancelling,
                "warming": g.standby_warming,
            },
            "tier2a_init": {
                "max": self.tier2a_max,
                "free": g.tier2a_free.len(),
                "busy": g.tier2a_busy_count,
                "soft_cancelling": g.tier2a_soft_cancelling,
                "warming": g.tier2a_warming,
                "waiters": g.tier2a_waiters.len(),
            },
            "tier2b_fallback": {
                "max": self.tier2b_max,
                "idle": g.tier2b_idle.len(),
                "distinct_headers": distinct_2b.len(),
                "busy": g.tier2b_busy_count,
                "soft_cancelling": g.tier2b_soft_cancelling,
                "warming": g.tier2b_warming,
                "waiters": g.tier2b_waiters.len(),
            },
            "admission": {
                "queued_snippets": g.queued_snippets,
                "queued_bytes": g.queued_bytes,
                "max_queued_snippets": self.settings.max_queued_snippets,
                "max_queued_bytes": self.settings.max_queued_bytes,
            },
            "spawn_health": {
                "consecutive_failures": g.spawn_health.consecutive_failures,
                "circuit_open": g.spawn_health.is_circuit_open(now),
                "backoff_active": g.spawn_health.is_backoff_active(now),
            },
            "counters": g.counters,
            "memory": {
                "tracked_anon_rss_mb": ((anon_rss_kb as f64 / 1024.0) * 100.0).round() / 100.0,
                "anon_rss_watermark_mb": ((self.anon_rss_max_kb as f64 / 1024.0) * 100.0).round() / 100.0,
            },
            "latency_ms": { "samples": lat.len(), "p50_ms": pct(0.50), "p95_ms": pct(0.95), "p99_ms": pct(0.99) },
            "latency_histogram": {
                "buckets": buckets,
                "sum_seconds": (g.hist_sum_sec * 1_000_000.0).round() / 1_000_000.0,
                "count": g.hist_count,
            },
        });

        HealthSnapshot {
            lifecycle: g.lifecycle,
            status_str,
            state_label,
            http_status,
            retry_after_s,
            pool_ready,
            wave2_settled,
            degraded_reasons,
            warm_headers,
            tier1_closure_modules_count: closure_len,
            uptime_s,
            stats_json,
        }
    }

    pub fn active_workers_debug(&self) -> Vec<WorkerDebugInfo> {
        let g = self.state.lock();
        let mut out = Vec::new();
        for slot in &g.tier1_slots {
            match slot {
                Tier1Slot::Ready(w) => {
                    let m = WorkerMeta::from_worker(w, WorkerSlotState::Ready);
                    out.push(meta_to_debug(&m));
                }
                Tier1Slot::Busy { meta, .. } | Tier1Slot::SoftCancelling { meta, .. } => {
                    out.push(meta_to_debug(meta));
                }
                _ => {}
            }
        }
        for m in g.aux_worker_meta.values() {
            out.push(meta_to_debug(m));
        }
        out
    }
}

fn meta_to_debug(m: &WorkerMeta) -> WorkerDebugInfo {
    WorkerDebugInfo {
        uuid: m.uuid.clone(),
        pid: m.pid,
        tier: m.role.as_str().to_string(),
        state: m.state.as_str().to_string(),
        core_rank: m.core_rank,
        cpu_core: m.cpu_core,
        uses: m.uses,
        anon_rss_mb: ((m.anon_rss_kb as f64 / 1024.0) * 100.0).round() / 100.0,
        busy_ms: m
            .busy_since
            .map_or(0.0, |t| (t.elapsed().as_secs_f64() * 10_000.0).round() / 10.0),
        header: m.header.clone(),
    }
}

fn parse_closure_probe(raw: &[u8], disk_public_closure: &HashSet<String>) -> Option<HashSet<String>> {
    let val: serde_json::Value = serde_json::from_slice(raw).ok()?;
    for m in val.get("messages")?.as_array()? {
        let Some(rest) = m
            .get("data")
            .and_then(serde_json::Value::as_str)
            .and_then(|d| d.trim().strip_prefix("KIMINA_CLOSURE:"))
        else {
            continue;
        };
        let mut set: HashSet<String> = rest
            .split('\n')
            .next()
            .unwrap_or(rest)
            .split(',')
            .map(str::trim)
            .filter(|n| !n.is_empty() && (disk_public_closure.is_empty() || disk_public_closure.contains(*n)))
            .map(str::to_string)
            .collect();
        set.insert("Mathlib".to_string());
        set.insert("Init".to_string());
        return Some(set);
    }
    None
}

#[cfg(target_os = "linux")]
fn parse_cgroup_v2_path() -> Option<std::path::PathBuf> {
    let txt = std::fs::read_to_string("/proc/self/cgroup").ok()?;
    for line in txt.lines() {
        let mut parts = line.trim().splitn(3, ':');
        if let (Some("0"), Some(""), Some(rel)) = (parts.next(), parts.next(), parts.next()) {
            let trimmed = rel.trim_start_matches('/');
            return Some(std::path::Path::new("/sys/fs/cgroup").join(trimmed));
        }
    }
    None
}

fn is_memory_pressured() -> bool {
    if std::env::var("LEAN_SERVER_FORCE_MEM_PRESSURE").ok().as_deref() == Some("1") {
        return true;
    }
    #[cfg(target_os = "linux")]
    {
        if let Some(mut cg_dir) = parse_cgroup_v2_path() {
            let root = std::path::Path::new("/sys/fs/cgroup");
            loop {
                if let (Ok(cur_s), Ok(max_s)) = (
                    std::fs::read_to_string(cg_dir.join("memory.current")),
                    std::fs::read_to_string(cg_dir.join("memory.max")),
                ) {
                    if let (Ok(cur), Ok(max)) = (cur_s.trim().parse::<u64>(), max_s.trim().parse::<u64>()) {
                        let inactive_file = std::fs::read_to_string(cg_dir.join("memory.stat"))
                            .ok()
                            .and_then(|st| {
                                st.lines().find_map(|ln| {
                                    ln.strip_prefix("inactive_file ")
                                        .and_then(|v| v.trim().parse::<u64>().ok())
                                })
                            })
                            .unwrap_or(0);
                        let working = cur.saturating_sub(inactive_file);
                        if max > 0 && (working as f64) / (max as f64) >= 0.90 {
                            return true;
                        }
                    }
                }
                if cg_dir == root {
                    break;
                }
                match cg_dir.parent() {
                    Some(p) if p.starts_with(root) => cg_dir = p.to_path_buf(),
                    _ => break,
                }
            }
        }
        if let Ok(txt) = std::fs::read_to_string("/proc/meminfo") {
            let (mut total, mut avail, mut commit_lim, mut committed) = (0u64, 0u64, 0u64, 0u64);
            for line in txt.lines() {
                let parse_kb = |rest: &str| rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
                if let Some(rest) = line.strip_prefix("MemTotal:") {
                    total = parse_kb(rest);
                } else if let Some(rest) = line.strip_prefix("MemAvailable:") {
                    avail = parse_kb(rest);
                } else if let Some(rest) = line.strip_prefix("CommitLimit:") {
                    commit_lim = parse_kb(rest);
                } else if let Some(rest) = line.strip_prefix("Committed_AS:") {
                    committed = parse_kb(rest);
                }
            }
            if total > 0 && (avail as f64) / (total as f64) < 0.12 {
                return true;
            }
            if std::fs::read_to_string("/proc/sys/vm/overcommit_memory")
                .ok()
                .map_or(false, |s| s.trim() == "2")
                && commit_lim > 0
                && (committed as f64) / (commit_lim as f64) >= 0.92
            {
                return true;
            }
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
            exec_repl_b2b: String::new(),
            project_dir: PathBuf::from("/nonexistent_test_proj"),
            env: HashMap::new(),
            dynlib_paths: Vec::new(),
            bwrap_prefix: Vec::new(),
            sandbox_active: false,
            caps: ReplCapabilities::default(),
            protocol: "ndjson",
            worker_cpus: vec![0, 1, 2],
            use_taskset: false,
            use_prefix_cache: false,
            use_result_fd: false,
        });
        let topo = CpuTopology {
            physical_cpus: vec![0, 1, 2],
            smt_cpus: Vec::new(),
            orchestrator_cpus: Vec::new(),
        };
        PoolManager::new(settings, spec, topo, BTreeMap::new())
    }

    #[tokio::test]
    async fn test_oneshot_guard_reclaims_orphan_and_distinguishes_shutdown() {
        let (tx, rx) = oneshot::channel::<Result<usize, WaitCloseReason>>();
        let orphans = Arc::new(AtomicUsize::new(0));
        let guard = OneshotGuard::new(rx, {
            let o = Arc::clone(&orphans);
            move |v| {
                o.fetch_add(v, Ordering::SeqCst);
            }
        });
        tx.send(Ok(42)).unwrap();
        assert!(matches!(guard.recv_timeout(Duration::ZERO).await, WaitResult::TimedOut));
        assert_eq!(orphans.load(Ordering::SeqCst), 42);

        // ShuttingDown close MUST NOT look like TimedOut!
        let (tx2, rx2) = oneshot::channel::<Result<usize, WaitCloseReason>>();
        let guard2 = OneshotGuard::new(rx2, |_| {});
        tx2.send(Err(WaitCloseReason::ShuttingDown)).unwrap();
        assert!(matches!(
            guard2.recv_timeout(Duration::from_secs(5)).await,
            WaitResult::Closed(WaitCloseReason::ShuttingDown)
        ));
    }

    #[test]
    fn test_pool_lifecycle_drain_and_readiness() {
        let p_zero = test_pool(Some(0), Some(3), false);
        assert_eq!((p_zero.tier1_min, p_zero.tier1_max, p_zero.standby_target), (0, 3, 0));
        assert!(p_zero.health_snapshot().pool_ready);

        let p_absent = test_pool(None, Some(3), false);
        assert_eq!((p_absent.tier1_min, p_absent.tier1_max), (3, 3));
        assert!(!p_absent.health_snapshot().pool_ready);
        p_absent.state.lock().lifecycle = PoolLifecycle::Serving;
        let snap1 = p_absent.health_snapshot();
        assert!(snap1.degraded_reasons.contains(&"tier1_unavailable".to_string()));
        assert_eq!(snap1.http_status, StatusCode::SERVICE_UNAVAILABLE);

        // Simulate one live busy Tier-1 worker -> ready!
        p_absent.state.lock().tier1_slots[0] = Tier1Slot::Busy {
            meta: WorkerMeta {
                uuid: "w0".to_string(),
                pid: Some(123),
                role: WorkerRole::Mathlib,
                state: WorkerSlotState::Busy,
                core_rank: Some(0),
                cpu_core: Some(0),
                uses: 0,
                anon_rss_kb: 0,
                busy_since: Some(Instant::now()),
                header: CANONICAL_MATHLIB_HEADER.to_string(),
            },
            lane: BusyLane::Fast,
        };
        let snap2 = p_absent.health_snapshot();
        assert!(snap2.pool_ready && snap2.http_status == StatusCode::OK);

        // Enter Draining -> /health/ready flips to 503 + Retry-After: 5, new admissions rejected, workers stay live!
        p_absent.begin_drain(Duration::from_secs(90));
        assert!(p_absent.lifecycle().is_draining());
        let snap3 = p_absent.health_snapshot();
        assert!(!snap3.pool_ready);
        assert!(snap3.lifecycle.is_draining());
        assert_eq!(snap3.status_str, "draining");
        assert_eq!(snap3.http_status, StatusCode::SERVICE_UNAVAILABLE);
        assert_eq!(snap3.retry_after_s, Some(5));
        assert!(matches!(
            p_absent.try_admit(1, 16, 30.0),
            Err(AdmitError::Draining { retry_after_s: 5 })
        ));
    }

    #[tokio::test]
    async fn test_cleanup_wakes_waiters_with_shutting_down_not_timeout() {
        let p = test_pool(Some(1), Some(1), true);
        let (tx, rx) = oneshot::channel();
        {
            let mut g = p.state.lock();
            g.tier1_waiters.push(Tier1Waiter {
                priority_key_us: 0,
                seq: 1,
                enqueued_at: Instant::now(),
                is_fast_lane: false,
                tx,
            });
        }
        let guard = OneshotGuard::new(rx, |_| {});
        let waiter_task = tokio::spawn(async move { guard.recv_timeout(Duration::from_secs(60)).await });
        tokio::task::yield_now().await;
        p.cleanup().await;
        let res = waiter_task.await.unwrap();
        assert!(matches!(res, WaitResult::Closed(WaitCloseReason::ShuttingDown)));
        let pf = PrepFailure::from_close(WaitCloseReason::ShuttingDown, true);
        assert_eq!(pf.kind.to_outcome_kind(), OutcomeKind::ShuttingDown);
    }

    #[tokio::test]
    async fn test_group_phase_waves_and_exact_winner_retry() {
        let p = test_pool(Some(0), Some(1), true);

        // Wave 1: 4 snippets enter, snippet 1 wins -> cancels 3 siblings.
        let t1 = p.register_group_member("local", "G1", false, false, 4);
        let cancelled = p.cancel_group(
            "local",
            "G1",
            "s1",
            Some(101),
            Some("theorem ok : True := trivial".to_string()),
            Some(t1.wave),
            false,
        );
        assert_eq!(cancelled, 3);
        drop(t1); // transitions Won -> Closed

        // Joining with group_join=true sees Closed winner + winner_code for exact retry exemption.
        let joined = p.register_group_member("local", "G1", true, false, 1);
        assert_eq!(
            joined.prior_winner.as_ref().map(|w| w.display_id.as_str()),
            Some("s1")
        );
        assert_eq!(
            joined.prior_winner.as_ref().and_then(|w| w.winner_code.as_deref()),
            Some("theorem ok : True := trivial")
        );
        assert!(!joined.prior_is_active);
        drop(joined);

        // Fresh wave via group_join=false or bypass_cache=true ignores Closed history!
        let fresh = p.register_group_member("local", "G1", false, false, 2);
        assert!(fresh.prior_winner.is_none());
        assert!(fresh.rx.borrow().is_none());

        // Stale wave-1 cancel CANNOT cancel wave 2!
        let stale_cancel = p.cancel_group("local", "G1", "stale", Some(1), None, Some(1), false);
        assert_eq!(stale_cancel, 0);
        assert!(fresh.rx.borrow().is_none());
        drop(fresh);
    }

    #[test]
    fn test_admit_413_too_large_vs_429_overloaded_and_spawn_health() {
        let p = test_pool(Some(0), Some(2), true);
        // Oversized single batch -> TooLarge (413), not transient Overloaded (429).
        assert!(matches!(
            p.try_admit(p.settings.max_queued_snippets + 1, 100, 30.0),
            Err(AdmitError::TooLarge { .. })
        ));
        assert!(matches!(
            p.try_admit(1, p.settings.max_queued_bytes + 1, 30.0),
            Err(AdmitError::TooLarge { .. })
        ));
        // Filling queue transiently -> Overloaded (429) with dynamic Retry-After >= 1.
        let _g = p.try_admit(p.settings.max_queued_snippets, 100, 30.0).unwrap();
        assert!(matches!(
            p.try_admit(1, 10, 30.0),
            Err(AdmitError::Overloaded { retry_after_s, .. }) if retry_after_s >= 1
        ));

        // SpawnHealth exponential backoff & circuit breaker after 3 failures.
        let now = Instant::now();
        let mut sh = SpawnHealth::default();
        let d1 = sh.record_failure(now, "e1".to_string());
        let d2 = sh.record_failure(now, "e2".to_string());
        assert!(d2 > d1 && !sh.is_circuit_open(now));
        let _d3 = sh.record_failure(now, "e3".to_string());
        assert!(sh.is_circuit_open(now));
        sh.record_success();
        assert!(!sh.is_circuit_open(now) && !sh.is_backoff_active(now));
    }

    #[test]
    fn test_closure_probe_cancel_drop_guard_resets_probing_to_unprobed() {
        let p = test_pool(Some(0), Some(1), true);
        {
            *p.closure_state.write() = ClosureProbeState::Probing;
        }
        {
            let _guard = ScopeGuard::new({
                let mgr = Arc::clone(&p);
                move || {
                    let mut cs = mgr.closure_state.write();
                    if matches!(*cs, ClosureProbeState::Probing) {
                        *cs = ClosureProbeState::Unprobed;
                    }
                }
            });
            // Simulated async cancellation drops guard without disarming!
        }
        assert!(matches!(*p.closure_state.read(), ClosureProbeState::Unprobed));
    }
}
