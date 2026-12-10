use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap, HashMap, HashSet, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use parking_lot::{Mutex, RwLock};
use serde::Serialize;
use tokio::sync::{oneshot, watch, Semaphore};

use tracing::warn;

use crate::cache::summarize_lean_payload;
use crate::env_probe::{set_process_tree_affinity, CpuTopology, ReplLaunchSpec, Settings};
use crate::lexer::{
    resolve_mathlib_closure_from_disk, validate_and_format_lean_options, OptionValue,
    PreambleHashes, CANONICAL_MATHLIB_HEADER,
};
use crate::repl::{ReplError, ReplWorker};

pub const HIST_BOUNDS_SEC: [f64; 16] = [
    0.002, 0.005, 0.01, 0.025, 0.05, 0.1, 0.25, 0.5, 1.0, 2.5, 5.0, 10.0, 30.0, 60.0, 120.0,
    300.0,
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
pub fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e3779b97f4a7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

#[inline]
pub fn hrw_score(key_hash: u64, rank: usize) -> u64 {
    splitmix64(key_hash ^ splitmix64((rank as u64).wrapping_add(1)))
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct PoolCounters {
    pub spawns_total: u64,
    pub spawn_failures_total: u64,
    pub direct_spawns_total: u64,
    pub kills_total: u64,
    pub timeouts_total: u64,
    pub cancelled_total: u64,
    pub soft_cancels_succeeded_total: u64,
    pub soft_cancels_escalated_total: u64,
    pub protocol_violations_total: u64,
    pub rss_recycles_total: u64,
    pub max_uses_recycles_total: u64,
    pub scale_ups_total: u64,
    pub idle_reaps_total: u64,
    pub standby_swaps_total: u64,
    pub fast_lane_bursts_total: u64,
    pub admission_rejects_total: u64,
    pub tier1_closure_hits_total: u64,
    pub prefix_affinity_hits_total: u64,
    pub group_cancels_total: u64,
    pub client_disconnects_total: u64,
}

#[derive(Debug, Clone)]
pub struct PrepFailure {
    pub raw_response: Option<Arc<Vec<u8>>>,
    pub error: String,
    pub elapsed_s: f64,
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

struct Tier1Waiter {
    priority_key_us: u64,
    seq: u64,
    is_fast_lane: bool,
    tx: oneshot::Sender<Box<ReplWorker>>,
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
        Self {
            worker: Some(worker),
            manager,
            abort_reason: "cancelled",
        }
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
            let mgr = Arc::clone(&self.manager);
            let reason = self.abort_reason;
            if let Ok(handle) = tokio::runtime::Handle::try_current() {
                handle.spawn(async move {
                    mgr.abort_inflight_repl(w, reason).await;
                });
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

struct GroupFlightState {
    active: HashMap<(String, String), GroupEntry>,
    recent_winners: HashMap<(String, String), (GroupWinner, Instant)>,
}

impl GroupFlightState {
    fn new() -> Self {
        Self {
            active: HashMap::new(),
            recent_winners: HashMap::new(),
        }
    }

    fn prune_recent(&mut self) {
        let now = Instant::now();
        self.recent_winners
            .retain(|_, (_, ts)| now.duration_since(*ts) < Duration::from_secs(15));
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
            if entry.active_count == 0 {
                g.active.remove(&self.key);
            }
        }
    }
}

struct PoolInner {
    boot_instant: Instant,
    shutting_down: bool,
    pool_ready: bool,
    wave2_settled: bool,
    degraded_reasons: Vec<String>,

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
    last_scale_up: Option<Instant>,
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
    tier2b_inflight_init: HashMap<String, watch::Receiver<Option<Result<(), PrepFailure>>>>,

    soft_cancelling_count: usize,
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

pub struct PoolManager {
    pub settings: Settings,
    pub launch_spec: Arc<ReplLaunchSpec>,
    pub topology: CpuTopology,
    pub default_options: BTreeMap<String, OptionValue>,
    pub n_phys_workers: usize,
    pub tier1_min: usize,
    pub tier1_max: usize,
    pub standby_target: usize,
    pub tier2a_max: usize,
    pub tier2b_max: usize,
    pub fast_lane_reserve: usize,
    pub anon_rss_max_kb: usize,
    pub cancel_grace: Duration,
    pub prewarm_configured: bool,

    state: Mutex<PoolInner>,
    groups: Mutex<GroupFlightState>,
    group_token_seq: AtomicU64,
    disk_public_closure: HashSet<String>,
    mathlib_closure: RwLock<Arc<HashSet<String>>>,
    closure_probed: AtomicBool,
    warm_sem: Arc<Semaphore>,
    oneshot_sem: Arc<Semaphore>,
    exec_sem: Arc<Semaphore>,
    tier2b_init_txs: Mutex<HashMap<String, watch::Sender<Option<Result<(), PrepFailure>>>>>,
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
        let tier1_max = if settings.tier1_max > 0 {
            settings.tier1_max
        } else if settings.max_repls > 0 {
            settings.max_repls.max(init_mathlib)
        } else {
            default_t1_max.max(init_mathlib)
        }
        .max(1);
        let tier1_min = if settings.tier1_min > 0 {
            settings.tier1_min.min(tier1_max)
        } else if init_mathlib > 0 {
            init_mathlib.min(tier1_max)
        } else {
            tier1_max
        };
        let standby_target = if settings.standby_count >= 0 {
            settings.standby_count as usize
        } else if settings.disable_prewarm {
            0
        } else {
            (tier1_min / 16).clamp(1, 4)
        };
        let tier2a_max = (tier1_max / 8).clamp(2, 8);
        let tier2b_max = (tier1_max / 4).clamp(4, 16);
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

        let mut free_ranks = BinaryHeap::new();
        for r in 0..tier1_max {
            free_ranks.push(Reverse(r));
        }

        let inner = PoolInner {
            boot_instant: Instant::now(),
            shutting_down: false,
            pool_ready: settings.disable_prewarm,
            wave2_settled: settings.disable_prewarm,
            degraded_reasons: Vec::new(),
            tier1_free: Vec::with_capacity(tier1_max),
            tier1_busy_count: 0,
            busy_ranks: HashSet::with_capacity(tier1_max),
            busy_heavy_ranks: HashSet::with_capacity(tier1_max),
            tier1_free_ranks: free_ranks,
            tier1_bg_inflight: 0,
            tier1_fg_inflight: 0,
            tier1_waiters: BinaryHeap::new(),
            tier1_fast_waiters: 0,
            heap_seq: 0,
            last_scale_up: None,
            consecutive_spawn_failures: 0,
            standby_free: Vec::with_capacity(standby_target),
            standby_busy_count: 0,
            standby_warming: 0,
            tier2a_free: Vec::with_capacity(tier2a_max),
            tier2a_busy_count: 0,
            tier2a_warming: 0,
            tier2a_waiters: VecDeque::new(),
            tier2b_idle: Vec::with_capacity(tier2b_max),
            tier2b_busy_count: 0,
            tier2b_warming: 0,
            tier2b_waiters: VecDeque::new(),
            tier2b_inflight_init: HashMap::new(),
            soft_cancelling_count: 0,
            worker_meta: HashMap::new(),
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
        let fast_lane_reserve = settings.fast_lane_reserve;
        let prewarm_configured = !settings.disable_prewarm;

        Arc::new(Self {
            settings,
            launch_spec,
            topology,
            default_options,
            n_phys_workers: phys_n,
            tier1_min,
            tier1_max,
            standby_target,
            tier2a_max,
            tier2b_max,
            fast_lane_reserve,
            anon_rss_max_kb,
            cancel_grace,
            prewarm_configured,
            state: Mutex::new(inner),
            groups: Mutex::new(GroupFlightState::new()),
            group_token_seq: AtomicU64::new(1),
            disk_public_closure: disk_closure.clone(),
            mathlib_closure: RwLock::new(Arc::new(disk_closure)),
            closure_probed: AtomicBool::new(false),
            warm_sem: Arc::new(Semaphore::new(prewarm_conc)),
            oneshot_sem: Arc::new(Semaphore::new(8)),
            exec_sem: Arc::new(Semaphore::new(tier1_max.max(8))),
            tier2b_init_txs: Mutex::new(HashMap::new()),
        })
    }

    pub fn rank_to_cpu(&self, rank: usize) -> Option<usize> {
        if let Some(&c) = self.topology.physical_cpus.get(rank) {
            return Some(c);
        }
        if self.settings.allow_smt {
            let smt_idx = rank.saturating_sub(self.topology.physical_cpus.len());
            if let Some(&c) = self.topology.smt_cpus.get(smt_idx) {
                return Some(c);
            }
        }
        if !self.topology.physical_cpus.is_empty() {
            return Some(self.topology.physical_cpus[rank % self.topology.physical_cpus.len()]);
        }
        None
    }

    pub fn mathlib_closure_snapshot(&self) -> Arc<HashSet<String>> {
        Arc::clone(&self.mathlib_closure.read())
    }

    pub fn mathlib_closure_len(&self) -> usize {
        self.mathlib_closure.read().len()
    }

    pub fn uptime_s(&self) -> f64 {
        let secs = self.state.lock().boot_instant.elapsed().as_secs_f64();
        (secs * 1000.0).round() / 1000.0
    }

    pub fn warm_headers_list(&self) -> Vec<String> {
        let g = self.state.lock();
        let mut set: HashSet<String> = HashSet::new();
        if !g.tier1_free.is_empty() || g.tier1_busy_count > 0 {
            set.insert(CANONICAL_MATHLIB_HEADER.to_string());
        }
        for w in &g.tier2b_idle {
            if !w.header.is_empty() {
                set.insert(w.header.clone());
            }
        }
        let mut out: Vec<String> = set.into_iter().collect();
        out.sort();
        out
    }

    pub fn is_pool_ready(&self) -> bool {
        self.state.lock().pool_ready
    }

    pub fn is_shutting_down(&self) -> bool {
        self.state.lock().shutting_down
    }

    pub fn is_wave2_settled(&self) -> bool {
        self.state.lock().wave2_settled
    }

    pub fn degraded_reasons(&self) -> Vec<String> {
        let g = self.state.lock();
        let mut reasons = g.degraded_reasons.clone();
        if self.standby_target > 0 && g.standby_free.is_empty() && g.wave2_settled {
            reasons.push("standby_empty".to_string());
        }
        if g.queued_snippets >= (self.settings.max_queued_snippets * 9 / 10).max(1) {
            reasons.push("queue_saturated".to_string());
        }
        reasons
    }

    pub fn note_tier1_closure_hit(&self) {
        self.state.lock().counters.tier1_closure_hits_total += 1;
    }

    pub fn note_client_disconnect(&self) {
        self.state.lock().counters.client_disconnects_total += 1;
    }

    pub fn record_latency_s(&self, elapsed_s: f64) {
        let sec = if elapsed_s.is_finite() && elapsed_s >= 0.0 {
            elapsed_s
        } else {
            0.0
        };
        let mut g = self.state.lock();
        g.ewma_exec_s = 0.85 * g.ewma_exec_s + 0.15 * sec;
        let ms = sec * 1000.0;
        if g.latency_ring_ms.len() >= 4096 {
            g.latency_ring_ms.pop_front();
        }
        g.latency_ring_ms.push_back(ms);
        g.hist_sum_sec += sec;
        g.hist_count += 1;
        let mut placed = false;
        for (i, &b) in HIST_BOUNDS_SEC.iter().enumerate() {
            if sec <= b {
                g.hist_buckets[i] += 1;
                placed = true;
                break;
            }
        }
        if !placed {
            g.hist_buckets[16] += 1;
        }
    }

    pub fn try_admit(
        self: &Arc<Self>,
        snippets: usize,
        bytes: usize,
    ) -> Result<AdmissionGuard, String> {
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
        Ok(AdmissionGuard {
            manager: Arc::clone(self),
            snippets,
            bytes,
        })
    }

    pub fn next_group_member_token(&self) -> u64 {
        self.group_token_seq.fetch_add(1, Ordering::Relaxed)
    }

    pub fn register_group_member(
        self: &Arc<Self>,
        tenant_scope: &str,
        group_id: &str,
        group_join: bool,
    ) -> GroupTicket {
        let key = (tenant_scope.to_string(), group_id.to_string());
        let mut g = self.groups.lock();
        g.prune_recent();
        let prior = if group_join {
            g.recent_winners.get(&key).map(|(w, _)| w.clone())
        } else {
            None
        };
        let entry = g.active.entry(key.clone()).or_insert_with(|| {
            let (tx, _rx) = watch::channel(prior.clone());
            GroupEntry {
                cancel_tx: tx,
                active_count: 0,
            }
        });
        entry.active_count += 1;
        let rx = entry.cancel_tx.subscribe();
        let effective_prior = rx
            .borrow()
            .clone()
            .or(prior)
            .map(|w| w.display_id);
        GroupTicket {
            manager: Arc::clone(self),
            key,
            rx,
            prior_winner: effective_prior,
        }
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
        let win = GroupWinner {
            display_id: winner_id.to_string(),
            member_token,
        };
        let mut g = self.groups.lock();
        g.prune_recent();
        if overwrite {
            g.recent_winners
                .insert(key.clone(), (win.clone(), Instant::now()));
        } else {
            g.recent_winners
                .entry(key.clone())
                .or_insert_with(|| (win.clone(), Instant::now()));
        }
        let cancelled = if let Some(entry) = g.active.get(&key) {
            if overwrite {
                let _ = entry.cancel_tx.send(Some(win));
            } else {
                entry.cancel_tx.send_if_modified(|cur| {
                    if cur.is_none() {
                        *cur = Some(win);
                        true
                    } else {
                        false
                    }
                });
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
        if self.settings.disable_prewarm {
            let mut g = self.state.lock();
            g.pool_ready = true;
            g.wave2_settled = true;
            return;
        }
        let wave1_target = if self.settings.wave1_ready > 0 {
            self.settings.wave1_ready.min(self.tier1_min)
        } else {
            (self.tier1_min / 2).clamp(1, 8).min(self.tier1_min)
        };

        let mut wave1_ranks = Vec::new();
        {
            let mut g = self.state.lock();
            for _ in 0..wave1_target {
                if let Some(Reverse(r)) = g.tier1_free_ranks.pop() {
                    g.tier1_bg_inflight += 1;
                    wave1_ranks.push(r);
                }
            }
            if g.tier2a_warming == 0 && g.tier2a_free.is_empty() {
                g.tier2a_warming += 1;
                let mgr = Arc::clone(self);
                tokio::spawn(async move {
                    mgr.bg_warm_tier2a().await;
                });
            }
        }

        let mut handles = Vec::with_capacity(wave1_ranks.len());
        for rank in wave1_ranks {
            let mgr = Arc::clone(self);
            handles.push(tokio::spawn(async move {
                mgr.bg_warm_tier1_rank(rank).await;
            }));
        }
        for h in handles {
            let _ = h.await;
        }

        {
            let mut g = self.state.lock();
            if g.tier1_free.len() + g.tier1_busy_count > 0 {
                g.pool_ready = true;
            }
        }

        let mut wave2_ranks = Vec::new();
        {
            let mut g = self.state.lock();
            let planned = g.tier1_free.len() + g.tier1_busy_count + g.tier1_bg_inflight + g.tier1_fg_inflight;
            let remaining = self.tier1_min.saturating_sub(planned);
            for _ in 0..remaining {
                if let Some(Reverse(r)) = g.tier1_free_ranks.pop() {
                    g.tier1_bg_inflight += 1;
                    wave2_ranks.push(r);
                }
            }
        }

        let mgr_w2 = Arc::clone(self);
        tokio::spawn(async move {
            let mut w2_handles = Vec::with_capacity(wave2_ranks.len());
            for rank in wave2_ranks {
                let m = Arc::clone(&mgr_w2);
                w2_handles.push(tokio::spawn(async move {
                    m.bg_warm_tier1_rank(rank).await;
                }));
            }
            for h in w2_handles {
                let _ = h.await;
            }
            mgr_w2.ensure_standby_replenished();
            mgr_w2.state.lock().wave2_settled = true;
        });

        let mgr_reaper = Arc::clone(self);
        tokio::spawn(async move {
            mgr_reaper.reaper_loop().await;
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

    fn update_worker_meta(&self, w: &ReplWorker, state: &'static str) {
        let mut g = self.state.lock();
        g.worker_meta.insert(
            w.uuid.clone(),
            WorkerMeta {
                uuid: w.uuid.clone(),
                pid: w.pid,
                tier: w.tier.clone(),
                state,
                core_rank: w.core_rank,
                cpu_core: w.cpu_core,
                uses: w.user_queries,
                anon_rss_kb: w.last_anon_rss_kb,
                busy_since: w.busy_since,
                header: w.header.chars().take(80).collect(),
            },
        );
    }

    fn remove_worker_meta(&self, uuid: &str) {
        self.state.lock().worker_meta.remove(uuid);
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
        let _permit = if acquire_warm_permit {
            self.warm_sem.acquire().await.ok()
        } else {
            None
        };
        let t0 = Instant::now();
        let mut worker = Box::new(ReplWorker::new(
            header.to_string(),
            tier.to_string(),
            Arc::clone(&self.launch_spec),
            self.settings.max_repl_uses,
            self.anon_rss_max_kb,
            core_rank,
            cpu_core,
            self.settings.coop_cancel,
        ));
        if let Err(e) = worker.start().await {
            self.state.lock().counters.spawn_failures_total += 1;
            return Err(PrepFailure {
                raw_response: None,
                error: e.to_string(),
                elapsed_s: t0.elapsed().as_secs_f64(),
            });
        }
        self.state.lock().counters.spawns_total += 1;

        if !init_code.trim().is_empty() {
            match worker
                .send_command(init_code, timeout_s.max(5.0), None, false, false)
                .await
            {
                Ok((raw, dt, _env)) => {
                    let sum = summarize_lean_payload(&raw);
                    if sum.has_error || !sum.has_env || worker.base_env_id.is_none() {
                        worker.close().await;
                        return Err(PrepFailure {
                            raw_response: if sum.has_env || sum.has_error {
                                Some(Arc::new(raw))
                            } else {
                                None
                            },
                            error: if !sum.has_env || worker.base_env_id.is_none() {
                                "Header initialization failed: missing env".to_string()
                            } else {
                                "Header initialization failed".to_string()
                            },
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
                    self.state.lock().counters.spawn_failures_total += 1;
                    return Err(PrepFailure {
                        raw_response: None,
                        error: e.to_string(),
                        elapsed_s: t0.elapsed().as_secs_f64(),
                    });
                }
            }
        } else if tier == "init" {
            match worker
                .send_command("example : True := trivial", timeout_s.max(5.0), None, false, false)
                .await
            {
                Ok((raw, dt, _)) => {
                    let sum = summarize_lean_payload(&raw);
                    if sum.has_error || !sum.has_env || worker.base_env_id.is_none() {
                        worker.close().await;
                        return Err(PrepFailure {
                            raw_response: None,
                            error: "Init worker initialization failed: missing env".to_string(),
                            elapsed_s: dt,
                        });
                    }
                }
                Err(e) => {
                    worker.close().await;
                    return Err(PrepFailure {
                        raw_response: None,
                        error: e.to_string(),
                        elapsed_s: t0.elapsed().as_secs_f64(),
                    });
                }
            }
        }

        if (tier == "mathlib" || tier == "standby") && self.launch_spec.caps.ephemeral {
            if !self.closure_probed.swap(true, Ordering::AcqRel) {
                match worker
                    .send_command(CLOSURE_PROBE_CMD, 15.0, None, false, true)
                    .await
                {
                    Ok((raw, _, _)) => {
                        let mut parsed_closure = false;
                        if let Ok(val) = serde_json::from_slice::<serde_json::Value>(&raw) {
                            if let Some(msgs) = val.get("messages").and_then(|v| v.as_array()) {
                                for m in msgs {
                                    if let Some(d) = m.get("data").and_then(|v| v.as_str()) {
                                        if let Some(rest) = d.trim().strip_prefix("KIMINA_CLOSURE:")
                                        {
                                            let first_line =
                                                rest.split('\n').next().unwrap_or(rest);
                                            let mut set: HashSet<String> = HashSet::new();
                                            for name in first_line.split(',') {
                                                let n = name.trim();
                                                if !n.is_empty()
                                                    && (self.disk_public_closure.is_empty()
                                                        || self.disk_public_closure.contains(n))
                                                {
                                                    set.insert(n.to_string());
                                                }
                                            }
                                            set.insert("Mathlib".to_string());
                                            set.insert("Init".to_string());
                                            *self.mathlib_closure.write() = Arc::new(set);
                                            parsed_closure = true;
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        if !parsed_closure {
                            self.closure_probed.store(false, Ordering::Release);
                        }
                        worker.user_queries = worker.user_queries.saturating_sub(1);
                    }
                    Err(e) => {
                        self.closure_probed.store(false, Ordering::Release);
                        worker.close().await;
                        return Err(PrepFailure {
                            raw_response: None,
                            error: format!("Closure probe failed: {e}"),
                            elapsed_s: t0.elapsed().as_secs_f64(),
                        });
                    }
                }
            }
            if !self.settings.is_repro_profile() {
                match worker
                    .send_command(HYDRATION_PROBE_CMD, 20.0, None, false, true)
                    .await
                {
                    Ok((h_raw, _, _)) => {
                        let h_sum = summarize_lean_payload(&h_raw);
                        if h_sum.has_error {
                            warn!(uuid = %worker.uuid, "env:0 hydration probe reported Lean error");
                        }
                        worker.user_queries = worker.user_queries.saturating_sub(1);
                    }
                    Err(e) => {
                        warn!(uuid = %worker.uuid, error = %e, "env:0 hydration probe failed; closing worker");
                        worker.close().await;
                        return Err(PrepFailure {
                            raw_response: None,
                            error: format!("Hydration probe failed: {e}"),
                            elapsed_s: t0.elapsed().as_secs_f64(),
                        });
                    }
                }
            }
        }

        worker.sample_anon_rss_kb();
        Ok(worker)
    }

    async fn bg_warm_tier1_rank(self: Arc<Self>, mut rank: usize) {
        loop {
            let cpu = self.rank_to_cpu(rank);
            let res = self
                .create_and_prep_worker(
                    CANONICAL_MATHLIB_HEADER,
                    CANONICAL_MATHLIB_HEADER,
                    "mathlib",
                    90.0,
                    Some(rank),
                    cpu,
                    true,
                )
                .await;

            let mut drop_worker: Option<Box<ReplWorker>> = None;
            let mut retry_rank: Option<usize> = None;
            {
                let mut g = self.state.lock();
                g.tier1_bg_inflight = g.tier1_bg_inflight.saturating_sub(1);
                match res {
                    Ok(w) => {
                        g.consecutive_spawn_failures = 0;
                        g.pool_ready = true;
                        if g.shutting_down {
                            drop_worker = Some(w);
                        } else {
                            Self::hand_off_or_park_tier1_locked(&mut g, w);
                        }
                    }
                    Err(_) => {
                        g.consecutive_spawn_failures += 1;
                        let planned = g.tier1_free.len()
                            + g.tier1_busy_count
                            + g.tier1_bg_inflight
                            + g.tier1_fg_inflight;
                        if !g.shutting_down && !g.tier1_waiters.is_empty() && planned == 0 {
                            if g.consecutive_spawn_failures < 3 {
                                g.tier1_bg_inflight += 1;
                                retry_rank = Some(rank);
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
            if let Some(mut w) = drop_worker {
                w.close().await;
            }
            if let Some(r) = retry_rank {
                rank = r;
                continue;
            }
            break;
        }
    }

    async fn bg_warm_standby(self: Arc<Self>) {
        let res = self
            .create_and_prep_worker(
                CANONICAL_MATHLIB_HEADER,
                CANONICAL_MATHLIB_HEADER,
                "standby",
                90.0,
                None,
                None,
                true,
            )
            .await;
        let mut drop_worker: Option<Box<ReplWorker>> = None;
        {
            let mut g = self.state.lock();
            g.standby_warming = g.standby_warming.saturating_sub(1);
            if let Ok(w) = res {
                if g.shutting_down || g.standby_free.len() >= self.standby_target {
                    drop_worker = Some(w);
                } else {
                    g.worker_meta.insert(
                        w.uuid.clone(),
                        WorkerMeta {
                            uuid: w.uuid.clone(),
                            pid: w.pid,
                            tier: w.tier.clone(),
                            state: "standby",
                            core_rank: None,
                            cpu_core: None,
                            uses: w.user_queries,
                            anon_rss_kb: w.last_anon_rss_kb,
                            busy_since: None,
                            header: w.header.chars().take(80).collect(),
                        },
                    );
                    g.standby_free.push(w);
                }
            }
        }
        if let Some(mut w) = drop_worker {
            w.close().await;
        }
    }

    fn ensure_standby_replenished(self: &Arc<Self>) {
        if self.standby_target == 0 {
            return;
        }
        let spawn_n = {
            let mut g = self.state.lock();
            if g.shutting_down {
                return;
            }
            let have = g.standby_free.len() + g.standby_warming;
            let need = self.standby_target.saturating_sub(have);
            g.standby_warming += need;
            need
        };
        for _ in 0..spawn_n {
            let mgr = Arc::clone(self);
            tokio::spawn(async move {
                mgr.bg_warm_standby().await;
            });
        }
    }

    async fn bg_warm_tier2a(self: Arc<Self>) {
        let init_cmd = self.tier2a_init_command();
        let res = self
            .create_and_prep_worker("", &init_cmd, "init", 30.0, None, None, true)
            .await;
        let mut drop_worker: Option<Box<ReplWorker>> = None;
        {
            let mut g = self.state.lock();
            g.tier2a_warming = g.tier2a_warming.saturating_sub(1);
            if let Ok(w) = res {
                if g.shutting_down {
                    drop_worker = Some(w);
                } else {
                    Self::hand_off_or_park_tier2a_locked(&mut g, w);
                }
            }
        }
        if let Some(mut w) = drop_worker {
            w.close().await;
        }
    }

    fn hand_off_or_park_tier1_locked(g: &mut PoolInner, mut w: Box<ReplWorker>) {
        w.busy_since = None;
        if let Some(r) = w.core_rank {
            g.busy_ranks.remove(&r);
            g.busy_heavy_ranks.remove(&r);
        }
        while let Some(waiter) = g.tier1_waiters.pop() {
            if waiter.is_fast_lane {
                g.tier1_fast_waiters = g.tier1_fast_waiters.saturating_sub(1);
            }
            w.busy_since = Some(Instant::now());
            let rank = w.core_rank;
            let meta = WorkerMeta {
                uuid: w.uuid.clone(),
                pid: w.pid,
                tier: w.tier.clone(),
                state: "busy",
                core_rank: w.core_rank,
                cpu_core: w.cpu_core,
                uses: w.user_queries,
                anon_rss_kb: w.last_anon_rss_kb,
                busy_since: w.busy_since,
                header: w.header.chars().take(80).collect(),
            };
            match waiter.tx.send(w) {
                Ok(()) => {
                    g.tier1_busy_count += 1;
                    if let Some(r) = rank {
                        g.busy_ranks.insert(r);
                        if !waiter.is_fast_lane {
                            g.busy_heavy_ranks.insert(r);
                        }
                    }
                    g.worker_meta.insert(meta.uuid.clone(), meta);
                    return;
                }
                Err(returned) => {
                    w = returned;
                    w.busy_since = None;
                }
            }
        }
        g.worker_meta.insert(
            w.uuid.clone(),
            WorkerMeta {
                uuid: w.uuid.clone(),
                pid: w.pid,
                tier: w.tier.clone(),
                state: "ready",
                core_rank: w.core_rank,
                cpu_core: w.cpu_core,
                uses: w.user_queries,
                anon_rss_kb: w.last_anon_rss_kb,
                busy_since: None,
                header: w.header.chars().take(80).collect(),
            },
        );
        g.tier1_free.push(w);
    }

    fn hand_off_or_park_tier2a_locked(g: &mut PoolInner, mut w: Box<ReplWorker>) {
        w.busy_since = None;
        while let Some(tx) = g.tier2a_waiters.pop_front() {
            w.busy_since = Some(Instant::now());
            let meta = WorkerMeta {
                uuid: w.uuid.clone(),
                pid: w.pid,
                tier: w.tier.clone(),
                state: "busy",
                core_rank: None,
                cpu_core: None,
                uses: w.user_queries,
                anon_rss_kb: w.last_anon_rss_kb,
                busy_since: w.busy_since,
                header: String::new(),
            };
            match tx.send(w) {
                Ok(()) => {
                    g.tier2a_busy_count += 1;
                    g.worker_meta.insert(meta.uuid.clone(), meta);
                    return;
                }
                Err(returned) => {
                    w = returned;
                    w.busy_since = None;
                }
            }
        }
        g.worker_meta.insert(
            w.uuid.clone(),
            WorkerMeta {
                uuid: w.uuid.clone(),
                pid: w.pid,
                tier: w.tier.clone(),
                state: "ready",
                core_rank: None,
                cpu_core: None,
                uses: w.user_queries,
                anon_rss_kb: w.last_anon_rss_kb,
                busy_since: None,
                header: String::new(),
            },
        );
        g.tier2a_free.push(w);
    }

    fn pop_best_tier1_free(
        g: &mut PoolInner,
        n_phys: usize,
        is_fast_lane: bool,
        preamble: PreambleHashes,
        dead_to_close: &mut Vec<Box<ReplWorker>>,
    ) -> Option<Box<ReplWorker>> {
        let mut i = 0;
        while i < g.tier1_free.len() {
            let alive = g.tier1_free[i].is_running() && !g.tier1_free[i].is_exhausted();
            if !alive {
                let w = g.tier1_free.swap_remove(i);
                g.worker_meta.remove(&w.uuid);
                if let Some(r) = w.core_rank {
                    g.busy_ranks.remove(&r);
                    g.busy_heavy_ranks.remove(&r);
                    g.tier1_free_ranks.push(Reverse(r));
                }
                dead_to_close.push(w);
            } else {
                i += 1;
            }
        }
        if g.tier1_free.is_empty() {
            return None;
        }

        let sibling_tier = |rank: usize| -> u8 {
            let sib = if rank < n_phys {
                rank + n_phys
            } else {
                rank - n_phys
            };
            if !g.busy_ranks.contains(&sib) {
                0
            } else if !g.busy_heavy_ranks.contains(&sib) {
                1
            } else {
                2
            }
        };

        let pick_idx = if preamble.root_anchor == 0 {
            g.tier1_free
                .iter()
                .enumerate()
                .min_by_key(|(_, w)| {
                    let r = w.core_rank.unwrap_or(usize::MAX);
                    (sibling_tier(r), r)
                })
                .map(|(idx, _)| idx)
                .unwrap_or(0)
        } else {
            let best_full = g
                .tier1_free
                .iter()
                .enumerate()
                .filter(|(_, w)| w.has_warm_prefix(preamble.full_prefix))
                .max_by_key(|(_, w)| hrw_score(preamble.root_anchor, w.core_rank.unwrap_or(0)))
                .map(|(idx, _)| idx);
            if let Some(idx) = best_full {
                g.counters.prefix_affinity_hits_total += 1;
                idx
            } else if let Some(idx) = g
                .tier1_free
                .iter()
                .enumerate()
                .filter(|(_, w)| w.has_warm_prefix(preamble.root_anchor))
                .max_by_key(|(_, w)| hrw_score(preamble.root_anchor, w.core_rank.unwrap_or(0)))
                .map(|(idx, _)| idx)
            {
                g.counters.prefix_affinity_hits_total += 1;
                idx
            } else {
                let k_max = 1
                    + ((preamble.leaf_cost_ms as usize)
                        / (preamble.prefix_cost_ms.max(1) as usize))
                        .min(7);
                let hrw_key = if preamble.prefix_cmds <= 25 {
                    preamble.full_prefix
                } else {
                    preamble.root_anchor
                };
                let mut indices: Vec<usize> = (0..g.tier1_free.len()).collect();
                indices.sort_by_key(|&idx| {
                    Reverse(hrw_score(
                        hrw_key,
                        g.tier1_free[idx].core_rank.unwrap_or(0),
                    ))
                });
                let top_k = k_max.min(indices.len());
                indices[..top_k]
                    .iter()
                    .copied()
                    .min_by_key(|&idx| {
                        let r = g.tier1_free[idx].core_rank.unwrap_or(usize::MAX);
                        (sibling_tier(r), r)
                    })
                    .unwrap_or(0)
            }
        };

        let mut w = g.tier1_free.swap_remove(pick_idx);
        w.busy_since = Some(Instant::now());
        g.tier1_busy_count += 1;
        if let Some(r) = w.core_rank {
            g.busy_ranks.insert(r);
            if !is_fast_lane {
                g.busy_heavy_ranks.insert(r);
            }
        }
        g.worker_meta.insert(
            w.uuid.clone(),
            WorkerMeta {
                uuid: w.uuid.clone(),
                pid: w.pid,
                tier: w.tier.clone(),
                state: "busy",
                core_rank: w.core_rank,
                cpu_core: w.cpu_core,
                uses: w.user_queries,
                anon_rss_kb: w.last_anon_rss_kb,
                busy_since: w.busy_since,
                header: w.header.chars().take(80).collect(),
            },
        );
        Some(w)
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
        let mut dead_to_close: Vec<Box<ReplWorker>> = Vec::new();
        let mut fg_rank_to_spawn: Option<usize> = None;
        let mut bg_rank_to_spawn: Option<usize> = None;
        let mut waiter_rx: Option<oneshot::Receiver<Box<ReplWorker>>> = None;

        {
            let mut g = self.state.lock();
            let can_use_free = !(!is_fast_lane
                && self.fast_lane_reserve > 0
                && g.tier1_fast_waiters > 0
                && g.tier1_free.len() <= self.fast_lane_reserve
                && g.tier1_free_ranks.is_empty());

            if can_use_free {
                if let Some(w) = Self::pop_best_tier1_free(
                    &mut g,
                    self.n_phys_workers,
                    is_fast_lane,
                    preamble,
                    &mut dead_to_close,
                ) {
                    drop(g);
                    Self::spawn_close_batch(dead_to_close);
                    return Ok(w);
                }
            }

            let planned =
                g.tier1_free.len() + g.tier1_busy_count + g.tier1_bg_inflight + g.tier1_fg_inflight;
            if let Some(Reverse(rank)) = g.tier1_free_ranks.pop() {
                while let Some(mut sb) = g.standby_free.pop() {
                    if sb.is_running() && !sb.is_exhausted() {
                        sb.tier = "mathlib".to_string();
                        sb.core_rank = Some(rank);
                        sb.cpu_core = self.rank_to_cpu(rank);
                        if let (Some(pid), Some(core)) = (sb.pid, sb.cpu_core) {
                            set_process_tree_affinity(pid, &[core]);
                        }
                        sb.busy_since = Some(Instant::now());
                        g.tier1_busy_count += 1;
                        g.busy_ranks.insert(rank);
                        if !is_fast_lane {
                            g.busy_heavy_ranks.insert(rank);
                        }
                        g.counters.standby_swaps_total += 1;
                        if planned >= self.tier1_min {
                            g.counters.scale_ups_total += 1;
                            g.last_scale_up = Some(Instant::now());
                        }
                        g.worker_meta.insert(
                            sb.uuid.clone(),
                            WorkerMeta {
                                uuid: sb.uuid.clone(),
                                pid: sb.pid,
                                tier: sb.tier.clone(),
                                state: "busy",
                                core_rank: sb.core_rank,
                                cpu_core: sb.cpu_core,
                                uses: sb.user_queries,
                                anon_rss_kb: sb.last_anon_rss_kb,
                                busy_since: sb.busy_since,
                                header: sb.header.chars().take(80).collect(),
                            },
                        );
                        drop(g);
                        Self::spawn_close_batch(dead_to_close);
                        self.ensure_standby_replenished();
                        return Ok(sb);
                    } else {
                        g.worker_meta.remove(&sb.uuid);
                        dead_to_close.push(sb);
                    }
                }
                if planned == 0 || (!self.prewarm_configured && planned < self.tier1_min) {
                    g.tier1_fg_inflight += 1;
                    if planned >= self.tier1_min {
                        g.counters.scale_ups_total += 1;
                        g.last_scale_up = Some(Instant::now());
                    }
                    fg_rank_to_spawn = Some(rank);
                } else if planned < self.tier1_max {
                    g.tier1_bg_inflight += 1;
                    if planned >= self.tier1_min {
                        g.counters.scale_ups_total += 1;
                        g.last_scale_up = Some(Instant::now());
                    }
                    bg_rank_to_spawn = Some(rank);
                } else {
                    g.tier1_free_ranks.push(Reverse(rank));
                }
            }

            if fg_rank_to_spawn.is_none() && is_fast_lane && !g.standby_free.is_empty() && g.tier1_busy_count > 0 {
                let all_busy_long = g.worker_meta.values().filter(|m| m.tier == "mathlib" && m.state == "busy").all(|m| {
                    m.busy_since.map_or(false, |t| t.elapsed() >= Duration::from_millis(120))
                });
                if all_busy_long {
                    while let Some(mut sb) = g.standby_free.pop() {
                        if sb.is_running() && !sb.is_exhausted() {
                            sb.tier = "burst_mathlib".to_string();
                            sb.busy_since = Some(Instant::now());
                            g.standby_busy_count += 1;
                            g.counters.fast_lane_bursts_total += 1;
                            g.worker_meta.insert(
                                sb.uuid.clone(),
                                WorkerMeta {
                                    uuid: sb.uuid.clone(),
                                    pid: sb.pid,
                                    tier: sb.tier.clone(),
                                    state: "burst_busy",
                                    core_rank: None,
                                    cpu_core: None,
                                    uses: sb.user_queries,
                                    anon_rss_kb: sb.last_anon_rss_kb,
                                    busy_since: sb.busy_since,
                                    header: sb.header.chars().take(80).collect(),
                                },
                            );
                            drop(g);
                            Self::spawn_close_batch(dead_to_close);
                            if let Some(br) = bg_rank_to_spawn {
                                let m = Arc::clone(self);
                                tokio::spawn(async move { m.bg_warm_tier1_rank(br).await; });
                            }
                            self.ensure_standby_replenished();
                            return Ok(sb);
                        } else {
                            g.worker_meta.remove(&sb.uuid);
                            dead_to_close.push(sb);
                        }
                    }
                }
            }

            if fg_rank_to_spawn.is_none() {
                let (tx, rx) = oneshot::channel();
                let now_us = g.boot_instant.elapsed().as_micros() as u64;
                let off_us = (cost_offset_s.max(0.0) * 1_000_000.0) as u64;
                g.heap_seq = g.heap_seq.wrapping_add(1);
                let seq = g.heap_seq;
                if is_fast_lane {
                    g.tier1_fast_waiters += 1;
                }
                g.tier1_waiters.push(Tier1Waiter {
                    priority_key_us: now_us.saturating_add(off_us),
                    seq,
                    is_fast_lane,
                    tx,
                });
                waiter_rx = Some(rx);
            }
        }

        Self::spawn_close_batch(dead_to_close);
        if let Some(br) = bg_rank_to_spawn {
            let m = Arc::clone(self);
            tokio::spawn(async move {
                m.bg_warm_tier1_rank(br).await;
            });
        }

        if let Some(rank) = fg_rank_to_spawn {
            struct FgRankGuard {
                mgr: Arc<PoolManager>,
                rank: Option<usize>,
            }
            impl Drop for FgRankGuard {
                fn drop(&mut self) {
                    if let Some(r) = self.rank.take() {
                        let mut g = self.mgr.state.lock();
                        g.tier1_fg_inflight = g.tier1_fg_inflight.saturating_sub(1);
                        g.tier1_free_ranks.push(Reverse(r));
                    }
                }
            }
            let mut guard = FgRankGuard {
                mgr: Arc::clone(self),
                rank: Some(rank),
            };
            let rem_s = deadline.saturating_duration_since(Instant::now()).as_secs_f64().max(5.0);
            let res = self
                .create_and_prep_worker(
                    CANONICAL_MATHLIB_HEADER,
                    CANONICAL_MATHLIB_HEADER,
                    "mathlib",
                    rem_s,
                    Some(rank),
                    self.rank_to_cpu(rank),
                    false,
                )
                .await;
            guard.rank = None;
            let mut g = self.state.lock();
            g.tier1_fg_inflight = g.tier1_fg_inflight.saturating_sub(1);
            match res {
                Ok(mut w) => {
                    g.consecutive_spawn_failures = 0;
                    w.busy_since = Some(Instant::now());
                    g.tier1_busy_count += 1;
                    g.busy_ranks.insert(rank);
                    if !is_fast_lane {
                        g.busy_heavy_ranks.insert(rank);
                    }
                    g.worker_meta.insert(
                        w.uuid.clone(),
                        WorkerMeta {
                            uuid: w.uuid.clone(),
                            pid: w.pid,
                            tier: w.tier.clone(),
                            state: "busy",
                            core_rank: w.core_rank,
                            cpu_core: w.cpu_core,
                            uses: w.user_queries,
                            anon_rss_kb: w.last_anon_rss_kb,
                            busy_since: w.busy_since,
                            header: w.header.chars().take(80).collect(),
                        },
                    );
                    drop(g);
                    self.ensure_standby_replenished();
                    return Ok(w);
                }
                Err(fail) => {
                    g.consecutive_spawn_failures += 1;
                    g.tier1_free_ranks.push(Reverse(rank));
                    return Err(fail);
                }
            }
        }

        let Some(rx) = waiter_rx else {
            return Err(PrepFailure {
                raw_response: None,
                error: "Internal waiter registration failure".to_string(),
                elapsed_s: 0.0,
            });
        };
        struct T1WaiterGuard {
            mgr: Arc<PoolManager>,
            rx: Option<oneshot::Receiver<Box<ReplWorker>>>,
        }
        impl Drop for T1WaiterGuard {
            fn drop(&mut self) {
                if let Some(mut rx) = self.rx.take() {
                    rx.close();
                    if let Ok(orphan) = rx.try_recv() {
                        let mut g = self.mgr.state.lock();
                        g.tier1_busy_count = g.tier1_busy_count.saturating_sub(1);
                        PoolManager::hand_off_or_park_tier1_locked(&mut g, orphan);
                    }
                }
            }
        }
        let mut wguard = T1WaiterGuard {
            mgr: Arc::clone(self),
            rx: Some(rx),
        };
        let rem = deadline.saturating_duration_since(Instant::now());
        let wait_res = match wguard.rx.as_mut() {
            Some(rx_ref) => tokio::time::timeout(rem, rx_ref).await,
            None => return Err(PrepFailure {
                raw_response: None,
                error: "Internal waiter missing".to_string(),
                elapsed_s: 0.0,
            }),
        };
        match wait_res {
            Ok(Ok(w)) => {
                wguard.rx = None;
                Ok(w)
            }
            _ => {
                drop(wguard);
                Err(PrepFailure {
                    raw_response: None,
                    error: format!("Timed out after {q_wait:.1}s waiting for a Mathlib REPL"),
                    elapsed_s: q_wait,
                })
            }
        }
    }

    pub async fn acquire_init_repl(
        self: &Arc<Self>,
        timeout_s: f64,
    ) -> Result<Box<ReplWorker>, PrepFailure> {
        let q_wait = self.settings.max_wait_s.max(timeout_s);
        let deadline = Instant::now() + Duration::from_secs_f64(q_wait);
        let mut dead_to_close = Vec::new();
        let mut spawn_fg = false;
        let mut waiter_rx: Option<oneshot::Receiver<Box<ReplWorker>>> = None;

        {
            let mut g = self.state.lock();
            while let Some(mut w) = g.tier2a_free.pop() {
                if w.is_running() && !w.is_exhausted() {
                    w.busy_since = Some(Instant::now());
                    g.tier2a_busy_count += 1;
                    g.worker_meta.insert(
                        w.uuid.clone(),
                        WorkerMeta {
                            uuid: w.uuid.clone(),
                            pid: w.pid,
                            tier: w.tier.clone(),
                            state: "busy",
                            core_rank: None,
                            cpu_core: None,
                            uses: w.user_queries,
                            anon_rss_kb: w.last_anon_rss_kb,
                            busy_since: w.busy_since,
                            header: String::new(),
                        },
                    );
                    drop(g);
                    Self::spawn_close_batch(dead_to_close);
                    return Ok(w);
                } else {
                    g.worker_meta.remove(&w.uuid);
                    dead_to_close.push(w);
                }
            }
            let total = g.tier2a_free.len() + g.tier2a_busy_count + g.tier2a_warming;
            if total < self.tier2a_max {
                g.tier2a_warming += 1;
                spawn_fg = true;
            } else {
                let (tx, rx) = oneshot::channel();
                g.tier2a_waiters.push_back(tx);
                waiter_rx = Some(rx);
            }
        }
        Self::spawn_close_batch(dead_to_close);

        if spawn_fg {
            struct T2aWarmGuard {
                mgr: Arc<PoolManager>,
                armed: bool,
            }
            impl Drop for T2aWarmGuard {
                fn drop(&mut self) {
                    if self.armed {
                        let mut g = self.mgr.state.lock();
                        g.tier2a_warming = g.tier2a_warming.saturating_sub(1);
                    }
                }
            }
            let mut guard = T2aWarmGuard {
                mgr: Arc::clone(self),
                armed: true,
            };
            let init_cmd = self.tier2a_init_command();
            let rem_s = deadline.saturating_duration_since(Instant::now()).as_secs_f64().max(5.0);
            let res = self
                .create_and_prep_worker("", &init_cmd, "init", rem_s, None, None, false)
                .await;
            guard.armed = false;
            let mut g = self.state.lock();
            g.tier2a_warming = g.tier2a_warming.saturating_sub(1);
            return match res {
                Ok(mut w) => {
                    w.busy_since = Some(Instant::now());
                    g.tier2a_busy_count += 1;
                    g.worker_meta.insert(
                        w.uuid.clone(),
                        WorkerMeta {
                            uuid: w.uuid.clone(),
                            pid: w.pid,
                            tier: w.tier.clone(),
                            state: "busy",
                            core_rank: None,
                            cpu_core: None,
                            uses: w.user_queries,
                            anon_rss_kb: w.last_anon_rss_kb,
                            busy_since: w.busy_since,
                            header: String::new(),
                        },
                    );
                    Ok(w)
                }
                Err(fail) => Err(fail),
            };
        }

        let Some(rx) = waiter_rx else {
            return Err(PrepFailure {
                raw_response: None,
                error: "Internal Init waiter failure".to_string(),
                elapsed_s: 0.0,
            });
        };
        struct T2aWaiterGuard {
            mgr: Arc<PoolManager>,
            rx: Option<oneshot::Receiver<Box<ReplWorker>>>,
        }
        impl Drop for T2aWaiterGuard {
            fn drop(&mut self) {
                if let Some(mut rx) = self.rx.take() {
                    rx.close();
                    if let Ok(orphan) = rx.try_recv() {
                        let mut g = self.mgr.state.lock();
                        g.tier2a_busy_count = g.tier2a_busy_count.saturating_sub(1);
                        PoolManager::hand_off_or_park_tier2a_locked(&mut g, orphan);
                    }
                }
            }
        }
        let mut wguard = T2aWaiterGuard {
            mgr: Arc::clone(self),
            rx: Some(rx),
        };
        let rem = deadline.saturating_duration_since(Instant::now());
        let wait_res = match wguard.rx.as_mut() {
            Some(rx_ref) => tokio::time::timeout(rem, rx_ref).await,
            None => return Err(PrepFailure {
                raw_response: None,
                error: "Internal Init waiter missing".to_string(),
                elapsed_s: 0.0,
            }),
        };
        match wait_res {
            Ok(Ok(w)) => {
                wguard.rx = None;
                Ok(w)
            }
            _ => {
                drop(wguard);
                Err(PrepFailure {
                    raw_response: None,
                    error: format!("Timed out after {timeout_s}s waiting for Init REPL"),
                    elapsed_s: q_wait,
                })
            }
        }
    }

    fn pop_tier2b_matching_locked(
        g: &mut PoolInner,
        header: &str,
        dead_to_close: &mut Vec<Box<ReplWorker>>,
    ) -> Option<Box<ReplWorker>> {
        let mut idx = g.tier2b_idle.len();
        while idx > 0 {
            idx -= 1;
            if g.tier2b_idle[idx].header == header {
                let mut w = g.tier2b_idle.remove(idx);
                if w.is_running() && !w.is_exhausted() {
                    w.busy_since = Some(Instant::now());
                    g.tier2b_busy_count += 1;
                    g.worker_meta.insert(
                        w.uuid.clone(),
                        WorkerMeta {
                            uuid: w.uuid.clone(),
                            pid: w.pid,
                            tier: w.tier.clone(),
                            state: "busy",
                            core_rank: None,
                            cpu_core: None,
                            uses: w.user_queries,
                            anon_rss_kb: w.last_anon_rss_kb,
                            busy_since: w.busy_since,
                            header: w.header.chars().take(80).collect(),
                        },
                    );
                    return Some(w);
                } else {
                    g.worker_meta.remove(&w.uuid);
                    dead_to_close.push(w);
                }
            }
        }
        None
    }

    fn wake_next_tier2b_waiter_locked(g: &mut PoolInner, mut released: Option<Box<ReplWorker>>) {
        if let Some(mut w) = released.take() {
            w.busy_since = None;
            let mut matched_idx = None;
            for (idx, waiter) in g.tier2b_waiters.iter().enumerate() {
                if waiter.header == w.header {
                    matched_idx = Some(idx);
                    break;
                }
            }
            if let Some(idx) = matched_idx {
                if let Some(waiter) = g.tier2b_waiters.remove(idx) {
                    w.busy_since = Some(Instant::now());
                    let meta = WorkerMeta {
                        uuid: w.uuid.clone(),
                        pid: w.pid,
                        tier: w.tier.clone(),
                        state: "busy",
                        core_rank: None,
                        cpu_core: None,
                        uses: w.user_queries,
                        anon_rss_kb: w.last_anon_rss_kb,
                        busy_since: w.busy_since,
                        header: w.header.chars().take(80).collect(),
                    };
                    match waiter.tx.send(Some(w)) {
                        Ok(()) => {
                            g.tier2b_busy_count += 1;
                            g.worker_meta.insert(meta.uuid.clone(), meta);
                            return;
                        }
                        Err(Some(returned)) => {
                            w = returned;
                            w.busy_since = None;
                        }
                        Err(None) => return,
                    }
                }
            }
            g.worker_meta.insert(
                w.uuid.clone(),
                WorkerMeta {
                    uuid: w.uuid.clone(),
                    pid: w.pid,
                    tier: w.tier.clone(),
                    state: "idle",
                    core_rank: None,
                    cpu_core: None,
                    uses: w.user_queries,
                    anon_rss_kb: w.last_anon_rss_kb,
                    busy_since: None,
                    header: w.header.chars().take(80).collect(),
                },
            );
            g.tier2b_idle.push(w);
        }
        while let Some(waiter) = g.tier2b_waiters.pop_front() {
            if waiter.tx.send(None).is_ok() {
                return;
            }
        }
    }

    pub async fn acquire_fallback_repl(
        self: &Arc<Self>,
        canonical_header: &str,
        timeout_s: f64,
    ) -> Result<Box<ReplWorker>, PrepFailure> {
        let q_wait = self.settings.max_wait_s.max(timeout_s);
        let deadline = Instant::now() + Duration::from_secs_f64(q_wait);

        loop {
            let mut dead_to_close = Vec::new();
            let mut inflight_rx: Option<watch::Receiver<Option<Result<(), PrepFailure>>>> = None;
            let mut wait_slot_rx: Option<oneshot::Receiver<Option<Box<ReplWorker>>>> = None;
            let mut evicted: Option<Box<ReplWorker>> = None;
            let mut can_spawn = false;

            {
                let mut g = self.state.lock();
                if let Some(hit) =
                    Self::pop_tier2b_matching_locked(&mut g, canonical_header, &mut dead_to_close)
                {
                    drop(g);
                    Self::spawn_close_batch(dead_to_close);
                    return Ok(hit);
                }
                if let Some(rx) = g.tier2b_inflight_init.get(canonical_header) {
                    inflight_rx = Some(rx.clone());
                } else {
                    let total = g.tier2b_idle.len() + g.tier2b_busy_count + g.tier2b_warming;
                    if total < self.tier2b_max {
                        g.tier2b_warming += 1;
                        let (tx, rx) = watch::channel(None);
                        g.tier2b_inflight_init
                            .insert(canonical_header.to_string(), rx);
                        self.tier2b_init_txs
                            .lock()
                            .insert(canonical_header.to_string(), tx);
                        can_spawn = true;
                    } else if !g.tier2b_idle.is_empty() {
                        let old = g.tier2b_idle.remove(0);
                        g.worker_meta.remove(&old.uuid);
                        evicted = Some(old);
                        g.tier2b_warming += 1;
                        let (tx, rx) = watch::channel(None);
                        g.tier2b_inflight_init
                            .insert(canonical_header.to_string(), rx);
                        self.tier2b_init_txs
                            .lock()
                            .insert(canonical_header.to_string(), tx);
                        can_spawn = true;
                    } else {
                        let (tx, rx) = oneshot::channel();
                        g.tier2b_waiters.push_back(Tier2bWaiter {
                            header: canonical_header.to_string(),
                            tx,
                        });
                        wait_slot_rx = Some(rx);
                    }
                }
            }

            Self::spawn_close_batch(dead_to_close);
            if let Some(mut ev) = evicted {
                tokio::spawn(async move { ev.close().await; });
            }

            if let Some(mut rx) = inflight_rx {
                struct T2bWaiterGuard {
                    mgr: Arc<PoolManager>,
                    rx: Option<oneshot::Receiver<Option<Box<ReplWorker>>>>,
                }
                impl Drop for T2bWaiterGuard {
                    fn drop(&mut self) {
                        let Some(mut rx) = self.rx.take() else {
                            return;
                        };
                        rx.close();
                        match rx.try_recv() {
                            Ok(Some(orphan)) => {
                                let mut g = self.mgr.state.lock();
                                g.tier2b_busy_count = g.tier2b_busy_count.saturating_sub(1);
                                PoolManager::wake_next_tier2b_waiter_locked(&mut g, Some(orphan));
                            }
                            Ok(None) => {
                                let mut g = self.mgr.state.lock();
                                PoolManager::wake_next_tier2b_waiter_locked(&mut g, None);
                            }
                            Err(_) => {}
                        }
                    }
                }
                let rem = deadline.saturating_duration_since(Instant::now());
                if rem.is_zero() {
                    return Err(PrepFailure {
                        raw_response: None,
                        error: format!("Timed out after {timeout_s}s waiting for header init"),
                        elapsed_s: q_wait,
                    });
                }
                let _ = tokio::time::timeout(rem, rx.wait_for(|v| v.is_some())).await;
                if let Some(Err(fail)) = rx.borrow().clone() {
                    return Err(fail);
                }
                let (tx, fast_rx) = oneshot::channel();
                {
                    let mut g = self.state.lock();
                    let mut dead = Vec::new();
                    if let Some(hit) = Self::pop_tier2b_matching_locked(&mut g, canonical_header, &mut dead) {
                        drop(g);
                        Self::spawn_close_batch(dead);
                        return Ok(hit);
                    }
                    g.tier2b_waiters.push_back(Tier2bWaiter {
                        header: canonical_header.to_string(),
                        tx,
                    });
                }
                let mut fguard = T2bWaiterGuard {
                    mgr: Arc::clone(self),
                    rx: Some(fast_rx),
                };
                let coalesce_wait = Duration::from_millis(40)
                    .min(deadline.saturating_duration_since(Instant::now()));
                let fast_res = match fguard.rx.as_mut() {
                    Some(rx_ref) => tokio::time::timeout(coalesce_wait, rx_ref).await,
                    None => continue,
                };
                if let Ok(Ok(Some(handed))) = fast_res {
                    fguard.rx = None;
                    return Ok(handed);
                }
                drop(fguard);
                continue;
            }

            if let Some(rx) = wait_slot_rx {
                struct T2bSlotGuard {
                    mgr: Arc<PoolManager>,
                    rx: Option<oneshot::Receiver<Option<Box<ReplWorker>>>>,
                }
                impl Drop for T2bSlotGuard {
                    fn drop(&mut self) {
                        let Some(mut rx) = self.rx.take() else {
                            return;
                        };
                        rx.close();
                        match rx.try_recv() {
                            Ok(Some(orphan)) => {
                                let mut g = self.mgr.state.lock();
                                g.tier2b_busy_count = g.tier2b_busy_count.saturating_sub(1);
                                PoolManager::wake_next_tier2b_waiter_locked(&mut g, Some(orphan));
                            }
                            Ok(None) => {
                                let mut g = self.mgr.state.lock();
                                PoolManager::wake_next_tier2b_waiter_locked(&mut g, None);
                            }
                            Err(_) => {}
                        }
                    }
                }
                let mut sguard = T2bSlotGuard {
                    mgr: Arc::clone(self),
                    rx: Some(rx),
                };
                let rem = deadline.saturating_duration_since(Instant::now());
                if rem.is_zero() {
                    drop(sguard);
                    return Err(PrepFailure {
                        raw_response: None,
                        error: format!("Timed out after {timeout_s}s waiting for fallback REPL"),
                        elapsed_s: q_wait,
                    });
                }
                let slot_res = match sguard.rx.as_mut() {
                    Some(rx_ref) => tokio::time::timeout(rem, rx_ref).await,
                    None => continue,
                };
                match slot_res {
                    Ok(Ok(Some(handed))) => {
                        sguard.rx = None;
                        return Ok(handed);
                    }
                    Ok(Ok(None)) => {
                        sguard.rx = None;
                        continue;
                    }
                    _ => {
                        drop(sguard);
                        return Err(PrepFailure {
                            raw_response: None,
                            error: format!("Timed out after {timeout_s}s waiting for fallback REPL"),
                            elapsed_s: q_wait,
                        });
                    }
                }
            }

            if can_spawn {
                struct T2bWarmGuard {
                    mgr: Arc<PoolManager>,
                    hdr: Option<String>,
                }
                impl Drop for T2bWarmGuard {
                    fn drop(&mut self) {
                        if let Some(h) = self.hdr.take() {
                            let init_tx = self.mgr.tier2b_init_txs.lock().remove(&h);
                            let mut g = self.mgr.state.lock();
                            g.tier2b_warming = g.tier2b_warming.saturating_sub(1);
                            g.tier2b_inflight_init.remove(&h);
                            if let Some(tx) = init_tx {
                                let _ = tx.send(Some(Ok(())));
                            }
                            PoolManager::wake_next_tier2b_waiter_locked(&mut g, None);
                        }
                    }
                }
                let mut guard = T2bWarmGuard {
                    mgr: Arc::clone(self),
                    hdr: Some(canonical_header.to_string()),
                };
                let rem_s = deadline
                    .saturating_duration_since(Instant::now())
                    .as_secs_f64()
                    .min(timeout_s)
                    .max(5.0);
                let res = self
                    .create_and_prep_worker(
                        canonical_header,
                        canonical_header,
                        "fallback",
                        rem_s,
                        None,
                        None,
                        false,
                    )
                    .await;
                guard.hdr = None;
                let init_tx = self.tier2b_init_txs.lock().remove(canonical_header);
                let mut g = self.state.lock();
                g.tier2b_warming = g.tier2b_warming.saturating_sub(1);
                g.tier2b_inflight_init.remove(canonical_header);
                match res {
                    Ok(mut w) => {
                        if let Some(tx) = init_tx {
                            let _ = tx.send(Some(Ok(())));
                        }
                        w.busy_since = Some(Instant::now());
                        g.tier2b_busy_count += 1;
                        g.worker_meta.insert(
                            w.uuid.clone(),
                            WorkerMeta {
                                uuid: w.uuid.clone(),
                                pid: w.pid,
                                tier: w.tier.clone(),
                                state: "busy",
                                core_rank: None,
                                cpu_core: None,
                                uses: w.user_queries,
                                anon_rss_kb: w.last_anon_rss_kb,
                                busy_since: w.busy_since,
                                header: w.header.chars().take(80).collect(),
                            },
                        );
                        return Ok(w);
                    }
                    Err(fail) => {
                        if let Some(tx) = init_tx {
                            let _ = tx.send(Some(Err(fail.clone())));
                        }
                        Self::wake_next_tier2b_waiter_locked(&mut g, None);
                        return Err(fail);
                    }
                }
            }
        }
    }

    pub async fn run_whole_file_fresh(
        self: &Arc<Self>,
        code: &str,
        timeout_s: f64,
        infotree: Option<&str>,
    ) -> Result<(Vec<u8>, f64), ReplError> {
        let q_wait = self.settings.max_wait_s.max(timeout_s);
        let deadline = Instant::now() + Duration::from_secs_f64(q_wait);
        let _oneshot_permit = tokio::time::timeout(
            deadline.saturating_duration_since(Instant::now()),
            self.oneshot_sem.acquire(),
        )
        .await
        .map_err(|_| ReplError::Timeout(format!("Timed out waiting for oneshot slot ({q_wait}s)")))?
        .map_err(|_| ReplError::Io("Oneshot semaphore closed".to_string()))?;

        let _exec_permit = tokio::time::timeout(
            deadline.saturating_duration_since(Instant::now()),
            self.exec_sem.acquire(),
        )
        .await
        .map_err(|_| ReplError::Timeout(format!("Timed out waiting for exec slot ({q_wait}s)")))?
        .map_err(|_| ReplError::Io("Exec semaphore closed".to_string()))?;

        let mut worker = ReplWorker::new(
            String::new(),
            "oneshot".to_string(),
            Arc::clone(&self.launch_spec),
            1,
            self.anon_rss_max_kb,
            None,
            None,
            false,
        );
        worker.start().await?;
        self.state.lock().counters.direct_spawns_total += 1;
        let res = worker
            .send_command(code, timeout_s, infotree, true, true)
            .await;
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
                if worker.retire_requested {
                    g.counters.rss_recycles_total += 1;
                } else if worker.max_repl_uses >= 0 && worker.user_queries >= worker.max_repl_uses {
                    g.counters.max_uses_recycles_total += 1;
                }
            }
            self.destroy_repl(worker, "recycle").await;
            return;
        }

        let mut close_excess: Option<Box<ReplWorker>> = None;
        {
            let mut g = self.state.lock();
            match worker.tier.as_str() {
                "mathlib" => {
                    g.tier1_busy_count = g.tier1_busy_count.saturating_sub(1);
                    Self::hand_off_or_park_tier1_locked(&mut g, worker);
                }
                "burst_mathlib" => {
                    g.standby_busy_count = g.standby_busy_count.saturating_sub(1);
                    worker.tier = "standby".to_string();
                    worker.busy_since = None;
                    if g.standby_free.len() < self.standby_target {
                        g.worker_meta.insert(
                            worker.uuid.clone(),
                            WorkerMeta {
                                uuid: worker.uuid.clone(),
                                pid: worker.pid,
                                tier: worker.tier.clone(),
                                state: "standby",
                                core_rank: None,
                                cpu_core: None,
                                uses: worker.user_queries,
                                anon_rss_kb: worker.last_anon_rss_kb,
                                busy_since: None,
                                header: worker.header.chars().take(80).collect(),
                            },
                        );
                        g.standby_free.push(worker);
                    } else {
                        g.worker_meta.remove(&worker.uuid);
                        close_excess = Some(worker);
                    }
                }
                "init" => {
                    g.tier2a_busy_count = g.tier2a_busy_count.saturating_sub(1);
                    Self::hand_off_or_park_tier2a_locked(&mut g, worker);
                }
                "fallback" => {
                    g.tier2b_busy_count = g.tier2b_busy_count.saturating_sub(1);
                    Self::wake_next_tier2b_waiter_locked(&mut g, Some(worker));
                }
                _ => {
                    g.worker_meta.remove(&worker.uuid);
                    close_excess = Some(worker);
                }
            }
        }
        if let Some(mut w) = close_excess {
            w.close().await;
        }
    }

    fn release_destroyed_slot(self: &Arc<Self>, worker: &mut ReplWorker) {
        let mut bg_t1_rank: Option<usize> = None;
        let mut bg_t2a = false;
        let mut replenish_sb = false;
        {
            let mut g = self.state.lock();
            g.worker_meta.remove(&worker.uuid);
            match worker.tier.as_str() {
                "mathlib" => {
                    g.tier1_busy_count = g.tier1_busy_count.saturating_sub(1);
                    if let Some(rank) = worker.core_rank.take() {
                        g.busy_ranks.remove(&rank);
                        g.busy_heavy_ranks.remove(&rank);
                        let planned = g.tier1_free.len()
                            + g.tier1_busy_count
                            + g.tier1_bg_inflight
                            + g.tier1_fg_inflight;
                        if !g.shutting_down
                            && (!g.tier1_waiters.is_empty()
                                || (self.prewarm_configured && planned < self.tier1_min))
                        {
                            if let Some(mut sb) = g.standby_free.pop() {
                                if sb.is_running() && !sb.is_exhausted() {
                                    sb.tier = "mathlib".to_string();
                                    sb.core_rank = Some(rank);
                                    sb.cpu_core = self.rank_to_cpu(rank);
                                    if let (Some(pid), Some(core)) = (sb.pid, sb.cpu_core) {
                                        set_process_tree_affinity(pid, &[core]);
                                    }
                                    g.counters.standby_swaps_total += 1;
                                    Self::hand_off_or_park_tier1_locked(&mut g, sb);
                                    replenish_sb = true;
                                } else {
                                    g.worker_meta.remove(&sb.uuid);
                                    tokio::spawn(async move { sb.close().await; });
                                    g.tier1_bg_inflight += 1;
                                    bg_t1_rank = Some(rank);
                                }
                            } else {
                                g.tier1_bg_inflight += 1;
                                bg_t1_rank = Some(rank);
                            }
                        } else {
                            g.tier1_free_ranks.push(Reverse(rank));
                        }
                    }
                }
                "burst_mathlib" => {
                    g.standby_busy_count = g.standby_busy_count.saturating_sub(1);
                    replenish_sb = true;
                }
                "init" => {
                    g.tier2a_busy_count = g.tier2a_busy_count.saturating_sub(1);
                    let total = g.tier2a_free.len() + g.tier2a_busy_count + g.tier2a_warming;
                    if !g.shutting_down
                        && (!g.tier2a_waiters.is_empty() || (self.prewarm_configured && total == 0))
                    {
                        g.tier2a_warming += 1;
                        bg_t2a = true;
                    }
                }
                "fallback" => {
                    g.tier2b_busy_count = g.tier2b_busy_count.saturating_sub(1);
                    if !g.shutting_down {
                        Self::wake_next_tier2b_waiter_locked(&mut g, None);
                    }
                }
                _ => {}
            }
        }
        if let Some(r) = bg_t1_rank {
            let m = Arc::clone(self);
            tokio::spawn(async move { m.bg_warm_tier1_rank(r).await; });
        }
        if bg_t2a {
            let m = Arc::clone(self);
            tokio::spawn(async move { m.bg_warm_tier2a().await; });
        }
        if replenish_sb {
            self.ensure_standby_replenished();
        }
    }

    pub async fn destroy_repl(self: &Arc<Self>, mut worker: Box<ReplWorker>, reason: &str) {
        {
            let mut g = self.state.lock();
            if worker.protocol_violation {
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
                "kill" => {
                    g.counters.kills_total += 1;
                }
                _ => {}
            }
        }
        self.release_destroyed_slot(&mut worker);
        tokio::spawn(async move {
            worker.close().await;
        });
    }

    pub async fn abort_inflight_repl(self: &Arc<Self>, mut worker: Box<ReplWorker>, reason: &str) {
        let shutting_down = self.state.lock().shutting_down;
        if shutting_down || !worker.can_attempt_soft_cancel() {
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
            self.release_destroyed_slot(&mut worker);
            worker.close().await;
            return;
        }

        self.update_worker_meta(&worker, "soft_cancelling");
        self.state.lock().soft_cancelling_count += 1;

        let mgr = Arc::clone(self);
        tokio::spawn(async move {
            let recovered = worker.await_soft_cancel_drain(mgr.cancel_grace).await;
            let shutting_down = {
                let mut g = mgr.state.lock();
                g.soft_cancelling_count = g.soft_cancelling_count.saturating_sub(1);
                g.shutting_down
            };
            if shutting_down {
                mgr.remove_worker_meta(&worker.uuid);
                worker.close().await;
                return;
            }
            if recovered && worker.is_running() && !worker.is_exhausted() {
                mgr.state.lock().counters.soft_cancels_succeeded_total += 1;
                mgr.release_repl(worker).await;
            } else {
                {
                    let mut g = mgr.state.lock();
                    if worker.protocol_violation {
                        g.counters.protocol_violations_total += 1;
                    }
                    g.counters.soft_cancels_escalated_total += 1;
                    g.counters.kills_total += 1;
                }
                mgr.release_destroyed_slot(&mut worker);
                worker.close().await;
            }
        });
    }

    async fn reaper_loop(self: Arc<Self>) {
        loop {
            tokio::time::sleep(Duration::from_secs(5)).await;
            let mut to_close: Vec<Box<ReplWorker>> = Vec::new();
            let pressured = is_memory_pressured();
            {
                let mut g = self.state.lock();
                if g.shutting_down {
                    break;
                }
                let idle_ttl = Duration::from_secs_f64(self.settings.idle_ttl_s.max(30.0));
                let live_t1 = g.tier1_free.len() + g.tier1_busy_count;
                if live_t1 > self.tier1_min {
                    let excess = live_t1 - self.tier1_min;
                    let mut reaped = 0;
                    let mut i = 0;
                    while i < g.tier1_free.len() && reaped < excess {
                        let old_enough = g.tier1_free[i].last_used.elapsed() >= idle_ttl;
                        if old_enough || pressured {
                            let w = g.tier1_free.swap_remove(i);
                            g.worker_meta.remove(&w.uuid);
                            if let Some(r) = w.core_rank {
                                g.tier1_free_ranks.push(Reverse(r));
                            }
                            g.counters.idle_reaps_total += 1;
                            to_close.push(w);
                            reaped += 1;
                        } else {
                            i += 1;
                        }
                    }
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

    fn spawn_close_batch(workers: Vec<Box<ReplWorker>>) {
        for mut w in workers {
            tokio::spawn(async move {
                w.close().await;
            });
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
        let mut handles = Vec::with_capacity(to_close.len());
        for mut w in to_close {
            handles.push(tokio::spawn(async move {
                w.close().await;
            }));
        }
        for h in handles {
            let _ = h.await;
        }
    }

    pub fn stats_snapshot(&self) -> serde_json::Value {
        let g = self.state.lock();
        let mut lat_sorted: Vec<f64> = g.latency_ring_ms.iter().copied().collect();
        lat_sorted.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        let n_lat = lat_sorted.len();
        let pct = |p: f64| -> f64 {
            if n_lat == 0 {
                return 0.0;
            }
            let idx = ((p * (n_lat - 1) as f64).round() as usize).min(n_lat - 1);
            (lat_sorted[idx] * 1000.0).round() / 1000.0
        };
        let anon_rss_kb: usize = g
            .worker_meta
            .values()
            .filter(|m| m.state != "soft_cancelling")
            .map(|m| m.anon_rss_kb)
            .sum();
        let soft_t1 = g
            .worker_meta
            .values()
            .filter(|m| m.tier == "mathlib" && m.state == "soft_cancelling")
            .count();
        let distinct_2b: HashSet<&str> = g.tier2b_idle.iter().map(|w| w.header.as_str()).collect();

        let mut cum: u64 = 0;
        let mut buckets: Vec<serde_json::Value> = Vec::with_capacity(17);
        for (idx, &bound) in HIST_BOUNDS_SEC.iter().enumerate() {
            cum += g.hist_buckets[idx];
            let le_str = if bound.fract() == 0.0 {
                format!("{bound:.1}")
            } else {
                bound.to_string()
            };
            buckets.push(serde_json::json!([le_str, cum]));
        }
        buckets.push(serde_json::json!(["+Inf", cum + g.hist_buckets[16]]));

        serde_json::json!({
            "profile": self.settings.profile,
            "smt_enabled": self.settings.allow_smt && !self.topology.smt_cpus.is_empty(),
            "tier1_closure_hits_total": g.counters.tier1_closure_hits_total,
            "tier1_mathlib": {
                "min": self.tier1_min,
                "max": self.tier1_max,
                "free": g.tier1_free.len(),
                "busy": g.tier1_busy_count,
                "soft_cancelling": soft_t1,
                "free_ranks": g.tier1_free_ranks.len(),
                "bg_warming": g.tier1_bg_inflight,
                "fg_warming": g.tier1_fg_inflight,
                "waiters": g.tier1_waiters.len(),
                "ewma_exec_ms": (g.ewma_exec_s * 1000.0 * 100.0).round() / 100.0,
                "ewma_import_ms": (g.ewma_import_s * 1000.0 * 100.0).round() / 100.0,
                "idle_ttl_s": self.settings.idle_ttl_s,
            },
            "standby_mathlib": {
                "target": self.standby_target,
                "ready": g.standby_free.len(),
                "burst_busy": g.standby_busy_count,
                "warming": g.standby_warming,
            },
            "tier2a_init": {
                "max": self.tier2a_max,
                "free": g.tier2a_free.len(),
                "busy": g.tier2a_busy_count,
                "warming": g.tier2a_warming,
                "waiters": g.tier2a_waiters.len(),
            },
            "tier2b_fallback": {
                "max": self.tier2b_max,
                "idle": g.tier2b_idle.len(),
                "distinct_headers": distinct_2b.len(),
                "busy": g.tier2b_busy_count,
                "warming": g.tier2b_warming,
                "waiters": g.tier2b_waiters.len(),
            },
            "admission": {
                "queued_snippets": g.queued_snippets,
                "queued_bytes": g.queued_bytes,
                "max_queued_snippets": self.settings.max_queued_snippets,
                "max_queued_bytes": self.settings.max_queued_bytes,
            },
            "counters": g.counters,
            "memory": {
                "tracked_anon_rss_mb": ((anon_rss_kb as f64 / 1024.0) * 100.0).round() / 100.0,
                "anon_rss_watermark_mb": ((self.anon_rss_max_kb as f64 / 1024.0) * 100.0).round() / 100.0,
            },
            "latency_ms": {
                "samples": n_lat,
                "p50_ms": pct(0.50),
                "p95_ms": pct(0.95),
                "p99_ms": pct(0.99),
            },
            "latency_histogram": {
                "buckets": buckets,
                "sum_seconds": (g.hist_sum_sec * 1_000_000.0).round() / 1_000_000.0,
                "count": g.hist_count,
            },
        })
    }

    pub fn active_workers_debug(&self) -> Vec<WorkerDebugInfo> {
        let g = self.state.lock();
        g.worker_meta
            .values()
            .map(|m| WorkerDebugInfo {
                uuid: m.uuid.clone(),
                pid: m.pid,
                tier: m.tier.clone(),
                state: m.state.to_string(),
                core_rank: m.core_rank,
                cpu_core: m.cpu_core,
                uses: m.uses,
                anon_rss_mb: ((m.anon_rss_kb as f64 / 1024.0) * 100.0).round() / 100.0,
                busy_ms: m
                    .busy_since
                    .map_or(0.0, |t| (t.elapsed().as_secs_f64() * 1000.0 * 10.0).round() / 10.0),
                header: m.header.clone(),
            })
            .collect()
    }
}

#[cfg(target_os = "linux")]
fn is_memory_pressured() -> bool {
    if let (Ok(cur_s), Ok(max_s)) = (
        std::fs::read_to_string("/sys/fs/cgroup/memory.current"),
        std::fs::read_to_string("/sys/fs/cgroup/memory.max"),
    ) {
        let max_t = max_s.trim();
        if max_t != "max" {
            if let (Ok(cur), Ok(max)) = (cur_s.trim().parse::<u64>(), max_t.parse::<u64>()) {
                if max > 0 && (cur as f64) / (max as f64) >= 0.88 {
                    return true;
                }
            }
        }
    }
    if let Ok(txt) = std::fs::read_to_string("/proc/meminfo") {
        let mut total: u64 = 0;
        let mut avail: u64 = 0;
        for line in txt.lines() {
            if let Some(rest) = line.strip_prefix("MemTotal:") {
                total = rest.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
            } else if let Some(rest) = line.strip_prefix("MemAvailable:") {
                avail = rest.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
            }
        }
        if total > 0 && (avail as f64) / (total as f64) < 0.12 {
            return true;
        }
    }
    false
}

#[cfg(not(target_os = "linux"))]
fn is_memory_pressured() -> bool {
    false
}
