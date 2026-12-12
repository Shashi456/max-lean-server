use std::collections::{HashMap, VecDeque};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::thread::JoinHandle;
use std::time::Instant;

use dashmap::mapref::entry::Entry;
use dashmap::DashMap;
use parking_lot::Mutex;
use regex::Regex;
use serde::{Deserialize, Serialize};
use tokio::sync::{mpsc, watch};
use tracing::warn;

use crate::env_probe::{blake2b_bytes, hex_encode, now_unix_s, Blake2bHasher};
use crate::lexer::strip_lean_comments_and_strings;

pub const SEMANTICS_VERSION: u32 = 4;

const SORRY_WARN_SNIPPETS: &[&str] = &[
    "declaration uses 'sorry'", "uses 'sorry'", "declaration uses `sorry`",
    "using '#exit' to interrupt lean", "using 'exit' to interrupt lean",
];

const HEARTBEAT_ERR_SNIPPETS: &[&str] = &[
    "deterministic timeout",
    "(deterministic) timeout",
    "maximum number of heartbeats",
];

fn effectful_command_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(concat!(
            r"(?:#eval\b|",
            r"\brun_(?:cmd|elab|meta|tac)\b|\bby_elab\b|\belab(?:_rules)?\b|",
            r"\bd?simproc(?:_decl)?\b|\bdeclare_aesop_rule_sets\b|",
            r"\bregister_(?:simp_attr|label_attr|option)\b|\bregisterEnvExtension\b|\benv_extension\b|",
            r"\b(?:builtin_)?initialize\b|\baddLinter\b|",
            r"\blintersRef\b|\binheritedTraceOptions\b|\bpersistentEnvExtensionsRef\b|",
            r"\bIO\.(?:FS|Process|monoMsNow|monoNanosNow|rand|getEnv|getRandomBytes|asTask|currentDir|sleep)\b|",
            r"\bStd\.Time\b|\bTask\.spawn\b|\bopen\s+IO\b|\bSystem\.FilePath\b|",
            r"\bgetFileMap\b|\bfileMap\b|\binclude_str\b|",
            r"\bunsafe\b|\bextern\b|\bimplemented_by\b|",
            r"«(?:IO|Lean|Elab|System|elab|run_|initialize))"
        ))
        .expect("valid effectful command regex")
    })
}

pub fn is_effectful_or_tainted_command(code: &str) -> bool {
    let stripped = strip_lean_comments_and_strings(code);
    effectful_command_re().is_match(&stripped)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum OutcomeKind {
    Valid,
    Sorry,
    LeanError,
    LeanTimeout,
    HeartbeatLimit,
    QueueTimeout,
    Overloaded,
    #[default]
    WorkerCrash,
    ProtocolError,
    Cancelled,
    ShuttingDown,
}

impl OutcomeKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Valid => "valid",
            Self::Sorry => "sorry",
            Self::LeanError => "lean_error",
            Self::LeanTimeout => "lean_timeout",
            Self::HeartbeatLimit => "heartbeat_limit",
            Self::QueueTimeout => "queue_timeout",
            Self::Overloaded => "overloaded",
            Self::WorkerCrash => "worker_crash",
            Self::ProtocolError => "protocol_error",
            Self::Cancelled => "cancelled",
            Self::ShuttingDown => "shutting_down",
        }
    }

    pub fn is_retryable(self) -> bool {
        matches!(
            self,
            Self::QueueTimeout
                | Self::Overloaded
                | Self::WorkerCrash
                | Self::ProtocolError
                | Self::Cancelled
                | Self::ShuttingDown
        )
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub struct PayloadSummary {
    pub has_error: bool,
    pub sorry_count: usize,
    pub has_env: bool,
    pub has_heartbeat_limit: bool,
}

impl PayloadSummary {
    pub fn classify_outcome(self) -> OutcomeKind {
        if self.has_heartbeat_limit {
            OutcomeKind::HeartbeatLimit
        } else if self.has_error || !self.has_env {
            OutcomeKind::LeanError
        } else if self.sorry_count > 0 {
            OutcomeKind::Sorry
        } else {
            OutcomeKind::Valid
        }
    }
}

#[derive(Deserialize)]
struct MsgLite {
    #[serde(default)]
    severity: String,
    #[serde(default)]
    data: serde_json::Value,
}

#[derive(Deserialize)]
struct PayloadLite {
    env: Option<serde_json::Value>,
    message: Option<serde_json::Value>,
    #[serde(default)]
    messages: Vec<MsgLite>,
    #[serde(default)]
    sorries: Vec<serde::de::IgnoredAny>,
    #[serde(default)]
    cancelled: bool,
    #[serde(default)]
    dirty: bool,
}

fn contains_heartbeat_limit(s: &str) -> bool {
    let low = s.to_ascii_lowercase();
    HEARTBEAT_ERR_SNIPPETS.iter().any(|pat| low.contains(pat))
}

pub fn validate_and_inspect_lean_payload(
    raw_json: &[u8],
) -> Result<(PayloadSummary, bool, Option<Vec<u8>>), String> {
    let p: PayloadLite =
        serde_json::from_slice(raw_json).map_err(|e| format!("Malformed JSON from REPL: {e}"))?;
    if p.cancelled || p.dirty {
        return Err("REPL returned cancelled or dirty frame".to_string());
    }
    let has_env = p.env.as_ref().and_then(serde_json::Value::as_u64).is_some();
    let msg_str_opt = match p.message.as_ref() {
        None => None,
        Some(v) => match v.as_str() {
            Some(s) if !s.trim().is_empty() => Some(s),
            _ => return Err("Malformed REPL response: invalid message field".to_string()),
        },
    };
    if !has_env && msg_str_opt.is_none() {
        return Err("Malformed REPL response: missing env".to_string());
    }
    if has_env && msg_str_opt.is_some() {
        return Err("Malformed REPL response: scalar message alongside env".to_string());
    }

    let mut has_error = !has_env || msg_str_opt.is_some();
    let mut has_heartbeat_limit = msg_str_opt.map_or(false, contains_heartbeat_limit);
    let mut sorry_count = p.sorries.len();
    for m in &p.messages {
        if m.severity.eq_ignore_ascii_case("error") {
            has_error = true;
            if !has_heartbeat_limit
                && m.data.as_str().map_or(false, contains_heartbeat_limit)
            {
                has_heartbeat_limit = true;
            }
        } else if m.severity.eq_ignore_ascii_case("warning") {
            if sorry_count == 0
                && m.data.as_str().map_or(false, |d| {
                    let low = d.to_ascii_lowercase();
                    SORRY_WARN_SNIPPETS.iter().any(|pat| low.contains(pat))
                })
            {
                sorry_count = 1;
            }
        } else if !["info", "information", "trace"]
            .iter()
            .any(|s| m.severity.eq_ignore_ascii_case(s))
        {
            has_error = true;
        }
    }

    let patched = msg_str_opt.filter(|_| p.messages.is_empty()).and_then(|msg_text| {
        let mut val: serde_json::Value = serde_json::from_slice(raw_json).ok()?;
        let obj = val.as_object_mut()?;
        if obj.contains_key("messages") {
            return None;
        }
        obj.insert(
            "messages".to_string(),
            serde_json::json!([{ "severity": "error", "data": msg_text }]),
        );
        serde_json::to_vec(&val).ok()
    });

    Ok((
        PayloadSummary {
            has_error,
            sorry_count,
            has_env,
            has_heartbeat_limit,
        },
        msg_str_opt.is_none() && has_env,
        patched,
    ))
}

pub fn summarize_lean_payload(raw_json: &[u8]) -> PayloadSummary {
    validate_and_inspect_lean_payload(raw_json)
        .map(|(sum, _, _)| sum)
        .unwrap_or(PayloadSummary {
            has_error: true,
            sorry_count: 0,
            has_env: false,
            has_heartbeat_limit: false,
        })
}

pub fn splice_json_object_field_f64(raw_obj: &[u8], key: &str, val: f64) -> Vec<u8> {
    let trimmed = raw_obj.trim_ascii();
    let safe_val = if val.is_finite() {
        (val * 1_000_000.0).round() / 1_000_000.0
    } else {
        0.0
    };
    let mut ryu_buf = ryu::Buffer::new();
    let num = ryu_buf.format_finite(safe_val);
    let is_obj = trimmed.len() >= 2 && trimmed[0] == b'{' && trimmed[trimmed.len() - 1] == b'}';
    let mut out =
        Vec::with_capacity(if is_obj { trimmed.len() } else { 2 } + key.len() + num.len() + 8);
    if is_obj {
        let inner = trimmed[1..trimmed.len() - 1].trim_ascii();
        out.extend_from_slice(&trimmed[..trimmed.len() - 1]);
        out.extend_from_slice(if inner.is_empty() { b"\"" } else { b",\"" });
    } else {
        out.extend_from_slice(b"{\"");
    }
    out.extend_from_slice(key.as_bytes());
    out.extend_from_slice(b"\":");
    out.extend_from_slice(num.as_bytes());
    out.push(b'}');
    out
}

pub type CacheKey = [u8; 16];

pub fn make_cache_key(
    workspace_fp: &str,
    routing_header_tag: &str,
    line_aligned_body: &str,
    infotree: Option<&str>,
    import_policy: &str,
    opts_cmd_key: &str,
    extra_tags: &str,
) -> CacheKey {
    let mut h = Blake2bHasher::new(16);
    let sem_tag = format!("sem={SEMANTICS_VERSION}|pol={import_policy}|opts={opts_cmd_key}{extra_tags}");
    for p in [
        workspace_fp,
        routing_header_tag,
        line_aligned_body,
        infotree.unwrap_or(""),
        "0",
        &sem_tag,
    ] {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p.as_bytes());
    }
    let mut key = [0u8; 16];
    key.copy_from_slice(&h.finalize()[..16]);
    key
}

pub fn make_tenant_scope(auth_header: &str, tenant_tag: &str) -> String {
    let (a, t) = (auth_header.trim(), tenant_tag.trim());
    if a.is_empty() && t.is_empty() {
        return "local".to_string();
    }
    hex_encode(&blake2b_bytes(format!("{a}|{t}").as_bytes(), 8))
}

pub fn normalize_group_id(raw: &str) -> String {
    let g = raw.trim();
    if g.chars().count() <= 96 {
        return g.to_string();
    }
    let prefix: String = g.chars().take(64).collect();
    format!("{prefix}#{}", hex_encode(&blake2b_bytes(g.as_bytes(), 12)))
}

#[derive(Debug, Clone)]
pub struct CachedValue {
    pub raw_response: Arc<Vec<u8>>,
    pub summary: PayloadSummary,
    pub exec_s: f64,
    pub heartbeats: Option<u64>,
    pub positions_shifted: bool,
}

#[derive(Debug, Clone, Default)]
pub struct FlightOutcome {
    pub raw_response: Option<Arc<Vec<u8>>>,
    pub error: Option<String>,
    pub outcome_kind: OutcomeKind,
    pub retryable: bool,
    pub summary: PayloadSummary,
    pub elapsed_s: f64,
    pub exec_s: f64,
    pub heartbeats: Option<u64>,
    pub cacheable: bool,
    pub positions_shifted: bool,
    pub diagnostics: Option<serde_json::Value>,
    pub cancelled: bool,
    pub cancelled_by: Option<String>,
    pub failure_goals_truncated: bool,
}

impl FlightOutcome {
    pub fn err(msg: impl Into<String>, kind: OutcomeKind, elapsed_s: f64) -> Self {
        Self {
            error: Some(msg.into()),
            outcome_kind: kind,
            retryable: kind.is_retryable(),
            elapsed_s,
            cancelled: kind == OutcomeKind::Cancelled,
            ..Default::default()
        }
    }
}

struct LruNode {
    key: CacheKey,
    val: CachedValue,
    bytes: usize,
    prev: Option<usize>,
    next: Option<usize>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PutOutcome {
    SkippedOversized,
    Stored { evicted: usize },
}

#[derive(Default)]
struct LruInner {
    map: HashMap<CacheKey, usize>,
    nodes: Vec<Option<LruNode>>,
    free_slots: Vec<usize>,
    head: Option<usize>,
    tail: Option<usize>,
    cur_bytes: usize,
    cur_entries: usize,
    max_entries: usize,
    max_bytes: usize,
    max_entry_bytes: usize,
}

impl LruInner {
    fn new(max_entries: usize, max_bytes: usize, max_entry_bytes: usize) -> Self {
        Self {
            max_entries: max_entries.max(1),
            max_bytes: max_bytes.max(1024),
            max_entry_bytes,
            ..Default::default()
        }
    }

    fn detach(&mut self, idx: usize) {
        let Some(n) = self.nodes[idx].as_mut() else { return };
        let (prev, next) = (n.prev.take(), n.next.take());
        if let Some(p) = prev {
            if let Some(pn) = self.nodes[p].as_mut() {
                pn.next = next;
            }
        } else {
            self.head = next;
        }
        if let Some(nx) = next {
            if let Some(nn) = self.nodes[nx].as_mut() {
                nn.prev = prev;
            }
        } else {
            self.tail = prev;
        }
    }

    fn push_back(&mut self, idx: usize) {
        let old_tail = self.tail.replace(idx);
        if let Some(t) = old_tail {
            if let Some(tn) = self.nodes[t].as_mut() {
                tn.next = Some(idx);
            }
        } else {
            self.head = Some(idx);
        }
        if let Some(n) = self.nodes[idx].as_mut() {
            n.prev = old_tail;
            n.next = None;
        }
    }

    fn get(&mut self, key: &CacheKey) -> Option<CachedValue> {
        let idx = *self.map.get(key)?;
        self.detach(idx);
        self.push_back(idx);
        self.nodes[idx].as_ref().map(|n| n.val.clone())
    }

    fn put(&mut self, key: CacheKey, val: CachedValue) -> PutOutcome {
        let bsz = val.raw_response.len() + 80;
        if bsz > self.max_entry_bytes {
            return PutOutcome::SkippedOversized;
        }
        if let Some(&idx) = self.map.get(&key) {
            self.detach(idx);
            if let Some(n) = self.nodes[idx].as_mut() {
                self.cur_bytes = self.cur_bytes.saturating_sub(n.bytes) + bsz;
                n.val = val;
                n.bytes = bsz;
            }
            self.push_back(idx);
        } else {
            let node = LruNode { key, val, bytes: bsz, prev: None, next: None };
            let idx = if let Some(slot) = self.free_slots.pop() {
                self.nodes[slot] = Some(node);
                slot
            } else {
                self.nodes.push(Some(node));
                self.nodes.len() - 1
            };
            self.map.insert(key, idx);
            self.push_back(idx);
            self.cur_entries += 1;
            self.cur_bytes += bsz;
        }

        let mut evicted = 0usize;
        while self.cur_entries > self.max_entries || self.cur_bytes > self.max_bytes {
            let Some(old_head) = self.head else { break };
            self.detach(old_head);
            if let Some(node) = self.nodes[old_head].take() {
                self.map.remove(&node.key);
                self.cur_entries = self.cur_entries.saturating_sub(1);
                self.cur_bytes = self.cur_bytes.saturating_sub(node.bytes);
                self.free_slots.push(old_head);
                evicted += 1;
            }
        }
        PutOutcome::Stored { evicted }
    }
}

#[derive(Debug, Clone)]
pub enum FlightPhase {
    Spawning,
    Queued,
    Running { started: Instant },
    Done(Arc<FlightOutcome>),
    Failed(Arc<FlightOutcome>),
    Abandoned,
}

struct FlightState {
    phase: FlightPhase,
    waiters: usize,
    abort_handle: Option<tokio::task::AbortHandle>,
}

pub struct InflightFlight {
    state: Mutex<FlightState>,
    gen_tx: watch::Sender<u64>,
    gen_rx: watch::Receiver<u64>,
}

impl InflightFlight {
    fn new() -> Self {
        let (gen_tx, gen_rx) = watch::channel(0u64);
        Self {
            state: Mutex::new(FlightState {
                phase: FlightPhase::Spawning,
                waiters: 1,
                abort_handle: None,
            }),
            gen_tx,
            gen_rx,
        }
    }

    pub fn phase(&self) -> FlightPhase {
        self.state.lock().phase.clone()
    }

    pub fn subscribe(&self) -> watch::Receiver<u64> {
        self.gen_rx.clone()
    }

    pub fn set_abort_handle(&self, handle: tokio::task::AbortHandle) {
        let mut st = self.state.lock();
        if matches!(st.phase, FlightPhase::Abandoned) {
            drop(st);
            handle.abort();
            return;
        }
        st.abort_handle = Some(handle);
        if matches!(st.phase, FlightPhase::Spawning) {
            st.phase = FlightPhase::Queued;
            let _ = self.gen_tx.send_modify(|g| *g = g.wrapping_add(1));
        }
    }

    pub fn mark_exec_started(&self) {
        let mut st = self.state.lock();
        if matches!(st.phase, FlightPhase::Spawning | FlightPhase::Queued) {
            st.phase = FlightPhase::Running { started: Instant::now() };
            let _ = self.gen_tx.send_modify(|g| *g = g.wrapping_add(1));
        }
    }

    fn try_add_waiter(&self) -> bool {
        let mut st = self.state.lock();
        if st.waiters > 0
            && !matches!(
                st.phase,
                FlightPhase::Done(_) | FlightPhase::Failed(_) | FlightPhase::Abandoned
            )
        {
            st.waiters += 1;
            true
        } else {
            false
        }
    }

    fn release_waiter(&self) -> bool {
        let mut st = self.state.lock();
        st.waiters = st.waiters.saturating_sub(1);
        if st.waiters == 0 {
            let abort_h = if !matches!(st.phase, FlightPhase::Done(_) | FlightPhase::Failed(_)) {
                st.phase = FlightPhase::Abandoned;
                let _ = self.gen_tx.send_modify(|g| *g = g.wrapping_add(1));
                st.abort_handle.take()
            } else {
                None
            };
            drop(st);
            if let Some(h) = abort_h {
                h.abort();
            }
            true
        } else {
            false
        }
    }
}

pub struct LeaderFlightGuard {
    key: CacheKey,
    flight: Arc<InflightFlight>,
    inflight_map: Arc<DashMap<CacheKey, Arc<InflightFlight>>>,
    completed: bool,
}

impl Drop for LeaderFlightGuard {
    fn drop(&mut self) {
        if self.completed {
            return;
        }
        self.inflight_map
            .remove_if(&self.key, |_, v| Arc::ptr_eq(v, &self.flight));
        let mut st = self.flight.state.lock();
        if !matches!(
            st.phase,
            FlightPhase::Done(_) | FlightPhase::Failed(_) | FlightPhase::Abandoned
        ) {
            st.phase = FlightPhase::Failed(Arc::new(FlightOutcome::err(
                "Singleflight leader terminated",
                OutcomeKind::WorkerCrash,
                0.0,
            )));
            let _ = self.flight.gen_tx.send_modify(|g| *g = g.wrapping_add(1));
        }
    }
}

pub struct WaiterGuard {
    key: CacheKey,
    flight: Arc<InflightFlight>,
    inflight_map: Arc<DashMap<CacheKey, Arc<InflightFlight>>>,
    released: bool,
}

impl WaiterGuard {
    pub fn flight(&self) -> &Arc<InflightFlight> {
        &self.flight
    }
}

impl Drop for WaiterGuard {
    fn drop(&mut self) {
        if std::mem::replace(&mut self.released, true) {
            return;
        }
        let flight = &self.flight;
        let mut seen = false;
        let _ = self.inflight_map.remove_if(&self.key, |_, v| {
            if !Arc::ptr_eq(v, flight) {
                return false;
            }
            seen = true;
            v.release_waiter()
        });
        if !seen {
            let _ = flight.release_waiter();
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct CacheStats {
    pub entries: usize,
    pub max_entries: usize,
    pub bytes: usize,
    pub max_bytes: usize,
    pub inflight: usize,
    pub hits: u64,
    pub misses: u64,
    pub coalesced: u64,
    pub singleflight_coalesced: u64,
    pub bypasses: u64,
    pub bypassed: u64,
    pub stores: u64,
    pub oversized_skips: u64,
    pub evictions: u64,
    pub cache_enabled: bool,
    pub singleflight_enabled: bool,
}

#[derive(Default)]
struct CacheCounters {
    hits: AtomicU64,
    misses: AtomicU64,
    coalesced: AtomicU64,
    bypasses: AtomicU64,
    stores: AtomicU64,
    oversized_skips: AtomicU64,
    evictions: AtomicU64,
}

pub struct VerificationCacheSingleflight {
    lru: Mutex<LruInner>,
    inflight: Arc<DashMap<CacheKey, Arc<InflightFlight>>>,
    c: CacheCounters,
    cache_enabled: bool,
    singleflight_enabled: bool,
}

pub enum CacheLookup {
    Hit(CachedValue),
    Coalesced(WaiterGuard),
    Leader(Arc<InflightFlight>, LeaderFlightGuard, WaiterGuard),
}

impl VerificationCacheSingleflight {
    pub fn new(
        max_entries: usize,
        max_bytes: usize,
        cache_enabled: bool,
        singleflight_enabled: bool,
    ) -> Self {
        Self {
            lru: Mutex::new(LruInner::new(max_entries, max_bytes, 2 * 1024 * 1024)),
            inflight: Arc::new(DashMap::new()),
            c: CacheCounters::default(),
            cache_enabled,
            singleflight_enabled,
        }
    }

    pub fn cache_enabled(&self) -> bool {
        self.cache_enabled
    }
    pub fn singleflight_enabled(&self) -> bool {
        self.singleflight_enabled
    }

    pub fn get_l1(&self, key: &CacheKey) -> Option<CachedValue> {
        if !self.cache_enabled {
            return None;
        }
        let hit = self.lru.lock().get(key);
        if hit.is_some() {
            self.c.hits.fetch_add(1, Ordering::Relaxed);
        }
        hit
    }

    pub fn note_miss(&self) {
        self.c.misses.fetch_add(1, Ordering::Relaxed);
    }

    pub fn store_l1(&self, key: CacheKey, outcome: &FlightOutcome) {
        if !self.cache_enabled
            || !outcome.cacheable
            || outcome.cancelled
            || outcome.error.is_some()
            || outcome.failure_goals_truncated
        {
            return;
        }
        let Some(raw) = &outcome.raw_response else {
            return;
        };
        if validate_and_inspect_lean_payload(raw).map_or(false, |(_, ok, _)| ok) {
            let exec_s = if outcome.exec_s > 0.0 && outcome.exec_s.is_finite() {
                outcome.exec_s
            } else if outcome.elapsed_s.is_finite() && outcome.elapsed_s >= 0.0 {
                outcome.elapsed_s
            } else {
                0.0
            };
            match self.lru.lock().put(
                key,
                CachedValue {
                    raw_response: Arc::clone(raw),
                    summary: outcome.summary,
                    exec_s,
                    heartbeats: outcome.heartbeats,
                    positions_shifted: outcome.positions_shifted,
                },
            ) {
                PutOutcome::Stored { evicted } => {
                    self.c.stores.fetch_add(1, Ordering::Relaxed);
                    if evicted > 0 {
                        self.c.evictions.fetch_add(evicted as u64, Ordering::Relaxed);
                    }
                }
                PutOutcome::SkippedOversized => {
                    self.c.oversized_skips.fetch_add(1, Ordering::Relaxed);
                }
            }
        }
    }

    fn make_waiter(&self, key: CacheKey, flight: Arc<InflightFlight>) -> WaiterGuard {
        WaiterGuard {
            key,
            flight,
            inflight_map: Arc::clone(&self.inflight),
            released: false,
        }
    }

    fn register_leader(
        &self,
        key: CacheKey,
        put: impl FnOnce(Arc<InflightFlight>),
    ) -> CacheLookup {
        if let Some(hit) = self.get_l1(&key) {
            return CacheLookup::Hit(hit);
        }
        let flight = Arc::new(InflightFlight::new());
        put(Arc::clone(&flight));
        self.c.misses.fetch_add(1, Ordering::Relaxed);
        let leader = LeaderFlightGuard {
            key,
            flight: Arc::clone(&flight),
            inflight_map: Arc::clone(&self.inflight),
            completed: false,
        };
        let waiter = self.make_waiter(key, Arc::clone(&flight));
        CacheLookup::Leader(flight, leader, waiter)
    }

    pub fn lookup_or_register(&self, key: CacheKey) -> CacheLookup {
        if let Some(hit) = self.get_l1(&key) {
            return CacheLookup::Hit(hit);
        }
        match self.inflight.entry(key) {
            Entry::Occupied(mut occ) => {
                let existing = Arc::clone(occ.get());
                if existing.try_add_waiter() {
                    self.c.coalesced.fetch_add(1, Ordering::Relaxed);
                    return CacheLookup::Coalesced(self.make_waiter(key, existing));
                }
                self.register_leader(key, |f| {
                    occ.insert(f);
                })
            }
            Entry::Vacant(vac) => self.register_leader(key, |f| {
                vac.insert(f);
            }),
        }
    }

    pub fn finish_flight(
        &self,
        key: CacheKey,
        mut leader_guard: LeaderFlightGuard,
        outcome: Arc<FlightOutcome>,
    ) {
        leader_guard.completed = true;
        let not_abandoned = {
            let st = leader_guard.flight.state.lock();
            !matches!(
                st.phase,
                FlightPhase::Abandoned | FlightPhase::Done(_) | FlightPhase::Failed(_)
            )
        };
        if !not_abandoned {
            return;
        }
        // Ownership fence: verify this flight still owns the inflight map entry BEFORE publishing to L1.
        let owned = self
            .inflight
            .remove_if(&key, |_, v| Arc::ptr_eq(v, &leader_guard.flight))
            .is_some();
        if owned {
            self.store_l1(key, &outcome);
        }
        let mut st = leader_guard.flight.state.lock();
        if !matches!(st.phase, FlightPhase::Abandoned) {
            let ok = outcome.error.is_none() && !outcome.cancelled && outcome.cacheable;
            st.phase = if ok {
                FlightPhase::Done(outcome)
            } else {
                FlightPhase::Failed(outcome)
            };
            let _ = leader_guard
                .flight
                .gen_tx
                .send_modify(|g| *g = g.wrapping_add(1));
        }
    }

    pub fn note_bypass(&self) {
        self.c.bypasses.fetch_add(1, Ordering::Relaxed);
    }

    pub fn stats(&self) -> CacheStats {
        let inflight = self.inflight.len();
        let g = self.lru.lock();
        let (coalesced, bypassed) = (
            self.c.coalesced.load(Ordering::Relaxed),
            self.c.bypasses.load(Ordering::Relaxed),
        );
        CacheStats {
            entries: g.cur_entries,
            max_entries: g.max_entries,
            bytes: g.cur_bytes,
            max_bytes: g.max_bytes,
            inflight,
            hits: self.c.hits.load(Ordering::Relaxed),
            misses: self.c.misses.load(Ordering::Relaxed),
            coalesced,
            singleflight_coalesced: coalesced,
            bypasses: bypassed,
            bypassed,
            stores: self.c.stores.load(Ordering::Relaxed),
            oversized_skips: self.c.oversized_skips.load(Ordering::Relaxed),
            evictions: self.c.evictions.load(Ordering::Relaxed),
            cache_enabled: self.cache_enabled,
            singleflight_enabled: self.singleflight_enabled,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct RequestTrace {
    pub ts: f64,
    pub snippet_id: String,
    pub route: String,
    pub cache_status: String,
    pub outcome_kind: OutcomeKind,
    pub duration_ms: f64,
    pub has_error: bool,
    pub sorries: usize,
    pub cancelled: bool,
    pub error: Option<String>,
}

#[derive(Debug, Clone, Copy, Serialize)]
pub struct TraceStats {
    pub dropped_traces_total: u64,
    pub write_errors_total: u64,
}

pub struct RequestTraceRing {
    ring: Mutex<VecDeque<RequestTrace>>,
    cap: usize,
    jsonl_tx: Mutex<Option<mpsc::Sender<String>>>,
    writer_thread: Mutex<Option<JoinHandle<()>>>,
    dropped_traces_total: Arc<AtomicU64>,
    write_errors_total: Arc<AtomicU64>,
}

impl RequestTraceRing {
    pub fn new(cap: usize, telemetry_jsonl_path: &str, max_file_bytes: u64) -> Self {
        let dropped = Arc::new(AtomicU64::new(0));
        let write_errs = Arc::new(AtomicU64::new(0));
        let path = telemetry_jsonl_path.trim();
        let (tx_opt, thread_opt) = if !path.is_empty() {
            let path = path.to_string();
            let err_ctr = Arc::clone(&write_errs);
            let (tx, mut rx) = mpsc::channel::<String>(4096);
            let handle = std::thread::spawn(move || {
                let open_log = |p: &str| OpenOptions::new().create(true).append(true).open(p);
                let mut file = match open_log(&path) {
                    Ok(f) => f,
                    Err(e) => {
                        warn!(path = %path, error = %e, "Failed to open telemetry JSONL log file");
                        err_ctr.fetch_add(1, Ordering::Relaxed);
                        return;
                    }
                };
                let mut cur_bytes = file.metadata().map_or(0, |m| m.len());
                while let Some(line) = rx.blocking_recv() {
                    if max_file_bytes > 0 && cur_bytes >= max_file_bytes {
                        let _ = file.flush();
                        let rotated = format!("{path}.1");
                        if let Err(e) = fs::rename(&path, &rotated) {
                            warn!(path = %path, error = %e, "Failed to rotate telemetry JSONL file");
                            err_ctr.fetch_add(1, Ordering::Relaxed);
                        } else {
                            match open_log(&path) {
                                Ok(new_f) => {
                                    file = new_f;
                                    cur_bytes = 0;
                                }
                                Err(e) => {
                                    warn!(path = %path, error = %e, "Failed to reopen rotated telemetry JSONL file");
                                    err_ctr.fetch_add(1, Ordering::Relaxed);
                                    return;
                                }
                            }
                        }
                    }
                    let line_bytes = line.len() as u64 + 1;
                    if let Err(e) = writeln!(file, "{line}") {
                        warn!(path = %path, error = %e, "Telemetry JSONL write error");
                        err_ctr.fetch_add(1, Ordering::Relaxed);
                    } else {
                        cur_bytes = cur_bytes.saturating_add(line_bytes);
                    }
                }
                if let Err(e) = file.flush() {
                    warn!(path = %path, error = %e, "Telemetry JSONL flush error on shutdown");
                    err_ctr.fetch_add(1, Ordering::Relaxed);
                }
            });
            (Some(tx), Some(handle))
        } else {
            (None, None)
        };
        Self {
            ring: Mutex::new(VecDeque::with_capacity(cap.min(16_384))),
            cap: cap.max(64),
            jsonl_tx: Mutex::new(tx_opt),
            writer_thread: Mutex::new(thread_opt),
            dropped_traces_total: dropped,
            write_errors_total: write_errs,
        }
    }

    pub fn record(&self, mut trace: RequestTrace) {
        if trace.ts <= 0.0 {
            trace.ts = now_unix_s();
        }
        let tx_opt = self.jsonl_tx.lock().clone();
        if let Some(tx) = tx_opt {
            if let Ok(line) = serde_json::to_string(&trace) {
                if tx.try_send(line).is_err() {
                    self.dropped_traces_total.fetch_add(1, Ordering::Relaxed);
                }
            }
        }
        let mut g = self.ring.lock();
        if g.len() >= self.cap {
            g.pop_front();
        }
        g.push_back(trace);
    }

    pub fn flush_and_shutdown(&self) {
        self.jsonl_tx.lock().take();
        if let Some(handle) = self.writer_thread.lock().take() {
            let _ = handle.join();
        }
    }

    pub fn stats(&self) -> TraceStats {
        TraceStats {
            dropped_traces_total: self.dropped_traces_total.load(Ordering::Relaxed),
            write_errors_total: self.write_errors_total.load(Ordering::Relaxed),
        }
    }

    pub fn recent(&self, limit: usize, slow_ms: Option<f64>, errors_only: bool) -> Vec<RequestTrace> {
        let g = self.ring.lock();
        g.iter()
            .rev()
            .filter(|r| !errors_only || r.has_error || r.error.is_some())
            .filter(|r| slow_ms.map_or(true, |min| r.duration_ms >= min))
            .take(limit.clamp(1, self.cap).min(g.len()))
            .cloned()
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_splice_json_object_field_f64() {
        let parsed: serde_json::Value = serde_json::from_slice(&splice_json_object_field_f64(
            br#"{"env":0,"messages":[]}"#,
            "time",
            0.0123456,
        ))
        .unwrap();
        assert_eq!(parsed["env"], 0);
        assert!((parsed["time"].as_f64().unwrap() - 0.012346).abs() < 1e-9);
        let parsed_e: serde_json::Value =
            serde_json::from_slice(&splice_json_object_field_f64(b" { } ", "time", 0.0)).unwrap();
        assert_eq!(parsed_e["time"].as_f64().unwrap(), 0.0);
    }

    #[test]
    fn test_cache_key_determinism_and_comment_safe_nondet() {
        assert!(is_effectful_or_tainted_command("def f := IO.monoMsNow"));
        assert!(is_effectful_or_tainted_command("import Std\n#eval Std.Time.Timestamp.now"));
        assert!(is_effectful_or_tainted_command("example : True := by\n  run_tac pure ()\n  trivial"));
        assert!(is_effectful_or_tainted_command("run_meta pure ()"));
        assert!(is_effectful_or_tainted_command("def t := Task.spawn fun () => ()"));
        assert!(!is_effectful_or_tainted_command("theorem t : 1 = 1 := rfl"));
        assert!(!is_effectful_or_tainted_command("-- #eval IO.sleep unsafe\ntheorem t : 1 = 1 := rfl"));
        assert!(!is_effectful_or_tainted_command("/- Task.spawn run_tac -/\ntheorem t : 1 = 1 := rfl"));

        let k1 = make_cache_key("ws1", "cached_header:import Mathlib", "\ntheorem t : True := trivial", None, "exact", "", "");
        let k2 = make_cache_key("ws1", "cached_header:import Mathlib", "\ntheorem t : True := trivial", None, "exact", "", "");
        let k3 = make_cache_key("ws1", "cached_header:import Mathlib", "\ntheorem t : True := trivial", Some("full"), "exact", "", "");
        assert_eq!(k1, k2);
        assert_ne!(k1, k3);
    }

    #[test]
    fn test_lru_eviction_and_exec_s_budget_metadata() {
        let mut lru = LruInner::new(2, 1024, 512);
        let v = |b: &[u8], exec_s: f64| CachedValue {
            raw_response: Arc::new(b.to_vec()),
            summary: PayloadSummary::default(),
            exec_s,
            heartbeats: Some(1234),
            positions_shifted: false,
        };
        let (k1, k2, k3, k4) = ([1u8; 16], [2u8; 16], [3u8; 16], [4u8; 16]);
        assert_eq!(lru.put(k1, v(b"{\"env\":0}", 12.5)), PutOutcome::Stored { evicted: 0 });
        assert_eq!(lru.put(k2, v(b"{\"env\":1}", 1.0)), PutOutcome::Stored { evicted: 0 });
        let hit1 = lru.get(&k1).unwrap();
        assert!((hit1.exec_s - 12.5).abs() < 1e-9);
        assert_eq!(hit1.heartbeats, Some(1234));
        assert_eq!(lru.put(k3, v(b"{\"env\":2}", 2.0)), PutOutcome::Stored { evicted: 1 });
        assert!(lru.get(&k2).is_none() && lru.get(&k1).is_some() && lru.get(&k3).is_some());
        let big = vec![b'x'; 600];
        assert_eq!(lru.put(k4, v(&big, 0.1)), PutOutcome::SkippedOversized);

        let cache = VerificationCacheSingleflight::new(16, 4096, true, true);
        let huge_payload = format!(
            "{{\"env\":0,\"messages\":[{{\"severity\":\"info\",\"data\":\"{}\"}}]}}",
            "a".repeat(3 * 1024 * 1024)
        );
        let out = FlightOutcome {
            raw_response: Some(Arc::new(huge_payload.into_bytes())),
            summary: PayloadSummary { has_error: false, sorry_count: 0, has_env: true, has_heartbeat_limit: false },
            cacheable: true,
            ..Default::default()
        };
        cache.store_l1(k4, &out);
        let st = cache.stats();
        assert_eq!((st.entries, st.stores, st.oversized_skips), (0, 0, 1));
    }

    #[test]
    fn test_singleflight_ownership_fence_blocks_abandoned_l1_publish() {
        let cache = VerificationCacheSingleflight::new(16, 65_536, true, true);
        let key = [7u8; 16];
        let (_f1, leader1, waiter1) = match cache.lookup_or_register(key) {
            CacheLookup::Leader(f, l, w) => (f, l, w),
            _ => panic!("expected leader"),
        };
        // All waiters drop -> flight becomes Abandoned and is evicted from inflight map.
        drop(waiter1);
        let out = Arc::new(FlightOutcome {
            raw_response: Some(Arc::new(br#"{"env":0,"messages":[]}"#.to_vec())),
            summary: PayloadSummary { has_error: false, sorry_count: 0, has_env: true, has_heartbeat_limit: false },
            exec_s: 0.2,
            cacheable: true,
            ..Default::default()
        });
        cache.finish_flight(key, leader1, out);
        assert!(cache.get_l1(&key).is_none());
    }

    #[test]
    fn test_trace_ring_jsonl_flush_and_rotation() {
        let dir = std::env::temp_dir().join(format!(
            "max_lean_trace_test_{}_{}",
            std::process::id(),
            crate::env_probe::random_hex(4)
        ));
        fs::create_dir_all(&dir).unwrap();
        let log_path = dir.join("traces.jsonl");
        let ring = RequestTraceRing::new(64, log_path.to_str().unwrap(), 120);
        for i in 0..4 {
            ring.record(RequestTrace {
                ts: 1.0 + i as f64,
                snippet_id: format!("s{i}"),
                route: "/api/check".to_string(),
                cache_status: "MISS".to_string(),
                outcome_kind: OutcomeKind::Valid,
                duration_ms: 5.0,
                has_error: false,
                sorries: 0,
                cancelled: false,
                error: None,
            });
        }
        ring.flush_and_shutdown();
        let st = ring.stats();
        assert_eq!((st.dropped_traces_total, st.write_errors_total), (0, 0));
        assert!(log_path.is_file());
        assert!(dir.join("traces.jsonl.1").is_file());

        // Bad path increments write_errors_total instead of failing silently.
        let bad_ring = RequestTraceRing::new(64, dir.to_str().unwrap(), 1024);
        bad_ring.flush_and_shutdown();
        assert!(bad_ring.stats().write_errors_total >= 1);
        let _ = fs::remove_dir_all(&dir);
    }
}
