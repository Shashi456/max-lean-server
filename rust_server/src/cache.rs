use std::collections::{HashMap, VecDeque};
use std::fs::OpenOptions;
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;

use dashmap::DashMap;
use parking_lot::Mutex;
use serde::{Deserialize, Serialize};
use tokio::sync::{mpsc, watch};

use crate::env_probe::{blake2b_bytes, now_unix_s, Blake2bHasher};

pub const SEMANTICS_VERSION: u32 = 3;

const NON_DET_IO_TOKENS: &[&str] = &[
    "IO.FS.",
    "IO.Process.",
    "IO.monoMsNow",
    "IO.monoNanosNow",
    "IO.rand",
    "IO.getEnv",
    "IO.getRandomBytes",
    "IO.asTask",
    "open IO",
    "«IO»",
    "«IO.",
    "run_cmd",
    "run_elab",
    "run_meta",
    "run_tac",
    "by_elab",
    "initialize",
    "builtin_initialize",
    "inheritedTraceOptions",
    "getFileMap",
    "fileMap",
    "include_str",
    "System.FilePath",
    "lintersRef",
    "persistentEnvExtensionsRef",
    "declare_aesop_rule_sets",
    "simproc_decl",
    "dsimproc_decl",
];

const SORRY_WARN_SNIPPETS: &[&str] = &[
    "declaration uses 'sorry'",
    "uses 'sorry'",
    "declaration uses `sorry`",
    "using '#exit' to interrupt lean",
    "using 'exit' to interrupt lean",
];

pub fn is_deterministic_for_cache(code: &str) -> bool {
    !NON_DET_IO_TOKENS.iter().any(|tok| code.contains(tok))
}

#[derive(Debug, Clone, Copy, Default)]
pub struct PayloadSummary {
    pub has_error: bool,
    pub sorry_count: usize,
    pub has_env: bool,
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

pub fn validate_and_inspect_lean_payload(
    raw_json: &[u8],
) -> Result<(PayloadSummary, bool, Option<Vec<u8>>), String> {
    let p = serde_json::from_slice::<PayloadLite>(raw_json)
        .map_err(|e| format!("Malformed JSON from REPL: {e}"))?;
    if p.cancelled || p.dirty {
        return Err("REPL returned cancelled or dirty frame".to_string());
    }
    let has_env = p.env.as_ref().and_then(|v| v.as_u64()).is_some();
    let msg_str_opt = match p.message.as_ref() {
        None => None,
        Some(v) => match v.as_str() {
            Some(s) if !s.trim().is_empty() => Some(s.to_string()),
            _ => {
                return Err("Malformed REPL response: invalid message field".to_string());
            }
        },
    };
    if !has_env && msg_str_opt.is_none() {
        return Err("Malformed REPL response: missing env".to_string());
    }

    let mut has_error = !has_env || msg_str_opt.is_some();
    let mut sorry_count = p.sorries.len();
    for m in &p.messages {
        if m.severity.eq_ignore_ascii_case("error") {
            has_error = true;
        } else if m.severity.eq_ignore_ascii_case("warning") {
            if let Some(data) = m.data.as_str() {
                let low = data.to_ascii_lowercase();
                if SORRY_WARN_SNIPPETS.iter().any(|pat| low.contains(pat)) && sorry_count == 0 {
                    sorry_count = 1;
                }
            }
        } else if !m.severity.eq_ignore_ascii_case("info")
            && !m.severity.eq_ignore_ascii_case("information")
            && !m.severity.eq_ignore_ascii_case("trace")
        {
            has_error = true;
        }
    }

    let mut patched: Option<Vec<u8>> = None;
    if let Some(ref msg_text) = msg_str_opt {
        if p.messages.is_empty() {
            if let Ok(mut full_val) = serde_json::from_slice::<serde_json::Value>(raw_json) {
                if let Some(obj) = full_val.as_object_mut() {
                    if !obj.contains_key("messages") {
                        obj.insert(
                            "messages".to_string(),
                            serde_json::json!([{ "severity": "error", "data": msg_text }]),
                        );
                        if let Ok(encoded) = serde_json::to_vec(&full_val) {
                            patched = Some(encoded);
                        }
                    }
                }
            }
        }
    }

    let cacheable = msg_str_opt.is_none() && has_env;
    Ok((
        PayloadSummary {
            has_error,
            sorry_count,
            has_env,
        },
        cacheable,
        patched,
    ))
}

pub fn inspect_lean_payload(raw_json: &[u8]) -> (PayloadSummary, bool) {
    match validate_and_inspect_lean_payload(raw_json) {
        Ok((sum, cacheable, _)) => (sum, cacheable),
        Err(_) => (
            PayloadSummary {
                has_error: true,
                sorry_count: 0,
                has_env: false,
            },
            false,
        ),
    }
}

pub fn summarize_lean_payload(raw_json: &[u8]) -> PayloadSummary {
    inspect_lean_payload(raw_json).0
}

pub fn is_cacheable_payload(raw_json: &[u8]) -> bool {
    inspect_lean_payload(raw_json).1
}

pub fn splice_json_object_field_f64(raw_obj: &[u8], key: &str, val: f64) -> Vec<u8> {
    let trimmed = trim_ascii_ws(raw_obj);
    let safe_val = if val.is_finite() {
        (val * 1_000_000.0).round() / 1_000_000.0
    } else {
        0.0
    };
    let mut ryu_buf = ryu::Buffer::new();
    let num_str = ryu_buf.format_finite(safe_val);

    if trimmed.len() >= 2 && trimmed[0] == b'{' && trimmed[trimmed.len() - 1] == b'}' {
        let inner = trim_ascii_ws(&trimmed[1..trimmed.len() - 1]);
        let mut out = Vec::with_capacity(trimmed.len() + key.len() + num_str.len() + 8);
        out.extend_from_slice(&trimmed[..trimmed.len() - 1]);
        if !inner.is_empty() {
            out.push(b',');
        }
        out.push(b'"');
        out.extend_from_slice(key.as_bytes());
        out.extend_from_slice(b"\":");
        out.extend_from_slice(num_str.as_bytes());
        out.push(b'}');
        return out;
    }
    let mut out = Vec::with_capacity(key.len() + num_str.len() + 8);
    out.extend_from_slice(b"{\"");
    out.extend_from_slice(key.as_bytes());
    out.extend_from_slice(b"\":");
    out.extend_from_slice(num_str.as_bytes());
    out.push(b'}');
    out
}

fn trim_ascii_ws(mut s: &[u8]) -> &[u8] {
    while let Some(&first) = s.first() {
        if first.is_ascii_whitespace() {
            s = &s[1..];
        } else {
            break;
        }
    }
    while let Some(&last) = s.last() {
        if last.is_ascii_whitespace() {
            s = &s[..s.len() - 1];
        } else {
            break;
        }
    }
    s
}

pub type CacheKey = [u8; 16];

pub fn make_cache_key(
    workspace_fp: &str,
    routing_header_tag: &str,
    line_aligned_body: &str,
    infotree: Option<&str>,
    import_policy: &str,
    opts_cmd_key: &str,
    fg_tag: &str,
) -> CacheKey {
    let mut h = Blake2bHasher::new(16);
    let sem_tag = format!(
        "sem={SEMANTICS_VERSION}|pol={import_policy}|opts={opts_cmd_key}{fg_tag}"
    );
    let parts: [&str; 6] = [
        workspace_fp,
        routing_header_tag,
        line_aligned_body,
        infotree.unwrap_or(""),
        "0",
        &sem_tag,
    ];
    for p in parts {
        let b = p.as_bytes();
        h.update(&(b.len() as u64).to_le_bytes());
        h.update(b);
    }
    let digest = h.finalize();
    let mut key = [0u8; 16];
    key.copy_from_slice(&digest[..16]);
    key
}

pub fn make_tenant_scope(auth_header: &str, tenant_tag: &str) -> String {
    let a = auth_header.trim();
    let t = tenant_tag.trim();
    if a.is_empty() && t.is_empty() {
        return "local".to_string();
    }
    let combined = format!("{a}|{t}");
    let d = blake2b_bytes(combined.as_bytes(), 8);
    crate::env_probe::hex_encode(&d)
}

pub fn normalize_group_id(raw: &str) -> String {
    let g = raw.trim();
    if g.chars().count() <= 96 {
        return g.to_string();
    }
    let prefix: String = g.chars().take(64).collect();
    let d = blake2b_bytes(g.as_bytes(), 12);
    format!("{prefix}#{}", crate::env_probe::hex_encode(&d))
}

#[derive(Debug, Clone)]
pub struct CachedValue {
    pub raw_response: Arc<Vec<u8>>,
    pub summary: PayloadSummary,
    pub positions_shifted: bool,
}

#[derive(Debug, Clone)]
pub struct FlightOutcome {
    pub raw_response: Option<Arc<Vec<u8>>>,
    pub error: Option<String>,
    pub summary: PayloadSummary,
    pub elapsed_s: f64,
    pub cacheable: bool,
    pub header_promoted: bool,
    pub positions_shifted: bool,
    pub diagnostics: Option<serde_json::Value>,
    pub cancelled: bool,
    pub cancelled_by: Option<String>,
}

struct LruNode {
    key: CacheKey,
    val: CachedValue,
    bytes: usize,
    prev: Option<usize>,
    next: Option<usize>,
}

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
            map: HashMap::new(),
            nodes: Vec::new(),
            free_slots: Vec::new(),
            head: None,
            tail: None,
            cur_bytes: 0,
            cur_entries: 0,
            max_entries: max_entries.max(1),
            max_bytes: max_bytes.max(1024),
            max_entry_bytes,
        }
    }

    fn detach(&mut self, idx: usize) {
        let (prev, next) = {
            let Some(n) = self.nodes[idx].as_ref() else {
                return;
            };
            (n.prev, n.next)
        };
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
        if let Some(n) = self.nodes[idx].as_mut() {
            n.prev = None;
            n.next = None;
        }
    }

    fn push_back(&mut self, idx: usize) {
        let old_tail = self.tail;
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
        self.tail = Some(idx);
    }

    fn get(&mut self, key: &CacheKey) -> Option<CachedValue> {
        let idx = *self.map.get(key)?;
        self.detach(idx);
        self.push_back(idx);
        self.nodes[idx].as_ref().map(|n| n.val.clone())
    }

    fn put(&mut self, key: CacheKey, val: CachedValue) -> usize {
        let bsz = val.raw_response.len() + 64;
        if bsz > self.max_entry_bytes {
            return 0;
        }
        if let Some(&idx) = self.map.get(&key) {
            self.detach(idx);
            if let Some(n) = self.nodes[idx].as_mut() {
                self.cur_bytes = self.cur_bytes.saturating_sub(n.bytes);
                n.val = val;
                n.bytes = bsz;
                self.cur_bytes += bsz;
            }
            self.push_back(idx);
        } else {
            let idx = if let Some(slot) = self.free_slots.pop() {
                self.nodes[slot] = Some(LruNode {
                    key,
                    val,
                    bytes: bsz,
                    prev: None,
                    next: None,
                });
                slot
            } else {
                let slot = self.nodes.len();
                self.nodes.push(Some(LruNode {
                    key,
                    val,
                    bytes: bsz,
                    prev: None,
                    next: None,
                }));
                slot
            };
            self.map.insert(key, idx);
            self.push_back(idx);
            self.cur_entries += 1;
            self.cur_bytes += bsz;
        }

        let mut evicted = 0usize;
        while self.cur_entries > self.max_entries || self.cur_bytes > self.max_bytes {
            let Some(old_head) = self.head else {
                break;
            };
            self.detach(old_head);
            if let Some(node) = self.nodes[old_head].take() {
                self.map.remove(&node.key);
                self.cur_entries = self.cur_entries.saturating_sub(1);
                self.cur_bytes = self.cur_bytes.saturating_sub(node.bytes);
                self.free_slots.push(old_head);
                evicted += 1;
            }
        }
        evicted
    }
}

pub struct InflightFlight {
    pub rx: watch::Receiver<Option<Arc<FlightOutcome>>>,
    waiters: AtomicUsize,
    task_handle: Mutex<Option<tokio::task::AbortHandle>>,
}

impl InflightFlight {
    fn new() -> (Self, watch::Sender<Option<Arc<FlightOutcome>>>) {
        let (tx, rx) = watch::channel(None);
        (
            Self {
                rx,
                waiters: AtomicUsize::new(1),
                task_handle: Mutex::new(None),
            },
            tx,
        )
    }

    pub fn set_abort_handle(&self, handle: tokio::task::AbortHandle) {
        *self.task_handle.lock() = Some(handle);
    }

    pub fn try_add_waiter(&self) -> bool {
        self.waiters
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |w| {
                (w > 0).then_some(w + 1)
            })
            .is_ok()
    }

    pub fn release_waiter(&self) -> bool {
        let prev = self.waiters.fetch_sub(1, Ordering::AcqRel);
        if prev <= 1 {
            if let Some(h) = self.task_handle.lock().take() {
                h.abort();
            }
            return true;
        }
        false
    }
}

pub struct LeaderFlightGuard {
    key: CacheKey,
    flight: Arc<InflightFlight>,
    inflight_map: Arc<DashMap<CacheKey, Arc<InflightFlight>>>,
    tx: Option<watch::Sender<Option<Arc<FlightOutcome>>>>,
}

impl LeaderFlightGuard {
    pub fn complete(mut self, outcome: Arc<FlightOutcome>) {
        self.inflight_map
            .remove_if(&self.key, |_, v| Arc::ptr_eq(v, &self.flight));
        if let Some(tx) = self.tx.take() {
            let _ = tx.send(Some(outcome));
        }
    }
}

impl Drop for LeaderFlightGuard {
    fn drop(&mut self) {
        if self.tx.is_some() {
            self.inflight_map
                .remove_if(&self.key, |_, v| Arc::ptr_eq(v, &self.flight));
            self.tx.take();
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
    pub fn rx(&self) -> watch::Receiver<Option<Arc<FlightOutcome>>> {
        self.flight.rx.clone()
    }
}

impl Drop for WaiterGuard {
    fn drop(&mut self) {
        if std::mem::replace(&mut self.released, true) {
            return;
        }
        let flight = &self.flight;
        let (mut seen, mut last) = (false, false);
        let _ = self.inflight_map.remove_if(&self.key, |_, v| {
            if !Arc::ptr_eq(v, flight) {
                return false;
            }
            seen = true;
            last = v.waiters.fetch_sub(1, Ordering::AcqRel) == 1;
            last
        });
        if !seen {
            last = flight.waiters.fetch_sub(1, Ordering::AcqRel) == 1;
        }
        if last {
            if let Some(h) = flight.task_handle.lock().take() {
                h.abort();
            }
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
    pub evictions: u64,
    pub cache_enabled: u8,
    pub singleflight_enabled: u8,
}

pub struct VerificationCacheSingleflight {
    lru: Mutex<LruInner>,
    inflight: Arc<DashMap<CacheKey, Arc<InflightFlight>>>,
    pub hits: AtomicU64,
    pub misses: AtomicU64,
    pub coalesced: AtomicU64,
    pub bypasses: AtomicU64,
    pub stores: AtomicU64,
    pub evictions: AtomicU64,
}

pub enum CacheLookup {
    Hit(CachedValue),
    Coalesced(WaiterGuard),
    Leader(Arc<InflightFlight>, LeaderFlightGuard, WaiterGuard),
}

impl VerificationCacheSingleflight {
    pub fn new(max_entries: usize, max_bytes: usize) -> Self {
        Self {
            lru: Mutex::new(LruInner::new(max_entries, max_bytes, 2 * 1024 * 1024)),
            inflight: Arc::new(DashMap::new()),
            hits: AtomicU64::new(0),
            misses: AtomicU64::new(0),
            coalesced: AtomicU64::new(0),
            bypasses: AtomicU64::new(0),
            stores: AtomicU64::new(0),
            evictions: AtomicU64::new(0),
        }
    }

    pub fn lookup_or_register(&self, key: CacheKey) -> CacheLookup {
        if let Some(hit) = self.lru.lock().get(&key) {
            self.hits.fetch_add(1, Ordering::Relaxed);
            return CacheLookup::Hit(hit);
        }

        use dashmap::mapref::entry::Entry;
        match self.inflight.entry(key) {
            Entry::Occupied(mut occ) => {
                let existing = Arc::clone(occ.get());
                if existing.try_add_waiter() {
                    self.coalesced.fetch_add(1, Ordering::Relaxed);
                    let guard = WaiterGuard {
                        key,
                        flight: existing,
                        inflight_map: Arc::clone(&self.inflight),
                        released: false,
                    };
                    return CacheLookup::Coalesced(guard);
                }
                if let Some(hit) = self.lru.lock().get(&key) {
                    self.hits.fetch_add(1, Ordering::Relaxed);
                    return CacheLookup::Hit(hit);
                }
                let (flight_raw, tx) = InflightFlight::new();
                let flight = Arc::new(flight_raw);
                occ.insert(Arc::clone(&flight));
                self.misses.fetch_add(1, Ordering::Relaxed);
                let leader_guard = LeaderFlightGuard {
                    key,
                    flight: Arc::clone(&flight),
                    inflight_map: Arc::clone(&self.inflight),
                    tx: Some(tx),
                };
                let waiter_guard = WaiterGuard {
                    key,
                    flight: Arc::clone(&flight),
                    inflight_map: Arc::clone(&self.inflight),
                    released: false,
                };
                CacheLookup::Leader(flight, leader_guard, waiter_guard)
            }
            Entry::Vacant(vac) => {
                if let Some(hit) = self.lru.lock().get(&key) {
                    self.hits.fetch_add(1, Ordering::Relaxed);
                    return CacheLookup::Hit(hit);
                }
                let (flight_raw, tx) = InflightFlight::new();
                let flight = Arc::new(flight_raw);
                vac.insert(Arc::clone(&flight));
                self.misses.fetch_add(1, Ordering::Relaxed);
                let leader_guard = LeaderFlightGuard {
                    key,
                    flight: Arc::clone(&flight),
                    inflight_map: Arc::clone(&self.inflight),
                    tx: Some(tx),
                };
                let waiter_guard = WaiterGuard {
                    key,
                    flight: Arc::clone(&flight),
                    inflight_map: Arc::clone(&self.inflight),
                    released: false,
                };
                CacheLookup::Leader(flight, leader_guard, waiter_guard)
            }
        }
    }

    pub fn finish_flight(
        &self,
        key: CacheKey,
        leader_guard: LeaderFlightGuard,
        outcome: Arc<FlightOutcome>,
    ) {
        if outcome.cacheable && !outcome.cancelled && outcome.error.is_none() {
            if let Some(raw) = &outcome.raw_response {
                if is_cacheable_payload(raw) {
                    let evicted = self.lru.lock().put(
                        key,
                        CachedValue {
                            raw_response: Arc::clone(raw),
                            summary: outcome.summary,
                            positions_shifted: outcome.positions_shifted,
                        },
                    );
                    self.stores.fetch_add(1, Ordering::Relaxed);
                    if evicted > 0 {
                        self.evictions.fetch_add(evicted as u64, Ordering::Relaxed);
                    }
                }
            }
        }
        leader_guard.complete(outcome);
    }

    pub fn note_bypass(&self) {
        self.bypasses.fetch_add(1, Ordering::Relaxed);
    }

    pub fn stats(&self) -> CacheStats {
        let inflight = self.inflight.len();
        let g = self.lru.lock();
        let coalesced = self.coalesced.load(Ordering::Relaxed);
        let bypassed = self.bypasses.load(Ordering::Relaxed);
        CacheStats {
            entries: g.cur_entries,
            max_entries: g.max_entries,
            bytes: g.cur_bytes,
            max_bytes: g.max_bytes,
            inflight,
            hits: self.hits.load(Ordering::Relaxed),
            misses: self.misses.load(Ordering::Relaxed),
            coalesced,
            singleflight_coalesced: coalesced,
            bypasses: bypassed,
            bypassed,
            stores: self.stores.load(Ordering::Relaxed),
            evictions: self.evictions.load(Ordering::Relaxed),
            cache_enabled: 1,
            singleflight_enabled: 1,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct RequestTrace {
    pub ts: f64,
    pub snippet_id: String,
    pub route: String,
    pub cache_status: String,
    pub duration_ms: f64,
    pub has_error: bool,
    pub sorries: usize,
    pub cancelled: bool,
    pub error: Option<String>,
}

pub struct RequestTraceRing {
    ring: Mutex<VecDeque<RequestTrace>>,
    cap: usize,
    jsonl_tx: Option<mpsc::Sender<String>>,
}

impl RequestTraceRing {
    pub fn new(cap: usize, telemetry_jsonl_path: &str) -> Self {
        let jsonl_tx = if !telemetry_jsonl_path.trim().is_empty() {
            let path = telemetry_jsonl_path.trim().to_string();
            let (tx, mut rx) = mpsc::channel::<String>(4096);
            std::thread::spawn(move || {
                let Ok(mut file) = OpenOptions::new().create(true).append(true).open(&path) else {
                    return;
                };
                while let Some(line) = rx.blocking_recv() {
                    let _ = writeln!(file, "{line}");
                }
            });
            Some(tx)
        } else {
            None
        };
        Self {
            ring: Mutex::new(VecDeque::with_capacity(cap.min(16384))),
            cap: cap.max(64),
            jsonl_tx,
        }
    }

    pub fn record(&self, mut trace: RequestTrace) {
        if trace.ts <= 0.0 {
            trace.ts = now_unix_s();
        }
        if let Some(tx) = &self.jsonl_tx {
            if let Ok(line) = serde_json::to_string(&trace) {
                let _ = tx.try_send(line);
            }
        }
        let mut g = self.ring.lock();
        if g.len() >= self.cap {
            g.pop_front();
        }
        g.push_back(trace);
    }

    pub fn recent(
        &self,
        limit: usize,
        slow_ms: Option<f64>,
        errors_only: bool,
    ) -> Vec<RequestTrace> {
        let g = self.ring.lock();
        let take = limit.clamp(1, self.cap).min(g.len());
        let mut out = Vec::with_capacity(take);
        for rec in g.iter().rev() {
            if errors_only && !rec.has_error && rec.error.is_none() {
                continue;
            }
            if let Some(min_ms) = slow_ms {
                if rec.duration_ms < min_ms {
                    continue;
                }
            }
            out.push(rec.clone());
            if out.len() >= take {
                break;
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_splice_json_object_field_f64() {
        let s = splice_json_object_field_f64(br#"{"env":0,"messages":[]}"#, "time", 0.0123456);
        let parsed: serde_json::Value = serde_json::from_slice(&s).unwrap();
        assert_eq!(parsed["env"], 0);
        assert!((parsed["time"].as_f64().unwrap() - 0.012346).abs() < 1e-9);

        let empty = splice_json_object_field_f64(b" { } ", "time", 0.0);
        let parsed_e: serde_json::Value = serde_json::from_slice(&empty).unwrap();
        assert_eq!(parsed_e["time"].as_f64().unwrap(), 0.0);
    }

    #[test]
    fn test_cache_key_determinism_and_nondet() {
        assert!(!is_deterministic_for_cache("def f := IO.monoMsNow"));
        assert!(is_deterministic_for_cache("theorem t : 1 = 1 := rfl"));
        let k1 = make_cache_key("ws1", "cached_header:import Mathlib", "\ntheorem t : True := trivial", None, "exact", "", "");
        let k2 = make_cache_key("ws1", "cached_header:import Mathlib", "\ntheorem t : True := trivial", None, "exact", "", "");
        let k3 = make_cache_key("ws1", "cached_header:import Mathlib", "\ntheorem t : True := trivial", Some("full"), "exact", "", "");
        assert_eq!(k1, k2);
        assert_ne!(k1, k3);
    }

    #[test]
    fn test_lru_eviction() {
        let mut lru = LruInner::new(2, 1024, 512);
        let v = |b: &[u8]| CachedValue {
            raw_response: Arc::new(b.to_vec()),
            summary: PayloadSummary::default(),
            positions_shifted: false,
        };
        let k1 = [1u8; 16];
        let k2 = [2u8; 16];
        let k3 = [3u8; 16];
        lru.put(k1, v(b"{\"env\":0}"));
        lru.put(k2, v(b"{\"env\":1}"));
        assert!(lru.get(&k1).is_some());
        assert_eq!(lru.put(k3, v(b"{\"env\":2}")), 1);
        assert!(lru.get(&k2).is_none());
        assert!(lru.get(&k1).is_some());
        assert!(lru.get(&k3).is_some());
    }
}
