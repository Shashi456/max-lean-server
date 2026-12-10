use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use serde::Serialize;

use crate::cache::SEMANTICS_VERSION;
use crate::lexer::{parse_lakefile_lean_options, OptionValue};

const DEFAULT_HUGETEXT_DIR: &str = "/opt/leanhuge";

const ALLOWED_BASE_ENV_KEYS: &[&str] = &[
    "PATH",
    "HOME",
    "USER",
    "LANG",
    "LC_ALL",
    "TMPDIR",
    "ELAN_HOME",
    "LEAN_PATH",
    "LEAN_SRC_PATH",
    "LEAN_SYSROOT",
    "LEAN_GITHASH",
    "LD_LIBRARY_PATH",
    "DYLD_LIBRARY_PATH",
    "LEAN_NUM_THREADS",
    "LEAN_IMPORT_WORKERS",
    "LEAN_REPL_PREFIX_CACHE_DOCS",
    "LEAN_REPL_PREFIX_CACHE_RSS_MB",
];

const DEFAULT_MIMALLOC_ENV: &[(&str, &str)] = &[
    ("MIMALLOC_ALLOW_THP", "1"),
    ("MIMALLOC_ALLOW_LARGE_OS_PAGES", "1"),
    ("MIMALLOC_EAGER_COMMIT", "1"),
    ("MIMALLOC_ARENA_EAGER_COMMIT", "1"),
    ("MIMALLOC_PURGE_DELAY", "-1"),
    ("MIMALLOC_PURGE_DECOMMITS", "0"),
];

const BLAKE2B_IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

const BLAKE2B_SIGMA: [[usize; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];

#[inline]
fn blake2b_g(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
    v[d] = (v[d] ^ v[a]).rotate_right(32);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(24);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(63);
}

fn blake2b_compress(h: &mut [u64; 8], block: &[u8; 128], t0: u64, t1: u64, last: bool) {
    let mut m = [0u64; 16];
    for i in 0..16 {
        let j = i * 8;
        m[i] = u64::from_le_bytes([
            block[j],
            block[j + 1],
            block[j + 2],
            block[j + 3],
            block[j + 4],
            block[j + 5],
            block[j + 6],
            block[j + 7],
        ]);
    }
    let mut v = [0u64; 16];
    v[..8].copy_from_slice(h);
    v[8..16].copy_from_slice(&BLAKE2B_IV);
    v[12] ^= t0;
    v[13] ^= t1;
    if last {
        v[14] = !v[14];
    }
    for r in 0..12 {
        let s = &BLAKE2B_SIGMA[r % 10];
        blake2b_g(&mut v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
        blake2b_g(&mut v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
        blake2b_g(&mut v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
        blake2b_g(&mut v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
        blake2b_g(&mut v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
        blake2b_g(&mut v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
        blake2b_g(&mut v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
        blake2b_g(&mut v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
    }
    for i in 0..8 {
        h[i] ^= v[i] ^ v[i + 8];
    }
}

pub struct Blake2bHasher {
    h: [u64; 8],
    buf: [u8; 128],
    buf_len: usize,
    t0: u64,
    t1: u64,
    out_len: usize,
}

impl Blake2bHasher {
    pub fn new(out_len: usize) -> Self {
        let out_len = out_len.clamp(1, 64);
        let mut h = BLAKE2B_IV;
        h[0] ^= 0x0101_0000 ^ (out_len as u64);
        Self {
            h,
            buf: [0u8; 128],
            buf_len: 0,
            t0: 0,
            t1: 0,
            out_len,
        }
    }

    pub fn update(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            if self.buf_len == 128 {
                let (new_t0, overflow) = self.t0.overflowing_add(128);
                self.t0 = new_t0;
                if overflow {
                    self.t1 = self.t1.wrapping_add(1);
                }
                blake2b_compress(&mut self.h, &self.buf, self.t0, self.t1, false);
                self.buf_len = 0;
            }
            let take = (128 - self.buf_len).min(input.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&input[..take]);
            self.buf_len += take;
            input = &input[take..];
        }
    }

    pub fn finalize(mut self) -> Vec<u8> {
        let (new_t0, overflow) = self.t0.overflowing_add(self.buf_len as u64);
        self.t0 = new_t0;
        if overflow {
            self.t1 = self.t1.wrapping_add(1);
        }
        for b in &mut self.buf[self.buf_len..] {
            *b = 0;
        }
        blake2b_compress(&mut self.h, &self.buf, self.t0, self.t1, true);
        let mut out = vec![0u8; self.out_len];
        for (i, chunk) in out.chunks_mut(8).enumerate() {
            let bytes = self.h[i].to_le_bytes();
            chunk.copy_from_slice(&bytes[..chunk.len()]);
        }
        out
    }
}

pub fn blake2b_bytes(data: &[u8], out_len: usize) -> Vec<u8> {
    let mut h = Blake2bHasher::new(out_len);
    h.update(data);
    h.finalize()
}

pub fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

pub fn blake2b_hex(data: &[u8], out_len: usize) -> String {
    hex_encode(&blake2b_bytes(data, out_len))
}

fn file_blake2b_hex(path: &Path, out_len: usize) -> Option<String> {
    let mut f = File::open(path).ok()?;
    let mut h = Blake2bHasher::new(out_len);
    let mut buf = vec![0u8; 1024 * 1024];
    loop {
        let n = f.read(&mut buf).ok()?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Some(hex_encode(&h.finalize()))
}

#[derive(Debug, Clone)]
pub struct Settings {
    pub host: String,
    pub port: u16,
    pub api_key: Option<String>,
    pub lean_version: String,
    pub repl_path: PathBuf,
    pub project_dir: PathBuf,
    pub environment: String,
    pub log_level: String,
    pub max_repls: usize,
    pub max_repl_uses: i64,
    pub max_repl_mem_mb: usize,
    pub init_repls: HashMap<String, usize>,
    pub max_wait_s: f64,
    pub prewarm_concurrency: usize,
    pub wave1_ready: usize,
    pub disable_prewarm: bool,
    pub profile: String,
    pub allow_smt: bool,
    pub cpu_list: String,
    pub orchestrator_cpus: String,
    pub tier1_min: usize,
    pub tier1_max: usize,
    pub standby_count: i64,
    pub idle_ttl_s: f64,
    pub anon_rss_max_mb: usize,
    pub max_queued_snippets: usize,
    pub max_queued_bytes: usize,
    pub cache_max_entries: usize,
    pub cache_max_bytes: usize,
    pub native_tactics: bool,
    pub precompiled_so: String,
    pub precompiled_so_dir: String,
    pub hugetext_dir: String,
    pub hugetext_repl: String,
    pub prefix_cache: bool,
    pub prefix_affinity: bool,
    pub coop_cancel: bool,
    pub default_options_raw: String,
    pub cancel_grace_ms: u64,
    pub telemetry_jsonl_path: String,
    pub sandbox_mode: String,
    pub sandbox_extra_ro: String,
    pub fast_lane_reserve: usize,
    pub header_alias_mode: String,
    pub header_alias_enabled: bool,
    pub prefix_batch_k: usize,
    pub allow_legacy_repl: bool,
    pub extra_dotenv: HashMap<String, String>,
}

impl Settings {
    pub fn is_repro_profile(&self) -> bool {
        matches!(
            self.profile.trim().to_ascii_lowercase().as_str(),
            "repro" | "reproducible" | "physical" | "strict"
        )
    }

    pub fn normalized_profile(&self) -> &'static str {
        if self.is_repro_profile() {
            "repro"
        } else {
            "throughput"
        }
    }

    pub fn load() -> Self {
        let mut dotenv: HashMap<String, String> = HashMap::new();
        let mut extra_dotenv: HashMap<String, String> = HashMap::new();
        if let Ok(txt) = fs::read_to_string(".env") {
            for line in txt.lines() {
                let s = line.trim();
                if s.is_empty() || s.starts_with('#') {
                    continue;
                }
                if let Some((k, v)) = s.split_once('=') {
                    let raw_key = k.trim().to_string();
                    let upper_key = raw_key.to_ascii_uppercase();
                    let val = v.trim().trim_matches('"').trim_matches('\'').to_string();
                    dotenv.entry(upper_key.clone()).or_insert_with(|| val.clone());
                    if upper_key.starts_with("MIMALLOC_")
                        || matches!(
                            upper_key.as_str(),
                            "LEAN_WORKER_LD_PRELOAD"
                                | "KIMINA_MIMALLOC_PRELOAD"
                                | "LEAN_NUM_THREADS"
                                | "LEAN_IMPORT_WORKERS"
                        )
                    {
                        extra_dotenv.entry(raw_key).or_insert(val);
                    }
                }
            }
        }
        let get = |suffix: &str| -> Option<String> {
            let full = format!("LEAN_SERVER_{suffix}");
            std::env::var(&full)
                .ok()
                .or_else(|| dotenv.get(&full).cloned())
        };
        let get_any = |suffixes: &[&str]| -> Option<String> {
            for s in suffixes {
                if let Some(v) = get(s) {
                    if !v.trim().is_empty() {
                        return Some(v);
                    }
                }
            }
            None
        };
        let get_str = |suffix: &str, default: &str| -> String {
            get(suffix).unwrap_or_else(|| default.to_string())
        };
        let get_bool = |suffix: &str, default: bool| -> bool {
            match get(suffix) {
                Some(v) => matches!(
                    v.trim().to_ascii_lowercase().as_str(),
                    "1" | "true" | "yes" | "on"
                ),
                None => default,
            }
        };
        let get_usize_any = |suffixes: &[&str], default: usize| -> usize {
            get_any(suffixes)
                .and_then(|v| v.trim().parse::<usize>().ok())
                .unwrap_or(default)
        };
        let get_i64 = |suffix: &str, default: i64| -> i64 {
            get(suffix)
                .and_then(|v| v.trim().parse::<i64>().ok())
                .unwrap_or(default)
        };
        let get_f64 = |suffix: &str, default: f64| -> f64 {
            get(suffix)
                .and_then(|v| v.trim().parse::<f64>().ok())
                .filter(|v| v.is_finite())
                .unwrap_or(default)
        };

        let profile = get_str("PROFILE", "throughput");
        let is_repro = matches!(
            profile.trim().to_ascii_lowercase().as_str(),
            "repro" | "reproducible" | "physical" | "strict"
        );
        let allow_smt = get_bool("ALLOW_SMT", !is_repro);
        let max_repls = get_usize_any(&["MAX_REPLS"], 0);
        let max_repl_mem_mb = parse_mem_mb(&get_str("MAX_REPL_MEM", "8G")).unwrap_or(8192);
        let init_repls: HashMap<String, usize> = get("INIT_REPLS")
            .and_then(|s| serde_json::from_str(&s).ok())
            .unwrap_or_default();
        let api_key = get("API_KEY")
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty());

        let cache_max_bytes = if let Some(mb_s) = get("CACHE_MAX_MB") {
            mb_s.trim()
                .parse::<usize>()
                .ok()
                .map(|mb| mb.saturating_mul(1024 * 1024))
                .unwrap_or(256 * 1024 * 1024)
        } else {
            get_usize_any(&["CACHE_MAX_BYTES"], 256 * 1024 * 1024)
        };

        let hugetext_dir_raw = get("HUGETEXT_DIR").unwrap_or_else(|| DEFAULT_HUGETEXT_DIR.to_string());
        let hugetext_dir = if matches!(
            hugetext_dir_raw.trim().to_ascii_lowercase().as_str(),
            "" | "0" | "off" | "false" | "no" | "none"
        ) {
            String::new()
        } else {
            hugetext_dir_raw.trim().to_string()
        };

        let abs_path = |raw: String| -> PathBuf {
            let p = PathBuf::from(&raw);
            if p.is_absolute() {
                fs::canonicalize(&p).unwrap_or(p)
            } else {
                fs::canonicalize(&p).unwrap_or_else(|_| {
                    std::env::current_dir()
                        .map(|cwd| cwd.join(&p))
                        .unwrap_or(p)
                })
            }
        };

        let hugetext_repl_raw = get_str("HUGETEXT_REPL", "");
        let hugetext_repl = if hugetext_repl_raw.trim().is_empty() {
            String::new()
        } else {
            abs_path(hugetext_repl_raw.trim().to_string())
                .to_string_lossy()
                .to_string()
        };

        Self {
            host: get_str("HOST", "0.0.0.0"),
            port: get_usize_any(&["PORT"], 8000) as u16,
            api_key,
            lean_version: get_str("LEAN_VERSION", "v4.34.0-rc1"),
            repl_path: abs_path(get_str("REPL_PATH", "repl/.lake/build/bin/repl")),
            project_dir: abs_path(get_str("PROJECT_DIR", "mathlib4")),
            environment: get_str("ENVIRONMENT", "prod"),
            log_level: get_str("LOG_LEVEL", "INFO"),
            max_repls,
            max_repl_uses: get_i64("MAX_REPL_USES", -1),
            max_repl_mem_mb,
            init_repls,
            max_wait_s: get_f64("MAX_WAIT", 60.0),
            prewarm_concurrency: get_usize_any(&["PREWARM_CONCURRENCY", "IMPORT_CONCURRENCY"], 0),
            wave1_ready: get_usize_any(&["WAVE1_READY"], 0),
            disable_prewarm: get_bool("DISABLE_PREWARM", false),
            profile,
            allow_smt,
            cpu_list: get_str("CPU_LIST", ""),
            orchestrator_cpus: get_str("ORCHESTRATOR_CPUS", ""),
            tier1_min: get_usize_any(&["TIER1_MIN", "MIN_REPLS"], 0),
            tier1_max: get_usize_any(&["TIER1_MAX"], 0),
            standby_count: get_i64("STANDBY_COUNT", -1),
            idle_ttl_s: get_f64("IDLE_TTL_S", 600.0),
            anon_rss_max_mb: get_usize_any(&["ANON_RSS_MAX_MB"], 2400),
            max_queued_snippets: get_usize_any(&["MAX_QUEUED_SNIPPETS", "MAX_QUEUE_DEPTH"], 4096),
            max_queued_bytes: get_usize_any(
                &["MAX_QUEUED_BYTES", "MAX_QUEUE_BYTES"],
                64 * 1024 * 1024,
            ),
            cache_max_entries: get_usize_any(&["CACHE_MAX_ENTRIES"], 65536),
            cache_max_bytes,
            native_tactics: get_bool("NATIVE_TACTICS", true),
            precompiled_so: get_str("PRECOMPILED_SO", ""),
            precompiled_so_dir: get_str("PRECOMPILED_SO_DIR", "native_tactics"),
            hugetext_dir,
            hugetext_repl,
            prefix_cache: get_bool("PREFIX_CACHE", !is_repro),
            prefix_affinity: get_bool("PREFIX_AFFINITY", false),
            coop_cancel: get_bool("COOP_CANCEL", true),
            default_options_raw: get_str("DEFAULT_OPTIONS", ""),
            cancel_grace_ms: get_usize_any(&["CANCEL_GRACE_MS"], 250) as u64,
            telemetry_jsonl_path: get_any(&["TELEMETRY_JSONL_PATH", "TELEMETRY_LOG"])
                .unwrap_or_default(),
            sandbox_mode: get_str("SANDBOX_MODE", "off"),
            sandbox_extra_ro: get_str("SANDBOX_EXTRA_RO", ""),
            fast_lane_reserve: get_usize_any(&["FAST_LANE_RESERVE"], 0),
            header_alias_mode: {
                let m = get_str("HEADER_ALIAS", "mathlib-first-closure")
                    .trim()
                    .to_ascii_lowercase();
                m
            },
            header_alias_enabled: !matches!(
                get_str("HEADER_ALIAS", "mathlib-first-closure")
                    .trim()
                    .to_ascii_lowercase()
                    .as_str(),
                "0" | "off" | "false" | "exact"
            ),
            prefix_batch_k: get_usize_any(&["PREFIX_BATCH_K"], 4).max(1),
            allow_legacy_repl: get_bool("ALLOW_LEGACY_REPL", false),
            extra_dotenv,
        }
    }

    pub fn resolve_default_options(&self) -> BTreeMap<String, OptionValue> {
        let raw = self.default_options_raw.trim();
        if raw.is_empty() {
            return BTreeMap::new();
        }
        if raw.eq_ignore_ascii_case("from-lakefile") {
            return parse_lakefile_lean_options(&self.project_dir);
        }
        let mut out = BTreeMap::new();
        if let Ok(serde_json::Value::Object(map)) = serde_json::from_str::<serde_json::Value>(raw) {
            for (k, v) in map {
                if let Ok(ov) = OptionValue::from_json(&v) {
                    out.insert(k, ov);
                }
            }
        }
        out
    }
}

pub fn parse_mem_mb(raw: &str) -> Option<usize> {
    let s = raw.trim().to_ascii_uppercase();
    if s.is_empty() {
        return None;
    }
    if let Some(num) = s.strip_suffix('G') {
        num.trim().parse::<usize>().ok().map(|v| v * 1024)
    } else if let Some(num) = s.strip_suffix('M') {
        num.trim().parse::<usize>().ok()
    } else {
        s.parse::<usize>().ok()
    }
}

pub fn parse_cpu_list(spec: &str) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut seen: HashSet<usize> = HashSet::new();
    for raw in spec.split(',') {
        let part = raw.trim();
        if part.is_empty() {
            continue;
        }
        if let Some((a_s, b_s)) = part.split_once('-') {
            if let (Ok(a), Ok(b)) = (a_s.trim().parse::<usize>(), b_s.trim().parse::<usize>()) {
                let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                for c in lo..=hi {
                    if seen.insert(c) {
                        out.push(c);
                    }
                }
            }
        } else if let Ok(c) = part.parse::<usize>() {
            if seen.insert(c) {
                out.push(c);
            }
        }
    }
    out.sort_unstable();
    out
}

#[derive(Debug, Clone)]
pub struct CpuTopology {
    pub allowed_cpus: Vec<usize>,
    pub physical_cpus: Vec<usize>,
    pub smt_cpus: Vec<usize>,
    pub orchestrator_cpus: Vec<usize>,
    pub ccd_groups: Vec<Vec<usize>>,
}

#[cfg(target_os = "linux")]
fn process_allowed_cpus() -> Vec<usize> {
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        if libc::sched_getaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &mut set) == 0 {
            let mut out = Vec::new();
            for cpu in 0..1024usize {
                if libc::CPU_ISSET(cpu, &set) {
                    out.push(cpu);
                }
            }
            if !out.is_empty() {
                return out;
            }
        }
    }
    let cnt = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    (0..cnt).collect()
}

#[cfg(not(target_os = "linux"))]
fn process_allowed_cpus() -> Vec<usize> {
    let cnt = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    (0..cnt).collect()
}

#[cfg(target_os = "linux")]
pub fn set_current_process_affinity(cpus: &[usize]) -> bool {
    if cpus.is_empty() {
        return false;
    }
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_ZERO(&mut set);
        for &c in cpus {
            if c < 1024 {
                libc::CPU_SET(c, &mut set);
            }
        }
        libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &set) == 0
    }
}

#[cfg(not(target_os = "linux"))]
pub fn set_current_process_affinity(_cpus: &[usize]) -> bool {
    false
}

#[cfg(target_os = "linux")]
pub fn set_process_tree_affinity(pid: u32, cpus: &[usize]) {
    if cpus.is_empty() {
        return;
    }
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_ZERO(&mut set);
        for &c in cpus {
            if c < 1024 {
                libc::CPU_SET(c, &mut set);
            }
        }
        let mut tids: Vec<libc::pid_t> = fs::read_dir(format!("/proc/{pid}/task"))
            .map(|rd| {
                rd.flatten()
                    .filter_map(|e| e.file_name().to_str()?.parse::<libc::pid_t>().ok())
                    .collect()
            })
            .unwrap_or_default();
        if tids.is_empty() {
            tids.push(pid as libc::pid_t);
        }
        for tid in tids {
            libc::sched_setaffinity(tid, std::mem::size_of::<libc::cpu_set_t>(), &set);
        }
    }
}

#[cfg(not(target_os = "linux"))]
pub fn set_process_tree_affinity(_pid: u32, _cpus: &[usize]) {}

pub fn discover_cpu_topology(
    explicit_cpu_list: &str,
    explicit_orch_cpus: &str,
    reserve_orchestrator: bool,
) -> CpuTopology {
    let mut allowed = if !explicit_cpu_list.trim().is_empty() {
        parse_cpu_list(explicit_cpu_list)
    } else {
        process_allowed_cpus()
    };
    if allowed.is_empty() {
        allowed = (0..std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4))
            .collect();
    }
    let allowed_set: HashSet<usize> = allowed.iter().copied().collect();

    let mut core_groups: BTreeMap<Vec<usize>, Vec<usize>> = BTreeMap::new();
    let mut sibling_of: HashMap<usize, Vec<usize>> = HashMap::new();

    for &cpu in &allowed {
        let sib_path = format!("/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list");
        let sibs: Vec<usize> = fs::read_to_string(&sib_path)
            .ok()
            .map(|s| {
                parse_cpu_list(&s)
                    .into_iter()
                    .filter(|c| allowed_set.contains(c))
                    .collect::<Vec<_>>()
            })
            .filter(|v| !v.is_empty())
            .unwrap_or_else(|| vec![cpu]);
        sibling_of.insert(cpu, sibs.clone());
        core_groups.entry(sibs.clone()).or_insert(sibs);
    }

    let mut phys_cores: Vec<Vec<usize>> = core_groups.into_values().collect();
    phys_cores.sort_by_key(|g| g[0]);

    let mut orch_cpus = if !explicit_orch_cpus.trim().is_empty() {
        parse_cpu_list(explicit_orch_cpus)
    } else if reserve_orchestrator && phys_cores.len() > 2 {
        let c0 = phys_cores[0][0];
        let mut r = vec![c0];
        if let Some(sibs) = sibling_of.get(&c0) {
            if sibs.len() > 1 {
                r.push(sibs[1]);
            }
        }
        r
    } else {
        Vec::new()
    };
    orch_cpus.retain(|c| allowed_set.contains(c));
    let orch_set: HashSet<usize> = orch_cpus.iter().copied().collect();

    let worker_cores: Vec<Vec<usize>> = phys_cores
        .into_iter()
        .filter(|g| !g.iter().any(|c| orch_set.contains(c)))
        .collect();

    let mut ccd_map: BTreeMap<Vec<usize>, Vec<Vec<usize>>> = BTreeMap::new();
    for core in worker_cores {
        let l3_path = format!(
            "/sys/devices/system/cpu/cpu{}/cache/index3/shared_cpu_list",
            core[0]
        );
        let group = fs::read_to_string(&l3_path)
            .ok()
            .map(|s| parse_cpu_list(&s))
            .filter(|v| !v.is_empty())
            .unwrap_or_else(|| vec![0]);
        ccd_map.entry(group).or_default().push(core);
    }
    let ordered: Vec<Vec<Vec<usize>>> = ccd_map
        .into_values()
        .map(|mut v| {
            v.sort_by_key(|c| c[0]);
            v
        })
        .collect();
    let max_len = ordered.iter().map(Vec::len).max().unwrap_or(0);
    let mut striped_cores: Vec<Vec<usize>> = Vec::new();
    for i in 0..max_len {
        for b in &ordered {
            if let Some(core) = b.get(i) {
                striped_cores.push(core.clone());
            }
        }
    }

    let physical_cpus: Vec<usize> = striped_cores.iter().map(|c| c[0]).collect();
    let smt_cpus: Vec<usize> = striped_cores
        .iter()
        .flat_map(|c| c.iter().skip(1).copied())
        .collect();
    let ccd_groups: Vec<Vec<usize>> = ordered
        .iter()
        .map(|b| b.iter().map(|c| c[0]).collect())
        .collect();

    CpuTopology {
        allowed_cpus: allowed,
        physical_cpus,
        smt_cpus,
        orchestrator_cpus: orch_cpus,
        ccd_groups,
    }
}

pub fn read_lean_toolchain_raw(project_dir: &Path) -> String {
    let p = project_dir.join("lean-toolchain");
    fs::read_to_string(p)
        .map(|s| s.trim().to_string())
        .unwrap_or_default()
}

pub fn read_lean_toolchain(project_dir: &Path) -> String {
    let raw = read_lean_toolchain_raw(project_dir);
    if let Some((_, ver)) = raw.rsplit_once(':') {
        ver.trim().to_string()
    } else {
        raw
    }
}

pub fn read_manifest_mathlib_rev(project_dir: &Path) -> String {
    let p = project_dir.join("lake-manifest.json");
    let Ok(txt) = fs::read_to_string(p) else {
        return String::new();
    };
    let Ok(val) = serde_json::from_str::<serde_json::Value>(&txt) else {
        return String::new();
    };
    if let Some(pkgs) = val.get("packages").and_then(|v| v.as_array()) {
        for pkg in pkgs {
            if pkg.get("name").and_then(|v| v.as_str()) == Some("mathlib") {
                if let Some(rev) = pkg.get("rev").and_then(|v| v.as_str()) {
                    return rev.to_string();
                }
            }
        }
    }
    String::new()
}

pub fn read_git_head_sha(dir: &Path) -> String {
    let search_dir = if dir.is_file() {
        dir.parent().unwrap_or(dir)
    } else {
        dir
    };
    let out = Command::new("git")
        .args(["rev-parse", "--short=12", "HEAD"])
        .current_dir(search_dir)
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .output();
    match out {
        Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout).trim().to_string(),
        _ => String::new(),
    }
}

pub fn compute_workspace_fingerprint(
    project_dir: &Path,
    repl_path: &Path,
    lean_version: &str,
) -> String {
    let mut h = Blake2bHasher::new(12);
    let proj_canon = project_dir
        .canonicalize()
        .unwrap_or_else(|_| project_dir.to_path_buf());
    let proj_name = proj_canon
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let repl_canon = repl_path
        .canonicalize()
        .unwrap_or_else(|_| repl_path.to_path_buf());

    h.update(b"proj=");
    h.update(proj_name.as_bytes());
    h.update(b"\n");
    h.update(b"ver=");
    h.update(lean_version.as_bytes());
    h.update(b"\n");
    h.update(b"repl=");
    h.update(repl_canon.to_string_lossy().as_bytes());
    h.update(b"\n");

    for rel in [
        "lean-toolchain",
        "lake-manifest.json",
        "lakefile.toml",
        "lakefile.lean",
    ] {
        let p = project_dir.join(rel);
        if let Ok(data) = fs::read(&p) {
            h.update(b"f:");
            h.update(rel.as_bytes());
            h.update(b":");
            h.update(data.len().to_string().as_bytes());
            h.update(b"\n");
            h.update(&data);
            h.update(b"\n");
        }
    }
    format!("b2b96:{}", hex_encode(&h.finalize()))
}

pub fn compute_dynlib_fingerprint(dynlib_paths: &[PathBuf]) -> Option<String> {
    let existing: Vec<PathBuf> = dynlib_paths
        .iter()
        .filter(|p| p.is_file())
        .map(|p| p.canonicalize().unwrap_or_else(|_| p.clone()))
        .collect();
    if existing.is_empty() {
        return None;
    }
    let mut h = Blake2bHasher::new(12);
    let mut chunk = vec![0u8; 1024 * 1024];
    for p in existing {
        let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
        h.update(name.as_bytes());
        let mut f = File::open(&p).ok()?;
        loop {
            let n = f.read(&mut chunk).ok()?;
            if n == 0 {
                break;
            }
            h.update(&chunk[..n]);
        }
    }
    Some(hex_encode(&h.finalize()))
}

pub fn resolve_dynlib_paths(
    settings: &Settings,
    expected_githash: Option<&str>,
) -> Vec<PathBuf> {
    if !settings.native_tactics || settings.is_repro_profile() {
        return Vec::new();
    }
    let mathlib_rev = read_manifest_mathlib_rev(&settings.project_dir);
    let mut raw_candidates: Vec<PathBuf> = Vec::new();

    if !settings.precompiled_so.trim().is_empty() {
        for raw in settings.precompiled_so.split(':') {
            let s = raw.trim();
            if s.is_empty() {
                continue;
            }
            let p = PathBuf::from(s);
            if p.is_file() {
                raw_candidates.push(p);
            } else if !p.is_absolute() {
                let alt = settings.project_dir.join(s);
                if alt.is_file() {
                    raw_candidates.push(alt);
                }
            }
        }
    } else {
        let dir_cand = PathBuf::from(&settings.precompiled_so_dir);
        let dir = if dir_cand.is_dir() {
            dir_cand
        } else {
            settings
                .project_dir
                .parent()
                .map(|p| p.join(&settings.precompiled_so_dir))
                .unwrap_or(dir_cand)
        };
        if let Ok(rd) = fs::read_dir(&dir) {
            let mut found: Vec<PathBuf> = rd
                .flatten()
                .map(|e| e.path())
                .filter(|p| {
                    p.is_file()
                        && p.extension().and_then(|e| e.to_str()) == Some("so")
                        && p.file_name()
                            .and_then(|n| n.to_str())
                            .map_or(false, |n| n.starts_with("libmathlib_tactics_"))
                })
                .collect();
            found.sort();
            raw_candidates.extend(found);
        }
    }

    let mut out = Vec::new();
    let mut seen: HashSet<PathBuf> = HashSet::new();
    for so in raw_candidates {
        let canon = so.canonicalize().unwrap_or(so);
        if !seen.insert(canon.clone()) {
            continue;
        }
        let meta_path = PathBuf::from(format!("{}.meta.json", canon.display()));
        if meta_path.is_file() {
            let Ok(txt) = fs::read_to_string(&meta_path) else {
                continue;
            };
            let Ok(val) = serde_json::from_str::<serde_json::Value>(&txt) else {
                continue;
            };
            if let Some(exp_gh) = expected_githash {
                if !exp_gh.is_empty() {
                    if let Some(m_gh) = val.get("lean_githash").and_then(|v| v.as_str()) {
                        if !m_gh.is_empty() && m_gh != exp_gh {
                            continue;
                        }
                    }
                }
            }
            if !mathlib_rev.is_empty() {
                if let Some(m_rev) = val.get("mathlib_rev").and_then(|v| v.as_str()) {
                    if !m_rev.is_empty() && m_rev != mathlib_rev {
                        continue;
                    }
                }
            }
        }
        out.push(canon);
    }
    out
}

fn is_executable_file(p: &Path) -> bool {
    if !p.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::metadata(p)
            .map(|m| m.permissions().mode() & 0o111 != 0)
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        true
    }
}

pub fn resolve_hugetext_path(
    source_path: &Path,
    hugetext_dir: &str,
    explicit_override: &str,
    require_exec: bool,
) -> (PathBuf, bool) {
    let ov = explicit_override.trim();
    if !ov.is_empty() {
        let ov_p = PathBuf::from(ov);
        if ov_p.is_file() && (!require_exec || is_executable_file(&ov_p)) {
            return (ov_p, true);
        }
    }

    let dir_s = hugetext_dir.trim();
    if dir_s.is_empty() {
        return (source_path.to_path_buf(), false);
    }
    let dir = Path::new(dir_s);
    if !dir.is_dir() {
        return (source_path.to_path_buf(), false);
    }
    if source_path.starts_with(dir) && source_path.is_file() {
        return (source_path.to_path_buf(), true);
    }

    let Some(fname) = source_path.file_name() else {
        return (source_path.to_path_buf(), false);
    };
    let dst = dir.join(fname);
    let src_meta = match fs::metadata(source_path) {
        Ok(m) => m,
        Err(_) => return (source_path.to_path_buf(), false),
    };
    let src_b2b = file_blake2b_hex(source_path, 16);

    if dst.is_file() && (!require_exec || is_executable_file(&dst)) {
        let sidecar = PathBuf::from(format!("{}.src_b2b", dst.display()));
        if let (Ok(sc_txt), Some(ref sb)) = (fs::read_to_string(&sidecar), &src_b2b) {
            if sc_txt.trim() == sb.as_str() {
                return (dst, true);
            }
        }
        if let (Ok(dst_meta), Some(ref sb)) = (fs::metadata(&dst), &src_b2b) {
            if dst_meta.len() == src_meta.len() {
                if let Some(db) = file_blake2b_hex(&dst, 16) {
                    if db == *sb {
                        return (dst, true);
                    }
                }
            }
        }
    }

    let tmp_dst = PathBuf::from(format!("{}.{}.tmp", dst.display(), std::process::id()));
    if fs::copy(source_path, &tmp_dst).is_ok() {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = if require_exec { 0o755 } else { 0o644 };
            let _ = fs::set_permissions(&tmp_dst, fs::Permissions::from_mode(mode));
        }
        if fs::rename(&tmp_dst, &dst).is_ok() {
            return (dst, true);
        }
        let _ = fs::remove_file(&tmp_dst);
    }
    (source_path.to_path_buf(), false)
}

fn resolve_lean_sysroot(project_dir: &Path, env: &HashMap<String, String>) -> String {
    if let Some(existing) = env.get("LEAN_SYSROOT") {
        let p = Path::new(existing);
        if p.is_dir() {
            return p
                .canonicalize()
                .unwrap_or_else(|_| p.to_path_buf())
                .to_string_lossy()
                .to_string();
        }
    }
    let out = Command::new("lean")
        .arg("--print-prefix")
        .current_dir(project_dir)
        .envs(env)
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .output();
    if let Ok(o) = out {
        if o.status.success() {
            let s = String::from_utf8_lossy(&o.stdout).trim().to_string();
            let p = Path::new(&s);
            if p.is_dir() {
                return p
                    .canonicalize()
                    .unwrap_or_else(|_| p.to_path_buf())
                    .to_string_lossy()
                    .to_string();
            }
        }
    }
    String::new()
}

pub fn resolve_lake_env_once(
    project_dir: &Path,
    extra_dotenv: &HashMap<String, String>,
) -> HashMap<String, String> {
    let mut raw_env: HashMap<String, String> = std::env::vars().collect();
    let mut lake_bins: Vec<PathBuf> = vec![PathBuf::from("lake")];
    if let Ok(home) = std::env::var("HOME") {
        let elan_lake = PathBuf::from(home).join(".elan/bin/lake");
        if elan_lake.is_file() {
            lake_bins.push(elan_lake);
        }
    }
    'outer: for lake_bin in &lake_bins {
        for cmd_args in [&["env", "env", "-0"][..], &["env", "printenv"][..]] {
            let out = Command::new(lake_bin)
                .args(cmd_args)
                .current_dir(project_dir)
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .output();
            let Ok(o) = out else {
                continue;
            };
            if !o.status.success() || o.stdout.is_empty() {
                continue;
            }
            let mut parsed = HashMap::new();
            if cmd_args.contains(&"-0") {
                for entry in o.stdout.split(|&b| b == 0) {
                    if let Ok(s) = std::str::from_utf8(entry) {
                        if let Some((k, v)) = s.split_once('=') {
                            parsed.insert(k.to_string(), v.to_string());
                        }
                    }
                }
            } else {
                let txt = String::from_utf8_lossy(&o.stdout);
                for line in txt.lines() {
                    if let Some((k, v)) = line.split_once('=') {
                        parsed.insert(k.to_string(), v.to_string());
                    }
                }
            }
            if !parsed.is_empty() {
                raw_env = parsed;
                break 'outer;
            }
        }
    }

    let mut env: HashMap<String, String> = raw_env
        .into_iter()
        .filter(|(k, _)| ALLOWED_BASE_ENV_KEYS.contains(&k.as_str()) || k.starts_with("MIMALLOC_"))
        .collect();

    if let Some(lp) = env.get("LEAN_PATH").cloned() {
        let mut seen = HashSet::new();
        let mut parts = Vec::new();
        for entry in lp.split(':') {
            if entry.is_empty() {
                continue;
            }
            let p = if Path::new(entry).is_absolute() {
                PathBuf::from(entry)
            } else {
                project_dir.join(entry)
            };
            let canon = p.canonicalize().unwrap_or(p).to_string_lossy().to_string();
            if seen.insert(canon.clone()) {
                parts.push(canon);
            }
        }
        env.insert("LEAN_PATH".to_string(), parts.join(":"));
    }

    let sysroot = resolve_lean_sysroot(project_dir, &env);
    if !sysroot.is_empty() {
        env.insert("LEAN_SYSROOT".to_string(), sysroot.clone());
        let tc_bin = Path::new(&sysroot).join("bin");
        if tc_bin.is_dir() {
            let tc_s = tc_bin.to_string_lossy().to_string();
            let old_path = env.get("PATH").cloned().unwrap_or_default();
            let mut parts = vec![tc_s];
            for p in old_path.split(':') {
                if !p.is_empty() && !parts.iter().any(|x| x == p) {
                    parts.push(p.to_string());
                }
            }
            env.insert("PATH".to_string(), parts.join(":"));
        }
    }

    for (k, v) in extra_dotenv {
        if k.starts_with("MIMALLOC_") || k == "LEAN_NUM_THREADS" || k == "LEAN_IMPORT_WORKERS" {
            env.entry(k.clone()).or_insert_with(|| v.clone());
        }
    }

    let preload = std::env::var("LEAN_WORKER_LD_PRELOAD")
        .ok()
        .or_else(|| std::env::var("KIMINA_MIMALLOC_PRELOAD").ok())
        .or_else(|| extra_dotenv.get("LEAN_WORKER_LD_PRELOAD").cloned())
        .or_else(|| extra_dotenv.get("KIMINA_MIMALLOC_PRELOAD").cloned())
        .unwrap_or_default();
    if !preload.trim().is_empty() {
        env.insert("LD_PRELOAD".to_string(), preload.trim().to_string());
    }

    env.entry("LEAN_NUM_THREADS".to_string())
        .or_insert_with(|| "1".to_string());
    env
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct ReplCapabilities {
    pub ndjson: bool,
    pub ephemeral: bool,
    pub leak_env: bool,
    pub rid_echo: bool,
    pub heartbeats: bool,
    pub failure_goals: bool,
    pub failure_goals_native: bool,
    pub cancel_fd: bool,
    pub load_dynlib: bool,
    pub fast_sorry_scan: bool,
    pub prefix_cache: bool,
    pub sync_elab: bool,
    pub deferred_drop: bool,
    pub native_tactics: bool,
    pub native_tactics_sha: String,
    pub hugetext_active: bool,
    pub bwrap_available: bool,
    pub lpt_batch_scheduling: bool,
    pub group_cancel: bool,
    pub per_request_options: bool,
    pub cache_enabled: bool,
    pub singleflight_enabled: bool,
    pub elastic_pool: bool,
    pub import_policy: Vec<&'static str>,
    pub infotree: Vec<&'static str>,
}

impl ReplCapabilities {
    pub fn with_server_defaults(mut self) -> Self {
        self.failure_goals = true;
        self.lpt_batch_scheduling = true;
        self.group_cancel = true;
        self.per_request_options = true;
        self.cache_enabled = true;
        self.singleflight_enabled = true;
        self.elastic_pool = true;
        self.import_policy = vec!["exact", "promote_mathlib"];
        self.infotree = vec!["full", "tactics", "original", "substantive", "failure_goals"];
        self
    }
}

pub fn probe_repl_capabilities(
    repl_path: &Path,
    project_dir: &Path,
    env: &HashMap<String, String>,
    settings: &Settings,
    initial_dynlibs: &[PathBuf],
) -> (ReplCapabilities, Vec<PathBuf>) {
    let mut caps = ReplCapabilities::default().with_server_defaults();
    let repro = settings.is_repro_profile();
    let mut active_dynlibs: Vec<PathBuf> = if repro {
        Vec::new()
    } else {
        initial_dynlibs.to_vec()
    };

    let run_cap_probe = |dynlibs: &[PathBuf]| -> Option<serde_json::Value> {
        let mut cmd = Command::new(repl_path);
        cmd.arg("--capabilities");
        for so in dynlibs {
            cmd.arg("--load-dynlib").arg(so);
        }
        let o = cmd
            .current_dir(project_dir)
            .env_clear()
            .envs(env)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .output()
            .ok()?;
        if !o.status.success() {
            return None;
        }
        serde_json::from_slice::<serde_json::Value>(&o.stdout).ok()
    };

    let mut cap_val = run_cap_probe(&active_dynlibs);
    if cap_val.is_none() && !active_dynlibs.is_empty() {
        active_dynlibs.clear();
        cap_val = run_cap_probe(&[]);
    }

    if let Some(val) = cap_val {
        let flag = |k: &str| val.get(k).and_then(|v| v.as_bool()).unwrap_or(false);
        caps.ndjson = flag("ndjson");
        caps.ephemeral = flag("ephemeral");
        caps.leak_env = flag("leak_env") || flag("leakEnv");
        caps.rid_echo = flag("rid") || flag("rid_echo") || flag("ridEcho");
        caps.heartbeats = flag("heartbeats");
        caps.failure_goals_native =
            flag("failure_goals") || flag("infotree_failure_goals") || flag("failureGoals");
        caps.cancel_fd = flag("cancel_fd") || flag("cancelFd");
        caps.load_dynlib = flag("load_dynlib") || flag("loadDynlib");
        caps.fast_sorry_scan = flag("fast_sorry_scan") || flag("fast_sorry_prefilter");
        caps.prefix_cache = flag("prefix_cache") || flag("prefixCache");
        caps.sync_elab = flag("sync_elab") || flag("syncElab");
        caps.deferred_drop = flag("deferred_drop") || flag("deferredDrop");

        if !repro && caps.load_dynlib && !active_dynlibs.is_empty() {
            let githash = val.get("lean_githash").and_then(|v| v.as_str());
            if let Some(gh) = githash {
                if !gh.is_empty() {
                    active_dynlibs = resolve_dynlib_paths(settings, Some(gh));
                }
            }
            let failed_empty = val
                .get("failed_dynlibs")
                .and_then(|v| v.as_array())
                .map_or(true, Vec::is_empty);
            let loaded_ok = val
                .get("loaded_dynlibs")
                .and_then(|v| v.as_array())
                .map_or(false, |a| !a.is_empty());
            if failed_empty && loaded_ok && !active_dynlibs.is_empty() {
                if let Some(sha) = compute_dynlib_fingerprint(&active_dynlibs) {
                    caps.native_tactics = true;
                    caps.native_tactics_sha = sha;
                }
            } else {
                active_dynlibs.clear();
            }
        } else {
            active_dynlibs.clear();
        }

        caps.bwrap_available = Command::new("bwrap")
            .arg("--version")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .map(|s| s.success())
            .unwrap_or(false);
        return (caps, active_dynlibs);
    }

    let help = Command::new(repl_path)
        .arg("--help")
        .current_dir(project_dir)
        .env_clear()
        .envs(env)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output();
    if let Ok(o) = help {
        let txt = format!(
            "{}\n{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        );
        caps.ndjson = txt.contains("--ndjson");
        caps.leak_env = txt.contains("--leak-env");
        caps.load_dynlib = txt.contains("--load-dynlib");
        caps.prefix_cache = txt.contains("--prefix-cache");
        caps.ephemeral = caps.ndjson;
        caps.rid_echo = caps.ndjson && txt.contains("rid");
    }
    active_dynlibs.clear();
    (caps, active_dynlibs)
}

pub fn build_bwrap_prefix(
    settings: &Settings,
    project_dir: &Path,
    repl_path: &Path,
    dynlib_paths: &[PathBuf],
    env: &HashMap<String, String>,
) -> Vec<String> {
    let mode = settings.sandbox_mode.trim().to_ascii_lowercase();
    if mode.is_empty() || mode == "off" || mode == "none" || mode == "false" {
        return Vec::new();
    }
    if Command::new("bwrap")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .map_or(true, |s| !s.success())
    {
        panic!("LEAN_SERVER_SANDBOX_MODE={mode:?} requested, but `bwrap` binary is unavailable");
    }
    let mut args: Vec<String> = vec![
        "bwrap".to_string(),
        "--die-with-parent".to_string(),
        "--unshare-net".to_string(),
        "--unshare-ipc".to_string(),
        "--unshare-uts".to_string(),
        "--proc".to_string(),
        "/proc".to_string(),
        "--dev".to_string(),
        "/dev".to_string(),
        "--tmpfs".to_string(),
        "/tmp".to_string(),
    ];
    let mut ro_binds: Vec<PathBuf> = vec![
        PathBuf::from("/usr"),
        PathBuf::from("/lib"),
        PathBuf::from("/lib64"),
        PathBuf::from("/bin"),
        PathBuf::from("/etc/alternatives"),
        project_dir.to_path_buf(),
    ];
    if let Some(p) = repl_path.parent() {
        ro_binds.push(p.to_path_buf());
    }
    for so in dynlib_paths {
        if let Some(p) = so.parent() {
            ro_binds.push(p.to_path_buf());
        }
    }
    if let Some(sys) = env.get("LEAN_SYSROOT") {
        ro_binds.push(PathBuf::from(sys));
    }
    if let Ok(home) = std::env::var("HOME") {
        let elan = PathBuf::from(home).join(".elan");
        if elan.is_dir() {
            ro_binds.push(elan);
        }
    }
    for extra in settings.sandbox_extra_ro.split(':') {
        let s = extra.trim();
        if !s.is_empty() {
            ro_binds.push(PathBuf::from(s));
        }
    }
    let mut seen: HashSet<PathBuf> = HashSet::new();
    for p in ro_binds {
        if p.exists() && seen.insert(p.clone()) {
            let s = p.to_string_lossy().to_string();
            args.push("--ro-bind".to_string());
            args.push(s.clone());
            args.push(s);
        }
    }
    args.push("--chdir".to_string());
    args.push(project_dir.to_string_lossy().to_string());
    args.push("--".to_string());
    args
}

#[derive(Debug, Clone)]
pub struct ReplLaunchSpec {
    pub repl_path: PathBuf,
    pub canonical_repl_path: PathBuf,
    pub project_dir: PathBuf,
    pub env: HashMap<String, String>,
    pub dynlib_paths: Vec<PathBuf>,
    pub bwrap_prefix: Vec<String>,
    pub caps: ReplCapabilities,
    pub protocol: &'static str,
    pub worker_cpus: Vec<usize>,
    pub use_taskset: bool,
    pub use_prefix_cache: bool,
}

impl ReplLaunchSpec {
    pub fn build(settings: &Settings, topology: &CpuTopology) -> Self {
        let repro = settings.is_repro_profile();
        let mut env = resolve_lake_env_once(&settings.project_dir, &settings.extra_dotenv);
        if !repro {
            for &(k, v) in DEFAULT_MIMALLOC_ENV {
                let effective = std::env::var(k)
                    .ok()
                    .or_else(|| settings.extra_dotenv.get(k).cloned())
                    .unwrap_or_else(|| v.to_string());
                env.entry(k.to_string()).or_insert(effective);
            }
        }

        let canonical_repl = settings
            .repl_path
            .canonicalize()
            .unwrap_or_else(|_| settings.repl_path.clone());
        let (mut exec_repl, mut repl_huge) = if repro {
            (canonical_repl.clone(), false)
        } else {
            resolve_hugetext_path(
                &canonical_repl,
                &settings.hugetext_dir,
                &settings.hugetext_repl,
                true,
            )
        };

        let cand_dynlibs = resolve_dynlib_paths(settings, None);
        let (mut caps, mut active_dynlibs) =
            probe_repl_capabilities(&exec_repl, &settings.project_dir, &env, settings, &cand_dynlibs);
        if exec_repl != canonical_repl && !caps.ndjson {
            exec_repl = canonical_repl.clone();
            repl_huge = false;
            let (fallback_caps, fallback_libs) = probe_repl_capabilities(
                &exec_repl,
                &settings.project_dir,
                &env,
                settings,
                &cand_dynlibs,
            );
            caps = fallback_caps;
            active_dynlibs = fallback_libs;
        }

        let mut any_lib_huge = false;
        let mut final_dynlibs = Vec::with_capacity(active_dynlibs.len());
        if !repro && caps.native_tactics {
            for so in active_dynlibs {
                let (staged, huge) =
                    resolve_hugetext_path(&so, &settings.hugetext_dir, "", false);
                any_lib_huge |= huge;
                final_dynlibs.push(staged);
            }
        }
        caps.hugetext_active = !repro && (repl_huge || any_lib_huge);

        let bwrap_prefix = build_bwrap_prefix(
            settings,
            &settings.project_dir,
            &exec_repl,
            &final_dynlibs,
            &env,
        );
        let use_taskset = cfg!(target_os = "linux")
            && Command::new("taskset")
                .arg("--version")
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .map(|s| s.success())
                .unwrap_or(false);
        let use_prefix_cache = settings.prefix_cache && caps.prefix_cache && !repro;
        if repro || !use_prefix_cache {
            env.insert("LEAN_REPL_PREFIX_CACHE_DOCS".to_string(), "0".to_string());
        }
        if repro {
            env.insert("LEAN_SERVER_PROFILE".to_string(), "repro".to_string());
        }
        let protocol = if caps.ndjson {
            "ndjson"
        } else {
            "pretty_double_newline"
        };
        let mut worker_cpus = topology.physical_cpus.clone();
        if settings.allow_smt {
            worker_cpus.extend_from_slice(&topology.smt_cpus);
        }

        Self {
            repl_path: exec_repl,
            canonical_repl_path: canonical_repl,
            project_dir: settings.project_dir.clone(),
            env,
            dynlib_paths: final_dynlibs,
            bwrap_prefix,
            caps,
            protocol,
            worker_cpus,
            use_taskset,
            use_prefix_cache,
        }
    }
}

pub fn format_python_sorted_json(v: &serde_json::Value) -> String {
    let mut out = String::new();
    write_python_json(v, &mut out);
    out
}

fn write_python_json(v: &serde_json::Value, out: &mut String) {
    match v {
        serde_json::Value::Null => out.push_str("null"),
        serde_json::Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        serde_json::Value::Number(n) => out.push_str(&n.to_string()),
        serde_json::Value::String(s) => {
            out.push_str(&serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_string()));
        }
        serde_json::Value::Array(arr) => {
            out.push('[');
            for (idx, item) in arr.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                write_python_json(item, out);
            }
            out.push(']');
        }
        serde_json::Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            out.push('{');
            for (idx, k) in keys.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                out.push_str(&serde_json::to_string(k).unwrap_or_else(|_| "\"\"".to_string()));
                out.push_str(": ");
                if let Some(val) = map.get(*k) {
                    write_python_json(val, out);
                }
            }
            out.push('}');
        }
    }
}

#[derive(Debug, Clone)]
pub struct HealthPins {
    pub fingerprint: String,
    pub verifier_version: String,
    pub server_version: String,
    pub lean_version: String,
    pub lean_toolchain: String,
    pub mathlib_rev: String,
    pub project_dir: String,
    pub project_git_sha: String,
    pub repl_bin: String,
    pub repl_version: String,
    pub workspace_fingerprint: String,
    pub profile: String,
    pub protocol: String,
    pub lake_lean_options: serde_json::Value,
    pub pins_obj: serde_json::Value,
}

fn options_to_json(opts: &BTreeMap<String, OptionValue>) -> serde_json::Value {
    let mut map = serde_json::Map::new();
    for (k, v) in opts {
        let jv = match v {
            OptionValue::Bool(b) => serde_json::Value::Bool(*b),
            OptionValue::Int(u) => serde_json::Value::from(*u),
            OptionValue::Str(s) => serde_json::Value::String(s.clone()),
        };
        map.insert(k.clone(), jv);
    }
    serde_json::Value::Object(map)
}

pub fn resolve_static_health_pins(
    settings: &Settings,
    launch_spec: &ReplLaunchSpec,
) -> (HealthPins, BTreeMap<String, OptionValue>, String) {
    let raw_tc = read_lean_toolchain_raw(&settings.project_dir);
    let lean_toolchain = if raw_tc.is_empty() {
        settings.lean_version.clone()
    } else {
        raw_tc
    };
    let lean_version = if let Some((_, ver)) = lean_toolchain.rsplit_once(':') {
        ver.trim().to_string()
    } else {
        lean_toolchain.clone()
    };

    let project_git_sha_raw = read_git_head_sha(&settings.project_dir);
    let project_git_sha = if project_git_sha_raw.is_empty() {
        "unknown".to_string()
    } else {
        project_git_sha_raw
    };
    let manifest_rev = read_manifest_mathlib_rev(&settings.project_dir);
    let mathlib_rev = if !manifest_rev.is_empty() {
        manifest_rev
    } else if settings.project_dir.join("Mathlib.lean").is_file() {
        project_git_sha.clone()
    } else {
        "unknown".to_string()
    };

    let mut repl_git_sha = settings
        .repl_path
        .ancestors()
        .find(|p| p.join(".git").exists())
        .map(read_git_head_sha)
        .unwrap_or_default();
    if repl_git_sha.is_empty() {
        if let Some(sibling_repl) = settings.project_dir.parent().map(|p| p.join("repl")) {
            if sibling_repl.is_dir() {
                repl_git_sha = read_git_head_sha(&sibling_repl);
            }
        }
    }
    if repl_git_sha.is_empty() {
        repl_git_sha = "unknown".to_string();
    }

    let base_ws_fp = compute_workspace_fingerprint(
        &settings.project_dir,
        &launch_spec.canonical_repl_path,
        &lean_version,
    );
    let norm_profile = settings.normalized_profile().to_string();
    let native_tactics_sha = if launch_spec.caps.native_tactics && norm_profile != "repro" {
        launch_spec.caps.native_tactics_sha.clone()
    } else {
        String::new()
    };
    let effective_cache_ws_fp = if !native_tactics_sha.is_empty() {
        format!("{base_ws_fp}|nt={native_tactics_sha}")
    } else {
        base_ws_fp.clone()
    };

    let lake_opts_json = options_to_json(&parse_lakefile_lean_options(&settings.project_dir));
    let default_options = settings.resolve_default_options();
    let default_opts_json = options_to_json(&default_options);

    let caps = &launch_spec.caps;
    let cap_tags: Vec<&str> = [
        ("ndjson", caps.ndjson),
        ("ephemeral", caps.ephemeral),
        ("leak_env", caps.leak_env),
        ("rid_echo", caps.rid_echo),
        ("heartbeats", caps.heartbeats),
        ("failure_goals", caps.failure_goals_native),
        ("cancel_fd", caps.cancel_fd),
        ("native_tactics", caps.native_tactics),
    ]
    .into_iter()
    .filter_map(|(k, on)| on.then_some(k))
    .collect();
    let repl_mode = if cap_tags.is_empty() {
        "stock".to_string()
    } else {
        cap_tags.join("+")
    };
    let repl_version = if repl_git_sha != "unknown" {
        format!("{} ({repl_mode})", &repl_git_sha[..repl_git_sha.len().min(12)])
    } else {
        repl_mode
    };
    let server_version = env!("CARGO_PKG_VERSION").to_string();
    let verifier_version = format!("kimina-rs-{server_version}");
    let proj_name = settings
        .project_dir
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("workspace");
    let proj_kind = if settings.project_dir.join("Mathlib.lean").is_file() {
        "mathlib"
    } else {
        "lake-project"
    };

    let pins_core = serde_json::json!({
        "semantics_version": SEMANTICS_VERSION,
        "server": {
            "name": "leanpool",
            "version": server_version,
            "verifier_version": verifier_version,
            "api": ["kimina-v2", "kimina-v1-verify"],
        },
        "lean": {
            "version": lean_version,
            "toolchain": lean_toolchain,
        },
        "project": {
            "name": proj_name,
            "kind": proj_kind,
            "git_sha": project_git_sha,
            "mathlib_rev": mathlib_rev,
            "workspace_fingerprint": base_ws_fp,
            "lake_lean_options": lake_opts_json,
        },
        "repl": {
            "kind": if cap_tags.is_empty() { "stock-repl" } else { "patched-repl" },
            "git_sha": repl_git_sha,
            "protocol": launch_spec.protocol,
            "native_tactics_sha": native_tactics_sha,
        },
        "defaults": {
            "profile": norm_profile,
            "options": default_opts_json,
            "import_policy": "exact",
            "header_alias": if settings.header_alias_enabled { settings.header_alias_mode.as_str() } else { "exact" },
            "strict_imports": true,
        },
    });

    let canon = format_python_sorted_json(&pins_core);
    let fp = format!("b2b128:{}", blake2b_hex(canon.as_bytes(), 16));

    let mut pins_full = match pins_core {
        serde_json::Value::Object(m) => m,
        _ => serde_json::Map::new(),
    };
    pins_full.insert("fingerprint".to_string(), serde_json::Value::String(fp.clone()));

    let pins = HealthPins {
        fingerprint: fp,
        verifier_version,
        server_version,
        lean_version,
        lean_toolchain,
        mathlib_rev,
        project_dir: settings.project_dir.to_string_lossy().to_string(),
        project_git_sha,
        repl_bin: launch_spec.repl_path.to_string_lossy().to_string(),
        repl_version,
        workspace_fingerprint: base_ws_fp,
        profile: norm_profile,
        protocol: launch_spec.protocol.to_string(),
        lake_lean_options: lake_opts_json,
        pins_obj: serde_json::Value::Object(pins_full),
    };
    (pins, default_options, effective_cache_ws_fp)
}

pub fn random_hex(n_bytes: usize) -> String {
    let mut buf = vec![0u8; n_bytes];
    if getrandom::getrandom(&mut buf).is_err() {
        let nanos = Instant::now().elapsed().as_nanos() as u64;
        for (i, b) in buf.iter_mut().enumerate() {
            *b = ((nanos >> ((i % 8) * 8)) ^ (i as u64 * 0x9e)) as u8;
        }
    }
    hex_encode(&buf)
}

pub fn now_unix_s() -> f64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or(Duration::ZERO)
        .as_secs_f64()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_blake2b_rfc7693_vectors() {
        assert_eq!(blake2b_hex(b"", 16), "cae66941d9efbd404e4d88758ea67670");
        assert_eq!(blake2b_hex(b"abc", 16), "cf4ab791c62b8d2b2109c90275287816");
        assert_eq!(blake2b_hex(b"abc", 12), "48b4f1f9042a2d5033b382b5");
    }

    #[test]
    fn test_python_sorted_json_and_cpu_list() {
        let mut m = serde_json::Map::new();
        m.insert("b".to_string(), serde_json::Value::Null);
        m.insert("a".to_string(), serde_json::Value::String("x".to_string()));
        assert_eq!(
            format_python_sorted_json(&serde_json::Value::Object(m)),
            "{\"a\": \"x\", \"b\": null}"
        );
        assert_eq!(parse_cpu_list("0-2,5,4-5"), vec![0, 1, 2, 4, 5]);
        assert_eq!(parse_mem_mb("8G"), Some(8192));
        assert_eq!(parse_mem_mb("2400M"), Some(2400));
    }
}
