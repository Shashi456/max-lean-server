use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use serde::Serialize;
use tracing::warn;

use crate::cache::SEMANTICS_VERSION;
use crate::lexer::{parse_lakefile_lean_options, validate_and_format_lean_options, OptionValue};

const DEFAULT_HUGETEXT_DIR: &str = "/opt/leanhuge";

const ALLOWED_BASE_ENV_KEYS: &[&str] = &[
    "PATH", "HOME", "USER", "LANG", "LC_ALL", "TMPDIR", "ELAN_HOME", "LEAN_PATH",
    "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_GITHASH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH",
    "LEAN_NUM_THREADS", "LEAN_IMPORT_WORKERS", "LEAN_REPL_PREFIX_CACHE_DOCS",
    "LEAN_REPL_PREFIX_CACHE_RSS_MB",
];

const DEFAULT_MIMALLOC_ENV: &[(&str, &str)] = &[
    ("MIMALLOC_ALLOW_THP", "1"), ("MIMALLOC_ALLOW_LARGE_OS_PAGES", "1"),
    ("MIMALLOC_EAGER_COMMIT", "1"), ("MIMALLOC_ARENA_EAGER_COMMIT", "1"),
    ("MIMALLOC_PURGE_DELAY", "5000"), ("MIMALLOC_PURGE_DECOMMITS", "0"),
];

const BLAKE2B_IV: [u64; 8] = [
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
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
    const MIX: [(usize, usize, usize, usize); 8] = [
        (0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
        (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14),
    ];
    let mut m = [0u64; 16];
    for (dst, chunk) in m.iter_mut().zip(block.chunks_exact(8)) {
        *dst = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    let mut v = [0u64; 16];
    v[..8].copy_from_slice(h);
    v[8..16].copy_from_slice(&BLAKE2B_IV);
    v[12] ^= t0;
    v[13] ^= t1;
    if last { v[14] = !v[14]; }
    for r in 0..12 {
        let s = &BLAKE2B_SIGMA[r % 10];
        for (k, &(a, b, c, d)) in MIX.iter().enumerate() {
            blake2b_g(&mut v, a, b, c, d, m[s[2 * k]], m[s[2 * k + 1]]);
        }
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
        Self { h, buf: [0u8; 128], buf_len: 0, t0: 0, t1: 0, out_len }
    }

    fn advance(&mut self, delta: u64) {
        let (next, ov) = self.t0.overflowing_add(delta);
        self.t0 = next;
        if ov { self.t1 = self.t1.wrapping_add(1); }
    }

    pub fn update(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            if self.buf_len == 128 {
                self.advance(128);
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
        self.advance(self.buf_len as u64);
        self.buf[self.buf_len..].fill(0);
        blake2b_compress(&mut self.h, &self.buf, self.t0, self.t1, true);
        let mut out = vec![0u8; self.out_len];
        for (i, chunk) in out.chunks_mut(8).enumerate() {
            chunk.copy_from_slice(&self.h[i].to_le_bytes()[..chunk.len()]);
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

fn blake2b_hex(data: &[u8], out_len: usize) -> String {
    hex_encode(&blake2b_bytes(data, out_len))
}

fn hash_file_into(h: &mut Blake2bHasher, path: &Path, buf: &mut [u8]) -> Option<()> {
    let mut f = File::open(path).ok()?;
    loop {
        let n = f.read(buf).ok()?;
        if n == 0 { return Some(()); }
        h.update(&buf[..n]);
    }
}

fn file_blake2b_hex(path: &Path, out_len: usize) -> Option<String> {
    let (mut h, mut buf) = (Blake2bHasher::new(out_len), vec![0u8; 1024 * 1024]);
    hash_file_into(&mut h, path, &mut buf)?;
    Some(hex_encode(&h.finalize()))
}

fn read_stream_capped<R: Read>(mut r: R, cap: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut buf = [0u8; 8192];
    loop {
        match r.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                if out.len() < cap {
                    let take = n.min(cap - out.len());
                    out.extend_from_slice(&buf[..take]);
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    out
}

fn run_cmd_with_timeout(cmd: &mut Command, timeout: Duration) -> Option<std::process::Output> {
    cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().ok()?;
    let out_pipe = child.stdout.take();
    let err_pipe = child.stderr.take();
    let t_out = out_pipe.map(|p| std::thread::spawn(move || read_stream_capped(p, 4 * 1024 * 1024)));
    let t_err = err_pipe.map(|p| std::thread::spawn(move || read_stream_capped(p, 1024 * 1024)));
    let deadline = Instant::now() + timeout;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(_) => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
        }
    };
    let stdout = t_out.and_then(|h| h.join().ok()).unwrap_or_default();
    let stderr = t_err.and_then(|h| h.join().ok()).unwrap_or_default();
    status.map(|status| std::process::Output { status, stdout, stderr })
}

fn cmd_ok(bin: &str, arg: &str) -> bool {
    let mut cmd = Command::new(bin);
    cmd.arg(arg);
    run_cmd_with_timeout(&mut cmd, Duration::from_secs(3)).map_or(false, |o| o.status.success())
}

fn canonical_or_self(p: &Path) -> PathBuf {
    fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf())
}

fn abs_path(raw: &str) -> PathBuf {
    let p = PathBuf::from(raw);
    fs::canonicalize(&p).unwrap_or_else(|_| {
        if p.is_absolute() { p } else { std::env::current_dir().map(|cwd| cwd.join(&p)).unwrap_or(p) }
    })
}

fn is_repro_str(s: &str) -> bool {
    matches!(s.trim().to_ascii_lowercase().as_str(), "repro" | "reproducible" | "physical" | "strict")
}

fn is_falsy_str(s: &str) -> bool {
    matches!(s.trim().to_ascii_lowercase().as_str(), "" | "0" | "off" | "false" | "no" | "none")
}

fn non_empty_or(s: String, fallback: &str) -> String {
    if s.is_empty() { fallback.to_string() } else { s }
}

fn parse_dotenv_value(raw: &str) -> String {
    let s = raw.trim();
    if let Some(rest) = s.strip_prefix('"') {
        let mut out = String::with_capacity(rest.len());
        let mut esc = false;
        for ch in rest.chars() {
            if esc {
                out.push(ch);
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                break;
            } else {
                out.push(ch);
            }
        }
        return out;
    }
    if let Some(rest) = s.strip_prefix('\'') {
        return rest.split('\'').next().unwrap_or("").to_string();
    }
    let bytes = s.as_bytes();
    let mut end = bytes.len();
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'#' && (i == 0 || bytes[i - 1].is_ascii_whitespace()) {
            end = i;
            break;
        }
    }
    s[..end].trim().to_string()
}

fn parse_dotenv_str(txt: &str) -> (HashMap<String, String>, HashMap<String, String>) {
    let (mut dotenv, mut extra) = (HashMap::new(), HashMap::new());
    for raw_line in txt.lines() {
        let mut line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(rest) = line.strip_prefix("export") {
            if rest.starts_with(char::is_whitespace) {
                line = rest.trim_start();
            }
        }
        let Some((k, v)) = line.split_once('=') else { continue };
        let raw_key = k.trim().to_string();
        if raw_key.is_empty() {
            continue;
        }
        let val = parse_dotenv_value(v);
        let upper = raw_key.to_ascii_uppercase();
        dotenv.insert(upper.clone(), val.clone());
        if upper.starts_with("MIMALLOC_")
            || matches!(
                upper.as_str(),
                "LEAN_WORKER_LD_PRELOAD" | "KIMINA_MIMALLOC_PRELOAD" | "LEAN_NUM_THREADS" | "LEAN_IMPORT_WORKERS"
            )
        {
            extra.insert(raw_key, val);
        }
    }
    (dotenv, extra)
}

fn parse_header_alias_mode(raw: &str) -> (String, bool) {
    let mode = raw.trim().to_ascii_lowercase();
    if matches!(mode.as_str(), "" | "0" | "off" | "false" | "no" | "none" | "exact") {
        ("exact".to_string(), false)
    } else if matches!(mode.as_str(), "1" | "true" | "yes" | "on" | "mathlib-first-closure") {
        ("mathlib-first-closure".to_string(), true)
    } else {
        (mode, true)
    }
}

struct EnvSrc {
    dotenv: HashMap<String, String>,
    extra: HashMap<String, String>,
}

impl EnvSrc {
    fn load() -> Self {
        let (dotenv, extra) = fs::read_to_string(".env")
            .map(|txt| parse_dotenv_str(&txt))
            .unwrap_or_default();
        Self { dotenv, extra }
    }

    fn get(&self, suffix: &str) -> Option<String> {
        let full = format!("LEAN_SERVER_{suffix}");
        std::env::var(&full).ok().or_else(|| self.dotenv.get(&full).cloned())
    }
    fn any(&self, suffixes: &[&str]) -> Option<String> {
        suffixes.iter().find_map(|s| self.get(s).filter(|v| !v.trim().is_empty()))
    }
    fn str(&self, s: &str, d: &str) -> String { self.get(s).unwrap_or_else(|| d.to_string()) }
    fn bool(&self, s: &str, d: bool) -> bool {
        self.get(s).map_or(d, |v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes" | "on"))
    }
    fn opt_usize(&self, suffixes: &[&str]) -> Option<usize> {
        self.any(suffixes).and_then(|v| v.trim().parse().ok())
    }
    fn usize(&self, suffixes: &[&str], d: usize) -> usize {
        self.opt_usize(suffixes).unwrap_or(d)
    }
    fn i64(&self, s: &str, d: i64) -> i64 {
        self.get(s).and_then(|v| v.trim().parse().ok()).unwrap_or(d)
    }
    fn f64(&self, s: &str, d: f64) -> f64 {
        self.get(s).and_then(|v| v.trim().parse::<f64>().ok()).filter(|v| v.is_finite()).unwrap_or(d)
    }
}

#[derive(Debug, Clone)]
pub struct Settings {
    pub host: String,
    pub port: u16,
    pub api_key: Option<String>,
    pub lean_version: String,
    pub repl_path: PathBuf,
    pub project_dir: PathBuf,
    pub log_level: String,
    pub max_repls: usize,
    pub max_repl_uses: i64,
    pub init_repls: HashMap<String, usize>,
    pub max_wait_s: f64,
    pub prewarm_concurrency: usize,
    pub wave1_ready: usize,
    pub disable_prewarm: bool,
    pub profile: String,
    pub allow_smt: bool,
    pub cpu_list: String,
    pub orchestrator_cpus: String,
    pub tier1_min: Option<usize>,
    pub tier1_max: Option<usize>,
    pub standby_count: i64,
    pub idle_ttl_s: f64,
    pub anon_rss_max_mb: usize,
    pub max_queued_snippets: usize,
    pub max_queued_bytes: usize,
    pub cache_enabled: bool,
    pub singleflight_enabled: bool,
    pub hard_max_timeout_s: f64,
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
    pub drain_timeout_s: f64,
    pub scale_down_cooldown_s: f64,
    pub saturation_window_s: f64,
    pub group_winner_ttl_s: f64,
    pub telemetry_jsonl_path: String,
    pub telemetry_max_bytes: u64,
    pub sandbox_mode: String,
    pub sandbox_extra_ro: String,
    pub fast_lane_reserve: usize,
    pub header_alias_mode: String,
    pub header_alias_enabled: bool,
    pub prefix_batch_k: usize,
    pub allow_legacy_repl: bool,
    pub use_result_fd: bool,
    pub extra_dotenv: HashMap<String, String>,
}

impl Settings {
    pub fn is_repro_profile(&self) -> bool { is_repro_str(&self.profile) }
    pub fn normalized_profile(&self) -> &'static str { if self.is_repro_profile() { "repro" } else { "throughput" } }

    pub fn load() -> Self {
        let env = EnvSrc::load();
        let profile = env.str("PROFILE", "throughput");
        let is_repro = is_repro_str(&profile);
        let cache_max_bytes = env
            .get("CACHE_MAX_MB")
            .map(|mb| mb.trim().parse::<usize>().map_or(256 * 1024 * 1024, |m| m.saturating_mul(1024 * 1024)))
            .unwrap_or_else(|| env.usize(&["CACHE_MAX_BYTES"], 256 * 1024 * 1024));
        let ht_raw = env.str("HUGETEXT_DIR", DEFAULT_HUGETEXT_DIR);
        let hugetext_dir = if is_falsy_str(&ht_raw) { String::new() } else { ht_raw.trim().to_string() };
        let ht_repl_raw = env.str("HUGETEXT_REPL", "");
        let hugetext_repl = if ht_repl_raw.trim().is_empty() {
            String::new()
        } else {
            abs_path(ht_repl_raw.trim()).to_string_lossy().into_owned()
        };
        let (header_alias_mode, header_alias_enabled) =
            parse_header_alias_mode(&env.str("HEADER_ALIAS", "mathlib-first-closure"));
        let cache_enabled = env.bool("CACHE_ENABLED", true);
        let singleflight_enabled = env.bool("SINGLEFLIGHT", env.bool("SINGLEFLIGHT_ENABLED", true));
        let hard_max_timeout_s = env.f64("HARD_MAX_TIMEOUT", 300.0).clamp(1.0, 86_400.0);
        let sandbox_mode = env
            .get("SANDBOX_MODE")
            .filter(|v| !v.trim().is_empty())
            .filter(|v| std::env::var("LEAN_SERVER_SANDBOX_MODE").is_ok() || !is_falsy_str(v))
            .unwrap_or_else(|| if env.bool("USE_BWRAP", false) { "bwrap" } else { "off" }.to_string());

        Self {
            host: env.str("HOST", "127.0.0.1"),
            port: env.usize(&["PORT"], 8000) as u16,
            api_key: env.get("API_KEY").map(|s| s.trim().to_string()).filter(|s| !s.is_empty()),
            lean_version: env.str("LEAN_VERSION", "v4.34.0-rc1"),
            repl_path: abs_path(&env.str("REPL_PATH", "repl/.lake/build/bin/repl")),
            project_dir: abs_path(&env.str("PROJECT_DIR", "mathlib4")),
            log_level: env.str("LOG_LEVEL", "INFO"),
            max_repls: env.usize(&["MAX_REPLS"], 0),
            max_repl_uses: env.i64("MAX_REPL_USES", -1),
            init_repls: env.get("INIT_REPLS").and_then(|s| serde_json::from_str(&s).ok()).unwrap_or_default(),
            max_wait_s: env.f64("MAX_WAIT", 60.0),
            prewarm_concurrency: env.usize(&["PREWARM_CONCURRENCY", "IMPORT_CONCURRENCY"], 0),
            wave1_ready: env.usize(&["WAVE1_READY"], 0),
            disable_prewarm: env.bool("DISABLE_PREWARM", false),
            profile,
            allow_smt: env.bool("ALLOW_SMT", !is_repro),
            cpu_list: env.str("CPU_LIST", ""),
            orchestrator_cpus: env.str("ORCHESTRATOR_CPUS", ""),
            tier1_min: env.opt_usize(&["MIN_REPLS", "TIER1_MIN"]),
            tier1_max: env.opt_usize(&["TIER1_MAX"]),
            standby_count: env.i64("STANDBY_COUNT", -1),
            idle_ttl_s: env.f64("IDLE_TTL_S", 300.0),
            anon_rss_max_mb: env.usize(&["ANON_RSS_MAX_MB"], 2048),
            max_queued_snippets: env.usize(&["MAX_QUEUED_SNIPPETS", "MAX_QUEUE_DEPTH"], 4096),
            max_queued_bytes: env.usize(&["MAX_QUEUED_BYTES", "MAX_QUEUE_BYTES"], 64 * 1024 * 1024),
            cache_enabled,
            singleflight_enabled,
            hard_max_timeout_s,
            cache_max_entries: env.usize(&["CACHE_MAX_ENTRIES"], 65536),
            cache_max_bytes,
            native_tactics: env.get("NATIVE_TACTICS").map_or(true, |v| !is_falsy_str(&v)),
            precompiled_so: env.str("PRECOMPILED_SO", ""),
            precompiled_so_dir: env.str("PRECOMPILED_SO_DIR", "native_tactics"),
            hugetext_dir,
            hugetext_repl,
            prefix_cache: env.bool("PREFIX_CACHE", !is_repro),
            prefix_affinity: env.bool("PREFIX_AFFINITY", false),
            coop_cancel: env.bool("COOP_CANCEL", true),
            default_options_raw: env.str("DEFAULT_OPTIONS", ""),
            cancel_grace_ms: env.usize(&["CANCEL_GRACE_MS"], 200) as u64,
            drain_timeout_s: env.f64("DRAIN_TIMEOUT_S", 90.0).clamp(1.0, 600.0),
            scale_down_cooldown_s: env.f64("SCALE_COOLDOWN_S", 45.0).max(0.0),
            saturation_window_s: env.f64("SATURATION_WINDOW_S", 2.0).max(0.05),
            group_winner_ttl_s: env.f64("GROUP_TTL_S", 15.0).max(0.5),
            telemetry_jsonl_path: env.any(&["TELEMETRY_JSONL_PATH", "TELEMETRY_LOG"]).unwrap_or_default(),
            telemetry_max_bytes: env.usize(&["TELEMETRY_MAX_BYTES"], 128 * 1024 * 1024) as u64,
            sandbox_mode,
            sandbox_extra_ro: env.str("SANDBOX_EXTRA_RO", ""),
            fast_lane_reserve: env.usize(&["FAST_LANE_RESERVE"], 0),
            header_alias_mode,
            header_alias_enabled,
            prefix_batch_k: env.usize(&["PREFIX_BATCH_K"], 4).max(1),
            allow_legacy_repl: env.bool("ALLOW_LEGACY_REPL", false),
            use_result_fd: env.bool("RESULT_FD", true),
            extra_dotenv: env.extra,
        }
    }

    pub fn resolve_default_options(&self) -> Result<BTreeMap<String, OptionValue>, String> {
        let raw = self.default_options_raw.trim();
        if raw.is_empty() {
            return Ok(BTreeMap::new());
        }
        let opts = if raw.eq_ignore_ascii_case("from-lakefile") {
            parse_lakefile_lean_options(&self.project_dir)
        } else {
            let val: serde_json::Value = serde_json::from_str(raw)
                .map_err(|e| format!("Invalid LEAN_SERVER_DEFAULT_OPTIONS JSON: {e}"))?;
            let serde_json::Value::Object(map) = val else {
                return Err("LEAN_SERVER_DEFAULT_OPTIONS must be 'from-lakefile' or a JSON object".to_string());
            };
            let mut out = BTreeMap::new();
            for (k, v) in map {
                out.insert(k, OptionValue::from_json(&v)?);
            }
            out
        };
        validate_and_format_lean_options(&opts)?;
        Ok(opts)
    }
}

fn parse_cpu_list(spec: &str) -> Vec<usize> {
    let mut seen = HashSet::new();
    for part in spec.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        if let Some((a_s, b_s)) = part.split_once('-') {
            if let (Ok(a), Ok(b)) = (a_s.trim().parse::<usize>(), b_s.trim().parse::<usize>()) {
                seen.extend(a.min(b)..=a.max(b));
            }
        } else if let Ok(c) = part.parse::<usize>() {
            seen.insert(c);
        }
    }
    let mut out: Vec<usize> = seen.into_iter().collect();
    out.sort_unstable();
    out
}

#[derive(Debug, Clone)]
pub struct CpuTopology {
    pub physical_cpus: Vec<usize>,
    pub smt_cpus: Vec<usize>,
    pub orchestrator_cpus: Vec<usize>,
}

#[cfg(target_os = "linux")]
fn build_cpu_set(cpus: &[usize]) -> libc::cpu_set_t {
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_ZERO(&mut set);
        for &c in cpus {
            if c < 1024 { libc::CPU_SET(c, &mut set); }
        }
        set
    }
}

fn process_allowed_cpus() -> Vec<usize> {
    #[cfg(target_os = "linux")]
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        if libc::sched_getaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &mut set) == 0 {
            let out: Vec<usize> = (0..1024usize).filter(|&c| libc::CPU_ISSET(c, &set)).collect();
            if !out.is_empty() { return out; }
        }
    }
    (0..std::thread::available_parallelism().map_or(4, |n| n.get())).collect()
}

pub fn set_current_process_affinity(cpus: &[usize]) -> bool {
    #[cfg(target_os = "linux")]
    {
        if cpus.is_empty() { return false; }
        let set = build_cpu_set(cpus);
        unsafe { libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &set) == 0 }
    }
    #[cfg(not(target_os = "linux"))]
    { let _ = cpus; false }
}

#[cfg(target_os = "linux")]
pub fn collect_process_tree_pids(root_pid: u32) -> Vec<u32> {
    use std::collections::VecDeque;
    let mut out = Vec::with_capacity(8);
    let mut seen = HashSet::with_capacity(8);
    let mut queue = VecDeque::with_capacity(8);
    seen.insert(root_pid);
    queue.push_back(root_pid);
    while let Some(pid) = queue.pop_front() {
        out.push(pid);
        if out.len() >= 64 {
            break;
        }
        if let Ok(rd) = fs::read_dir(format!("/proc/{pid}/task")) {
            for entry in rd.flatten() {
                let children_path = entry.path().join("children");
                if let Ok(txt) = fs::read_to_string(children_path) {
                    for tok in txt.split_whitespace() {
                        if let Ok(child_pid) = tok.parse::<u32>() {
                            if seen.insert(child_pid) {
                                queue.push_back(child_pid);
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

#[cfg(target_os = "linux")]
pub fn set_process_tree_oom_score_adj(pid: u32, score: i32) {
    let val = format!("{score}\n");
    for p in collect_process_tree_pids(pid) {
        let _ = fs::write(format!("/proc/{p}/oom_score_adj"), val.as_bytes());
    }
}

pub fn set_process_tree_affinity(pid: u32, cpus: &[usize]) {
    #[cfg(target_os = "linux")]
    {
        if cpus.is_empty() { return; }
        let set = build_cpu_set(cpus);
        for p in collect_process_tree_pids(pid) {
            let mut tids: Vec<libc::pid_t> = fs::read_dir(format!("/proc/{p}/task"))
                .map(|rd| rd.flatten().filter_map(|e| e.file_name().to_str()?.parse().ok()).collect())
                .unwrap_or_default();
            if tids.is_empty() { tids.push(p as libc::pid_t); }
            for tid in tids {
                unsafe { libc::sched_setaffinity(tid, std::mem::size_of::<libc::cpu_set_t>(), &set); }
            }
        }
    }
    #[cfg(not(target_os = "linux"))]
    { let _ = (pid, cpus); }
}

pub fn discover_cpu_topology(
    explicit_cpu_list: &str,
    explicit_orch_cpus: &str,
    reserve_orchestrator: bool,
) -> CpuTopology {
    let mut allowed = if !explicit_cpu_list.trim().is_empty() { parse_cpu_list(explicit_cpu_list) } else { process_allowed_cpus() };
    if allowed.is_empty() {
        allowed = (0..std::thread::available_parallelism().map_or(4, |n| n.get())).collect();
    }
    let allowed_set: HashSet<usize> = allowed.iter().copied().collect();

    let (mut core_groups, mut sibling_of) = (BTreeMap::new(), HashMap::new());
    for &cpu in &allowed {
        let sibs: Vec<usize> = fs::read_to_string(format!("/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list"))
            .ok()
            .map(|s| parse_cpu_list(&s).into_iter().filter(|c| allowed_set.contains(c)).collect::<Vec<_>>())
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
        if let Some(s1) = sibling_of.get(&c0).and_then(|s| s.get(1).copied()) { r.push(s1); }
        r
    } else {
        Vec::new()
    };
    orch_cpus.retain(|c| allowed_set.contains(c));
    let orch_set: HashSet<usize> = orch_cpus.iter().copied().collect();

    let mut ccd_map: BTreeMap<Vec<usize>, Vec<Vec<usize>>> = BTreeMap::new();
    for core in phys_cores.into_iter().filter(|g| !g.iter().any(|c| orch_set.contains(c))) {
        let group = fs::read_to_string(format!("/sys/devices/system/cpu/cpu{}/cache/index3/shared_cpu_list", core[0]))
            .ok()
            .map(|s| parse_cpu_list(&s))
            .filter(|v| !v.is_empty())
            .unwrap_or_else(|| vec![0]);
        ccd_map.entry(group).or_default().push(core);
    }
    let ordered: Vec<Vec<Vec<usize>>> = ccd_map
        .into_values()
        .map(|mut v| { v.sort_by_key(|c| c[0]); v })
        .collect();
    let max_len = ordered.iter().map(Vec::len).max().unwrap_or(0);
    let mut striped = Vec::new();
    for i in 0..max_len {
        for b in &ordered {
            if let Some(core) = b.get(i) { striped.push(core); }
        }
    }
    CpuTopology {
        physical_cpus: striped.iter().map(|c| c[0]).collect(),
        smt_cpus: striped.iter().flat_map(|c| c.iter().skip(1).copied()).collect(),
        orchestrator_cpus: orch_cpus,
    }
}

fn read_manifest_mathlib_rev(project_dir: &Path) -> String {
    fs::read_to_string(project_dir.join("lake-manifest.json"))
        .ok()
        .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
        .and_then(|v| {
            v.get("packages")?.as_array()?.iter().find_map(|pkg| {
                (pkg.get("name")?.as_str() == Some("mathlib"))
                    .then(|| pkg.get("rev").and_then(serde_json::Value::as_str).map(str::to_string))
                    .flatten()
            })
        })
        .unwrap_or_default()
}

fn read_git_head_sha(dir: &Path) -> String {
    let cwd = if dir.is_file() { dir.parent().unwrap_or(dir) } else { dir };
    let mut cmd = Command::new("git");
    cmd.args(["rev-parse", "--short=12", "HEAD"]).current_dir(cwd);
    run_cmd_with_timeout(&mut cmd, Duration::from_secs(5))
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default()
}

fn compute_workspace_fingerprint(
    project_dir: &Path,
    exec_repl_path: &Path,
    exec_repl_b2b: &str,
    patch_id: &str,
    lean_githash: &str,
    runtime_overlay: &str,
    lean_version: &str,
) -> String {
    let mut h = Blake2bHasher::new(12);
    let proj_canon = canonical_or_self(project_dir);
    let proj_name = proj_canon.file_name().and_then(|s| s.to_str()).unwrap_or("");
    let repl_id = if !exec_repl_b2b.is_empty() {
        exec_repl_b2b.to_string()
    } else {
        canonical_or_self(exec_repl_path).to_string_lossy().into_owned()
    };
    for (k, v) in [
        ("proj=", proj_name),
        ("ver=", lean_version),
        ("repl_b2b=", repl_id.as_str()),
        ("patch_id=", patch_id),
        ("lean_githash=", lean_githash),
        ("overlay=", runtime_overlay),
    ] {
        h.update(k.as_bytes());
        h.update(v.as_bytes());
        h.update(b"\n");
    }
    for rel in ["lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean"] {
        if let Ok(data) = fs::read(project_dir.join(rel)) {
            h.update(format!("f:{rel}:{}\n", data.len()).as_bytes());
            h.update(&data);
            h.update(b"\n");
        }
    }
    format!("b2b96:{}", hex_encode(&h.finalize()))
}

fn compute_dynlib_fingerprint(dynlib_paths: &[PathBuf]) -> Option<String> {
    let existing: Vec<PathBuf> = dynlib_paths.iter().filter(|p| p.is_file()).map(|p| canonical_or_self(p)).collect();
    if existing.is_empty() { return None; }
    let (mut h, mut chunk) = (Blake2bHasher::new(12), vec![0u8; 1024 * 1024]);
    for p in existing {
        h.update(p.file_name().and_then(|s| s.to_str()).unwrap_or("").as_bytes());
        hash_file_into(&mut h, &p, &mut chunk)?;
    }
    Some(hex_encode(&h.finalize()))
}

fn resolve_dynlib_paths(settings: &Settings, expected_githash: Option<&str>) -> Vec<PathBuf> {
    if !settings.native_tactics || settings.is_repro_profile() {
        return Vec::new();
    }
    let mathlib_rev = read_manifest_mathlib_rev(&settings.project_dir);
    let mut cands = Vec::new();
    if !settings.precompiled_so.trim().is_empty() {
        for s in settings.precompiled_so.split(':').map(str::trim).filter(|s| !s.is_empty()) {
            let p = PathBuf::from(s);
            if p.is_file() {
                cands.push(p);
            } else if !p.is_absolute() {
                let alt = settings.project_dir.join(s);
                if alt.is_file() { cands.push(alt); }
            }
        }
    } else {
        let dir_cand = PathBuf::from(&settings.precompiled_so_dir);
        let dir = if dir_cand.is_dir() {
            dir_cand
        } else {
            settings.project_dir.parent().map(|p| p.join(&settings.precompiled_so_dir)).unwrap_or(dir_cand)
        };
        if let Ok(rd) = fs::read_dir(&dir) {
            let mut found: Vec<PathBuf> = rd
                .flatten()
                .map(|e| e.path())
                .filter(|p| {
                    p.is_file()
                        && p.extension().and_then(|e| e.to_str()) == Some("so")
                        && p.file_name().and_then(|n| n.to_str()).map_or(false, |n| n.starts_with("libmathlib_tactics_"))
                })
                .collect();
            found.sort();
            cands.extend(found);
        }
    }

    let (mut out, mut seen) = (Vec::new(), HashSet::new());
    for so in cands {
        let canon = canonical_or_self(&so);
        if !seen.insert(canon.clone()) { continue; }
        let meta_path = PathBuf::from(format!("{}.meta.json", canon.display()));
        if meta_path.is_file() {
            let Some(val) = fs::read_to_string(&meta_path).ok().and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok()) else {
                continue;
            };
            let mismatch = |field: &str, exp: &str| {
                !exp.is_empty() && val.get(field).and_then(serde_json::Value::as_str).map_or(false, |m| !m.is_empty() && m != exp)
            };
            if expected_githash.map_or(false, |gh| mismatch("lean_githash", gh)) || mismatch("mathlib_rev", &mathlib_rev) {
                continue;
            }
        }
        out.push(canon);
    }
    out
}

fn is_executable_file(p: &Path) -> bool {
    if !p.is_file() { return false; }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::metadata(p).map_or(false, |m| m.permissions().mode() & 0o111 != 0)
    }
    #[cfg(not(unix))]
    { true }
}

fn write_hugetext_sidecar(sidecar: &Path, src_b2b: &str, bin_b2b: &str) -> bool {
    let tmp = PathBuf::from(format!("{}.{}.{}.tmp", sidecar.display(), std::process::id(), random_hex(4)));
    if fs::write(&tmp, format!("{src_b2b} {bin_b2b}\n")).is_ok() {
        if fs::rename(&tmp, sidecar).is_ok() {
            return true;
        }
        let _ = fs::remove_file(&tmp);
    } else {
        let _ = fs::remove_file(&tmp);
    }
    false
}

fn verify_hugetext_sidecar(
    source_b2b: &str,
    candidate: &Path,
    src_len: Option<u64>,
    allow_exact_without_sidecar: bool,
) -> bool {
    let Some(db) = file_blake2b_hex(candidate, 16) else { return false };
    let sidecar = PathBuf::from(format!("{}.src_b2b", candidate.display()));
    if sidecar.exists() {
        return fs::read_to_string(&sidecar).ok().map_or(false, |t| {
            let mut toks = t.split_whitespace();
            match (toks.next(), toks.next(), toks.next()) {
                (Some(s_tok), Some(b_tok), None) => s_tok == source_b2b && b_tok == db.as_str(),
                _ => false,
            }
        });
    }
    if allow_exact_without_sidecar {
        let len_ok = src_len.map_or(true, |l| fs::metadata(candidate).map_or(false, |m| m.len() == l));
        return len_ok && db == source_b2b;
    }
    false
}

fn resolve_hugetext_path(source: &Path, hugetext_dir: &str, explicit_override: &str, require_exec: bool) -> (PathBuf, bool) {
    let ok_file = |p: &Path| p.is_file() && (!require_exec || is_executable_file(p));
    let sb_opt = file_blake2b_hex(source, 16);
    let src_len = fs::metadata(source).ok().map(|m| m.len());

    let ov = explicit_override.trim();
    if !ov.is_empty() {
        let ov_path = Path::new(ov);
        if ok_file(ov_path) {
            if let Some(ref sb) = sb_opt {
                if verify_hugetext_sidecar(sb, ov_path, src_len, true) {
                    return (ov_path.to_path_buf(), true);
                }
                warn!(
                    override_path = %ov_path.display(),
                    "Rejecting LEAN_SERVER_HUGETEXT_REPL override: missing or mismatched .src_b2b sidecar"
                );
            } else {
                return (ov_path.to_path_buf(), true);
            }
        }
    }

    let dir = Path::new(hugetext_dir.trim());
    if hugetext_dir.trim().is_empty() || !dir.is_dir() {
        return (source.to_path_buf(), false);
    }
    if source.starts_with(dir) && ok_file(source) {
        return (source.to_path_buf(), true);
    }
    let (Some(fname), Some(sb), Some(slen)) = (source.file_name(), sb_opt, src_len) else {
        return (source.to_path_buf(), false);
    };
    let slot_dir = dir.join(&sb[..16]);
    let dst = slot_dir.join(fname);
    let sidecar = PathBuf::from(format!("{}.src_b2b", dst.display()));

    if ok_file(&dst) && verify_hugetext_sidecar(&sb, &dst, Some(slen), false) {
        return (dst, true);
    }
    if fs::create_dir_all(&slot_dir).is_err() {
        return (source.to_path_buf(), false);
    }

    let tmp = slot_dir.join(format!("{}.{}.{}.tmp", fname.to_string_lossy(), std::process::id(), random_hex(4)));
    if fs::copy(source, &tmp).is_ok() {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&tmp, fs::Permissions::from_mode(if require_exec { 0o755 } else { 0o644 }));
        }
        let installed = if !dst.exists() {
            match fs::hard_link(&tmp, &dst) {
                Ok(()) => {
                    let _ = fs::remove_file(&tmp);
                    true
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    let _ = fs::remove_file(&tmp);
                    if ok_file(&dst) && verify_hugetext_sidecar(&sb, &dst, Some(slen), false) {
                        return (dst, true);
                    }
                    false
                }
                Err(_) => {
                    let _ = fs::remove_file(&sidecar);
                    fs::rename(&tmp, &dst).is_ok()
                }
            }
        } else {
            let _ = fs::remove_file(&sidecar);
            fs::rename(&tmp, &dst).is_ok()
        };
        if installed && write_hugetext_sidecar(&sidecar, &sb, &sb)
            && ok_file(&dst)
            && verify_hugetext_sidecar(&sb, &dst, Some(slen), false)
        {
            return (dst, true);
        }
        let _ = fs::remove_file(&tmp);
    }
    (source.to_path_buf(), false)
}

fn resolve_lean_sysroot(project_dir: &Path, env: &HashMap<String, String>) -> String {
    let dir_str = |s: &str| {
        let p = Path::new(s);
        p.is_dir().then(|| canonical_or_self(p).to_string_lossy().into_owned())
    };
    if let Some(s) = env.get("LEAN_SYSROOT").and_then(|s| dir_str(s)) {
        return s;
    }
    let mut cmd = Command::new("lean");
    cmd.arg("--print-prefix").current_dir(project_dir).envs(env);
    run_cmd_with_timeout(&mut cmd, Duration::from_secs(10))
        .filter(|o| o.status.success())
        .and_then(|o| dir_str(String::from_utf8_lossy(&o.stdout).trim()))
        .unwrap_or_default()
}

fn dedup_colon(items: impl IntoIterator<Item = String>) -> String {
    let mut seen = HashSet::new();
    items.into_iter().filter(|s| !s.is_empty() && seen.insert(s.clone())).collect::<Vec<_>>().join(":")
}

fn resolve_lake_env_once(project_dir: &Path, extra_dotenv: &HashMap<String, String>) -> HashMap<String, String> {
    let mut raw_env: HashMap<String, String> = std::env::vars().collect();
    let mut lake_bins = vec![PathBuf::from("lake")];
    if let Ok(home) = std::env::var("HOME") {
        let elan = PathBuf::from(home).join(".elan/bin/lake");
        if elan.is_file() { lake_bins.push(elan); }
    }
    'outer: for lake_bin in &lake_bins {
        for (cmd_args, sep) in [(&["env", "env", "-0"][..], '\0'), (&["env", "printenv"][..], '\n')] {
            let mut cmd = Command::new(lake_bin);
            cmd.args(cmd_args).current_dir(project_dir);
            let Some(o) = run_cmd_with_timeout(&mut cmd, Duration::from_secs(30)) else {
                continue;
            };
            if !o.status.success() || o.stdout.is_empty() { continue; }
            let parsed: HashMap<String, String> = String::from_utf8_lossy(&o.stdout)
                .split(sep)
                .filter_map(|s| s.split_once('=').map(|(k, v)| (k.to_string(), v.to_string())))
                .collect();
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
        let joined = dedup_colon(lp.split(':').filter(|e| !e.is_empty()).map(|e| {
            let p = if Path::new(e).is_absolute() { PathBuf::from(e) } else { project_dir.join(e) };
            canonical_or_self(&p).to_string_lossy().into_owned()
        }));
        env.insert("LEAN_PATH".to_string(), joined);
    }

    let sysroot = resolve_lean_sysroot(project_dir, &env);
    if !sysroot.is_empty() {
        env.insert("LEAN_SYSROOT".to_string(), sysroot.clone());
        let tc_bin = Path::new(&sysroot).join("bin");
        if tc_bin.is_dir() {
            let old = env.get("PATH").cloned().unwrap_or_default();
            let path = dedup_colon(
                std::iter::once(tc_bin.to_string_lossy().into_owned()).chain(old.split(':').map(str::to_string)),
            );
            env.insert("PATH".to_string(), path);
        }
    }

    for (k, v) in extra_dotenv {
        if k.starts_with("MIMALLOC_") || k == "LEAN_NUM_THREADS" || k == "LEAN_IMPORT_WORKERS" {
            env.entry(k.clone()).or_insert_with(|| v.clone());
        }
    }
    let preload = ["LEAN_WORKER_LD_PRELOAD", "KIMINA_MIMALLOC_PRELOAD"]
        .into_iter()
        .find_map(|k| std::env::var(k).ok())
        .or_else(|| ["LEAN_WORKER_LD_PRELOAD", "KIMINA_MIMALLOC_PRELOAD"].into_iter().find_map(|k| extra_dotenv.get(k).cloned()))
        .unwrap_or_default();
    if !preload.trim().is_empty() {
        env.insert("LD_PRELOAD".to_string(), preload.trim().to_string());
    }
    env.entry("LEAN_NUM_THREADS".to_string()).or_insert_with(|| "1".to_string());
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
    pub result_fd: bool,
    pub declarations: bool,
    pub max_heartbeats: bool,
    pub patch_id: String,
    pub lean_githash: String,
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

fn probe_repl_capabilities(
    repl_path: &Path,
    project_dir: &Path,
    env: &HashMap<String, String>,
    settings: &Settings,
    initial_dynlibs: &[PathBuf],
) -> (ReplCapabilities, Vec<PathBuf>) {
    let mut caps = ReplCapabilities {
        failure_goals: true,
        lpt_batch_scheduling: true,
        group_cancel: true,
        per_request_options: true,
        cache_enabled: settings.cache_enabled,
        singleflight_enabled: settings.singleflight_enabled,
        elastic_pool: true,
        import_policy: vec!["exact", "promote_mathlib"],
        infotree: vec!["full", "tactics", "original", "substantive", "failure_goals"],
        ..Default::default()
    };
    let repro = settings.is_repro_profile();
    let mut active_dynlibs = if repro { Vec::new() } else { initial_dynlibs.to_vec() };

    let run_probe = |dynlibs: &[PathBuf]| -> Option<serde_json::Value> {
        let mut cmd = Command::new(repl_path);
        cmd.arg("--capabilities");
        for so in dynlibs { cmd.arg("--load-dynlib").arg(so); }
        cmd.current_dir(project_dir).env_clear().envs(env);
        let o = run_cmd_with_timeout(&mut cmd, Duration::from_secs(15))?;
        o.status.success().then(|| serde_json::from_slice(&o.stdout).ok()).flatten()
    };

    let mut probed_dynlibs = active_dynlibs.clone();
    let mut cap_val = run_probe(&probed_dynlibs);
    if cap_val.is_none() && !probed_dynlibs.is_empty() {
        probed_dynlibs.clear();
        cap_val = run_probe(&[]);
    }

    if let Some(mut val) = cap_val {
        let any = |v: &serde_json::Value, ks: &[&str]| {
            ks.iter().any(|k| v.get(*k).and_then(serde_json::Value::as_bool).unwrap_or(false))
        };
        caps.ndjson = any(&val, &["ndjson"]);
        caps.ephemeral = any(&val, &["ephemeral"]);
        caps.leak_env = any(&val, &["leak_env", "leakEnv"]);
        caps.rid_echo = any(&val, &["rid", "rid_echo", "ridEcho"]);
        caps.heartbeats = any(&val, &["heartbeats"]);
        caps.failure_goals_native = any(&val, &["failure_goals", "infotree_failure_goals", "failureGoals"]);
        caps.cancel_fd = any(&val, &["cancel_fd", "cancelFd"]);
        caps.result_fd = any(&val, &["result_fd", "resultFd"]);
        caps.declarations = any(&val, &["declarations", "include_decls", "includeDecls"]);
        caps.max_heartbeats = any(&val, &["max_heartbeats", "maxHeartbeats"]);
        caps.load_dynlib = any(&val, &["load_dynlib", "loadDynlib"]);
        caps.fast_sorry_scan = any(&val, &["fast_sorry_scan", "fast_sorry_prefilter"]);
        caps.prefix_cache = any(&val, &["prefix_cache", "prefixCache"]);
        caps.sync_elab = any(&val, &["sync_elab", "syncElab"]);
        caps.deferred_drop = any(&val, &["deferred_drop", "deferredDrop"]);
        caps.patch_id = val
            .get("patchId")
            .or_else(|| val.get("patch_id"))
            .and_then(serde_json::Value::as_str)
            .unwrap_or("")
            .trim()
            .to_string();
        caps.lean_githash = val
            .get("lean_githash")
            .or_else(|| val.get("leanGithash"))
            .and_then(serde_json::Value::as_str)
            .unwrap_or("")
            .trim()
            .to_string();

        if !repro && caps.load_dynlib && !initial_dynlibs.is_empty() {
            let filtered = if !caps.lean_githash.is_empty() {
                resolve_dynlib_paths(settings, Some(&caps.lean_githash))
            } else {
                active_dynlibs.clone()
            };
            if filtered != probed_dynlibs {
                if filtered.is_empty() {
                    active_dynlibs.clear();
                } else if let Some(reprobed) = run_probe(&filtered) {
                    val = reprobed;
                    active_dynlibs = filtered;
                } else {
                    active_dynlibs.clear();
                }
            } else {
                active_dynlibs = filtered;
            }
            let failed_empty = val.get("failed_dynlibs").and_then(serde_json::Value::as_array).map_or(true, Vec::is_empty);
            let loaded_ok = val.get("loaded_dynlibs").and_then(serde_json::Value::as_array).map_or(false, |a| !a.is_empty());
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
        caps.bwrap_available = cmd_ok("bwrap", "--version");
        return (caps, active_dynlibs);
    }

    let mut help_cmd = Command::new(repl_path);
    help_cmd.arg("--help").current_dir(project_dir).env_clear().envs(env);
    if let Some(o) = run_cmd_with_timeout(&mut help_cmd, Duration::from_secs(15)) {
        let txt = format!("{}\n{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        caps.ndjson = txt.contains("--ndjson");
        caps.leak_env = txt.contains("--leak-env");
        caps.load_dynlib = txt.contains("--load-dynlib");
        caps.prefix_cache = txt.contains("--prefix-cache");
        caps.ephemeral = caps.ndjson;
        caps.rid_echo = caps.ndjson && txt.contains("rid");
    }
    caps.bwrap_available = cmd_ok("bwrap", "--version");
    active_dynlibs.clear();
    (caps, active_dynlibs)
}

fn build_bwrap_prefix(
    settings: &Settings,
    project_dir: &Path,
    repl_path: &Path,
    dynlib_paths: &[PathBuf],
    env: &HashMap<String, String>,
) -> Result<Vec<String>, String> {
    let mode = settings.sandbox_mode.trim().to_ascii_lowercase();
    if matches!(mode.as_str(), "" | "off" | "none" | "false") {
        return Ok(Vec::new());
    }
    if !cmd_ok("bwrap", "--version") {
        return Err(format!("LEAN_SERVER_SANDBOX_MODE={mode:?} requested, but `bwrap` binary is unavailable"));
    }
    let mut args: Vec<String> = [
        "bwrap", "--die-with-parent", "--new-session",
        "--unshare-pid", "--unshare-net", "--unshare-ipc", "--unshare-uts",
        "--cap-drop", "ALL",
        "--proc", "/proc", "--dev", "/dev",
        "--size", "268435456", "--tmpfs", "/tmp",
    ].into_iter().map(String::from).collect();

    let mut ro_binds: Vec<PathBuf> = ["/usr", "/lib", "/lib64", "/bin", "/etc/alternatives"].into_iter().map(PathBuf::from).collect();
    ro_binds.push(project_dir.to_path_buf());
    ro_binds.extend(repl_path.parent().map(Path::to_path_buf));
    ro_binds.extend(dynlib_paths.iter().filter_map(|so| so.parent().map(Path::to_path_buf)));
    ro_binds.extend(env.get("LEAN_SYSROOT").map(PathBuf::from));
    if let Some(lp) = env.get("LEAN_PATH") {
        ro_binds.extend(lp.split(':').filter(|s| !s.is_empty()).map(PathBuf::from));
    }
    if let Ok(home) = std::env::var("HOME") {
        let elan = PathBuf::from(home).join(".elan");
        if elan.is_dir() { ro_binds.push(elan); }
    }
    ro_binds.extend(settings.sandbox_extra_ro.split(':').map(str::trim).filter(|s| !s.is_empty()).map(PathBuf::from));

    let mut seen = HashSet::new();
    for p in ro_binds {
        if p.exists() && seen.insert(p.clone()) {
            let s = p.to_string_lossy().into_owned();
            args.extend(["--ro-bind".to_string(), s.clone(), s]);
        }
    }
    args.extend(["--chdir".to_string(), project_dir.to_string_lossy().into_owned(), "--".to_string()]);
    Ok(args)
}

#[derive(Debug, Clone)]
pub struct ReplLaunchSpec {
    pub repl_path: PathBuf,
    pub canonical_repl_path: PathBuf,
    pub exec_repl_b2b: String,
    pub project_dir: PathBuf,
    pub env: HashMap<String, String>,
    pub dynlib_paths: Vec<PathBuf>,
    pub bwrap_prefix: Vec<String>,
    pub sandbox_active: bool,
    pub caps: ReplCapabilities,
    pub protocol: &'static str,
    #[cfg_attr(not(target_os = "linux"), allow(dead_code))]
    pub worker_cpus: Vec<usize>,
    pub use_taskset: bool,
    pub use_prefix_cache: bool,
    pub use_result_fd: bool,
}

impl ReplLaunchSpec {
    pub fn build(settings: &Settings, topology: &CpuTopology) -> Result<Self, String> {
        let repro = settings.is_repro_profile();
        let mut env = resolve_lake_env_once(&settings.project_dir, &settings.extra_dotenv);
        if !repro {
            for &(k, v) in DEFAULT_MIMALLOC_ENV {
                let eff = std::env::var(k).ok().or_else(|| settings.extra_dotenv.get(k).cloned()).unwrap_or_else(|| v.to_string());
                env.entry(k.to_string()).or_insert(eff);
            }
        }

        let canonical_repl = canonical_or_self(&settings.repl_path);
        let (mut exec_repl, mut repl_huge) = if repro {
            (canonical_repl.clone(), false)
        } else {
            resolve_hugetext_path(&canonical_repl, &settings.hugetext_dir, &settings.hugetext_repl, true)
        };

        let cand_dynlibs = resolve_dynlib_paths(settings, None);
        let (mut caps, mut active_dynlibs) = probe_repl_capabilities(&exec_repl, &settings.project_dir, &env, settings, &cand_dynlibs);
        if exec_repl != canonical_repl && !caps.ndjson {
            exec_repl = canonical_repl.clone();
            repl_huge = false;
            (caps, active_dynlibs) = probe_repl_capabilities(&exec_repl, &settings.project_dir, &env, settings, &cand_dynlibs);
        }

        let (mut any_lib_huge, mut final_dynlibs) = (false, Vec::with_capacity(active_dynlibs.len()));
        if !repro && caps.native_tactics {
            for so in active_dynlibs {
                let (staged, huge) = resolve_hugetext_path(&so, &settings.hugetext_dir, "", false);
                any_lib_huge |= huge;
                final_dynlibs.push(staged);
            }
        }
        caps.hugetext_active = !repro && (repl_huge || any_lib_huge);

        let bwrap_prefix = build_bwrap_prefix(settings, &settings.project_dir, &exec_repl, &final_dynlibs, &env)?;
        let sandbox_active = !bwrap_prefix.is_empty();
        let use_taskset = cfg!(target_os = "linux") && cmd_ok("taskset", "--version");
        let use_prefix_cache = settings.prefix_cache && caps.prefix_cache && !repro;
        let use_result_fd = settings.use_result_fd && caps.result_fd;
        caps.prefix_cache = use_prefix_cache;
        if repro || !use_prefix_cache {
            env.insert("LEAN_REPL_PREFIX_CACHE_DOCS".to_string(), "0".to_string());
        }
        if repro {
            env.insert("LEAN_SERVER_PROFILE".to_string(), "repro".to_string());
        }
        let mut worker_cpus = topology.physical_cpus.clone();
        if settings.allow_smt { worker_cpus.extend_from_slice(&topology.smt_cpus); }

        let exec_repl_b2b = file_blake2b_hex(&exec_repl, 16).unwrap_or_default();
        let protocol = if caps.ndjson { "ndjson" } else { "pretty_double_newline" };
        Ok(Self {
            repl_path: exec_repl,
            canonical_repl_path: canonical_repl,
            exec_repl_b2b,
            project_dir: settings.project_dir.clone(),
            env,
            dynlib_paths: final_dynlibs,
            bwrap_prefix,
            sandbox_active,
            protocol,
            caps,
            worker_cpus,
            use_taskset,
            use_prefix_cache,
            use_result_fd,
        })
    }
}

fn format_python_sorted_json(v: &serde_json::Value) -> String {
    fn write(v: &serde_json::Value, out: &mut String) {
        match v {
            serde_json::Value::Null => out.push_str("null"),
            serde_json::Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            serde_json::Value::Number(n) => out.push_str(&n.to_string()),
            serde_json::Value::String(s) => out.push_str(&serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_string())),
            serde_json::Value::Array(arr) => {
                out.push('[');
                for (i, item) in arr.iter().enumerate() {
                    if i > 0 { out.push_str(", "); }
                    write(item, out);
                }
                out.push(']');
            }
            serde_json::Value::Object(map) => {
                let mut keys: Vec<&String> = map.keys().collect();
                keys.sort();
                out.push('{');
                for (i, k) in keys.iter().enumerate() {
                    if i > 0 { out.push_str(", "); }
                    out.push_str(&serde_json::to_string(k).unwrap_or_else(|_| "\"\"".to_string()));
                    out.push_str(": ");
                    if let Some(val) = map.get(*k) { write(val, out); }
                }
                out.push('}');
            }
        }
    }
    let mut out = String::new();
    write(v, &mut out);
    out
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
    serde_json::Value::Object(
        opts.iter()
            .map(|(k, v)| {
                let jv = match v {
                    OptionValue::Bool(b) => serde_json::Value::Bool(*b),
                    OptionValue::Int(u) => serde_json::Value::from(*u),
                    OptionValue::Str(s) => serde_json::Value::String(s.clone()),
                };
                (k.clone(), jv)
            })
            .collect(),
    )
}

pub fn resolve_static_health_pins(
    settings: &Settings,
    launch_spec: &ReplLaunchSpec,
    default_options: &BTreeMap<String, OptionValue>,
) -> (HealthPins, String) {
    let raw_tc = fs::read_to_string(settings.project_dir.join("lean-toolchain"))
        .map(|s| s.trim().to_string())
        .unwrap_or_default();
    let lean_toolchain = non_empty_or(raw_tc, &settings.lean_version);
    let lean_version = lean_toolchain.rsplit_once(':').map_or_else(|| lean_toolchain.clone(), |(_, v)| v.trim().to_string());

    let project_git_sha = non_empty_or(read_git_head_sha(&settings.project_dir), "unknown");
    let manifest_rev = read_manifest_mathlib_rev(&settings.project_dir);
    let is_mathlib = settings.project_dir.join("Mathlib.lean").is_file();
    let mathlib_rev = if !manifest_rev.is_empty() { manifest_rev }
    else if is_mathlib { project_git_sha.clone() }
    else { "unknown".to_string() };

    let mut repl_git_sha = launch_spec
        .canonical_repl_path
        .ancestors()
        .find(|p| p.join(".git").exists())
        .map(read_git_head_sha)
        .unwrap_or_default();
    if repl_git_sha.is_empty() {
        if let Some(sib) = settings.project_dir.parent().map(|p| p.join("repl")).filter(|p| p.is_dir()) {
            repl_git_sha = read_git_head_sha(&sib);
        }
    }
    let repl_git_sha = non_empty_or(repl_git_sha, "unknown");

    let norm_profile = settings.normalized_profile().to_string();
    let native_tactics_sha = if launch_spec.caps.native_tactics && norm_profile != "repro" {
        launch_spec.caps.native_tactics_sha.clone()
    } else {
        String::new()
    };
    let runtime_overlay = format!(
        "profile={norm_profile}|pc={}|nt={native_tactics_sha}|sb={}|ht={}|rfd={}",
        u8::from(launch_spec.use_prefix_cache),
        u8::from(launch_spec.sandbox_active),
        u8::from(launch_spec.caps.hugetext_active),
        u8::from(launch_spec.use_result_fd),
    );
    let base_ws_fp = compute_workspace_fingerprint(
        &settings.project_dir,
        &launch_spec.repl_path,
        &launch_spec.exec_repl_b2b,
        &launch_spec.caps.patch_id,
        &launch_spec.caps.lean_githash,
        &runtime_overlay,
        &lean_version,
    );
    let effective_cache_ws_fp = if native_tactics_sha.is_empty() {
        base_ws_fp.clone()
    } else {
        format!("{base_ws_fp}|nt={native_tactics_sha}")
    };

    let lake_opts_json = options_to_json(&parse_lakefile_lean_options(&settings.project_dir));
    let default_opts_json = options_to_json(default_options);

    let caps = &launch_spec.caps;
    let cap_tags: Vec<&str> = [
        ("ndjson", caps.ndjson), ("ephemeral", caps.ephemeral), ("leak_env", caps.leak_env),
        ("rid_echo", caps.rid_echo), ("heartbeats", caps.heartbeats),
        ("failure_goals", caps.failure_goals_native), ("cancel_fd", caps.cancel_fd),
        ("result_fd", caps.result_fd), ("declarations", caps.declarations),
        ("max_heartbeats", caps.max_heartbeats), ("native_tactics", caps.native_tactics),
    ].into_iter().filter_map(|(k, on)| on.then_some(k)).collect();
    let repl_mode = if cap_tags.is_empty() { "stock".to_string() } else { cap_tags.join("+") };
    let repl_version = if repl_git_sha != "unknown" {
        format!("{} ({repl_mode})", &repl_git_sha[..repl_git_sha.len().min(12)])
    } else {
        repl_mode
    };
    let server_version = env!("CARGO_PKG_VERSION").to_string();
    let verifier_version = format!("kimina-rs-{server_version}");
    let proj_name = settings.project_dir.file_name().and_then(|s| s.to_str()).unwrap_or("workspace");

    let pins_core = serde_json::json!({
        "semantics_version": SEMANTICS_VERSION,
        "server": { "name": "leanpool", "version": server_version, "verifier_version": verifier_version, "api": ["kimina-v2", "kimina-v1-verify"] },
        "lean": { "version": lean_version, "toolchain": lean_toolchain, "githash": launch_spec.caps.lean_githash },
        "project": {
            "name": proj_name, "kind": if is_mathlib { "mathlib" } else { "lake-project" },
            "git_sha": project_git_sha, "mathlib_rev": mathlib_rev,
            "workspace_fingerprint": base_ws_fp, "lake_lean_options": lake_opts_json,
        },
        "repl": {
            "kind": if cap_tags.is_empty() { "stock-repl" } else { "patched-repl" },
            "git_sha": repl_git_sha,
            "exec_b2b": launch_spec.exec_repl_b2b,
            "patch_id": launch_spec.caps.patch_id,
            "protocol": launch_spec.protocol,
            "native_tactics_sha": native_tactics_sha,
        },
        "runtime_overlay": runtime_overlay,
        "defaults": {
            "profile": norm_profile, "options": default_opts_json, "import_policy": "exact",
            "header_alias": if settings.header_alias_enabled { settings.header_alias_mode.as_str() } else { "exact" },
            "strict_imports": true,
        },
    });

    let fp = format!("b2b128:{}", blake2b_hex(format_python_sorted_json(&pins_core).as_bytes(), 16));
    let mut pins_full = match pins_core { serde_json::Value::Object(m) => m, _ => serde_json::Map::new() };
    pins_full.insert("fingerprint".to_string(), serde_json::Value::String(fp.clone()));

    let pins = HealthPins {
        fingerprint: fp, verifier_version, server_version, lean_version, lean_toolchain, mathlib_rev,
        project_dir: settings.project_dir.to_string_lossy().into_owned(),
        project_git_sha, repl_bin: launch_spec.repl_path.to_string_lossy().into_owned(), repl_version,
        workspace_fingerprint: base_ws_fp, profile: norm_profile, protocol: launch_spec.protocol.to_string(),
        lake_lean_options: lake_opts_json, pins_obj: serde_json::Value::Object(pins_full),
    };
    (pins, effective_cache_ws_fp)
}

pub fn random_hex(n_bytes: usize) -> String {
    static FALLBACK_SEQ: AtomicU64 = AtomicU64::new(1);
    let mut buf = vec![0u8; n_bytes];
    if getrandom::getrandom(&mut buf).is_err() {
        let mut h = blake3::Hasher::new();
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or(Duration::ZERO)
            .as_nanos();
        h.update(&nanos.to_le_bytes());
        h.update(&std::process::id().to_le_bytes());
        h.update(&FALLBACK_SEQ.fetch_add(1, Ordering::Relaxed).to_le_bytes());
        h.finalize_xof().fill(&mut buf);
    }
    hex_encode(&buf)
}

pub fn now_unix_s() -> f64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or(Duration::ZERO).as_secs_f64()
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
        let m = serde_json::Map::from_iter([
            ("b".to_string(), serde_json::Value::Null),
            ("a".to_string(), serde_json::Value::String("x".to_string())),
        ]);
        assert_eq!(format_python_sorted_json(&serde_json::Value::Object(m)), "{\"a\": \"x\", \"b\": null}");
        assert_eq!(parse_cpu_list("0-2,5,4-5"), vec![0, 1, 2, 4, 5]);
    }

    #[test]
    fn test_dotenv_inline_comments_and_last_wins() {
        let txt = "\
# comment
LEAN_SERVER_PROFILE=throughput
export LEAN_SERVER_PROFILE=repro          # physical cores only
LEAN_SERVER_CACHE_ENABLED=0 # disable cache
LEAN_SERVER_SINGLEFLIGHT=0
LEAN_SERVER_API_KEY=\"secret#123\" # keep hash inside quotes
";
        let (dotenv, _) = parse_dotenv_str(txt);
        assert_eq!(dotenv.get("LEAN_SERVER_PROFILE").map(String::as_str), Some("repro"));
        assert_eq!(dotenv.get("LEAN_SERVER_CACHE_ENABLED").map(String::as_str), Some("0"));
        assert_eq!(dotenv.get("LEAN_SERVER_SINGLEFLIGHT").map(String::as_str), Some("0"));
        assert_eq!(dotenv.get("LEAN_SERVER_API_KEY").map(String::as_str), Some("secret#123"));
    }

    #[test]
    fn test_header_alias_modes() {
        for off in ["exact", "off", "no", "false", "0", "none", ""] {
            assert_eq!(parse_header_alias_mode(off), ("exact".to_string(), false));
        }
        assert_eq!(parse_header_alias_mode("mathlib-first-closure"), ("mathlib-first-closure".to_string(), true));
    }

    #[test]
    fn test_hugetext_content_addressed_and_sidecar_safety() {
        let dir = std::env::temp_dir().join(format!("max_lean_ht_test_{}_{}", std::process::id(), random_hex(4)));
        let stage = dir.join("stage");
        fs::create_dir_all(&stage).unwrap();
        let src = dir.join("repl");

        fs::write(&src, b"A").unwrap();
        let h_a = file_blake2b_hex(&src, 16).unwrap();
        let slot_a = stage.join(&h_a[..16]);
        fs::create_dir_all(&slot_a).unwrap();
        let staged_a = slot_a.join("repl");
        let sidecar_a = slot_a.join("repl.src_b2b");
        fs::write(&staged_a, b"A-opt").unwrap();
        let h_a_opt = file_blake2b_hex(&staged_a, 16).unwrap();
        fs::write(&sidecar_a, format!("{h_a} {h_a_opt}\n")).unwrap();

        // Valid 2-token sidecar accepts BOLT-optimized A-opt in content-addressed slot.
        let (p1, ok1) = resolve_hugetext_path(&src, stage.to_str().unwrap(), "", false);
        assert!(ok1 && p1 == staged_a && fs::read(&p1).unwrap() == b"A-opt");

        // Staging B writes into a distinct content-addressed directory without clobbering A-opt!
        fs::write(&src, b"B").unwrap();
        let h_b = file_blake2b_hex(&src, 16).unwrap();
        let (p2, ok2) = resolve_hugetext_path(&src, stage.to_str().unwrap(), "", false);
        assert!(ok2 && p2 == stage.join(&h_b[..16]).join("repl") && fs::read(&p2).unwrap() == b"B");
        assert_eq!(fs::read(&staged_a).unwrap(), b"A-opt");

        // Rollback A -> B -> A uses A's own slot cleanly (never B).
        fs::write(&src, b"A").unwrap();
        let (p3, ok3) = resolve_hugetext_path(&src, stage.to_str().unwrap(), "", false);
        assert!(ok3 && p3 == staged_a && fs::read(&p3).unwrap() == b"A-opt");

        // Corrupt staged file with stale sidecar is rejected and atomically re-staged.
        fs::write(&staged_a, b"CORRUPT").unwrap();
        let (p4, ok4) = resolve_hugetext_path(&src, stage.to_str().unwrap(), "", false);
        assert!(ok4 && fs::read(&p4).unwrap() == b"A");

        // Missing sidecar fails closed and re-stages with fresh 2-token sidecar.
        let _ = fs::remove_file(&sidecar_a);
        fs::write(&staged_a, b"STALE").unwrap();
        let (p5, ok5) = resolve_hugetext_path(&src, stage.to_str().unwrap(), "", false);
        assert!(ok5 && fs::read(&p5).unwrap() == b"A" && sidecar_a.is_file());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_invalid_default_options_rejected() {
        let mut s = Settings::load();
        s.default_options_raw = r#"{"bad-name": 1}"#.to_string();
        assert!(s.resolve_default_options().is_err());
        s.default_options_raw = r#"{"warn.sorry": false}"#.to_string();
        assert!(s.resolve_default_options().is_err());
        s.default_options_raw = r#"{"autoImplicit": false}"#.to_string();
        assert_eq!(s.resolve_default_options().unwrap().get("autoImplicit"), Some(&OptionValue::Bool(false)));
    }
}
