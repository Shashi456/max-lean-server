use std::collections::VecDeque;
use std::fmt;
use std::process::Stdio;
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use memchr::memchr;
use parking_lot::Mutex;
use regex::Regex;
use serde::de::{Deserialize, Deserializer, MapAccess, Visitor};
use serde_json::value::RawValue;
use tokio::io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader};
use tokio::process::{Child, ChildStdin, ChildStdout, Command};

#[cfg(unix)]
use std::os::unix::io::{AsRawFd, FromRawFd, OwnedFd};

use crate::env_probe::{random_hex, set_process_tree_affinity, ReplLaunchSpec};

pub const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;
const FAILURE_GOALS_BUDGET_BYTES: usize = 65_536;

fn soft_cancel_unsafe_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?:#eval\b|\brun_elab\b|\brun_cmd\b|\bIO\.Process\b|\bIO\.FS\b|\bunsafe\b|\bextern\b|\binitialize\b|\bbuiltin_initialize\b)")
            .expect("valid soft-cancel regex")
    })
}

#[derive(Debug)]
pub enum ReplError {
    Timeout(String),
    LimitOverrun(String),
    StaleFrame(String),
    ProtocolViolation(String),
    ProcessDied(String),
    Io(String),
}

impl fmt::Display for ReplError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Timeout(s)
            | Self::LimitOverrun(s)
            | Self::StaleFrame(s)
            | Self::ProtocolViolation(s)
            | Self::ProcessDied(s)
            | Self::Io(s) => f.write_str(s),
        }
    }
}

impl std::error::Error for ReplError {}

#[derive(Debug)]
pub struct TopLevelRawObject {
    pub fields: Vec<(String, Box<RawValue>)>,
}

impl<'de> Deserialize<'de> for TopLevelRawObject {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct ObjVisitor;
        impl<'de> Visitor<'de> for ObjVisitor {
            type Value = TopLevelRawObject;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON object")
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: MapAccess<'de>,
            {
                let mut fields = Vec::with_capacity(map.size_hint().unwrap_or(6));
                while let Some((k, v)) = map.next_entry::<String, Box<RawValue>>()? {
                    fields.push((k, v));
                }
                Ok(TopLevelRawObject { fields })
            }
        }
        deserializer.deserialize_map(ObjVisitor)
    }
}

struct ParsedFrame {
    rid: Option<String>,
    env: Option<i64>,
    cancelled: bool,
    dirty: bool,
    stripped_json: Vec<u8>,
}

fn parse_and_strip_frame(raw_line: &[u8]) -> Result<ParsedFrame, ReplError> {
    let obj: TopLevelRawObject = serde_json::from_slice(raw_line)
        .map_err(|e| ReplError::ProtocolViolation(format!("Malformed JSON from REPL: {e}")))?;

    let mut rid: Option<String> = None;
    let mut env: Option<i64> = None;
    let mut cancelled = false;
    let mut dirty = false;

    let mut out = Vec::with_capacity(raw_line.len());
    out.push(b'{');
    let mut first = true;

    for (k, v) in &obj.fields {
        let raw = v.get();
        match k.as_str() {
            "rid" => {
                rid = serde_json::from_str::<String>(raw).ok();
                continue;
            }
            "env" => {
                env = serde_json::from_str::<u64>(raw)
                    .ok()
                    .and_then(|u| i64::try_from(u).ok());
            }
            "cancelled" => {
                cancelled |= raw.trim() == "true";
            }
            "dirty" => {
                dirty |= raw.trim() == "true";
            }
            _ => {}
        }
        if !first {
            out.push(b',');
        }
        first = false;
        let key_json = serde_json::to_string(k).unwrap_or_else(|_| "\"\"".to_string());
        out.extend_from_slice(key_json.as_bytes());
        out.push(b':');
        out.extend_from_slice(raw.as_bytes());
    }
    out.push(b'}');

    Ok(ParsedFrame {
        rid,
        env,
        cancelled,
        dirty,
        stripped_json: out,
    })
}

pub fn project_failure_goals_from_infotree(raw_json: &[u8]) -> Vec<u8> {
    let Ok(mut val) = serde_json::from_slice::<serde_json::Value>(raw_json) else {
        return raw_json.to_vec();
    };
    let Some(obj) = val.as_object_mut() else {
        return raw_json.to_vec();
    };

    let mut err_lines: Vec<i64> = Vec::new();
    if let Some(msgs) = obj.get("messages").and_then(|v| v.as_array()) {
        for m in msgs {
            if m.get("severity")
                .and_then(|v| v.as_str())
                .map_or(false, |s| s.eq_ignore_ascii_case("error"))
            {
                if let Some(ln) = m
                    .get("pos")
                    .and_then(|p| p.get("line"))
                    .and_then(|l| l.as_i64())
                {
                    err_lines.push(ln);
                }
            }
        }
    }

    if err_lines.is_empty() {
        obj.insert("infotree".to_string(), serde_json::Value::Array(Vec::new()));
        return serde_json::to_vec(&val).unwrap_or_else(|_| raw_json.to_vec());
    }

    let mut collected: Vec<serde_json::Value> = Vec::new();
    let mut budget = FAILURE_GOALS_BUDGET_BYTES;

    if let Some(tree) = obj.get("infotree") {
        collect_tactic_nodes(tree, &err_lines, &mut collected, &mut budget);
    }

    obj.insert("infotree".to_string(), serde_json::Value::Array(collected));
    serde_json::to_vec(&val).unwrap_or_else(|_| raw_json.to_vec())
}

fn collect_tactic_nodes(
    node: &serde_json::Value,
    err_lines: &[i64],
    out: &mut Vec<serde_json::Value>,
    budget: &mut usize,
) {
    if *budget == 0 || out.len() >= 16 {
        return;
    }
    match node {
        serde_json::Value::Array(arr) => {
            for item in arr {
                collect_tactic_nodes(item, err_lines, out, budget);
                if *budget == 0 || out.len() >= 16 {
                    break;
                }
            }
        }
        serde_json::Value::Object(map) => {
            let inner = map.get("node").unwrap_or(node);
            if let Some(in_obj) = inner.as_object() {
                if in_obj.contains_key("goalsBefore") || in_obj.contains_key("goalsAfter") {
                    let stx_line = in_obj
                        .get("stx")
                        .and_then(|s| s.get("range"))
                        .and_then(|r| r.get("start"))
                        .and_then(|p| p.get("line"))
                        .and_then(|l| l.as_i64());
                    let matches_line = match stx_line {
                        Some(ln) => err_lines.iter().any(|&el| (el - ln).abs() <= 3),
                        None => true,
                    };
                    if matches_line {
                        let mut slim = serde_json::Map::new();
                        if let Some(k) = map.get("kind") {
                            slim.insert("kind".to_string(), k.clone());
                        } else {
                            slim.insert(
                                "kind".to_string(),
                                serde_json::Value::String("TacticInfo".to_string()),
                            );
                        }
                        let mut node_slim = serde_json::Map::new();
                        for key in ["goalsBefore", "goalsAfter", "stx"] {
                            if let Some(v) = in_obj.get(key) {
                                node_slim.insert(key.to_string(), truncate_json_strings(v, 4096));
                            }
                        }
                        slim.insert("node".to_string(), serde_json::Value::Object(node_slim));
                        let candidate = serde_json::Value::Object(slim);
                        let sz = serde_json::to_vec(&candidate).map_or(0, |b| b.len());
                        if sz <= *budget {
                            *budget -= sz;
                            out.push(candidate);
                        }
                    }
                }
            }
            if let Some(children) = map.get("children") {
                collect_tactic_nodes(children, err_lines, out, budget);
            }
        }
        _ => {}
    }
}

fn truncate_json_strings(v: &serde_json::Value, max_bytes: usize) -> serde_json::Value {
    match v {
        serde_json::Value::String(s) => {
            if s.len() <= max_bytes {
                serde_json::Value::String(s.clone())
            } else {
                let mut cut = max_bytes;
                while cut > 0 && !s.is_char_boundary(cut) {
                    cut -= 1;
                }
                serde_json::Value::String(format!("{}...", &s[..cut]))
            }
        }
        serde_json::Value::Array(arr) => serde_json::Value::Array(
            arr.iter()
                .take(16)
                .map(|x| truncate_json_strings(x, max_bytes))
                .collect(),
        ),
        serde_json::Value::Object(m) => {
            let mut nm = serde_json::Map::new();
            for (k, val) in m {
                nm.insert(k.clone(), truncate_json_strings(val, max_bytes));
            }
            serde_json::Value::Object(nm)
        }
        _ => v.clone(),
    }
}

pub struct ReplWorker {
    pub uuid: String,
    pub header: String,
    pub tier: String,
    pub core_rank: Option<usize>,
    pub cpu_core: Option<usize>,
    pub max_repl_uses: i64,
    pub user_queries: i64,
    pub anon_rss_max_kb: usize,
    pub last_anon_rss_kb: usize,
    pub retire_requested: bool,
    pub protocol_violation: bool,
    pub base_env_id: Option<i64>,
    pub busy_since: Option<Instant>,
    pub last_used: Instant,
    pub warm_prefixes: VecDeque<u64>,
    pub launch_spec: Arc<ReplLaunchSpec>,
    child: Option<Child>,
    pub pid: Option<u32>,
    stdin: Option<ChildStdin>,
    stdout: Option<BufReader<ChildStdout>>,
    #[cfg(unix)]
    cancel_write_fd: Option<OwnedFd>,
    stderr_tail: Arc<Mutex<VecDeque<String>>>,
    stderr_task: Option<tokio::task::JoinHandle<()>>,
    rid_salt: String,
    rid_seq: u64,
    recent_rids: VecDeque<String>,
    last_sent_rid: Option<String>,
    rx_partial: Vec<u8>,
    cancel_signalled: bool,
    inflight_soft_safe: bool,
    consecutive_soft_cancels: u32,
    coop_cancel_enabled: bool,
}

impl ReplWorker {
    pub fn new(
        header: String,
        tier: String,
        launch_spec: Arc<ReplLaunchSpec>,
        max_repl_uses: i64,
        anon_rss_max_kb: usize,
        core_rank: Option<usize>,
        cpu_core: Option<usize>,
        coop_cancel_enabled: bool,
    ) -> Self {
        Self {
            uuid: random_hex(6),
            header,
            tier,
            core_rank,
            cpu_core,
            max_repl_uses,
            user_queries: 0,
            anon_rss_max_kb,
            last_anon_rss_kb: 0,
            retire_requested: false,
            protocol_violation: false,
            base_env_id: None,
            busy_since: None,
            last_used: Instant::now(),
            warm_prefixes: VecDeque::with_capacity(256),
            launch_spec,
            child: None,
            pid: None,
            stdin: None,
            stdout: None,
            #[cfg(unix)]
            cancel_write_fd: None,
            stderr_tail: Arc::new(Mutex::new(VecDeque::with_capacity(64))),
            stderr_task: None,
            rid_salt: random_hex(6),
            rid_seq: 0,
            recent_rids: VecDeque::with_capacity(64),
            last_sent_rid: None,
            rx_partial: Vec::with_capacity(4096),
            cancel_signalled: false,
            inflight_soft_safe: false,
            consecutive_soft_cancels: 0,
            coop_cancel_enabled,
        }
    }

    pub fn is_running(&mut self) -> bool {
        if self.protocol_violation {
            return false;
        }
        let Some(child) = self.child.as_mut() else {
            return false;
        };
        match child.try_wait() {
            Ok(None) => true,
            _ => false,
        }
    }

    pub fn is_exhausted(&self) -> bool {
        self.retire_requested
            || self.protocol_violation
            || (self.max_repl_uses >= 0 && self.user_queries >= self.max_repl_uses)
    }

    pub fn record_warm_prefix(&mut self, h_root: u64, h_full: u64) {
        for h in [h_root, h_full] {
            if h == 0 {
                continue;
            }
            if !self.warm_prefixes.contains(&h) {
                if self.warm_prefixes.len() >= 256 {
                    self.warm_prefixes.pop_front();
                }
                self.warm_prefixes.push_back(h);
            }
        }
    }

    pub fn has_warm_prefix(&self, h: u64) -> bool {
        h != 0 && self.warm_prefixes.contains(&h)
    }

    pub fn sample_anon_rss_kb(&mut self) -> usize {
        #[cfg(target_os = "linux")]
        if let Some(pid) = self.pid {
            if let Ok(txt) = std::fs::read_to_string(format!("/proc/{pid}/statm")) {
                let mut parts = txt.split_whitespace();
                let _size = parts.next();
                let rss_pages = parts.next().and_then(|s| s.parse::<usize>().ok()).unwrap_or(0);
                let shared_pages = parts.next().and_then(|s| s.parse::<usize>().ok()).unwrap_or(0);
                let page_kb = (unsafe { libc::sysconf(libc::_SC_PAGESIZE) }.max(4096) as usize) / 1024;
                let anon_kb = rss_pages.saturating_sub(shared_pages) * page_kb;
                self.last_anon_rss_kb = anon_kb;
                if self.anon_rss_max_kb > 0 && anon_kb >= self.anon_rss_max_kb {
                    self.retire_requested = true;
                }
                return anon_kb;
            }
        }
        self.last_anon_rss_kb
    }

    pub fn stderr_snapshot(&self) -> String {
        let g = self.stderr_tail.lock();
        g.iter().cloned().collect::<Vec<_>>().join(" | ")
    }

    pub async fn start(&mut self) -> Result<(), ReplError> {
        let spec = &self.launch_spec;
        let mut repl_args: Vec<String> = Vec::new();
        if spec.caps.ndjson {
            repl_args.push("--ndjson".to_string());
        }
        let is_long_lived_mathlib =
            matches!(self.tier.as_str(), "mathlib" | "standby" | "burst_mathlib");
        if spec.caps.leak_env && is_long_lived_mathlib {
            repl_args.push("--leak-env".to_string());
        }
        if spec.caps.prefix_cache && !spec.use_prefix_cache {
            repl_args.push("--prefix-cache-docs".to_string());
            repl_args.push("0".to_string());
        }
        if spec.caps.native_tactics {
            for so in &spec.dynlib_paths {
                repl_args.push("--load-dynlib".to_string());
                repl_args.push(so.to_string_lossy().to_string());
            }
        }

        let mut cmd = if !spec.bwrap_prefix.is_empty() {
            let mut c = Command::new(&spec.bwrap_prefix[0]);
            c.args(&spec.bwrap_prefix[1..]);
            c.arg(&spec.repl_path);
            c.args(&repl_args);
            c
        } else if spec.use_taskset && self.cpu_core.is_some() {
            let core = self.cpu_core.unwrap_or(0);
            let mut c = Command::new("taskset");
            c.arg("-c").arg(core.to_string());
            c.arg(&spec.repl_path);
            c.args(&repl_args);
            c
        } else {
            let mut c = Command::new(&spec.repl_path);
            c.args(&repl_args);
            c
        };

        cmd.current_dir(&spec.project_dir);
        cmd.env_clear();
        cmd.envs(&spec.env);
        cmd.stdin(Stdio::piped());
        cmd.stdout(Stdio::piped());
        cmd.stderr(Stdio::piped());
        cmd.kill_on_drop(true);

        #[cfg(unix)]
        {
            cmd.process_group(0);
        }

        #[cfg(unix)]
        let mut cancel_pipe_pair: Option<(OwnedFd, OwnedFd)> = None;

        #[cfg(unix)]
        if spec.caps.cancel_fd && spec.bwrap_prefix.is_empty() && self.coop_cancel_enabled {
            let mut fds = [0i32; 2];
            #[cfg(target_os = "linux")]
            let pipe_rc = unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) };
            #[cfg(not(target_os = "linux"))]
            let pipe_rc = unsafe {
                let rc = libc::pipe(fds.as_mut_ptr());
                if rc == 0 {
                    libc::fcntl(fds[0], libc::F_SETFD, libc::FD_CLOEXEC);
                    libc::fcntl(fds[1], libc::F_SETFD, libc::FD_CLOEXEC);
                }
                rc
            };
            if pipe_rc == 0 {
                unsafe {
                    let flags = libc::fcntl(fds[1], libc::F_GETFL, 0);
                    if flags >= 0 {
                        libc::fcntl(fds[1], libc::F_SETFL, flags | libc::O_NONBLOCK);
                    }
                }
                let r_fd = unsafe { OwnedFd::from_raw_fd(fds[0]) };
                let w_fd = unsafe { OwnedFd::from_raw_fd(fds[1]) };
                let r_raw = r_fd.as_raw_fd();
                cmd.env("LEAN_REPL_CANCEL_FD", "3");
                unsafe {
                    cmd.pre_exec(move || {
                        if r_raw == 3 {
                            if libc::fcntl(3, libc::F_SETFD, 0) < 0 {
                                return Err(std::io::Error::last_os_error());
                            }
                        } else if libc::dup2(r_raw, 3) < 0 {
                            return Err(std::io::Error::last_os_error());
                        }
                        Ok(())
                    });
                }
                cancel_pipe_pair = Some((r_fd, w_fd));
            }
        }

        let mut child = cmd
            .spawn()
            .map_err(|e| ReplError::Io(format!("Failed to spawn REPL: {e}")))?;

        #[cfg(unix)]
        if let Some((r_fd, w_fd)) = cancel_pipe_pair {
            drop(r_fd);
            self.cancel_write_fd = Some(w_fd);
        }

        self.pid = child.id();
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| ReplError::Io("Missing child stdin".to_string()))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| ReplError::Io("Missing child stdout".to_string()))?;
        let stderr = child.stderr.take();

        #[cfg(target_os = "linux")]
        {
            for fd in [stdin.as_raw_fd(), stdout.as_raw_fd()] {
                unsafe {
                    if libc::fcntl(fd, libc::F_SETPIPE_SZ, 262_144 as libc::c_int) < 0 {
                        libc::fcntl(fd, libc::F_SETPIPE_SZ, 131_072 as libc::c_int);
                    }
                }
            }
            if let Some(pid) = self.pid {
                let _ = std::fs::write(format!("/proc/{pid}/oom_score_adj"), b"500");
                if let Some(core) = self.cpu_core {
                    set_process_tree_affinity(pid, &[core]);
                } else if !self.launch_spec.worker_cpus.is_empty() {
                    set_process_tree_affinity(pid, &self.launch_spec.worker_cpus);
                }
            }
        }

        if let Some(mut se) = stderr {
            let tail = Arc::clone(&self.stderr_tail);
            self.stderr_task = Some(tokio::spawn(async move {
                let mut buf = [0u8; 4096];
                let mut carry = Vec::with_capacity(512);
                loop {
                    match se.read(&mut buf).await {
                        Ok(0) | Err(_) => break,
                        Ok(n) => {
                            for &b in &buf[..n] {
                                if b == b'\n' || carry.len() >= 512 {
                                    let s = String::from_utf8_lossy(&carry);
                                    let trimmed = s.trim();
                                    if !trimmed.is_empty() {
                                        let mut g = tail.lock();
                                        if g.len() >= 64 {
                                            g.pop_front();
                                        }
                                        g.push_back(trimmed.to_string());
                                    }
                                    carry.clear();
                                } else {
                                    carry.push(b);
                                }
                            }
                        }
                    }
                }
                if !carry.is_empty() {
                    let s = String::from_utf8_lossy(&carry);
                    let trimmed = s.trim();
                    if !trimmed.is_empty() {
                        let mut g = tail.lock();
                        if g.len() >= 64 {
                            g.pop_front();
                        }
                        g.push_back(trimmed.to_string());
                    }
                }
            }));
        }

        self.stdin = Some(stdin);
        self.stdout = Some(BufReader::with_capacity(65_536, stdout));
        self.child = Some(child);
        Ok(())
    }

    pub fn has_unread_stdout_bytes(&self) -> bool {
        !self.rx_partial.is_empty()
            || self
                .stdout
                .as_ref()
                .map_or(false, |r| !r.buffer().is_empty())
    }

    fn next_rid(&mut self) -> String {
        self.rid_seq = self.rid_seq.wrapping_add(1);
        let rid = format!("{}-{}", self.rid_salt, self.rid_seq);
        if self.recent_rids.len() >= 64 {
            self.recent_rids.pop_front();
        }
        self.recent_rids.push_back(rid.clone());
        self.last_sent_rid = Some(rid.clone());
        rid
    }

    async fn read_bounded_frame(&mut self) -> Result<Vec<u8>, ReplError> {
        let ndjson = self.launch_spec.caps.ndjson;
        let stderr_tail = Arc::clone(&self.stderr_tail);
        let snap_stderr = || -> String {
            stderr_tail
                .lock()
                .iter()
                .cloned()
                .collect::<Vec<_>>()
                .join(" | ")
        };
        let reader = self
            .stdout
            .as_mut()
            .ok_or_else(|| ReplError::ProcessDied("REPL stdout closed".to_string()))?;

        if ndjson {
            loop {
                let buf = reader
                    .fill_buf()
                    .await
                    .map_err(|e| ReplError::Io(format!("REPL stdout read error: {e}")))?;
                if buf.is_empty() {
                    return Err(ReplError::ProcessDied(format!(
                        "REPL process died (EOF). stderr={}",
                        snap_stderr()
                    )));
                }
                if let Some(nl) = memchr(b'\n', buf) {
                    if self.rx_partial.len() + nl > MAX_FRAME_BYTES {
                        self.rx_partial.clear();
                        reader.consume(nl + 1);
                        return Err(ReplError::LimitOverrun(format!(
                            "REPL frame exceeded {} bytes",
                            MAX_FRAME_BYTES
                        )));
                    }
                    self.rx_partial.extend_from_slice(&buf[..nl]);
                    reader.consume(nl + 1);
                    if self.rx_partial.iter().all(|b| b.is_ascii_whitespace()) {
                        self.rx_partial.clear();
                        continue;
                    }
                    return Ok(std::mem::take(&mut self.rx_partial));
                } else {
                    let take = buf.len();
                    if self.rx_partial.len() + take > MAX_FRAME_BYTES {
                        self.rx_partial.clear();
                        reader.consume(take);
                        return Err(ReplError::LimitOverrun(format!(
                            "REPL frame exceeded {} bytes",
                            MAX_FRAME_BYTES
                        )));
                    }
                    self.rx_partial.extend_from_slice(buf);
                    reader.consume(take);
                }
            }
        } else {
            let mut line = Vec::with_capacity(1024);
            loop {
                line.clear();
                let n = reader
                    .read_until(b'\n', &mut line)
                    .await
                    .map_err(|e| ReplError::Io(format!("REPL stdout read error: {e}")))?;
                if n == 0 {
                    if !self.rx_partial.is_empty() {
                        return Ok(std::mem::take(&mut self.rx_partial));
                    }
                    return Err(ReplError::ProcessDied(format!(
                        "REPL process died (EOF). stderr={}",
                        snap_stderr()
                    )));
                }
                if line == b"\n" || line == b"\r\n" {
                    if !self.rx_partial.is_empty() {
                        return Ok(std::mem::take(&mut self.rx_partial));
                    }
                    continue;
                }
                if self.rx_partial.len() + line.len() > MAX_FRAME_BYTES {
                    self.rx_partial.clear();
                    return Err(ReplError::LimitOverrun(format!(
                        "REPL frame exceeded {} bytes",
                        MAX_FRAME_BYTES
                    )));
                }
                self.rx_partial.extend_from_slice(&line);
            }
        }
    }

    pub async fn send_command(
        &mut self,
        cmd_code: &str,
        timeout_s: f64,
        infotree: Option<&str>,
        force_no_env: bool,
        is_user_query: bool,
    ) -> Result<(Vec<u8>, f64, Option<i64>), ReplError> {
        let t0 = Instant::now();
        let deadline = t0 + Duration::from_secs_f64(timeout_s.max(0.05));
        let ndjson = self.launch_spec.caps.ndjson;
        let use_rid = self.launch_spec.caps.rid_echo;
        let expected_rid = if use_rid { Some(self.next_rid()) } else { None };
        self.inflight_soft_safe =
            is_user_query && !soft_cancel_unsafe_re().is_match(cmd_code);

        let mut payload = serde_json::Map::new();
        payload.insert(
            "cmd".to_string(),
            serde_json::Value::String(cmd_code.to_string()),
        );
        if !force_no_env {
            if let Some(env_id) = self.base_env_id {
                payload.insert("env".to_string(), serde_json::Value::from(env_id));
                if is_user_query {
                    if self.launch_spec.caps.ephemeral {
                        payload.insert("ephemeral".to_string(), serde_json::Value::Bool(true));
                    } else {
                        payload.insert("gc".to_string(), serde_json::Value::Bool(true));
                    }
                }
            } else if is_user_query {
                self.protocol_violation = true;
                return Err(ReplError::ProtocolViolation(
                    "REPL worker missing initialized base_env_id".to_string(),
                ));
            }
        }
        let needs_client_fg_projection =
            infotree == Some("failure_goals") && !self.launch_spec.caps.failure_goals_native;
        if let Some(it) = infotree {
            let wire_it = if needs_client_fg_projection {
                "tactics"
            } else {
                it
            };
            payload.insert(
                "infotree".to_string(),
                serde_json::Value::String(wire_it.to_string()),
            );
        }
        if let Some(ref rid) = expected_rid {
            payload.insert("rid".to_string(), serde_json::Value::String(rid.clone()));
        }

        let mut wire = serde_json::to_vec(&serde_json::Value::Object(payload))
            .map_err(|e| ReplError::Io(format!("Failed to serialize REPL payload: {e}")))?;
        if ndjson {
            wire.push(b'\n');
        } else {
            wire.extend_from_slice(b"\n\n");
        }

        let stdin = self
            .stdin
            .as_mut()
            .ok_or_else(|| ReplError::ProcessDied("REPL stdin closed".to_string()))?;
        let write_rem = deadline
            .saturating_duration_since(Instant::now())
            .max(Duration::from_millis(50));
        tokio::time::timeout(write_rem, stdin.write_all(&wire))
            .await
            .map_err(|_| {
                ReplError::Timeout(format!(
                    "Lean REPL stdin write timed out in {timeout_s:?} seconds"
                ))
            })?
            .map_err(|e| ReplError::ProcessDied(format!("REPL stdin write failed: {e}")))?;
        let flush_rem = deadline
            .saturating_duration_since(Instant::now())
            .max(Duration::from_millis(50));
        tokio::time::timeout(flush_rem, stdin.flush())
            .await
            .map_err(|_| {
                ReplError::Timeout(format!(
                    "Lean REPL stdin flush timed out in {timeout_s:?} seconds"
                ))
            })?
            .map_err(|e| ReplError::ProcessDied(format!("REPL stdin flush failed: {e}")))?;

        let frame = loop {
            let rem = deadline.saturating_duration_since(Instant::now());
            if rem.is_zero() {
                return Err(ReplError::Timeout(format!(
                    "Lean REPL command timed out in {timeout_s:?} seconds"
                )));
            }
            let raw = tokio::time::timeout(rem, self.read_bounded_frame())
                .await
                .map_err(|_| {
                    ReplError::Timeout(format!(
                        "Lean REPL command timed out in {timeout_s:?} seconds"
                    ))
                })??;

            let parsed = match parse_and_strip_frame(&raw) {
                Ok(p) => p,
                Err(e) => {
                    self.protocol_violation = true;
                    return Err(e);
                }
            };
            if let Some(ref exp) = expected_rid {
                match parsed.rid.as_deref() {
                    Some(got) if got == exp => break parsed,
                    Some(got) if self.recent_rids.iter().any(|r| r == got) => {
                        self.retire_requested = true;
                        return Err(ReplError::StaleFrame(
                            "Stale REPL frame received on active query".to_string(),
                        ));
                    }
                    _ => {
                        self.protocol_violation = true;
                        return Err(ReplError::ProtocolViolation(
                            "REPL protocol violation: frame rid mismatch".to_string(),
                        ));
                    }
                }
            } else {
                break parsed;
            }
        };

        self.inflight_soft_safe = false;
        if frame.dirty || frame.cancelled {
            self.retire_requested = true;
            if is_user_query {
                return Err(ReplError::StaleFrame(
                    "REPL returned dirty/cancelled frame on active query".to_string(),
                ));
            }
        } else if is_user_query {
            self.consecutive_soft_cancels = 0;
        }
        if is_user_query {
            self.user_queries += 1;
            if self.user_queries % 4 == 0 {
                self.sample_anon_rss_kb();
            }
        } else if self.base_env_id.is_none() && frame.env.is_some() {
            self.base_env_id = frame.env;
        }
        self.last_used = Instant::now();
        let elapsed_s = t0.elapsed().as_secs_f64();

        let final_json = if needs_client_fg_projection {
            project_failure_goals_from_infotree(&frame.stripped_json)
        } else {
            frame.stripped_json
        };
        Ok((final_json, elapsed_s, frame.env))
    }

    pub fn can_attempt_soft_cancel(&mut self) -> bool {
        #[cfg(unix)]
        {
            self.coop_cancel_enabled
                && self.inflight_soft_safe
                && self.consecutive_soft_cancels < 2
                && self.last_sent_rid.is_some()
                && self.cancel_write_fd.is_some()
                && self.launch_spec.caps.ndjson
                && self.launch_spec.caps.ephemeral
                && self.base_env_id.is_some()
                && !self.protocol_violation
                && !self.retire_requested
                && self.is_running()
        }
        #[cfg(not(unix))]
        {
            false
        }
    }

    pub fn send_cancel_signal(&mut self) -> bool {
        #[cfg(unix)]
        {
            let Some(ref fd) = self.cancel_write_fd else {
                return false;
            };
            let Some(ref rid) = self.last_sent_rid else {
                return false;
            };
            let Ok(rid_json) = serde_json::to_string(rid) else {
                return false;
            };
            let msg = format!("{{\"op\":\"cancel\",\"rid\":{rid_json}}}\n");
            let bytes = msg.as_bytes();
            let mut written = 0usize;
            while written < bytes.len() {
                let rc = unsafe {
                    libc::write(
                        fd.as_raw_fd(),
                        bytes[written..].as_ptr().cast::<libc::c_void>(),
                        bytes.len() - written,
                    )
                };
                if rc > 0 {
                    written += rc as usize;
                } else {
                    return false;
                }
            }
            self.cancel_signalled = true;
            true
        }
        #[cfg(not(unix))]
        {
            false
        }
    }

    pub async fn await_soft_cancel_drain(&mut self, grace: Duration) -> bool {
        if !self.cancel_signalled {
            return false;
        }
        self.cancel_signalled = false;
        let deadline = Instant::now() + grace;
        let target_rid = self.last_sent_rid.clone();

        let drained = loop {
            let rem = deadline.saturating_duration_since(Instant::now());
            if rem.is_zero() {
                return false;
            }
            let Ok(Ok(raw)) = tokio::time::timeout(rem, self.read_bounded_frame()).await else {
                return false;
            };
            let Ok(parsed) = parse_and_strip_frame(&raw) else {
                self.protocol_violation = true;
                return false;
            };
            if parsed.dirty {
                return false;
            }
            if target_rid.is_some() && parsed.rid != target_rid {
                if let Some(ref got) = parsed.rid {
                    if self.recent_rids.iter().any(|r| r == got) {
                        continue;
                    }
                }
                self.protocol_violation = true;
                return false;
            }
            if parsed.cancelled || parsed.env == self.base_env_id {
                break true;
            }
            return false;
        };

        if !drained {
            return false;
        }
        if let Some(ref r) = self.stdout {
            if !r.buffer().is_empty() {
                return false;
            }
        }

        #[cfg(target_os = "linux")]
        if let Some(pid) = self.pid {
            let ticks0 = read_proc_cpu_ticks(pid);
            let sample_wait = Duration::from_millis(40)
                .min(grace / 4)
                .max(Duration::from_millis(8));
            tokio::time::sleep(sample_wait).await;
            let ticks1 = read_proc_cpu_ticks(pid);
            let ticks_ok = match (ticks0, ticks1) {
                (Some(t0), Some(t1)) => t1.saturating_sub(t0) <= 1,
                _ => true,
            };
            if !ticks_ok || !worker_threads_quiescent(pid) {
                return false;
            }
        }

        let prior_soft_cancels = self.consecutive_soft_cancels;
        let barrier_timeout = deadline
            .saturating_duration_since(Instant::now())
            .as_secs_f64()
            .max(0.15);
        match self
            .send_command("example : True := trivial", barrier_timeout, None, false, true)
            .await
        {
            Ok((bytes, _, _)) => {
                self.user_queries = self.user_queries.saturating_sub(1);
                let sum = crate::cache::summarize_lean_payload(&bytes);
                let ok = !sum.has_error && !self.retire_requested && !self.protocol_violation;
                if ok {
                    self.consecutive_soft_cancels = prior_soft_cancels.saturating_add(1);
                }
                ok
            }
            Err(_) => false,
        }
    }

    pub async fn close(&mut self) {
        self.stdin.take();
        #[cfg(unix)]
        {
            self.cancel_write_fd.take();
        }
        #[cfg(unix)]
        if let Some(live_pid) = self.child.as_ref().and_then(|c| c.id()) {
            let pgid = -(live_pid as libc::pid_t);
            unsafe {
                libc::kill(pgid, libc::SIGTERM);
            }
            if let Some(child) = self.child.as_mut() {
                if tokio::time::timeout(Duration::from_millis(150), child.wait())
                    .await
                    .is_err()
                {
                    unsafe {
                        libc::kill(pgid, libc::SIGKILL);
                    }
                    let _ = tokio::time::timeout(Duration::from_millis(200), child.wait()).await;
                }
            }
        }
        #[cfg(not(unix))]
        if let Some(child) = self.child.as_mut() {
            let _ = child.kill().await;
            let _ = child.wait().await;
        }
        self.child = None;
        self.stdout = None;
        if let Some(t) = self.stderr_task.take() {
            t.abort();
        }
    }
}

#[cfg(target_os = "linux")]
fn read_proc_cpu_ticks(pid: u32) -> Option<u64> {
    let txt = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    let idx = txt.rfind(')')?;
    let fields: Vec<&str> = txt[idx + 1..].split_whitespace().collect();
    let utime = fields.get(11)?.parse::<u64>().ok()?;
    let stime = fields.get(12)?.parse::<u64>().ok()?;
    Some(utime.saturating_add(stime))
}

#[cfg(target_os = "linux")]
fn worker_threads_quiescent(pid: u32) -> bool {
    let task_dir = format!("/proc/{pid}/task");
    let Ok(rd) = std::fs::read_dir(&task_dir) else {
        return true;
    };
    for entry in rd.flatten() {
        let stat_path = entry.path().join("stat");
        let Ok(txt) = std::fs::read_to_string(&stat_path) else {
            continue;
        };
        if let Some(idx) = txt.rfind(')') {
            let state = txt[idx + 1..].trim_start().as_bytes().first().copied();
            if state == Some(b'R') {
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_and_strip_frame_preserves_strings_containing_rid() {
        let raw = br#"{"env":0,"rid":"abc-1","messages":[{"severity":"error","data":"literal \"rid\": \"keep\""}]}"#;
        let parsed = parse_and_strip_frame(raw).unwrap();
        assert_eq!(parsed.rid.as_deref(), Some("abc-1"));
        assert_eq!(parsed.env, Some(0));
        let v: serde_json::Value = serde_json::from_slice(&parsed.stripped_json).unwrap();
        assert!(v.get("rid").is_none());
        assert_eq!(v["env"], 0);
        assert!(v["messages"][0]["data"].as_str().unwrap().contains("rid"));
    }

    #[test]
    fn test_project_failure_goals() {
        let raw = r#"{"env":0,"messages":[{"severity":"error","pos":{"line":5,"column":2},"data":"fail"}],"infotree":[{"kind":"TacticInfo","node":{"goalsBefore":["⊢ Q"],"stx":{"range":{"start":{"line":5,"column":2}}}}}]}"#.as_bytes();
        let out = project_failure_goals_from_infotree(raw);
        let v: serde_json::Value = serde_json::from_slice(&out).unwrap();
        assert_eq!(v["infotree"].as_array().unwrap().len(), 1);

        let ok_raw = r#"{"env":0,"messages":[],"infotree":[{"kind":"TacticInfo","node":{"goalsBefore":["⊢ True"]}}]}"#.as_bytes();
        let ok_out = project_failure_goals_from_infotree(ok_raw);
        let ok_v: serde_json::Value = serde_json::from_slice(&ok_out).unwrap();
        assert_eq!(ok_v["infotree"].as_array().unwrap().len(), 0);
    }
}
