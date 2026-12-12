use std::collections::VecDeque;
use std::fmt;
use std::process::Stdio;
use std::sync::Arc;
use std::time::{Duration, Instant};

use memchr::memchr;
use parking_lot::Mutex;
use serde::de::{Deserialize, Deserializer, MapAccess, Visitor};
use serde_json::value::RawValue;
use tokio::io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader};
use tokio::process::{Child, ChildStdin, ChildStdout, Command};

#[cfg(unix)]
use std::os::unix::io::{AsRawFd, FromRawFd, OwnedFd};

use crate::cache::is_effectful_or_tainted_command;
#[cfg(target_os = "linux")]
use crate::env_probe::set_process_tree_affinity;
use crate::env_probe::{random_hex, ReplLaunchSpec};

const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;
const FAILURE_GOALS_BUDGET_BYTES: usize = 65_536;

fn format_stderr(tail: &Mutex<VecDeque<String>>) -> String {
    tail.lock().iter().cloned().collect::<Vec<_>>().join(" | ")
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
            Self::Timeout(s) | Self::LimitOverrun(s) | Self::StaleFrame(s)
            | Self::ProtocolViolation(s) | Self::ProcessDied(s) | Self::Io(s) => f.write_str(s),
        }
    }
}

impl std::error::Error for ReplError {}

struct TopLevelRawObject(Vec<(String, Box<RawValue>)>);

impl<'de> Deserialize<'de> for TopLevelRawObject {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = TopLevelRawObject;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("a JSON object") }
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut fields = Vec::with_capacity(map.size_hint().unwrap_or(6));
                while let Some(pair) = map.next_entry::<String, Box<RawValue>>()? {
                    fields.push(pair);
                }
                Ok(TopLevelRawObject(fields))
            }
        }
        deserializer.deserialize_map(V)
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
    let TopLevelRawObject(fields) = serde_json::from_slice(raw_line)
        .map_err(|e| ReplError::ProtocolViolation(format!("Malformed JSON from REPL: {e}")))?;

    let (mut rid, mut env, mut cancelled, mut dirty) = (None, None, false, false);
    let (mut seen_rid, mut seen_env, mut seen_cancelled, mut seen_dirty, mut seen_message) =
        (false, false, false, false, false);
    let mut out = Vec::with_capacity(raw_line.len());
    out.push(b'{');
    let mut first = true;

    for (k, v) in &fields {
        let raw = v.get();
        match k.as_str() {
            "rid" => {
                if seen_rid {
                    return Err(ReplError::ProtocolViolation("Duplicate 'rid' field in REPL frame".to_string()));
                }
                seen_rid = true;
                let parsed_rid = serde_json::from_str::<String>(raw)
                    .map_err(|_| ReplError::ProtocolViolation("Invalid 'rid' field in REPL frame".to_string()))?;
                rid = Some(parsed_rid);
                continue;
            }
            "env" => {
                if seen_env {
                    return Err(ReplError::ProtocolViolation("Duplicate 'env' field in REPL frame".to_string()));
                }
                seen_env = true;
                let parsed_env = serde_json::from_str::<u64>(raw)
                    .ok()
                    .and_then(|u| i64::try_from(u).ok())
                    .ok_or_else(|| ReplError::ProtocolViolation("Invalid 'env' field in REPL frame".to_string()))?;
                env = Some(parsed_env);
            }
            "cancelled" => {
                if seen_cancelled {
                    return Err(ReplError::ProtocolViolation("Duplicate 'cancelled' field in REPL frame".to_string()));
                }
                seen_cancelled = true;
                cancelled = raw.trim() == "true";
            }
            "dirty" => {
                if seen_dirty {
                    return Err(ReplError::ProtocolViolation("Duplicate 'dirty' field in REPL frame".to_string()));
                }
                seen_dirty = true;
                dirty = raw.trim() == "true";
            }
            "message" => {
                if seen_message {
                    return Err(ReplError::ProtocolViolation("Duplicate 'message' field in REPL frame".to_string()));
                }
                seen_message = true;
            }
            _ => {}
        }
        if !first { out.push(b','); }
        first = false;
        let key_json = serde_json::to_string(k).unwrap_or_else(|_| "\"\"".to_string());
        out.extend_from_slice(key_json.as_bytes());
        out.push(b':');
        out.extend_from_slice(raw.as_bytes());
    }
    out.push(b'}');
    Ok(ParsedFrame { rid, env, cancelled, dirty, stripped_json: out })
}

fn project_failure_goals_from_infotree(raw_json: &[u8]) -> Vec<u8> {
    let Ok(mut val) = serde_json::from_slice::<serde_json::Value>(raw_json) else { return raw_json.to_vec() };
    let Some(obj) = val.as_object_mut() else { return raw_json.to_vec() };
    let err_lines: Vec<i64> = obj
        .get("messages")
        .and_then(serde_json::Value::as_array)
        .into_iter()
        .flatten()
        .filter(|m| m.get("severity").and_then(serde_json::Value::as_str).map_or(false, |s| s.eq_ignore_ascii_case("error")))
        .filter_map(|m| m.get("pos")?.get("line")?.as_i64())
        .collect();
    let mut collected = Vec::new();
    if !err_lines.is_empty() {
        let mut budget = FAILURE_GOALS_BUDGET_BYTES;
        if let Some(tree) = obj.get("infotree") {
            collect_tactic_nodes(tree, &err_lines, &mut collected, &mut budget);
        }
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
    if *budget == 0 || out.len() >= 16 { return; }
    match node {
        serde_json::Value::Array(arr) => {
            for item in arr {
                collect_tactic_nodes(item, err_lines, out, budget);
                if *budget == 0 || out.len() >= 16 { break; }
            }
        }
        serde_json::Value::Object(map) => {
            if let Some(in_obj) = map.get("node").unwrap_or(node).as_object() {
                if in_obj.contains_key("goalsBefore") || in_obj.contains_key("goalsAfter") {
                    let stx_line = in_obj
                        .get("stx").and_then(|s| s.get("range")).and_then(|r| r.get("start"))
                        .and_then(|p| p.get("line")).and_then(serde_json::Value::as_i64);
                    if stx_line.map_or(true, |ln| err_lines.iter().any(|&el| (el - ln).abs() <= 3)) {
                        let node_slim: serde_json::Map<String, serde_json::Value> = ["goalsBefore", "goalsAfter", "stx"]
                            .into_iter()
                            .filter_map(|k| in_obj.get(k).map(|v| (k.to_string(), truncate_json_strings(v, 4096))))
                            .collect();
                        let candidate = serde_json::json!({
                            "kind": map.get("kind").cloned().unwrap_or_else(|| serde_json::Value::String("TacticInfo".to_string())),
                            "node": node_slim,
                        });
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
        serde_json::Value::String(s) if s.len() > max_bytes => {
            let mut cut = max_bytes;
            while cut > 0 && !s.is_char_boundary(cut) { cut -= 1; }
            serde_json::Value::String(format!("{}...", &s[..cut]))
        }
        serde_json::Value::Array(arr) => serde_json::Value::Array(
            arr.iter().take(16).map(|x| truncate_json_strings(x, max_bytes)).collect(),
        ),
        serde_json::Value::Object(m) => serde_json::Value::Object(
            m.iter().map(|(k, val)| (k.clone(), truncate_json_strings(val, max_bytes))).collect(),
        ),
        _ => v.clone(),
    }
}

#[cfg(unix)]
fn make_cancel_pipe() -> Option<(OwnedFd, OwnedFd)> {
    let mut fds = [0i32; 2];
    #[cfg(target_os = "linux")]
    let rc = unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) };
    #[cfg(not(target_os = "linux"))]
    let rc = unsafe {
        let rc = libc::pipe(fds.as_mut_ptr());
        if rc == 0 {
            libc::fcntl(fds[0], libc::F_SETFD, libc::FD_CLOEXEC);
            libc::fcntl(fds[1], libc::F_SETFD, libc::FD_CLOEXEC);
        }
        rc
    };
    if rc != 0 { return None; }
    unsafe {
        let flags = libc::fcntl(fds[1], libc::F_GETFL, 0);
        if flags >= 0 { libc::fcntl(fds[1], libc::F_SETFL, flags | libc::O_NONBLOCK); }
        Some((OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])))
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
    anon_rss_max_kb: usize,
    pub last_anon_rss_kb: usize,
    pub retire_requested: bool,
    pub retired_for_rss: bool,
    pub protocol_violation: bool,
    pub base_env_id: Option<i64>,
    pub busy_since: Option<Instant>,
    pub last_used: Instant,
    warm_prefixes: VecDeque<u64>,
    launch_spec: Arc<ReplLaunchSpec>,
    child: Option<Child>,
    pub pid: Option<u32>,
    #[cfg(unix)]
    pgid: Option<i32>,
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
            uuid: random_hex(6), header, tier, core_rank, cpu_core, max_repl_uses,
            user_queries: 0, anon_rss_max_kb, last_anon_rss_kb: 0,
            retire_requested: false, retired_for_rss: false, protocol_violation: false, base_env_id: None,
            busy_since: None, last_used: Instant::now(), warm_prefixes: VecDeque::with_capacity(256),
            launch_spec, child: None, pid: None,
            #[cfg(unix)]
            pgid: None,
            stdin: None, stdout: None,
            #[cfg(unix)]
            cancel_write_fd: None,
            stderr_tail: Arc::new(Mutex::new(VecDeque::with_capacity(64))),
            stderr_task: None, rid_salt: random_hex(6), rid_seq: 0,
            recent_rids: VecDeque::with_capacity(64), last_sent_rid: None,
            rx_partial: Vec::with_capacity(4096), cancel_signalled: false,
            inflight_soft_safe: false, consecutive_soft_cancels: 0, coop_cancel_enabled,
        }
    }

    pub fn is_running(&mut self) -> bool {
        !self.protocol_violation && self.child.as_mut().map_or(false, |c| matches!(c.try_wait(), Ok(None)))
    }

    pub fn is_exhausted(&self) -> bool {
        self.retire_requested
            || self.protocol_violation
            || (self.max_repl_uses >= 0 && self.user_queries >= self.max_repl_uses)
    }

    pub fn record_warm_prefix(&mut self, h_root: u64, h_full: u64) {
        for h in [h_root, h_full] {
            if h != 0 && !self.warm_prefixes.contains(&h) {
                if self.warm_prefixes.len() >= 256 { self.warm_prefixes.pop_front(); }
                self.warm_prefixes.push_back(h);
            }
        }
    }

    pub fn has_warm_prefix(&self, h: u64) -> bool { h != 0 && self.warm_prefixes.contains(&h) }

    pub fn sample_anon_rss_kb(&mut self) -> usize {
        #[cfg(target_os = "linux")]
        if let Some(pid) = self.pid {
            if let Ok(txt) = std::fs::read_to_string(format!("/proc/{pid}/statm")) {
                let mut parts = txt.split_whitespace();
                let _ = parts.next();
                let rss = parts.next().and_then(|s| s.parse::<usize>().ok()).unwrap_or(0);
                let shared = parts.next().and_then(|s| s.parse::<usize>().ok()).unwrap_or(0);
                let page_kb = (unsafe { libc::sysconf(libc::_SC_PAGESIZE) }.max(4096) as usize) / 1024;
                self.last_anon_rss_kb = rss.saturating_sub(shared) * page_kb;
                if self.anon_rss_max_kb > 0 && self.last_anon_rss_kb >= self.anon_rss_max_kb {
                    self.retire_requested = true;
                    self.retired_for_rss = true;
                }
            }
        }
        self.last_anon_rss_kb
    }

    pub async fn start(&mut self) -> Result<(), ReplError> {
        let spec = &self.launch_spec;
        let mut repl_args = Vec::new();
        if spec.caps.ndjson { repl_args.push("--ndjson".to_string()); }
        if spec.caps.leak_env && matches!(self.tier.as_str(), "mathlib" | "standby" | "burst_mathlib") {
            repl_args.push("--leak-env".to_string());
        }
        if spec.caps.native_tactics {
            for so in &spec.dynlib_paths {
                repl_args.extend(["--load-dynlib".to_string(), so.to_string_lossy().into_owned()]);
            }
        }

        let mut cmd = if !spec.bwrap_prefix.is_empty() {
            let mut c = Command::new(&spec.bwrap_prefix[0]);
            c.args(&spec.bwrap_prefix[1..]).arg(&spec.repl_path);
            c
        } else if spec.use_taskset && self.cpu_core.is_some() {
            let mut c = Command::new("taskset");
            c.arg("-c").arg(self.cpu_core.unwrap_or(0).to_string()).arg(&spec.repl_path);
            c
        } else {
            Command::new(&spec.repl_path)
        };
        cmd.args(&repl_args)
            .current_dir(&spec.project_dir)
            .env_clear()
            .envs(&spec.env)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true);
        #[cfg(unix)]
        cmd.process_group(0);

        #[cfg(unix)]
        let cancel_pair = if spec.caps.cancel_fd && spec.bwrap_prefix.is_empty() && self.coop_cancel_enabled {
            make_cancel_pipe().map(|(r_fd, w_fd)| {
                let r_raw = r_fd.as_raw_fd();
                cmd.env("LEAN_REPL_CANCEL_FD", "3");
                unsafe {
                    cmd.pre_exec(move || {
                        let rc = if r_raw == 3 { libc::fcntl(3, libc::F_SETFD, 0) } else { libc::dup2(r_raw, 3) };
                        if rc < 0 { Err(std::io::Error::last_os_error()) } else { Ok(()) }
                    });
                }
                (r_fd, w_fd)
            })
        } else {
            None
        };

        let mut child = cmd.spawn().map_err(|e| ReplError::Io(format!("Failed to spawn REPL: {e}")))?;
        #[cfg(unix)]
        if let Some((r_fd, w_fd)) = cancel_pair {
            drop(r_fd);
            self.cancel_write_fd = Some(w_fd);
        }

        self.pid = child.id();
        #[cfg(unix)]
        {
            self.pgid = self.pid.and_then(|p| i32::try_from(p).ok());
        }
        let stdin = child.stdin.take().ok_or_else(|| ReplError::Io("Missing child stdin".to_string()))?;
        let stdout = child.stdout.take().ok_or_else(|| ReplError::Io("Missing child stdout".to_string()))?;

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

        if let Some(mut se) = child.stderr.take() {
            let tail = Arc::clone(&self.stderr_tail);
            self.stderr_task = Some(tokio::spawn(async move {
                let push = |carry: &mut Vec<u8>| {
                    let s = String::from_utf8_lossy(carry);
                    if !s.trim().is_empty() {
                        let mut g = tail.lock();
                        if g.len() >= 64 { g.pop_front(); }
                        g.push_back(s.trim().to_string());
                    }
                    carry.clear();
                };
                let (mut buf, mut carry) = ([0u8; 4096], Vec::with_capacity(512));
                while let Ok(n) = se.read(&mut buf).await {
                    if n == 0 { break; }
                    for &b in &buf[..n] {
                        if b == b'\n' || carry.len() >= 512 { push(&mut carry); } else { carry.push(b); }
                    }
                }
                if !carry.is_empty() { push(&mut carry); }
            }));
        }

        self.stdin = Some(stdin);
        self.stdout = Some(BufReader::with_capacity(65_536, stdout));
        self.child = Some(child);
        Ok(())
    }

    pub fn has_unread_stdout_bytes(&self) -> bool {
        !self.rx_partial.is_empty() || self.stdout.as_ref().map_or(false, |r| !r.buffer().is_empty())
    }

    fn next_rid(&mut self) -> String {
        self.rid_seq = self.rid_seq.wrapping_add(1);
        let rid = format!("{}-{}", self.rid_salt, self.rid_seq);
        if self.recent_rids.len() >= 64 { self.recent_rids.pop_front(); }
        self.recent_rids.push_back(rid.clone());
        self.last_sent_rid = Some(rid.clone());
        rid
    }

    async fn read_bounded_frame(&mut self) -> Result<Vec<u8>, ReplError> {
        let (ndjson, stderr_tail) = (self.launch_spec.caps.ndjson, Arc::clone(&self.stderr_tail));
        let reader = self.stdout.as_mut().ok_or_else(|| ReplError::ProcessDied("REPL stdout closed".to_string()))?;
        let overrun = || ReplError::LimitOverrun(format!("REPL frame exceeded {MAX_FRAME_BYTES} bytes"));
        let eof_err = || ReplError::ProcessDied(format!("REPL process died (EOF). stderr={}", format_stderr(&stderr_tail)));

        if ndjson {
            loop {
                let buf = reader.fill_buf().await.map_err(|e| ReplError::Io(format!("REPL stdout read error: {e}")))?;
                if buf.is_empty() { return Err(eof_err()); }
                let (copy_len, consume_len, complete) = match memchr(b'\n', buf) {
                    Some(nl) => (nl, nl + 1, true),
                    None => (buf.len(), buf.len(), false),
                };
                if self.rx_partial.len() + copy_len > MAX_FRAME_BYTES {
                    self.rx_partial.clear();
                    reader.consume(consume_len);
                    return Err(overrun());
                }
                self.rx_partial.extend_from_slice(&buf[..copy_len]);
                reader.consume(consume_len);
                if complete {
                    if self.rx_partial.iter().all(u8::is_ascii_whitespace) {
                        self.rx_partial.clear();
                        continue;
                    }
                    return Ok(std::mem::take(&mut self.rx_partial));
                }
            }
        }

        let mut line = Vec::with_capacity(1024);
        loop {
            line.clear();
            let n = reader.read_until(b'\n', &mut line).await.map_err(|e| ReplError::Io(format!("REPL stdout read error: {e}")))?;
            if n == 0 {
                return if !self.rx_partial.is_empty() { Ok(std::mem::take(&mut self.rx_partial)) } else { Err(eof_err()) };
            }
            if line == b"\n" || line == b"\r\n" {
                if !self.rx_partial.is_empty() { return Ok(std::mem::take(&mut self.rx_partial)); }
                continue;
            }
            if self.rx_partial.len() + line.len() > MAX_FRAME_BYTES {
                self.rx_partial.clear();
                return Err(overrun());
            }
            self.rx_partial.extend_from_slice(&line);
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
        self.send_command_inner(cmd_code, timeout_s, infotree, force_no_env, is_user_query, false).await
    }

    pub async fn send_internal_probe(
        &mut self,
        cmd_code: &str,
        timeout_s: f64,
    ) -> Result<(Vec<u8>, f64, Option<i64>), ReplError> {
        self.send_command_inner(cmd_code, timeout_s, None, false, true, true).await
    }

    async fn send_command_inner(
        &mut self,
        cmd_code: &str,
        timeout_s: f64,
        infotree: Option<&str>,
        force_no_env: bool,
        is_user_query: bool,
        is_internal_probe: bool,
    ) -> Result<(Vec<u8>, f64, Option<i64>), ReplError> {
        let t0 = Instant::now();
        let deadline = t0 + Duration::from_secs_f64(timeout_s.max(0.05));
        let expected_rid = self.launch_spec.caps.rid_echo.then(|| self.next_rid());
        let tainted = is_user_query && !is_internal_probe && is_effectful_or_tainted_command(cmd_code);
        if tainted {
            self.retire_requested = true;
        }
        self.inflight_soft_safe = is_user_query && !tainted;

        let mut payload = serde_json::Map::from_iter([
            ("cmd".to_string(), serde_json::Value::String(cmd_code.to_string())),
        ]);
        let mut expected_ephemeral_env: Option<i64> = None;
        if !force_no_env {
            if let Some(env_id) = self.base_env_id {
                payload.insert("env".to_string(), serde_json::Value::from(env_id));
                if is_user_query {
                    let key = if self.launch_spec.caps.ephemeral {
                        expected_ephemeral_env = Some(env_id);
                        "ephemeral"
                    } else {
                        "gc"
                    };
                    payload.insert(key.to_string(), serde_json::Value::Bool(true));
                }
            } else if is_user_query {
                self.protocol_violation = true;
                return Err(ReplError::ProtocolViolation("REPL worker missing initialized base_env_id".to_string()));
            }
        }
        let needs_fg_proj = infotree == Some("failure_goals") && !self.launch_spec.caps.failure_goals_native;
        if let Some(it) = infotree {
            payload.insert("infotree".to_string(), serde_json::Value::String(if needs_fg_proj { "tactics" } else { it }.to_string()));
        }
        if let Some(ref rid) = expected_rid {
            payload.insert("rid".to_string(), serde_json::Value::String(rid.clone()));
        }

        let mut wire = serde_json::to_vec(&serde_json::Value::Object(payload))
            .map_err(|e| ReplError::Io(format!("Failed to serialize REPL payload: {e}")))?;
        wire.extend_from_slice(if self.launch_spec.caps.ndjson { b"\n" } else { b"\n\n" });

        let stdin = self.stdin.as_mut().ok_or_else(|| ReplError::ProcessDied("REPL stdin closed".to_string()))?;
        let io_rem = deadline.saturating_duration_since(Instant::now()).max(Duration::from_millis(50));
        tokio::time::timeout(io_rem, async {
            stdin.write_all(&wire).await?;
            stdin.flush().await
        })
        .await
        .map_err(|_| ReplError::Timeout(format!("Lean REPL stdin write timed out in {timeout_s:?} seconds")))?
        .map_err(|e| ReplError::ProcessDied(format!("REPL stdin write failed: {e}")))?;

        let frame = loop {
            let rem = deadline.saturating_duration_since(Instant::now());
            if rem.is_zero() {
                return Err(ReplError::Timeout(format!("Lean REPL command timed out in {timeout_s:?} seconds")));
            }
            let raw = tokio::time::timeout(rem, self.read_bounded_frame())
                .await
                .map_err(|_| ReplError::Timeout(format!("Lean REPL command timed out in {timeout_s:?} seconds")))??;
            let parsed = parse_and_strip_frame(&raw).map_err(|e| { self.protocol_violation = true; e })?;
            let Some(ref exp) = expected_rid else { break parsed };
            match parsed.rid.as_deref() {
                Some(got) if got == exp => break parsed,
                Some(got) if self.recent_rids.iter().any(|r| r == got) => {
                    self.retire_requested = true;
                    return Err(ReplError::StaleFrame("Stale REPL frame received on active query".to_string()));
                }
                _ => {
                    self.protocol_violation = true;
                    return Err(ReplError::ProtocolViolation("REPL protocol violation: frame rid mismatch".to_string()));
                }
            }
        };

        self.inflight_soft_safe = false;
        if frame.dirty || frame.cancelled {
            self.retire_requested = true;
            if is_user_query {
                return Err(ReplError::StaleFrame("REPL returned dirty/cancelled frame on active query".to_string()));
            }
        } else if let (Some(expected_env), Some(got_env)) = (expected_ephemeral_env, frame.env) {
            if got_env != expected_env {
                self.protocol_violation = true;
                self.retire_requested = true;
                return Err(ReplError::ProtocolViolation(format!(
                    "REPL protocol violation: ephemeral response env {got_env} != expected base env {expected_env}"
                )));
            }
            if is_user_query && !is_internal_probe {
                self.consecutive_soft_cancels = 0;
            }
        } else if is_user_query && !is_internal_probe {
            self.consecutive_soft_cancels = 0;
        }
        if is_user_query && !is_internal_probe {
            self.user_queries += 1;
            if self.user_queries % 4 == 0 { self.sample_anon_rss_kb(); }
        } else if !is_user_query && self.base_env_id.is_none() && frame.env.is_some() {
            self.base_env_id = frame.env;
        }
        self.last_used = Instant::now();
        let final_json = if needs_fg_proj { project_failure_goals_from_infotree(&frame.stripped_json) } else { frame.stripped_json };
        Ok((final_json, t0.elapsed().as_secs_f64(), frame.env))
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
        { false }
    }

    pub fn send_cancel_signal(&mut self) -> bool {
        #[cfg(unix)]
        {
            let (Some(ref fd), Some(ref rid)) = (&self.cancel_write_fd, &self.last_sent_rid) else { return false };
            let Ok(rid_json) = serde_json::to_string(rid) else { return false };
            let msg = format!("{{\"op\":\"cancel\",\"rid\":{rid_json}}}\n");
            let bytes = msg.as_bytes();
            let mut written = 0usize;
            while written < bytes.len() {
                let rc = unsafe { libc::write(fd.as_raw_fd(), bytes[written..].as_ptr().cast(), bytes.len() - written) };
                if rc > 0 { written += rc as usize; } else { return false; }
            }
            self.cancel_signalled = true;
            true
        }
        #[cfg(not(unix))]
        { false }
    }

    pub async fn await_soft_cancel_drain(&mut self, grace: Duration) -> bool {
        if !std::mem::replace(&mut self.cancel_signalled, false) { return false; }
        let deadline = Instant::now() + grace;
        let target_rid = self.last_sent_rid.clone();

        loop {
            let rem = deadline.saturating_duration_since(Instant::now());
            if rem.is_zero() { return false; }
            let Ok(Ok(raw)) = tokio::time::timeout(rem, self.read_bounded_frame()).await else { return false };
            let Ok(parsed) = parse_and_strip_frame(&raw) else { self.protocol_violation = true; return false; };
            if parsed.dirty { return false; }
            if target_rid.is_some() && parsed.rid != target_rid {
                if parsed.rid.as_ref().map_or(false, |got| self.recent_rids.iter().any(|r| r == got)) {
                    continue;
                }
                self.protocol_violation = true;
                return false;
            }
            if parsed.cancelled || parsed.env == self.base_env_id { break; }
            if parsed.env.is_some() {
                self.protocol_violation = true;
            }
            return false;
        }
        if self.stdout.as_ref().map_or(false, |r| !r.buffer().is_empty()) { return false; }

        #[cfg(target_os = "linux")]
        if let Some(pid) = self.pid {
            let ticks0 = read_proc_cpu_ticks(pid);
            tokio::time::sleep(Duration::from_millis(40).min(grace / 4).max(Duration::from_millis(8))).await;
            let ticks_ok = match (ticks0, read_proc_cpu_ticks(pid)) {
                (Some(t0), Some(t1)) => t1.saturating_sub(t0) <= 1,
                _ => true,
            };
            if !ticks_ok || !worker_threads_quiescent(pid) { return false; }
        }

        let prior = self.consecutive_soft_cancels;
        let barrier_timeout = deadline.saturating_duration_since(Instant::now()).as_secs_f64().max(0.15);
        match self.send_command("example : True := trivial", barrier_timeout, None, false, true).await {
            Ok((bytes, _, _)) => {
                let ok = !crate::cache::summarize_lean_payload(&bytes).has_error && !self.retire_requested && !self.protocol_violation;
                if ok { self.consecutive_soft_cancels = prior.saturating_add(1); }
                ok
            }
            Err(_) => false,
        }
    }

    pub async fn close(&mut self) {
        self.stdin.take();
        #[cfg(unix)]
        self.cancel_write_fd.take();
        #[cfg(unix)]
        {
            let pgid = self.pgid.take().or_else(|| {
                self.child.as_ref().and_then(Child::id).and_then(|p| i32::try_from(p).ok())
            });
            if let Some(pg) = pgid.filter(|&p| p > 0) {
                let neg_pgid = -(pg as libc::pid_t);
                unsafe { libc::kill(neg_pgid, libc::SIGTERM); }
                if let Some(child) = self.child.as_mut() {
                    let _ = tokio::time::timeout(Duration::from_millis(150), child.wait()).await;
                }
                unsafe { libc::kill(neg_pgid, libc::SIGKILL); }
                if let Some(child) = self.child.as_mut() {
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
        if let Some(t) = self.stderr_task.take() { t.abort(); }
    }
}

impl Drop for ReplWorker {
    fn drop(&mut self) {
        #[cfg(unix)]
        if let Some(pg) = self.pgid.take().filter(|&p| p > 0) {
            unsafe { libc::kill(-(pg as libc::pid_t), libc::SIGKILL); }
        }
        if let Some(t) = self.stderr_task.take() {
            t.abort();
        }
    }
}

#[cfg(target_os = "linux")]
fn read_proc_cpu_ticks(pid: u32) -> Option<u64> {
    let txt = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    let fields: Vec<&str> = txt[txt.rfind(')')? + 1..].split_whitespace().collect();
    Some(fields.get(11)?.parse::<u64>().ok()?.saturating_add(fields.get(12)?.parse::<u64>().ok()?))
}

#[cfg(target_os = "linux")]
fn worker_threads_quiescent(pid: u32) -> bool {
    let Ok(rd) = std::fs::read_dir(format!("/proc/{pid}/task")) else { return true };
    rd.flatten().all(|entry| {
        std::fs::read_to_string(entry.path().join("stat")).ok().map_or(true, |txt| {
            txt.rfind(')').map_or(true, |idx| txt[idx + 1..].trim_start().as_bytes().first() != Some(&b'R'))
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_and_strip_frame_preserves_strings_containing_rid() {
        let parsed = parse_and_strip_frame(br#"{"env":0,"rid":"abc-1","messages":[{"severity":"error","data":"literal \"rid\": \"keep\""}]}"#).unwrap();
        assert_eq!(parsed.rid.as_deref(), Some("abc-1"));
        assert_eq!(parsed.env, Some(0));
        let v: serde_json::Value = serde_json::from_slice(&parsed.stripped_json).unwrap();
        assert!(v.get("rid").is_none() && v["env"] == 0 && v["messages"][0]["data"].as_str().unwrap().contains("rid"));
    }

    #[test]
    fn test_parse_and_strip_frame_rejects_duplicate_protocol_fields() {
        assert!(matches!(
            parse_and_strip_frame(br#"{"rid":"OTHER","env":0,"rid":"CURRENT"}"#),
            Err(ReplError::ProtocolViolation(_))
        ));
        assert!(matches!(
            parse_and_strip_frame(br#"{"env":1,"env":0,"rid":"CURRENT"}"#),
            Err(ReplError::ProtocolViolation(_))
        ));
        assert!(matches!(
            parse_and_strip_frame(br#"{"rid":123,"env":0}"#),
            Err(ReplError::ProtocolViolation(_))
        ));
    }

    #[test]
    fn test_project_failure_goals() {
        let raw = r#"{"env":0,"messages":[{"severity":"error","pos":{"line":5,"column":2},"data":"fail"}],"infotree":[{"kind":"TacticInfo","node":{"goalsBefore":["⊢ Q"],"stx":{"range":{"start":{"line":5,"column":2}}}}}]}"#.as_bytes();
        let v: serde_json::Value = serde_json::from_slice(&project_failure_goals_from_infotree(raw)).unwrap();
        assert_eq!(v["infotree"].as_array().unwrap().len(), 1);
        let ok_raw = r#"{"env":0,"messages":[],"infotree":[{"kind":"TacticInfo","node":{"goalsBefore":["⊢ True"]}}]}"#.as_bytes();
        let ok_v: serde_json::Value = serde_json::from_slice(&project_failure_goals_from_infotree(ok_raw)).unwrap();
        assert_eq!(ok_v["infotree"].as_array().unwrap().len(), 0);
    }
}
