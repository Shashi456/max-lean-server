use std::collections::VecDeque;
use std::fmt;
use std::pin::Pin;
use std::process::Stdio;
use std::sync::Arc;
use std::task::{Context, Poll};
use std::time::{Duration, Instant};

use memchr::memchr;
use parking_lot::Mutex;
use serde::de::{Deserialize, Deserializer, MapAccess, Visitor};
use serde::Serialize;
use serde_json::value::RawValue;
use tokio::io::{AsyncBufReadExt, AsyncRead, AsyncReadExt, AsyncWriteExt, BufReader, ReadBuf};
use tokio::process::{Child, ChildStdin, ChildStdout, Command};

#[cfg(unix)]
use std::os::unix::io::{AsRawFd, FromRawFd, OwnedFd};

use crate::cache::is_effectful_or_tainted_command;
#[cfg(target_os = "linux")]
use crate::env_probe::{
    collect_process_tree_pids, set_process_tree_affinity, set_process_tree_oom_score_adj,
};
use crate::env_probe::{random_hex, ReplLaunchSpec};

const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;
const FAILURE_GOALS_BUDGET_BYTES: usize = 65_536;

fn format_stderr(tail: &Mutex<VecDeque<String>>) -> String {
    tail.lock().iter().cloned().collect::<Vec<_>>().join(" | ")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum WorkerRole {
    Mathlib,
    Standby,
    BurstMathlib,
    Init,
    Fallback,
    Oneshot,
}

impl WorkerRole {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Mathlib => "mathlib",
            Self::Standby => "standby",
            Self::BurstMathlib => "burst_mathlib",
            Self::Init => "init",
            Self::Fallback => "fallback",
            Self::Oneshot => "oneshot",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RetireReason {
    Tainted,
    RssWatermark,
    MaxUses,
    FrameOverrun,
    StaleFrame,
    ProtocolViolation,
    DirtyOrCancelled,
    SoftCancelExhausted,
    UnreadStdout,
    Shutdown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WorkerPhase {
    NotStarted,
    Initializing,
    Idle,
    WritingCommand,
    AwaitingFrame { soft_safe: bool },
    SoftCancelSent,
    Poisoned(RetireReason),
    Closed,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct ReplCmdOpts<'a> {
    pub infotree: Option<&'a str>,
    pub include_decls: bool,
    pub max_heartbeats: Option<u64>,
    pub force_no_env: bool,
    pub is_user_query: bool,
}

#[derive(Debug)]
pub struct ReplCommandOutput {
    pub raw_json: Vec<u8>,
    pub elapsed_s: f64,
    pub env: Option<i64>,
    pub heartbeats: Option<u64>,
    pub cpu_ms: f64,
    pub memory_max_bytes: u64,
    pub prefix_reused_cmds: Option<u64>,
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

enum FrameStream {
    Stdout(ChildStdout),
    #[cfg(unix)]
    ResultPipe(tokio::net::unix::pipe::Receiver),
}

impl AsyncRead for FrameStream {
    fn poll_read(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<std::io::Result<()>> {
        match self.get_mut() {
            Self::Stdout(s) => Pin::new(s).poll_read(cx, buf),
            #[cfg(unix)]
            Self::ResultPipe(p) => Pin::new(p).poll_read(cx, buf),
        }
    }
}

struct TopLevelRawObject(Vec<(String, Box<RawValue>)>);

impl<'de> Deserialize<'de> for TopLevelRawObject {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = TopLevelRawObject;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON object")
            }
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
    tainted: bool,
    heartbeats: Option<u64>,
    prefix_reused_cmds: Option<u64>,
    stripped_json: Vec<u8>,
}

fn parse_and_strip_frame(raw_line: &[u8]) -> Result<ParsedFrame, ReplError> {
    let TopLevelRawObject(fields) = serde_json::from_slice(raw_line)
        .map_err(|e| ReplError::ProtocolViolation(format!("Malformed JSON from REPL: {e}")))?;

    let (mut rid, mut env, mut cancelled, mut dirty, mut tainted) = (None, None, false, false, false);
    let (mut heartbeats, mut prefix_reused_cmds) = (None, None);
    let (mut seen_rid, mut seen_env, mut seen_cancelled, mut seen_dirty, mut seen_tainted, mut seen_message) =
        (false, false, false, false, false, false);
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
                cancelled = serde_json::from_str::<bool>(raw)
                    .map_err(|_| ReplError::ProtocolViolation("Invalid 'cancelled' field in REPL frame".to_string()))?;
                continue;
            }
            "dirty" => {
                if seen_dirty {
                    return Err(ReplError::ProtocolViolation("Duplicate 'dirty' field in REPL frame".to_string()));
                }
                seen_dirty = true;
                dirty = serde_json::from_str::<bool>(raw)
                    .map_err(|_| ReplError::ProtocolViolation("Invalid 'dirty' field in REPL frame".to_string()))?;
                continue;
            }
            "tainted" => {
                if seen_tainted {
                    return Err(ReplError::ProtocolViolation("Duplicate 'tainted' field in REPL frame".to_string()));
                }
                seen_tainted = true;
                tainted = serde_json::from_str::<bool>(raw)
                    .map_err(|_| ReplError::ProtocolViolation("Invalid 'tainted' field in REPL frame".to_string()))?;
                continue;
            }
            "message" => {
                if seen_message {
                    return Err(ReplError::ProtocolViolation("Duplicate 'message' field in REPL frame".to_string()));
                }
                seen_message = true;
            }
            "heartbeats" => {
                if let Ok(hb) = serde_json::from_str::<u64>(raw) {
                    heartbeats = Some(hb);
                }
            }
            "prefixReusedCmds" | "prefix_reused_cmds" => {
                if let Ok(cnt) = serde_json::from_str::<u64>(raw) {
                    prefix_reused_cmds = Some(cnt);
                }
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
        tainted,
        heartbeats,
        prefix_reused_cmds,
        stripped_json: out,
    })
}

fn project_failure_goals_from_infotree(raw_json: &[u8]) -> Vec<u8> {
    let Ok(mut val) = serde_json::from_slice::<serde_json::Value>(raw_json) else {
        return raw_json.to_vec();
    };
    let Some(obj) = val.as_object_mut() else {
        return raw_json.to_vec();
    };
    let err_lines: Vec<i64> = obj
        .get("messages")
        .and_then(serde_json::Value::as_array)
        .into_iter()
        .flatten()
        .filter(|m| {
            m.get("severity")
                .and_then(serde_json::Value::as_str)
                .map_or(false, |s| s.eq_ignore_ascii_case("error"))
        })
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
            if let Some(in_obj) = map.get("node").unwrap_or(node).as_object() {
                if in_obj.contains_key("goalsBefore") || in_obj.contains_key("goalsAfter") {
                    let stx_line = in_obj
                        .get("stx")
                        .and_then(|s| s.get("range"))
                        .and_then(|r| r.get("start"))
                        .and_then(|p| p.get("line"))
                        .and_then(serde_json::Value::as_i64);
                    if stx_line.map_or(true, |ln| err_lines.iter().any(|&el| (el - ln).abs() <= 3)) {
                        let node_slim: serde_json::Map<String, serde_json::Value> =
                            ["goalsBefore", "goalsAfter", "stx"]
                                .into_iter()
                                .filter_map(|k| {
                                    in_obj.get(k).map(|v| (k.to_string(), truncate_json_strings(v, 4096)))
                                })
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
            while cut > 0 && !s.is_char_boundary(cut) {
                cut -= 1;
            }
            serde_json::Value::String(format!("{}...", &s[..cut]))
        }
        serde_json::Value::Array(arr) => serde_json::Value::Array(
            arr.iter()
                .take(16)
                .map(|x| truncate_json_strings(x, max_bytes))
                .collect(),
        ),
        serde_json::Value::Object(m) => serde_json::Value::Object(
            m.iter()
                .map(|(k, val)| (k.clone(), truncate_json_strings(val, max_bytes)))
                .collect(),
        ),
        _ => v.clone(),
    }
}

#[cfg(unix)]
fn make_pipe(nonblock_read: bool, nonblock_write: bool) -> Option<(OwnedFd, OwnedFd)> {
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
    if rc != 0 {
        return None;
    }
    unsafe {
        if nonblock_read {
            let flags = libc::fcntl(fds[0], libc::F_GETFL, 0);
            if flags >= 0 {
                libc::fcntl(fds[0], libc::F_SETFL, flags | libc::O_NONBLOCK);
            }
        }
        if nonblock_write {
            let flags = libc::fcntl(fds[1], libc::F_GETFL, 0);
            if flags >= 0 {
                libc::fcntl(fds[1], libc::F_SETFL, flags | libc::O_NONBLOCK);
            }
        }
        Some((OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])))
    }
}

pub struct ReplWorker {
    pub uuid: String,
    pub header: String,
    pub role: WorkerRole,
    pub core_rank: Option<usize>,
    pub cpu_core: Option<usize>,
    pub max_repl_uses: i64,
    pub user_queries: i64,
    #[cfg_attr(not(target_os = "linux"), allow(dead_code))]
    anon_rss_max_kb: usize,
    pub last_anon_rss_kb: usize,
    pub phase: WorkerPhase,
    pub retire_reason: Option<RetireReason>,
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
    frame_reader: Option<BufReader<FrameStream>>,
    #[cfg(unix)]
    cancel_write_fd: Option<OwnedFd>,
    stderr_tail: Arc<Mutex<VecDeque<String>>>,
    stderr_task: Option<tokio::task::JoinHandle<()>>,
    rid_salt: String,
    rid_seq: u64,
    recent_rids: VecDeque<String>,
    last_sent_rid: Option<String>,
    rx_partial: Vec<u8>,
    consecutive_soft_cancels: u32,
    coop_cancel_enabled: bool,
}

impl ReplWorker {
    pub fn new(
        header: String,
        role: WorkerRole,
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
            role,
            core_rank,
            cpu_core,
            max_repl_uses,
            user_queries: 0,
            anon_rss_max_kb,
            last_anon_rss_kb: 0,
            phase: WorkerPhase::NotStarted,
            retire_reason: None,
            base_env_id: None,
            busy_since: None,
            last_used: Instant::now(),
            warm_prefixes: VecDeque::with_capacity(256),
            launch_spec,
            child: None,
            pid: None,
            #[cfg(unix)]
            pgid: None,
            stdin: None,
            frame_reader: None,
            #[cfg(unix)]
            cancel_write_fd: None,
            stderr_tail: Arc::new(Mutex::new(VecDeque::with_capacity(64))),
            stderr_task: None,
            rid_salt: random_hex(6),
            rid_seq: 0,
            recent_rids: VecDeque::with_capacity(64),
            last_sent_rid: None,
            rx_partial: Vec::with_capacity(4096),
            consecutive_soft_cancels: 0,
            coop_cancel_enabled,
        }
    }

    pub fn request_retire(&mut self, reason: RetireReason) {
        if self.retire_reason.is_none() {
            self.retire_reason = Some(reason);
        }
    }

    pub fn mark_poisoned(&mut self, reason: RetireReason) {
        self.request_retire(reason);
        if self.phase != WorkerPhase::Closed {
            self.phase = WorkerPhase::Poisoned(reason);
        }
    }

    pub fn retired_for_rss(&self) -> bool {
        self.retire_reason == Some(RetireReason::RssWatermark)
    }

    pub fn protocol_violation(&self) -> bool {
        matches!(
            self.phase,
            WorkerPhase::Poisoned(RetireReason::ProtocolViolation | RetireReason::UnreadStdout)
        ) || matches!(
            self.retire_reason,
            Some(RetireReason::ProtocolViolation | RetireReason::UnreadStdout)
        )
    }

    pub fn is_running(&mut self) -> bool {
        if matches!(
            self.phase,
            WorkerPhase::NotStarted | WorkerPhase::Poisoned(_) | WorkerPhase::Closed
        ) {
            return false;
        }
        self.child
            .as_mut()
            .map_or(false, |c| matches!(c.try_wait(), Ok(None)))
    }

    pub fn is_exhausted(&self) -> bool {
        matches!(self.phase, WorkerPhase::Poisoned(_) | WorkerPhase::Closed)
            || self.retire_reason.is_some()
            || (self.max_repl_uses >= 0 && self.user_queries >= self.max_repl_uses)
    }

    pub fn record_warm_prefix(&mut self, h_root: u64, h_full: u64) {
        for h in [h_root, h_full] {
            if h != 0 && !self.warm_prefixes.contains(&h) {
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

    #[cfg(target_os = "linux")]
    fn supervised_pids(&self) -> Vec<u32> {
        let Some(root_pid) = self.pid else {
            return Vec::new();
        };
        let tree = collect_process_tree_pids(root_pid);
        if self.launch_spec.sandbox_active && tree.len() > 1 {
            tree[1..].to_vec()
        } else {
            tree
        }
    }

    #[cfg(target_os = "linux")]
    fn apply_linux_tree_tuning(&self) {
        if let Some(pid) = self.pid {
            set_process_tree_oom_score_adj(pid, 800);
            if let Some(core) = self.cpu_core {
                set_process_tree_affinity(pid, &[core]);
            } else if !self.launch_spec.worker_cpus.is_empty() {
                set_process_tree_affinity(pid, &self.launch_spec.worker_cpus);
            }
        }
    }

    pub fn sample_anon_rss_kb(&mut self) -> usize {
        #[cfg(target_os = "linux")]
        {
            let pids = self.supervised_pids();
            if !pids.is_empty() {
                let mut total_kb = 0usize;
                for p in pids {
                    if let Some(kb) = read_proc_anon_rss_kb(p) {
                        total_kb = total_kb.saturating_add(kb);
                    }
                }
                if total_kb > 0 {
                    self.last_anon_rss_kb = total_kb;
                    if self.anon_rss_max_kb > 0 && self.last_anon_rss_kb >= self.anon_rss_max_kb {
                        self.request_retire(RetireReason::RssWatermark);
                    }
                }
            }
        }
        self.last_anon_rss_kb
    }

    pub async fn start(&mut self) -> Result<(), ReplError> {
        if self.phase != WorkerPhase::NotStarted {
            return Err(ReplError::ProtocolViolation(format!(
                "Cannot start worker from phase {:?}",
                self.phase
            )));
        }
        let spec = &self.launch_spec;
        let mut repl_args = Vec::new();
        if spec.caps.ndjson {
            repl_args.push("--ndjson".to_string());
        }
        if spec.caps.leak_env
            && matches!(
                self.role,
                WorkerRole::Mathlib | WorkerRole::Standby | WorkerRole::BurstMathlib
            )
        {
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
            c.arg("-c")
                .arg(self.cpu_core.unwrap_or(0).to_string())
                .arg(&spec.repl_path);
            c
        } else {
            Command::new(&spec.repl_path)
        };

        #[cfg(unix)]
        let cancel_pair = if spec.caps.cancel_fd && self.coop_cancel_enabled {
            make_pipe(false, true)
        } else {
            None
        };
        #[cfg(unix)]
        let result_pair = if spec.use_result_fd && spec.caps.result_fd {
            make_pipe(true, false)
        } else {
            None
        };

        #[cfg(unix)]
        let use_result_pipe = result_pair.is_some();
        #[cfg(not(unix))]
        let use_result_pipe = false;

        cmd.args(&repl_args)
            .current_dir(&spec.project_dir)
            .env_clear()
            .envs(&spec.env)
            .stdin(Stdio::piped())
            .stdout(if use_result_pipe { Stdio::null() } else { Stdio::piped() })
            .stderr(Stdio::piped())
            .kill_on_drop(true);
        #[cfg(unix)]
        cmd.process_group(0);

        #[cfg(unix)]
        {
            if cancel_pair.is_some() {
                cmd.env("LEAN_REPL_CANCEL_FD", "3");
            }
            if result_pair.is_some() {
                cmd.env("LEAN_REPL_RESULT_FD", "4");
            }
            let cancel_r_raw = cancel_pair.as_ref().map(|(r, _)| r.as_raw_fd());
            let result_w_raw = result_pair.as_ref().map(|(_, w)| w.as_raw_fd());
            #[cfg(target_os = "linux")]
            let parent_pid = unsafe { libc::getpid() };
            unsafe {
                cmd.pre_exec(move || {
                    #[cfg(target_os = "linux")]
                    {
                        let _ = libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
                        if libc::getppid() != parent_pid {
                            libc::_exit(1);
                        }
                    }
                    let mut c_fd = cancel_r_raw;
                    let mut r_fd = result_w_raw;
                    if c_fd == Some(4) {
                        let moved = libc::fcntl(4, libc::F_DUPFD_CLOEXEC, 5);
                        if moved < 0 {
                            return Err(std::io::Error::last_os_error());
                        }
                        c_fd = Some(moved);
                    }
                    if r_fd == Some(3) {
                        let moved = libc::fcntl(3, libc::F_DUPFD_CLOEXEC, 5);
                        if moved < 0 {
                            return Err(std::io::Error::last_os_error());
                        }
                        r_fd = Some(moved);
                    }
                    if let Some(src) = c_fd {
                        let rc = if src == 3 {
                            libc::fcntl(3, libc::F_SETFD, 0)
                        } else {
                            libc::dup2(src, 3)
                        };
                        if rc < 0 {
                            return Err(std::io::Error::last_os_error());
                        }
                    }
                    if let Some(src) = r_fd {
                        let rc = if src == 4 {
                            libc::fcntl(4, libc::F_SETFD, 0)
                        } else {
                            libc::dup2(src, 4)
                        };
                        if rc < 0 {
                            return Err(std::io::Error::last_os_error());
                        }
                    }
                    Ok(())
                });
            }
        }

        let mut child = cmd
            .spawn()
            .map_err(|e| ReplError::Io(format!("Failed to spawn REPL: {e}")))?;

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
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| ReplError::Io("Missing child stdin".to_string()))?;

        #[cfg(target_os = "linux")]
        let mut pipe_fds = vec![stdin.as_raw_fd()];

        let frame_stream = {
            #[cfg(unix)]
            if let Some((r_fd, w_fd)) = result_pair {
                drop(w_fd);
                #[cfg(target_os = "linux")]
                pipe_fds.push(r_fd.as_raw_fd());
                let rx = tokio::net::unix::pipe::Receiver::from_owned_fd(r_fd)
                    .map_err(|e| ReplError::Io(format!("Failed to wrap result pipe: {e}")))?;
                FrameStream::ResultPipe(rx)
            } else {
                let stdout = child
                    .stdout
                    .take()
                    .ok_or_else(|| ReplError::Io("Missing child stdout".to_string()))?;
                #[cfg(target_os = "linux")]
                pipe_fds.push(stdout.as_raw_fd());
                FrameStream::Stdout(stdout)
            }
            #[cfg(not(unix))]
            {
                let stdout = child
                    .stdout
                    .take()
                    .ok_or_else(|| ReplError::Io("Missing child stdout".to_string()))?;
                FrameStream::Stdout(stdout)
            }
        };

        #[cfg(target_os = "linux")]
        {
            for fd in pipe_fds {
                unsafe {
                    if libc::fcntl(fd, libc::F_SETPIPE_SZ, 262_144 as libc::c_int) < 0 {
                        libc::fcntl(fd, libc::F_SETPIPE_SZ, 131_072 as libc::c_int);
                    }
                }
            }
            self.apply_linux_tree_tuning();
        }

        if let Some(mut se) = child.stderr.take() {
            let tail = Arc::clone(&self.stderr_tail);
            self.stderr_task = Some(tokio::spawn(async move {
                let push = |carry: &mut Vec<u8>| {
                    let s = String::from_utf8_lossy(carry);
                    if !s.trim().is_empty() {
                        let mut g = tail.lock();
                        if g.len() >= 64 {
                            g.pop_front();
                        }
                        g.push_back(s.trim().to_string());
                    }
                    carry.clear();
                };
                let (mut buf, mut carry) = ([0u8; 4096], Vec::with_capacity(512));
                while let Ok(n) = se.read(&mut buf).await {
                    if n == 0 {
                        break;
                    }
                    for &b in &buf[..n] {
                        if b == b'\n' || carry.len() >= 512 {
                            push(&mut carry);
                        } else {
                            carry.push(b);
                        }
                    }
                }
                if !carry.is_empty() {
                    push(&mut carry);
                }
            }));
        }

        self.stdin = Some(stdin);
        self.frame_reader = Some(BufReader::with_capacity(65_536, frame_stream));
        self.child = Some(child);
        self.phase = if self.role == WorkerRole::Oneshot {
            WorkerPhase::Idle
        } else {
            WorkerPhase::Initializing
        };
        Ok(())
    }

    pub fn has_unread_stdout_bytes(&self) -> bool {
        !self.rx_partial.is_empty()
            || self
                .frame_reader
                .as_ref()
                .map_or(false, |r| !r.buffer().trim_ascii().is_empty())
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
        let (ndjson, stderr_tail) = (self.launch_spec.caps.ndjson, Arc::clone(&self.stderr_tail));
        let reader = self
            .frame_reader
            .as_mut()
            .ok_or_else(|| ReplError::ProcessDied("REPL frame stream closed".to_string()))?;
        let overrun = || ReplError::LimitOverrun(format!("REPL frame exceeded {MAX_FRAME_BYTES} bytes"));
        let eof_err = || {
            ReplError::ProcessDied(format!(
                "REPL process died (EOF). stderr={}",
                format_stderr(&stderr_tail)
            ))
        };

        if ndjson {
            loop {
                let buf = reader
                    .fill_buf()
                    .await
                    .map_err(|e| ReplError::Io(format!("REPL stdout read error: {e}")))?;
                if buf.is_empty() {
                    return Err(eof_err());
                }
                let (copy_len, consume_len, complete) = match memchr(b'\n', buf) {
                    Some(nl) => (nl, nl + 1, true),
                    None => (buf.len(), buf.len(), false),
                };
                if self.rx_partial.len() + copy_len > MAX_FRAME_BYTES {
                    self.rx_partial.clear();
                    reader.consume(consume_len);
                    self.mark_poisoned(RetireReason::FrameOverrun);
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
            let n = reader
                .read_until(b'\n', &mut line)
                .await
                .map_err(|e| ReplError::Io(format!("REPL stdout read error: {e}")))?;
            if n == 0 {
                return if !self.rx_partial.is_empty() {
                    Ok(std::mem::take(&mut self.rx_partial))
                } else {
                    Err(eof_err())
                };
            }
            if line == b"\n" || line == b"\r\n" {
                if !self.rx_partial.is_empty() {
                    return Ok(std::mem::take(&mut self.rx_partial));
                }
                continue;
            }
            if self.rx_partial.len() + line.len() > MAX_FRAME_BYTES {
                self.rx_partial.clear();
                self.mark_poisoned(RetireReason::FrameOverrun);
                return Err(overrun());
            }
            self.rx_partial.extend_from_slice(&line);
        }
    }

    pub async fn send_command(
        &mut self,
        cmd_code: &str,
        timeout_s: f64,
        opts: ReplCmdOpts<'_>,
    ) -> Result<ReplCommandOutput, ReplError> {
        self.send_command_inner(cmd_code, timeout_s, opts, false).await
    }

    pub async fn send_internal_probe(
        &mut self,
        cmd_code: &str,
        timeout_s: f64,
    ) -> Result<ReplCommandOutput, ReplError> {
        self.send_command_inner(
            cmd_code,
            timeout_s,
            ReplCmdOpts {
                infotree: None,
                include_decls: false,
                max_heartbeats: None,
                force_no_env: false,
                is_user_query: true,
            },
            true,
        )
        .await
    }

    async fn send_command_inner(
        &mut self,
        cmd_code: &str,
        timeout_s: f64,
        opts: ReplCmdOpts<'_>,
        is_internal_probe: bool,
    ) -> Result<ReplCommandOutput, ReplError> {
        if matches!(
            self.phase,
            WorkerPhase::NotStarted | WorkerPhase::Poisoned(_) | WorkerPhase::Closed
        ) {
            return Err(ReplError::ProcessDied(format!(
                "Worker cannot accept command in phase {:?}",
                self.phase
            )));
        }
        let t0 = Instant::now();
        let min_s = if is_internal_probe { 0.005 } else { 0.05 };
        let deadline = t0 + Duration::from_secs_f64(timeout_s.max(min_s));
        let expected_rid = self.launch_spec.caps.rid_echo.then(|| self.next_rid());
        let tainted = opts.is_user_query && !is_internal_probe && is_effectful_or_tainted_command(cmd_code);
        if tainted {
            self.request_retire(RetireReason::Tainted);
        }
        let soft_safe = opts.is_user_query && !is_internal_probe && !tainted;

        let mut payload = serde_json::Map::from_iter([
            ("cmd".to_string(), serde_json::Value::String(cmd_code.to_string())),
        ]);
        let mut expected_ephemeral_env: Option<i64> = None;
        if !opts.force_no_env {
            if let Some(env_id) = self.base_env_id {
                payload.insert("env".to_string(), serde_json::Value::from(env_id));
                if opts.is_user_query {
                    let key = if self.launch_spec.caps.ephemeral {
                        expected_ephemeral_env = Some(env_id);
                        "ephemeral"
                    } else {
                        "gc"
                    };
                    payload.insert(key.to_string(), serde_json::Value::Bool(true));
                }
            } else if opts.is_user_query {
                self.mark_poisoned(RetireReason::ProtocolViolation);
                return Err(ReplError::ProtocolViolation(
                    "REPL worker missing initialized base_env_id".to_string(),
                ));
            }
        }
        let needs_fg_proj =
            opts.infotree == Some("failure_goals") && !self.launch_spec.caps.failure_goals_native;
        if let Some(it) = opts.infotree {
            payload.insert(
                "infotree".to_string(),
                serde_json::Value::String(if needs_fg_proj { "tactics" } else { it }.to_string()),
            );
        }
        if opts.include_decls && self.launch_spec.caps.declarations {
            payload.insert("includeDecls".to_string(), serde_json::Value::Bool(true));
        }
        if let Some(hb) = opts.max_heartbeats {
            if self.launch_spec.caps.max_heartbeats {
                payload.insert("maxHeartbeats".to_string(), serde_json::Value::from(hb));
            }
        }
        if let Some(ref rid) = expected_rid {
            payload.insert("rid".to_string(), serde_json::Value::String(rid.clone()));
        }

        let mut wire = serde_json::to_vec(&serde_json::Value::Object(payload))
            .map_err(|e| ReplError::Io(format!("Failed to serialize REPL payload: {e}")))?;
        wire.extend_from_slice(if self.launch_spec.caps.ndjson { b"\n" } else { b"\n\n" });

        #[cfg(target_os = "linux")]
        let ticks_before = read_pids_cpu_ticks(&self.supervised_pids());

        self.phase = WorkerPhase::WritingCommand;
        let stdin = self
            .stdin
            .as_mut()
            .ok_or_else(|| ReplError::ProcessDied("REPL stdin closed".to_string()))?;
        let io_rem = deadline
            .saturating_duration_since(Instant::now())
            .max(Duration::from_millis(if is_internal_probe { 5 } else { 50 }));
        let write_res = tokio::time::timeout(io_rem, async {
            stdin.write_all(&wire).await?;
            stdin.flush().await
        })
        .await;
        match write_res {
            Ok(Ok(())) => {
                self.phase = WorkerPhase::AwaitingFrame { soft_safe };
            }
            Ok(Err(e)) => {
                self.mark_poisoned(RetireReason::ProtocolViolation);
                return Err(ReplError::ProcessDied(format!("REPL stdin write failed: {e}")));
            }
            Err(_) => {
                self.mark_poisoned(RetireReason::ProtocolViolation);
                return Err(ReplError::Timeout(format!(
                    "Lean REPL stdin write timed out in {timeout_s:?} seconds"
                )));
            }
        }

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
            let parsed = parse_and_strip_frame(&raw).map_err(|e| {
                self.mark_poisoned(RetireReason::ProtocolViolation);
                e
            })?;
            let Some(ref exp) = expected_rid else {
                break parsed;
            };
            match parsed.rid.as_deref() {
                Some(got) if got == exp => break parsed,
                Some(got) if self.recent_rids.iter().any(|r| r == got) => {
                    self.mark_poisoned(RetireReason::StaleFrame);
                    return Err(ReplError::StaleFrame(
                        "Stale REPL frame received on active query".to_string(),
                    ));
                }
                _ => {
                    self.mark_poisoned(RetireReason::ProtocolViolation);
                    return Err(ReplError::ProtocolViolation(
                        "REPL protocol violation: frame rid mismatch".to_string(),
                    ));
                }
            }
        };

        if frame.tainted && !is_internal_probe {
            self.request_retire(RetireReason::Tainted);
        }
        if frame.dirty || frame.cancelled {
            self.mark_poisoned(RetireReason::DirtyOrCancelled);
            if opts.is_user_query {
                return Err(ReplError::StaleFrame(
                    "REPL returned dirty/cancelled frame on active query".to_string(),
                ));
            }
        } else if let (Some(expected_env), Some(got_env)) = (expected_ephemeral_env, frame.env) {
            if got_env != expected_env {
                self.mark_poisoned(RetireReason::ProtocolViolation);
                return Err(ReplError::ProtocolViolation(format!(
                    "REPL protocol violation: ephemeral response env {got_env} != expected base env {expected_env}"
                )));
            }
        }

        if !matches!(self.phase, WorkerPhase::Poisoned(_) | WorkerPhase::Closed) {
            self.phase = WorkerPhase::Idle;
        }
        if opts.is_user_query && !is_internal_probe {
            self.consecutive_soft_cancels = 0;
            self.user_queries += 1;
            if self.max_repl_uses >= 0 && self.user_queries >= self.max_repl_uses {
                self.request_retire(RetireReason::MaxUses);
            }
            if self.user_queries % 4 == 0 || self.last_anon_rss_kb == 0 {
                self.sample_anon_rss_kb();
            }
        } else if !opts.is_user_query && self.base_env_id.is_none() && frame.env.is_some() {
            self.base_env_id = frame.env;
            #[cfg(target_os = "linux")]
            if self.launch_spec.sandbox_active {
                self.apply_linux_tree_tuning();
            }
        }

        let elapsed_s = t0.elapsed().as_secs_f64();
        #[cfg(target_os = "linux")]
        let cpu_ms = match (ticks_before, read_pids_cpu_ticks(&self.supervised_pids())) {
            (Some(t0_ticks), Some(t1_ticks)) => {
                let hz = (unsafe { libc::sysconf(libc::_SC_CLK_TCK) }.max(1)) as f64;
                ((t1_ticks.saturating_sub(t0_ticks) as f64) / hz) * 1000.0
            }
            _ => 0.0,
        };
        #[cfg(not(target_os = "linux"))]
        let cpu_ms = 0.0;

        let memory_max_bytes = (self.last_anon_rss_kb as u64).saturating_mul(1024);
        self.last_used = Instant::now();
        let final_json = if needs_fg_proj {
            project_failure_goals_from_infotree(&frame.stripped_json)
        } else {
            frame.stripped_json
        };
        Ok(ReplCommandOutput {
            raw_json: final_json,
            elapsed_s,
            env: frame.env,
            heartbeats: frame.heartbeats,
            cpu_ms,
            memory_max_bytes,
            prefix_reused_cmds: frame.prefix_reused_cmds,
        })
    }

    pub fn can_attempt_soft_cancel(&mut self) -> bool {
        #[cfg(unix)]
        {
            self.coop_cancel_enabled
                && matches!(self.phase, WorkerPhase::AwaitingFrame { soft_safe: true })
                && self.consecutive_soft_cancels < 2
                && self.last_sent_rid.is_some()
                && self.cancel_write_fd.is_some()
                && self.launch_spec.caps.ndjson
                && self.launch_spec.caps.ephemeral
                && self.base_env_id.is_some()
                && self.retire_reason.is_none()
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
            if !matches!(self.phase, WorkerPhase::AwaitingFrame { soft_safe: true }) {
                return false;
            }
            let (Some(ref fd), Some(ref rid)) = (&self.cancel_write_fd, &self.last_sent_rid) else {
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
                        bytes[written..].as_ptr().cast(),
                        bytes.len() - written,
                    )
                };
                if rc > 0 {
                    written += rc as usize;
                } else {
                    let err = std::io::Error::last_os_error();
                    if err.raw_os_error() == Some(libc::EINTR) {
                        continue;
                    }
                    return false;
                }
            }
            self.phase = WorkerPhase::SoftCancelSent;
            true
        }
        #[cfg(not(unix))]
        {
            false
        }
    }

    pub async fn await_soft_cancel_drain(&mut self, grace: Duration) -> bool {
        if self.phase != WorkerPhase::SoftCancelSent {
            return false;
        }
        let deadline = Instant::now() + grace;
        let target_rid = self.last_sent_rid.clone();

        loop {
            let rem = deadline.saturating_duration_since(Instant::now());
            if rem.is_zero() {
                self.mark_poisoned(RetireReason::SoftCancelExhausted);
                return false;
            }
            let Ok(Ok(raw)) = tokio::time::timeout(rem, self.read_bounded_frame()).await else {
                self.mark_poisoned(RetireReason::SoftCancelExhausted);
                return false;
            };
            let Ok(parsed) = parse_and_strip_frame(&raw) else {
                self.mark_poisoned(RetireReason::ProtocolViolation);
                return false;
            };
            if parsed.dirty || parsed.tainted {
                self.mark_poisoned(RetireReason::DirtyOrCancelled);
                return false;
            }
            if target_rid.is_some() && parsed.rid != target_rid {
                if parsed
                    .rid
                    .as_ref()
                    .map_or(false, |got| self.recent_rids.iter().any(|r| r == got))
                {
                    continue;
                }
                self.mark_poisoned(RetireReason::ProtocolViolation);
                return false;
            }
            if parsed.cancelled || parsed.env == self.base_env_id {
                break;
            }
            if parsed.env.is_some() {
                self.mark_poisoned(RetireReason::ProtocolViolation);
            } else {
                self.mark_poisoned(RetireReason::SoftCancelExhausted);
            }
            return false;
        }

        if self.has_unread_stdout_bytes() {
            self.mark_poisoned(RetireReason::UnreadStdout);
            return false;
        }

        #[cfg(target_os = "linux")]
        {
            let pids = self.supervised_pids();
            if !pids.is_empty() {
                let ticks0 = read_pids_cpu_ticks(&pids);
                let sleep_slice = Duration::from_millis(40)
                    .min(grace / 4)
                    .max(Duration::from_millis(8))
                    .min(deadline.saturating_duration_since(Instant::now()));
                if !sleep_slice.is_zero() {
                    tokio::time::sleep(sleep_slice).await;
                }
                let pids_after = self.supervised_pids();
                let ticks_ok = match (ticks0, read_pids_cpu_ticks(&pids_after)) {
                    (Some(t0), Some(t1)) => t1.saturating_sub(t0) <= 1,
                    _ => true,
                };
                if !ticks_ok || !pids_threads_quiescent(&pids_after) {
                    self.mark_poisoned(RetireReason::SoftCancelExhausted);
                    return false;
                }
            }
        }

        let rem_barrier = deadline.saturating_duration_since(Instant::now());
        if rem_barrier.is_zero() {
            self.mark_poisoned(RetireReason::SoftCancelExhausted);
            return false;
        }

        let prior = self.consecutive_soft_cancels;
        self.phase = WorkerPhase::Idle;
        match self
            .send_internal_probe("example : True := trivial", rem_barrier.as_secs_f64())
            .await
        {
            Ok(out) => {
                let ok = !crate::cache::summarize_lean_payload(&out.raw_json).has_error
                    && out.env == self.base_env_id
                    && !self.has_unread_stdout_bytes()
                    && !matches!(self.phase, WorkerPhase::Poisoned(_) | WorkerPhase::Closed);
                if ok {
                    self.consecutive_soft_cancels = prior.saturating_add(1);
                    self.sample_anon_rss_kb();
                } else {
                    self.mark_poisoned(RetireReason::SoftCancelExhausted);
                }
                ok
            }
            Err(_) => {
                self.mark_poisoned(RetireReason::SoftCancelExhausted);
                false
            }
        }
    }

    pub async fn close(&mut self) {
        self.phase = WorkerPhase::Closed;
        self.stdin.take();
        #[cfg(unix)]
        self.cancel_write_fd.take();
        #[cfg(unix)]
        {
            let pgid = self.pgid.take().or_else(|| {
                self.child
                    .as_ref()
                    .and_then(Child::id)
                    .and_then(|p| i32::try_from(p).ok())
            });
            if let Some(pg) = pgid.filter(|&p| p > 0) {
                // Only signal the process group while the child is still unreaped, so PID/PGID reuse cannot occur.
                let already_reaped = self
                    .child
                    .as_mut()
                    .map_or(true, |c| matches!(c.try_wait(), Ok(Some(_))));
                if !already_reaped {
                    let neg_pgid = -(pg as libc::pid_t);
                    unsafe {
                        libc::kill(neg_pgid, libc::SIGTERM);
                    }
                    let wait_deadline = Instant::now() + Duration::from_millis(150);
                    while Instant::now() < wait_deadline {
                        if child_exited_unreaped(pg as libc::pid_t) {
                            break;
                        }
                        tokio::time::sleep(Duration::from_millis(15)).await;
                    }
                    unsafe {
                        libc::kill(neg_pgid, libc::SIGKILL);
                    }
                    if let Some(child) = self.child.as_mut() {
                        let _ = tokio::time::timeout(Duration::from_millis(200), child.wait()).await;
                    }
                }
            }
        }
        #[cfg(not(unix))]
        if let Some(child) = self.child.as_mut() {
            let _ = child.kill().await;
            let _ = child.wait().await;
        }
        self.child = None;
        self.frame_reader = None;
        if let Some(t) = self.stderr_task.take() {
            t.abort();
        }
    }
}

impl Drop for ReplWorker {
    fn drop(&mut self) {
        self.phase = WorkerPhase::Closed;
        #[cfg(unix)]
        if let Some(pg) = self.pgid.take().filter(|&p| p > 0) {
            let already_reaped = self
                .child
                .as_mut()
                .map_or(false, |c| matches!(c.try_wait(), Ok(Some(_))));
            if !already_reaped {
                unsafe {
                    libc::kill(-(pg as libc::pid_t), libc::SIGKILL);
                }
            }
        }
        if let Some(t) = self.stderr_task.take() {
            t.abort();
        }
    }
}

#[cfg(target_os = "linux")]
fn child_exited_unreaped(pid: libc::pid_t) -> bool {
    match std::fs::read_to_string(format!("/proc/{pid}/stat")) {
        Ok(txt) => txt
            .rfind(')')
            .and_then(|idx| txt[idx + 1..].trim_start().as_bytes().first().copied())
            .map_or(false, |st| st == b'Z' || st == b'X'),
        Err(_) => true,
    }
}

#[cfg(target_os = "macos")]
fn child_exited_unreaped(pid: libc::pid_t) -> bool {
    unsafe {
        let mut info: libc::siginfo_t = std::mem::zeroed();
        let rc = libc::waitid(
            libc::P_PID,
            pid as libc::id_t,
            &mut info,
            libc::WEXITED | libc::WNOWAIT | libc::WNOHANG,
        );
        rc == 0 && info.si_pid == pid
    }
}

#[cfg(all(unix, not(target_os = "linux"), not(target_os = "macos")))]
fn child_exited_unreaped(_pid: libc::pid_t) -> bool {
    false
}

#[cfg(target_os = "linux")]
fn read_proc_anon_rss_kb(pid: u32) -> Option<usize> {
    if let Ok(status) = std::fs::read_to_string(format!("/proc/{pid}/status")) {
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("RssAnon:") {
                if let Some(kb) = rest.split_whitespace().next().and_then(|s| s.parse::<usize>().ok()) {
                    return Some(kb);
                }
            }
        }
    }
    let txt = std::fs::read_to_string(format!("/proc/{pid}/statm")).ok()?;
    let mut parts = txt.split_whitespace();
    let _ = parts.next();
    let rss = parts.next()?.parse::<usize>().ok()?;
    let shared = parts.next()?.parse::<usize>().ok()?;
    let page_kb = (unsafe { libc::sysconf(libc::_SC_PAGESIZE) }.max(4096) as usize) / 1024;
    Some(rss.saturating_sub(shared).saturating_mul(page_kb))
}

#[cfg(target_os = "linux")]
fn read_proc_cpu_ticks(pid: u32) -> Option<u64> {
    let txt = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    let fields: Vec<&str> = txt[txt.rfind(')')? + 1..].split_whitespace().collect();
    Some(
        fields
            .get(11)?
            .parse::<u64>()
            .ok()?
            .saturating_add(fields.get(12)?.parse::<u64>().ok()?),
    )
}

#[cfg(target_os = "linux")]
fn read_pids_cpu_ticks(pids: &[u32]) -> Option<u64> {
    let mut any = false;
    let mut sum = 0u64;
    for &p in pids {
        if let Some(t) = read_proc_cpu_ticks(p) {
            any = true;
            sum = sum.saturating_add(t);
        }
    }
    any.then_some(sum)
}

#[cfg(target_os = "linux")]
fn pids_threads_quiescent(pids: &[u32]) -> bool {
    pids.iter().all(|&pid| {
        let Ok(rd) = std::fs::read_dir(format!("/proc/{pid}/task")) else {
            return true;
        };
        rd.flatten().all(|entry| {
            std::fs::read_to_string(entry.path().join("stat")).ok().map_or(true, |txt| {
                txt.rfind(')')
                    .map_or(true, |idx| txt[idx + 1..].trim_start().as_bytes().first() != Some(&b'R'))
            })
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_and_strip_frame_preserves_strings_containing_rid() {
        let parsed = parse_and_strip_frame(
            br#"{"env":0,"rid":"abc-1","cancelled":false,"dirty":false,"heartbeats":42,"messages":[{"severity":"error","data":"literal \"rid\": \"keep\""}]}"#,
        )
        .unwrap();
        assert_eq!(parsed.rid.as_deref(), Some("abc-1"));
        assert_eq!(parsed.env, Some(0));
        assert!(!parsed.cancelled && !parsed.dirty);
        assert_eq!(parsed.heartbeats, Some(42));
        let v: serde_json::Value = serde_json::from_slice(&parsed.stripped_json).unwrap();
        assert!(v.get("rid").is_none());
        assert!(v.get("cancelled").is_none());
        assert!(v.get("dirty").is_none());
        assert_eq!(v["env"], 0);
        assert!(v["messages"][0]["data"].as_str().unwrap().contains("rid"));
    }

    #[test]
    fn test_parse_and_strip_frame_rejects_duplicate_and_non_bool_protocol_fields() {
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
        assert!(matches!(
            parse_and_strip_frame(br#"{"env":0,"cancelled":"true"}"#),
            Err(ReplError::ProtocolViolation(_))
        ));
        assert!(matches!(
            parse_and_strip_frame(br#"{"env":0,"dirty":1}"#),
            Err(ReplError::ProtocolViolation(_))
        ));
        assert!(matches!(
            parse_and_strip_frame(br#"{"env":0,"tainted":"yes"}"#),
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
