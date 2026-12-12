use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::future::Future;
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use axum::body::Body;
use axum::extract::{DefaultBodyLimit, Path, Query, State};
use axum::http::{header, HeaderMap, HeaderName, HeaderValue, StatusCode};
use axum::response::Response;
use axum::routing::{get, post};
use axum::Router;
use bytes::Bytes;
use regex::Regex;
use serde::Deserialize;
use subtle::ConstantTimeEq;
use tokio::sync::watch;
use tokio::task::JoinSet;

use crate::cache::{
    is_effectful_or_tainted_command, make_cache_key, make_tenant_scope, normalize_group_id,
    splice_json_object_field_f64, validate_and_inspect_lean_payload, CacheLookup, FlightOutcome,
    InflightFlight, PayloadSummary, RequestTrace, RequestTraceRing, VerificationCacheSingleflight,
};
use crate::env_probe::{blake2b_bytes, hex_encode, now_unix_s, HealthPins};
use crate::lexer::{
    extract_preamble_hashes, inject_options_into_aligned_body, inject_options_into_whole_file,
    parse_lean_snippet, predict_lean_cost_ms, strip_lean_comments_and_strings,
    validate_and_format_lean_options, OptionValue, ParsedSnippet, PreambleHashes, RoutingMode,
    CANONICAL_MATHLIB_HEADER,
};
use crate::pool::{ActiveWorkerGuard, GroupWinner, PoolManager, PrepFailure};
use crate::repl::{ReplError, ReplWorker};

pub struct AppState {
    pub pool: Arc<PoolManager>,
    pub cache: Arc<VerificationCacheSingleflight>,
    pub traces: Arc<RequestTraceRing>,
    pub pins: HealthPins,
    pub cache_workspace_fp: String,
    pub api_key: Option<String>,
}

const VALID_INFOTREE_MODES: &[&str] = &["full", "tactics", "original", "substantive", "failure_goals"];

const DECL_HEAD_KEYWORDS: &[&str] = &[
    "theorem", "lemma", "def", "example", "instance", "structure", "inductive", "class", "abbrev", "opaque",
];
const DECL_MODIFIERS: &[&str] = &[
    "private", "protected", "noncomputable", "partial", "unsafe", "nonrec", "local", "scoped", "public", "meta",
];
const IN_PREFIX_COMMANDS: &[&str] = &[
    "open", "set_option", "attribute", "variable", "universe", "include", "omit",
];

fn is_decl_boundary(ch: char) -> bool {
    ch.is_whitespace() || matches!(ch, '(' | '{' | '[' | ':')
}

fn is_ident_char_lite(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || matches!(ch, '_' | '\'' | '!' | '?') || (ch as u32) > 127
}

fn strip_leading_attrs(mut s: &str) -> &str {
    loop {
        s = s.trim_start();
        if !s.starts_with("@[") {
            return s;
        }
        let bytes = s.as_bytes();
        let (mut i, mut depth) = (2usize, 1usize);
        while i < bytes.len() && depth > 0 {
            match bytes[i] {
                b'[' => depth += 1,
                b']' => depth -= 1,
                _ => {}
            }
            i += 1;
        }
        if depth != 0 {
            return "";
        }
        s = &s[i..];
    }
}

fn take_head_word(s: &str) -> (&str, &str) {
    let end = s.find(|c: char| !is_ident_char_lite(c)).unwrap_or(s.len());
    (&s[..end], &s[end..])
}

fn find_standalone_in_after(s: &str) -> Option<&str> {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i + 2 <= bytes.len() {
        if &bytes[i..i + 2] == b"in" {
            let prev_ok = i == 0
                || (!is_ident_char_lite(s[..i].chars().next_back().unwrap_or(' ')) && bytes[i - 1] != b'.');
            let next_ok = i + 2 == bytes.len()
                || (!is_ident_char_lite(s[i + 2..].chars().next().unwrap_or(' ')) && bytes[i + 2] != b'.');
            if prev_ok && next_ok {
                return Some(&s[i + 2..]);
            }
        }
        i += s[i..].chars().next().map_or(1, char::len_utf8);
    }
    None
}

fn line_has_decl_head(line: &str) -> bool {
    let mut s = line.trim_start();
    if s.is_empty() || s.starts_with('#') {
        return false;
    }
    loop {
        s = strip_leading_attrs(s);
        if s.is_empty() || s.starts_with('#') {
            return false;
        }
        let (word, rest) = take_head_word(s);
        if word.is_empty() || rest.starts_with('.') {
            return false;
        }
        if IN_PREFIX_COMMANDS.contains(&word) {
            let Some(after_in) = find_standalone_in_after(rest) else { return false };
            s = after_in.trim_start();
            continue;
        }
        if DECL_MODIFIERS.contains(&word) && rest.starts_with(char::is_whitespace) {
            s = rest;
            continue;
        }
        return DECL_HEAD_KEYWORDS.contains(&word)
            && rest.chars().next().map_or(true, is_decl_boundary);
    }
}

fn has_top_level_decl_head(stripped: &str) -> bool {
    stripped.lines().any(line_has_decl_head)
}

fn group_cheat_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(concat!(
            r"(?:#exit\b|#guard_msgs\b|#eval\b|\baxiom\b|\bsorry\b|\badmit\b|\bsorryAx\b|",
            r"\bnative_decide\b|\+native\b|\bnative\s*:=|\bbv_decide\b|",
            r"\bofReduceBool\b|\bofReduceNat\b|\breduceBool\b|\breduceNat\b|",
            r"\bskipKernelTC\b|\bbyAsSorry\b|\bproofAsSorry\b|\bdebug\.|\bwarn\.sorry\b|\blinter\.sorry\b|",
            r"(?:\bapply|\bexact|\brw|\bsimp)\?(?:$|[^A-Za-z0-9_'])|",
            r"\bunsafe\b|\bimplemented_by\b|\bextern\b|\bcsimp\b|\btrustCompiler\b|",
            r"\baddDecl\b|\baddDeclWithoutChecking\b|\bdoCheck\b|",
            r"\brun_cmd\b|\brun_elab\b|\brun_meta\b|\brun_tac\b|\bby_elab\b)"
        ))
        .expect("valid cheat regex")
    })
}

fn is_clean_verified_pass_with_opts(
    body: &str,
    opts_cmd_key: &str,
    summary: PayloadSummary,
    error: Option<&str>,
    header_promoted: bool,
) -> bool {
    if error.is_some() || !summary.has_env || summary.has_error || summary.sorry_count > 0 || header_promoted {
        return false;
    }
    if !opts_cmd_key.is_empty() && group_cheat_re().is_match(opts_cmd_key) {
        return false;
    }
    let stripped = strip_lean_comments_and_strings(body);
    has_top_level_decl_head(&stripped) && !group_cheat_re().is_match(&stripped)
}

pub fn build_router(state: Arc<AppState>) -> Router {
    Router::new()
        .route("/api/check", post(handle_api_check))
        .route("/api/check/", post(handle_api_check))
        .route("/verify", post(handle_verify))
        .route("/one_pass_verify_batch", post(handle_verify))
        .route("/api/groups/:group_id/cancel", post(handle_group_cancel))
        .route("/health", get(handle_health))
        .route("/health/", get(handle_health))
        .route("/", get(handle_health))
        .route("/health/live", get(handle_health_live))
        .route("/health/ready", get(handle_health_ready))
        .route("/api/info", get(handle_info))
        .route("/api/version", get(handle_info))
        .route("/metrics", get(handle_metrics))
        .route("/api/metrics", get(handle_metrics))
        .route("/debug/workers", get(handle_debug_workers))
        .route("/debug/requests", get(handle_debug_requests))
        .route("/openapi.json", get(handle_openapi))
        .route("/api/openapi.json", get(handle_openapi))
        .layer(DefaultBodyLimit::max(128 * 1024 * 1024))
        .with_state(state)
}

fn is_truthy_str(s: &str) -> bool {
    matches!(s.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes")
}

fn extract_tenant_scope(headers: &HeaderMap) -> String {
    let auth = headers.get(header::AUTHORIZATION).and_then(|v| v.to_str().ok()).unwrap_or("");
    let tenant = headers.get("x-tenant-id").or_else(|| headers.get("x-client-id")).and_then(|v| v.to_str().ok()).unwrap_or("");
    make_tenant_scope(auth, tenant)
}

fn verify_api_key(state: &AppState, headers: &HeaderMap) -> Result<(), Response> {
    let Some(ref expected) = state.api_key else { return Ok(()) };
    let provided = headers.get(header::AUTHORIZATION).and_then(|v| v.to_str().ok()).map(str::trim).unwrap_or("");
    let token = if provided.len() >= 7 && provided[..7].eq_ignore_ascii_case("bearer ") {
        provided[7..].trim()
    } else {
        provided
    };
    let (a, b) = (token.as_bytes(), expected.as_bytes());
    if a.len() == b.len() && bool::from(a.ct_eq(b)) {
        Ok(())
    } else {
        Err(json_error_response(state, StatusCode::UNAUTHORIZED, "Invalid or missing API key", None))
    }
}

fn json_status_response(state: &AppState, status: StatusCode, bytes: Vec<u8>, extra: &[(&'static str, String)]) -> Response {
    let mut b = Response::builder()
        .status(status)
        .header(header::CONTENT_TYPE, "application/json")
        .header(
            HeaderName::from_static("x-leanpool-fingerprint"),
            HeaderValue::from_str(&state.pins.fingerprint).unwrap_or_else(|_| HeaderValue::from_static("")),
        )
        .header(
            HeaderName::from_static("x-lean-version"),
            HeaderValue::from_str(&state.pins.lean_version).unwrap_or_else(|_| HeaderValue::from_static("")),
        );
    for (k, v) in extra {
        if let Ok(hv) = HeaderValue::from_str(v) { b = b.header(*k, hv); }
    }
    b.body(Body::from(bytes)).unwrap_or_else(|_| Response::new(Body::from("{}")))
}

fn json_val(state: &AppState, status: StatusCode, val: &serde_json::Value, extra: &[(&'static str, String)]) -> Response {
    json_status_response(state, status, serde_json::to_vec(val).unwrap_or_default(), extra)
}

fn json_error_response(state: &AppState, status: StatusCode, detail: &str, retry_after: Option<&str>) -> Response {
    let extra: Vec<(&'static str, String)> = retry_after.map(|r| ("retry-after", r.to_string())).into_iter().collect();
    json_val(state, status, &serde_json::json!({ "detail": detail }), &extra)
}

struct NormalizedRequest {
    items: Vec<(String, String)>,
    timeout_s: f64,
    infotree: Option<String>,
    debug: bool,
    reuse: bool,
    bypass_cache: bool,
    import_policy: String,
    options: BTreeMap<String, OptionValue>,
    opts_cmd_key: String,
    group_id: Option<String>,
    group_join: bool,
    stop_on_first_pass: bool,
    tenant_scope: String,
    total_bytes: usize,
}

fn parse_batch_request(state: &AppState, headers: &HeaderMap, raw_body: &Bytes, is_verify: bool) -> Result<NormalizedRequest, Response> {
    let e422 = |msg: &str| json_error_response(state, StatusCode::UNPROCESSABLE_ENTITY, msg, None);
    let val: serde_json::Value = serde_json::from_slice(raw_body)
        .map_err(|_| json_error_response(state, StatusCode::BAD_REQUEST, "Malformed JSON", None))?;
    let obj = val.as_object().ok_or_else(|| e422("Request body must be a JSON object"))?;

    let timeout_s = match obj.get("timeout") {
        None | Some(serde_json::Value::Null) => if is_verify { 300.0 } else { 30.0 },
        Some(v) => v.as_f64().filter(|f| f.is_finite() && *f > 0.0).map(|f| f.min(86_400.0))
            .ok_or_else(|| e422("timeout must be a finite number > 0"))?,
    };
    let infotree = match obj.get(if is_verify { "infotree_type" } else { "infotree" }) {
        None | Some(serde_json::Value::Null) => None,
        Some(serde_json::Value::String(s)) => {
            let trimmed = s.trim();
            if VALID_INFOTREE_MODES.contains(&trimmed) {
                Some(trimmed.to_string())
            } else {
                return Err(e422("Unsupported infotree mode"));
            }
        }
        _ => return Err(e422("Unsupported infotree mode")),
    };
    let import_policy = match obj.get("import_policy") {
        None | Some(serde_json::Value::Null) => "exact".to_string(),
        Some(serde_json::Value::String(s)) => {
            let trimmed = s.trim();
            if trimmed == "exact" || trimmed == "promote_mathlib" {
                trimmed.to_string()
            } else {
                return Err(e422("Unsupported import_policy"));
            }
        }
        _ => return Err(e422("Unsupported import_policy")),
    };

    let mut options = state.pool.default_options.clone();
    match obj.get("options") {
        None | Some(serde_json::Value::Null) => {}
        Some(serde_json::Value::Object(map)) => {
            for (k, v) in map {
                options.insert(k.clone(), OptionValue::from_json(v).map_err(|e| e422(&e))?);
            }
        }
        _ => return Err(e422("options must be a JSON object")),
    }
    let opts_cmd_key = validate_and_format_lean_options(&options).map_err(|e| e422(&e))?;

    let (list_key, id_field) = if is_verify { ("codes", "custom_id") } else { ("snippets", "id") };
    let raw_arr = obj.get(list_key).and_then(serde_json::Value::as_array)
        .ok_or_else(|| e422(&format!("Missing required array field '{list_key}'")))?;
    if raw_arr.is_empty() { return Err(e422(&format!("'{list_key}' must contain at least one item"))); }

    let (mut items, mut seen_ids, mut total_bytes) = (
        Vec::with_capacity(raw_arr.len()),
        if !is_verify { HashSet::with_capacity(raw_arr.len()) } else { HashSet::new() },
        0usize,
    );
    for entry in raw_arr {
        let eobj = entry.as_object().ok_or_else(|| e422("Batch item must be a JSON object"))?;
        let sid = match eobj.get(id_field) {
            Some(serde_json::Value::String(s)) => s.clone(),
            Some(serde_json::Value::Number(n)) => n.to_string(),
            _ => return Err(e422(&format!("Each item in '{list_key}' requires '{id_field}'"))),
        };
        let code = if is_verify {
            match eobj.get("proof") {
                Some(serde_json::Value::String(s)) => s.clone(),
                Some(serde_json::Value::Null) | None => eobj.get("code").and_then(serde_json::Value::as_str)
                    .map(str::to_string).ok_or_else(|| e422("Each item in 'codes' requires 'proof' or 'code' string"))?,
                _ => return Err(e422("'proof' must be a string")),
            }
        } else {
            let c = eobj.get("code").and_then(serde_json::Value::as_str)
                .map(str::to_string).ok_or_else(|| e422("Each item in 'snippets' requires 'code' string"))?;
            if !seen_ids.insert(sid.clone()) { return Err(e422("`snippets` must have unique ids")); }
            c
        };
        total_bytes += sid.len() + code.len();
        items.push((sid, code));
    }

    let group_id = match obj.get("group_id") {
        None | Some(serde_json::Value::Null) => None,
        Some(serde_json::Value::String(s)) => {
            if s.trim().is_empty() { return Err(e422("group_id cannot be empty")); }
            Some(normalize_group_id(s.trim()))
        }
        _ => return Err(e422("group_id must be a string")),
    };

    let bget = |k: &str, def: bool| -> Result<bool, Response> {
        match obj.get(k) {
            None | Some(serde_json::Value::Null) => Ok(def),
            Some(serde_json::Value::Bool(b)) => Ok(*b),
            Some(_) => Err(e422(&format!("'{k}' must be a boolean"))),
        }
    };
    let reuse = if is_verify { !bget("disable_cache", false)? } else { bget("reuse", true)? };
    let debug = if is_verify { false } else { bget("debug", false)? };
    let hdr_bypass = headers.get("x-bypass-cache").and_then(|v| v.to_str().ok()).map_or(false, is_truthy_str);
    let cc_bypass = headers.get(header::CACHE_CONTROL).and_then(|v| v.to_str().ok()).map_or(false, |s| {
        let low = s.to_ascii_lowercase();
        low.contains("no-cache") || low.contains("no-store")
    });
    let bypass_cache = bget("bypass_cache", false)? || !reuse || hdr_bypass || cc_bypass;
    let group_join = bget("group_join", false)?;
    let stop_on_first_pass = match obj.get("stop_after_first_verified") {
        None | Some(serde_json::Value::Null) => bget("stop_on_first_pass", false)?,
        Some(serde_json::Value::Bool(b)) => *b,
        Some(_) => return Err(e422("'stop_after_first_verified' must be a boolean")),
    };

    Ok(NormalizedRequest {
        items, timeout_s, infotree,
        debug,
        reuse,
        bypass_cache,
        import_policy, options, opts_cmd_key, group_id,
        group_join,
        stop_on_first_pass,
        tenant_scope: extract_tenant_scope(headers),
        total_bytes,
    })
}

struct ComputedItem {
    id: String,
    cache_status: &'static str,
    outcome: FlightOutcome,
}

struct DisconnectGuard { pool: Arc<PoolManager>, armed: bool }
impl Drop for DisconnectGuard {
    fn drop(&mut self) { if self.armed { self.pool.note_client_disconnect(); } }
}

struct ScheduledItem {
    orig_idx: usize,
    member_token: u64,
    id: String,
    code: String,
    parsed: ParsedSnippet,
    use_tier1_mathlib: bool,
    header_promoted: bool,
    eff_hdr: String,
    is_tainted: bool,
    cost_ms: f64,
    is_unbounded: bool,
    preamble: PreambleHashes,
    band: u8,
    cost_offset_s: f64,
}

struct BatchExecCtx {
    state: Arc<AppState>,
    timeout_s: f64,
    infotree: Option<String>,
    debug: bool,
    reuse: bool,
    bypass_cache: bool,
    import_policy: String,
    options: BTreeMap<String, OptionValue>,
    opts_cmd_key: String,
    group_id: Option<String>,
    stop_on_first_pass: bool,
    tenant_scope: String,
    route_label: &'static str,
    mathlib_closure: Arc<HashSet<String>>,
}

fn build_scheduled_item(ctx: &BatchExecCtx, prefix_routing_on: bool, orig_idx: usize, id: String, code: String) -> ScheduledItem {
    let parsed = parse_lean_snippet(&code);
    let (use_tier1_mathlib, header_promoted, eff_hdr) = if ctx.reuse {
        resolve_routing(
            &parsed, &ctx.import_policy, ctx.state.pool.settings.header_alias_enabled, &ctx.mathlib_closure,
        )
    } else {
        (false, false, parsed.canonical_header.clone())
    };
    let is_tainted = is_effectful_or_tainted_command(&code);
    let est = predict_lean_cost_ms(&parsed.body, ctx.timeout_s);
    let preamble = if use_tier1_mathlib && prefix_routing_on {
        extract_preamble_hashes(&parsed.line_aligned_body, &ctx.opts_cmd_key, ctx.timeout_s)
    } else {
        PreambleHashes::default()
    };
    let (band, cost_offset_s) = if est.is_unbounded { (3u8, 2.0) }
    else if !ctx.reuse || parsed.is_whole_file_fresh() { (2u8, 0.05) }
    else if !use_tier1_mathlib { (0u8, 0.0) }
    else if est.cost_ms < 95.0 && parsed.body.len() <= 2400 { (1u8, 0.0) }
    else { (1u8, ((est.cost_ms / 1000.0) * 0.25).min(0.5)) };

    ScheduledItem {
        orig_idx, member_token: ctx.state.pool.next_group_member_token(),
        id, code, parsed, use_tier1_mathlib, header_promoted, eff_hdr, is_tainted,
        cost_ms: est.cost_ms, is_unbounded: est.is_unbounded, preamble, band, cost_offset_s,
    }
}

async fn drain_batch_join_set(
    join_set: &mut JoinSet<(usize, ComputedItem)>,
    task_to_idx: &HashMap<tokio::task::Id, usize>,
    orig_ids: &[String],
    computed: &mut [Option<ComputedItem>],
) {
    while let Some(joined) = join_set.join_next().await {
        match joined {
            Ok((orig_idx, item)) => {
                if orig_idx < computed.len() {
                    computed[orig_idx] = Some(item);
                }
            }
            Err(err) => {
                let msg = if err.is_panic() {
                    "Internal task panic".to_string()
                } else {
                    format!("Internal task join error: {err}")
                };
                if let Some(&orig_idx) = task_to_idx.get(&err.id()) {
                    if orig_idx < computed.len() && computed[orig_idx].is_none() {
                        computed[orig_idx] = Some(ComputedItem {
                            id: orig_ids.get(orig_idx).cloned().unwrap_or_default(),
                            cache_status: "BYPASS",
                            outcome: FlightOutcome::err(msg, 0.0),
                        });
                    }
                }
            }
        }
    }
}

async fn handle_api_check(State(state): State<Arc<AppState>>, headers: HeaderMap, body: Bytes) -> Response {
    handle_check_impl(state, headers, body, false).await
}

async fn handle_verify(State(state): State<Arc<AppState>>, headers: HeaderMap, body: Bytes) -> Response {
    handle_check_impl(state, headers, body, true).await
}

async fn handle_check_impl(state: Arc<AppState>, headers: HeaderMap, body: Bytes, is_verify: bool) -> Response {
    if let Err(resp) = verify_api_key(&state, &headers) { return resp; }
    let req = match parse_batch_request(&state, &headers, &body, is_verify) { Ok(r) => r, Err(resp) => return resp };
    let _admit = match state.pool.try_admit(req.items.len(), req.total_bytes) {
        Ok(g) => g,
        Err(msg) => return json_error_response(&state, StatusCode::TOO_MANY_REQUESTS, &msg, Some("1")),
    };

    let mut disc_guard = DisconnectGuard { pool: Arc::clone(&state.pool), armed: true };
    let (t_total, n) = (Instant::now(), req.items.len());
    let join_history = req.group_join && !req.bypass_cache;
    let group_ticket = req.group_id.as_ref().map(|gid| state.pool.register_group_member(&req.tenant_scope, gid, join_history));

    if let Some(prior) = group_ticket.as_ref().and_then(|t| t.prior_winner.as_deref()).filter(|_| join_history) {
        let out: Vec<ComputedItem> = req.items.iter().map(|(sid, _)| ComputedItem {
            id: sid.clone(), cache_status: "BYPASS", outcome: cancelled_outcome(prior),
        }).collect();
        disc_guard.armed = false;
        return encode_batch_response(&state, &out, is_verify, req.debug, 0.0, t_total.elapsed().as_secs_f64() * 1000.0);
    }

    let orig_ids: Vec<String> = req.items.iter().map(|(id, _)| id.clone()).collect();
    let mut computed: Vec<Option<ComputedItem>> = (0..n).map(|_| None).collect();
    let t_exec = Instant::now();
    let prefix_routing_on = state.pool.launch_spec.use_prefix_cache || state.pool.settings.prefix_affinity;
    let shared_ctx = Arc::new(BatchExecCtx {
        state: Arc::clone(&state), timeout_s: req.timeout_s, infotree: req.infotree,
        debug: req.debug, reuse: req.reuse, bypass_cache: req.bypass_cache,
        import_policy: req.import_policy, options: req.options, opts_cmd_key: req.opts_cmd_key,
        group_id: req.group_id, stop_on_first_pass: req.stop_on_first_pass,
        tenant_scope: req.tenant_scope,
        route_label: if is_verify { "/verify" } else { "/api/check" },
        mathlib_closure: state.pool.mathlib_closure_snapshot(),
    });

    if n == 1 {
        let (sid, code) = req.items.into_iter().next().unwrap_or_default();
        let sched = build_scheduled_item(&shared_ctx, prefix_routing_on, 0, sid, code);
        let grx = group_ticket.as_ref().map(|t| t.rx.clone());
        computed[0] = Some(execute_one_item(Arc::clone(&shared_ctx), sched, grx, None).await);
    } else if n > 1 {
        let mut scheduled: Vec<ScheduledItem> = req.items.into_iter().enumerate()
            .map(|(i, (id, code))| build_scheduled_item(&shared_ctx, prefix_routing_on, i, id, code))
            .collect();
        let cmp_f = |a: f64, b: f64| a.partial_cmp(&b).unwrap_or(std::cmp::Ordering::Equal);
        if shared_ctx.group_id.is_some() && shared_ctx.stop_on_first_pass {
            scheduled.sort_by(|a, b| a.is_unbounded.cmp(&b.is_unbounded).then_with(|| cmp_f(a.cost_ms, b.cost_ms)).then_with(|| a.orig_idx.cmp(&b.orig_idx)));
            for s in &mut scheduled { s.cost_offset_s = 0.0; }
        } else {
            scheduled.sort_by(|a, b| {
                a.band.cmp(&b.band)
                    .then_with(|| if a.band == 3 { cmp_f(a.cost_ms, b.cost_ms) } else { cmp_f(b.cost_ms, a.cost_ms) })
                    .then_with(|| a.orig_idx.cmp(&b.orig_idx))
            });
        }

        let mut prefix_sems = HashMap::new();
        if n >= 4 && shared_ctx.reuse && state.pool.launch_spec.use_prefix_cache {
            let cohort_k = state.pool.settings.prefix_batch_k.max(1);
            let mut counts: HashMap<u64, usize> = HashMap::new();
            for s in &scheduled {
                if s.preamble.root_anchor != 0 { *counts.entry(s.preamble.root_anchor).or_insert(0) += 1; }
            }
            for (anchor, cnt) in counts {
                if cnt >= 4 && cnt > cohort_k {
                    prefix_sems.insert(anchor, Arc::new(tokio::sync::Semaphore::new(cohort_k)));
                }
            }
        }

        let mut join_set = JoinSet::new();
        let mut task_to_idx: HashMap<tokio::task::Id, usize> = HashMap::with_capacity(scheduled.len());
        for item in scheduled {
            let (orig_idx, ctx) = (item.orig_idx, Arc::clone(&shared_ctx));
            let grx = group_ticket.as_ref().map(|t| t.rx.clone());
            let psem = (item.preamble.root_anchor != 0).then(|| prefix_sems.get(&item.preamble.root_anchor).cloned()).flatten();
            let handle = join_set.spawn(async move { (orig_idx, execute_one_item(ctx, item, grx, psem).await) });
            task_to_idx.insert(handle.id(), orig_idx);
        }
        drain_batch_join_set(&mut join_set, &task_to_idx, &orig_ids, &mut computed).await;
    }

    let (exec_ms, total_ms) = (t_exec.elapsed().as_secs_f64() * 1000.0, t_total.elapsed().as_secs_f64() * 1000.0);
    let final_items: Vec<ComputedItem> = computed.into_iter().enumerate().map(|(idx, opt)| {
        opt.unwrap_or_else(|| ComputedItem {
            id: orig_ids.get(idx).cloned().unwrap_or_default(),
            cache_status: "BYPASS",
            outcome: FlightOutcome::err("Internal scheduling error", 0.0),
        })
    }).collect();
    disc_guard.armed = false;
    encode_batch_response(&state, &final_items, is_verify, shared_ctx.debug, exec_ms, total_ms)
}

fn cancelled_outcome(winner_id: &str) -> FlightOutcome {
    FlightOutcome {
        error: Some(format!("Cancelled after sibling '{winner_id}' verified")),
        cancelled: true,
        cancelled_by: Some(winner_id.to_string()),
        ..Default::default()
    }
}

async fn race_group_cancel<T>(
    group_rx: &mut Option<watch::Receiver<Option<GroupWinner>>>,
    self_token: u64,
    fut: impl Future<Output = T>,
) -> Result<T, String> {
    let Some(grx) = group_rx.as_mut() else { return Ok(fut.await); };
    let cancel_fut = async {
        loop {
            if let Some(w) = grx.borrow().clone() {
                if w.member_token != Some(self_token) { return w.display_id; }
            }
            if grx.changed().await.is_err() { std::future::pending::<()>().await; }
        }
    };
    tokio::select! {
        biased;
        winner = cancel_fut => Err(winner),
        res = fut => Ok(res),
    }
}

async fn execute_one_item(
    ctx: Arc<BatchExecCtx>,
    item: ScheduledItem,
    mut group_rx: Option<watch::Receiver<Option<GroupWinner>>>,
    prefix_sem: Option<Arc<tokio::sync::Semaphore>>,
) -> ComputedItem {
    let (t_item, item) = (Instant::now(), Arc::new(item));
    let self_token = item.member_token;
    if let Some(w) = group_rx.as_ref().and_then(|rx| rx.borrow().clone()).filter(|w| w.member_token != Some(self_token)) {
        return ComputedItem { id: item.id.clone(), cache_status: "BYPASS", outcome: cancelled_outcome(&w.display_id) };
    }

    let _prefix_permit = if let Some(ref sem) = prefix_sem {
        match race_group_cancel(&mut group_rx, self_token, sem.acquire()).await {
            Ok(p) => p.ok(),
            Err(winner_id) => return ComputedItem { id: item.id.clone(), cache_status: "BYPASS", outcome: cancelled_outcome(&winner_id) },
        }
    } else {
        None
    };

    if item.use_tier1_mathlib && !item.parsed.is_canonical_mathlib() && !item.header_promoted {
        ctx.state.pool.note_tier1_closure_hit();
    }

    let cache_enabled = ctx.state.cache.cache_enabled();
    let sf_enabled = ctx.state.cache.singleflight_enabled();
    let hard_max_s = ctx.state.pool.settings.hard_max_timeout_s;
    let max_wait_s = ctx.state.pool.settings.max_wait_s;

    let eligible = !ctx.bypass_cache && ctx.reuse && !item.is_tainted;
    let use_l1 = eligible && cache_enabled;
    let use_sf = eligible && sf_enabled && ctx.timeout_s <= hard_max_s;

    let raw_hdr_differs = item.parsed.routing_mode == RoutingMode::CachedHeader
        && !item.use_tier1_mathlib
        && item.parsed.raw_header.trim_end_matches([' ', '\n', '\r']) != item.parsed.canonical_header;
    let routing_hdr_tag = if raw_hdr_differs {
        let raw_h = hex_encode(&blake2b_bytes(item.parsed.raw_header.as_bytes(), 8));
        format!("{}:{}:raw={raw_h}", item.parsed.routing_mode.as_str(), item.eff_hdr)
    } else {
        format!("{}:{}", item.parsed.routing_mode.as_str(), item.eff_hdr)
    };
    let fg_tag = if ctx.infotree.as_deref() == Some("failure_goals") { "|fg=1" } else { "" };
    let cache_key = make_cache_key(
        &ctx.state.cache_workspace_fp, &routing_hdr_tag, &item.parsed.line_aligned_body,
        ctx.infotree.as_deref(), &ctx.import_policy, &ctx.opts_cmd_key, fg_tag,
    );

    let (cache_status, outcome) = if !use_l1 && !use_sf {
        ctx.state.cache.note_bypass();
        let out = race_group_cancel(&mut group_rx, self_token, execute_uncached_lean(&ctx, &item, ctx.timeout_s, None))
            .await
            .unwrap_or_else(|w| cancelled_outcome(&w));
        ("BYPASS", out)
    } else if !use_sf {
        if let Some(hit) = ctx.state.cache.get_l1(&cache_key) {
            (
                "HIT",
                FlightOutcome {
                    raw_response: Some(hit.raw_response), summary: hit.summary,
                    elapsed_s: t_item.elapsed().as_secs_f64(), cacheable: true,
                    header_promoted: hit.header_promoted, positions_shifted: hit.positions_shifted,
                    diagnostics: ctx.debug.then(|| serde_json::json!({ "repl_uuid": "cache-hit", "cached": true })),
                    ..Default::default()
                },
            )
        } else {
            ctx.state.cache.note_miss();
            let out = race_group_cancel(&mut group_rx, self_token, execute_uncached_lean(&ctx, &item, ctx.timeout_s, None))
                .await
                .unwrap_or_else(|w| cancelled_outcome(&w));
            ctx.state.cache.store_l1(cache_key, &out);
            (if out.cancelled { "BYPASS" } else { "MISS" }, out)
        }
    } else {
        match ctx.state.cache.lookup_or_register(cache_key) {
            CacheLookup::Hit(hit) => (
                "HIT",
                FlightOutcome {
                    raw_response: Some(hit.raw_response), summary: hit.summary,
                    elapsed_s: t_item.elapsed().as_secs_f64(), cacheable: true,
                    header_promoted: hit.header_promoted, positions_shifted: hit.positions_shifted,
                    diagnostics: ctx.debug.then(|| serde_json::json!({ "repl_uuid": "cache-hit", "cached": true })),
                    ..Default::default()
                },
            ),
            CacheLookup::Coalesced(wait_guard) => {
                let mut rx = wait_guard.rx();
                let mut exec_rx = wait_guard.exec_started_rx();
                let mut out = await_flight_or_cancel(&mut rx, &mut exec_rx, &mut group_rx, self_token, max_wait_s, ctx.timeout_s).await;
                if ctx.debug && out.diagnostics.is_none() {
                    out.diagnostics = Some(serde_json::json!({ "repl_uuid": "singleflight-coalesced", "cached": true }));
                }
                let st = if out.cancelled {
                    "BYPASS"
                } else if !cache_enabled {
                    "COALESCE"
                } else if out.cacheable && out.error.is_none() {
                    "HIT"
                } else {
                    "MISS"
                };
                (st, out)
            }
            CacheLookup::Leader(flight, leader_guard, wait_guard) => {
                let (ctx_bg, item_bg, flight_bg) = (Arc::clone(&ctx), Arc::clone(&item), Arc::clone(&flight));
                let handle = tokio::spawn(async move {
                    let out = execute_uncached_lean(&ctx_bg, &item_bg, hard_max_s, Some(&flight_bg)).await;
                    ctx_bg.state.cache.finish_flight(cache_key, leader_guard, Arc::new(out));
                });
                flight.set_abort_handle(handle.abort_handle());
                let mut rx = wait_guard.rx();
                let mut exec_rx = wait_guard.exec_started_rx();
                let out = await_flight_or_cancel(&mut rx, &mut exec_rx, &mut group_rx, self_token, max_wait_s, ctx.timeout_s).await;
                (if out.cancelled { "BYPASS" } else { "MISS" }, out)
            }
        }
    };

    if let Some(ref gid) = ctx.group_id {
        if ctx.stop_on_first_pass
            && !outcome.cancelled
            && is_clean_verified_pass_with_opts(&item.parsed.body, &ctx.opts_cmd_key, outcome.summary, outcome.error.as_deref(), outcome.header_promoted)
        {
            ctx.state.pool.cancel_group(&ctx.tenant_scope, gid, &item.id, Some(self_token), false);
        }
    }

    ctx.state.traces.record(RequestTrace {
        ts: now_unix_s(), snippet_id: item.id.clone(), route: ctx.route_label.to_string(),
        cache_status: cache_status.to_string(), duration_ms: (outcome.elapsed_s * 100_000.0).round() / 100.0,
        has_error: outcome.summary.has_error || outcome.error.is_some(),
        sorries: outcome.summary.sorry_count, cancelled: outcome.cancelled, error: outcome.error.clone(),
    });
    ComputedItem { id: item.id.clone(), cache_status, outcome }
}

async fn await_flight_or_cancel(
    rx: &mut watch::Receiver<Option<Arc<FlightOutcome>>>,
    exec_rx: &mut watch::Receiver<Option<Instant>>,
    group_rx: &mut Option<watch::Receiver<Option<GroupWinner>>>,
    self_token: u64,
    max_wait_s: f64,
    timeout_s: f64,
) -> FlightOutcome {
    let q_wait_s = max_wait_s.max(timeout_s).clamp(0.05, 86_400.0);
    let exec_dur = Duration::from_secs_f64(timeout_s.clamp(0.05, 86_400.0));
    let wait_fut = async {
        if let Some(out) = rx.borrow().clone() {
            return Ok((*out).clone());
        }
        let initial_started = *exec_rx.borrow();
        let started_at = if let Some(ts) = initial_started {
            ts
        } else {
            let q_deadline = tokio::time::Instant::now() + Duration::from_secs_f64(q_wait_s);
            loop {
                tokio::select! {
                    biased;
                    res = rx.changed() => {
                        if res.is_err() {
                            return Ok(FlightOutcome::err("Singleflight leader terminated", 0.0));
                        }
                        if let Some(out) = rx.borrow().clone() {
                            return Ok((*out).clone());
                        }
                    }
                    res = exec_rx.changed() => {
                        if let Some(ts) = *exec_rx.borrow() {
                            break ts;
                        }
                        if res.is_err() {
                            break Instant::now();
                        }
                    }
                    _ = tokio::time::sleep_until(q_deadline) => {
                        return Err(q_wait_s);
                    }
                }
            }
        };
        if let Some(out) = rx.borrow().clone() {
            return Ok((*out).clone());
        }
        let rem = (started_at + exec_dur).saturating_duration_since(Instant::now());
        if rem.is_zero() {
            return Err(timeout_s);
        }
        let exec_wait = async {
            loop {
                if let Some(out) = rx.borrow().clone() {
                    return (*out).clone();
                }
                if rx.changed().await.is_err() {
                    return FlightOutcome::err("Singleflight leader terminated", 0.0);
                }
            }
        };
        tokio::time::timeout(rem, exec_wait).await.map_err(|_| timeout_s)
    };
    match race_group_cancel(group_rx, self_token, wait_fut).await {
        Err(winner) => cancelled_outcome(&winner),
        Ok(Ok(out)) => out,
        Ok(Err(t)) => FlightOutcome::err(format!("Lean REPL command timed out in {t:?} seconds"), t),
    }
}

fn resolve_routing(
    parsed: &ParsedSnippet,
    import_policy: &str,
    header_alias_enabled: bool,
    mathlib_closure: &HashSet<String>,
) -> (bool, bool, String) {
    if parsed.routing_mode != RoutingMode::CachedHeader {
        return (false, false, parsed.canonical_header.clone());
    }
    if parsed.is_canonical_mathlib() {
        return (true, false, CANONICAL_MATHLIB_HEADER.to_string());
    }
    if import_policy == "promote_mathlib" && parsed.can_promote_to_mathlib(Some(mathlib_closure)) {
        return (true, true, CANONICAL_MATHLIB_HEADER.to_string());
    }
    if header_alias_enabled && parsed.is_mathlib_closure_equivalent(Some(mathlib_closure)) {
        return (true, false, CANONICAL_MATHLIB_HEADER.to_string());
    }
    (false, false, parsed.canonical_header.clone())
}

fn outcome_from_validated(
    raw: Arc<Vec<u8>>,
    dt: f64,
    header_promoted: bool,
    positions_shifted: bool,
    diagnostics: Option<serde_json::Value>,
    allow_cache: bool,
) -> (FlightOutcome, bool) {
    match validate_and_inspect_lean_payload(&raw) {
        Ok((summary, cacheable, patched)) => (
            FlightOutcome {
                raw_response: Some(patched.map(Arc::new).unwrap_or(raw)), summary, elapsed_s: dt,
                cacheable: allow_cache && cacheable, header_promoted, positions_shifted, diagnostics,
                ..Default::default()
            },
            true,
        ),
        Err(proto_err) => (
            FlightOutcome {
                error: Some(proto_err),
                summary: PayloadSummary { has_error: true, sorry_count: 0, has_env: false },
                elapsed_s: dt, header_promoted, positions_shifted, diagnostics,
                ..Default::default()
            },
            false,
        ),
    }
}

async fn acquire_tier_worker(
    pool: &Arc<PoolManager>,
    item: &ScheduledItem,
    exec_timeout_s: f64,
    is_fast_lane: bool,
    cost_offset_s: f64,
) -> Result<Box<ReplWorker>, PrepFailure> {
    if item.use_tier1_mathlib {
        pool.acquire_mathlib_repl(exec_timeout_s, is_fast_lane, cost_offset_s, item.preamble).await
    } else if item.parsed.is_empty_header() {
        pool.acquire_init_repl(exec_timeout_s).await
    } else {
        pool.acquire_fallback_repl(&item.eff_hdr, exec_timeout_s).await
    }
}

async fn finish_worker_outcome(
    pool: &Arc<PoolManager>,
    mut guard: ActiveWorkerGuard,
    raw: Arc<Vec<u8>>,
    dt: f64,
    item: &ScheduledItem,
    shifted: bool,
    diag_meta: Option<serde_json::Value>,
    is_tainted: bool,
    record_prefix: bool,
) -> FlightOutcome {
    pool.record_latency_s(dt);
    let (out, valid) = outcome_from_validated(raw, dt, item.header_promoted, shifted, diag_meta, true);
    if valid {
        if let Some(mut w) = guard.take() {
            if is_tainted { w.retire_requested = true; }
            else if record_prefix && item.preamble.root_anchor != 0 {
                w.record_warm_prefix(item.preamble.root_anchor, item.preamble.full_prefix);
            }
            pool.release_repl(w).await;
        }
    } else {
        guard.set_abort_reason("kill");
        if let Some(mut w) = guard.take() {
            w.protocol_violation = true;
            w.retire_requested = true;
            pool.destroy_repl(w, "kill").await;
        }
    }
    out
}

async fn run_whole_file_helper(
    ctx: &BatchExecCtx,
    item: &ScheduledItem,
    exec_timeout_s: f64,
    t0: Instant,
    flight: Option<&InflightFlight>,
    allow_cache: bool,
) -> FlightOutcome {
    let pool = &ctx.state.pool;
    let (cmd_code, shifted) = match inject_options_into_whole_file(&item.code, &item.parsed, &ctx.options) {
        Ok(v) => v,
        Err(e) => return FlightOutcome { header_promoted: false, ..FlightOutcome::err(e, t0.elapsed().as_secs_f64()) },
    };
    match pool.run_whole_file_fresh(&cmd_code, exec_timeout_s, ctx.infotree.as_deref(), flight).await {
        Ok((raw, dt)) => {
            pool.record_latency_s(dt);
            let diag = ctx.debug.then(|| serde_json::json!({ "tier": "oneshot" }));
            outcome_from_validated(Arc::new(raw), dt, false, shifted, diag, allow_cache).0
        }
        Err(e) => FlightOutcome {
            header_promoted: false, positions_shifted: shifted,
            ..FlightOutcome::err(e.to_string(), t0.elapsed().as_secs_f64())
        },
    }
}

async fn execute_uncached_lean(
    ctx: &BatchExecCtx,
    item: &ScheduledItem,
    exec_timeout_s: f64,
    flight: Option<&InflightFlight>,
) -> FlightOutcome {
    let (t0, pool) = (Instant::now(), &ctx.state.pool);
    if !ctx.reuse || item.parsed.is_whole_file_fresh() {
        return run_whole_file_helper(ctx, item, exec_timeout_s, t0, flight, ctx.reuse).await;
    }

    let empty_opts = BTreeMap::new();
    let baked = if item.parsed.is_empty_header() { &pool.default_options } else { &empty_opts };
    let (cmd_body, shifted) = match inject_options_into_aligned_body(&item.parsed, &ctx.options, baked) {
        Ok(v) => v,
        Err(e) => return FlightOutcome { header_promoted: item.header_promoted, ..FlightOutcome::err(e, t0.elapsed().as_secs_f64()) },
    };
    let is_fast_lane = !item.is_unbounded && item.cost_ms < 95.0 && item.parsed.body.len() <= 2400;

    for attempt in 0..2usize {
        let worker = match acquire_tier_worker(pool, item, exec_timeout_s, is_fast_lane, item.cost_offset_s).await {
            Ok(w) => w,
            Err(fail) => {
                if let Some(raw) = fail.raw_response {
                    if !item.use_tier1_mathlib
                        && !item.parsed.is_empty_header()
                        && item.parsed.raw_header.trim_end_matches([' ', '\n', '\r']) != item.parsed.canonical_header
                    {
                        return run_whole_file_helper(ctx, item, exec_timeout_s, t0, flight, false).await;
                    }
                    pool.record_latency_s(fail.elapsed_s);
                    return outcome_from_validated(raw, fail.elapsed_s, item.header_promoted, shifted, None, false).0;
                }
                return FlightOutcome {
                    header_promoted: item.header_promoted, positions_shifted: shifted,
                    ..FlightOutcome::err(fail.error, fail.elapsed_s)
                };
            }
        };

        if let Some(f) = flight {
            f.mark_exec_started();
        }
        let mut guard = ActiveWorkerGuard::new(worker, Arc::clone(pool));
        if item.is_tainted {
            if let Some(w) = guard.worker_mut() {
                w.retire_requested = true;
            }
        }
        let diag_meta = ctx.debug.then(|| {
            guard.worker_ref().map(|w| serde_json::json!({
                "repl_uuid": w.uuid, "tier": w.tier, "core_rank": w.core_rank, "cpu_core": w.cpu_core,
            }))
        }).flatten();

        let cmd_res = match guard.worker_mut() {
            Some(w) => w.send_command(&cmd_body, exec_timeout_s, ctx.infotree.as_deref(), false, true).await,
            None => Err(ReplError::Io("Missing worker".to_string())),
        };
        let is_tainted = item.is_tainted;

        match cmd_res {
            Ok((raw, dt, _)) => {
                return finish_worker_outcome(pool, guard, Arc::new(raw), dt, item, shifted, diag_meta, is_tainted, true).await;
            }
            Err(ReplError::StaleFrame(_)) if attempt == 0 => {
                guard.set_abort_reason("kill");
                if let Some(w) = guard.take() { pool.destroy_repl(w, "kill").await; }
                continue;
            }
            Err(ReplError::LimitOverrun(msg)) if ctx.infotree.as_deref() == Some("failure_goals") => {
                guard.set_abort_reason("kill");
                if let Some(w) = guard.take() { pool.destroy_repl(w, "kill").await; }
                if let Ok(retry_w) = acquire_tier_worker(pool, item, exec_timeout_s, true, 0.0).await {
                    let mut rg = ActiveWorkerGuard::new(retry_w, Arc::clone(pool));
                    if item.is_tainted {
                        if let Some(w) = rg.worker_mut() { w.retire_requested = true; }
                    }
                    let res2 = match rg.worker_mut() {
                        Some(w) => w.send_command(&cmd_body, exec_timeout_s, None, false, true).await,
                        None => Err(ReplError::Io("Missing worker".to_string())),
                    };
                    if let Ok((raw2, dt2, _)) = res2 {
                        let patched = Arc::new(attach_empty_infotree(&raw2));
                        return finish_worker_outcome(pool, rg, patched, dt2, item, shifted, diag_meta, is_tainted, false).await;
                    }
                    rg.set_abort_reason("kill");
                    if let Some(w) = rg.take() { pool.destroy_repl(w, "kill").await; }
                }
                return FlightOutcome {
                    header_promoted: item.header_promoted, positions_shifted: shifted, diagnostics: diag_meta,
                    ..FlightOutcome::err(msg, t0.elapsed().as_secs_f64())
                };
            }
            Err(err) => {
                let is_timeout = matches!(err, ReplError::Timeout(_));
                guard.set_abort_reason(if is_timeout { "timeout" } else { "kill" });
                if let Some(w) = guard.take() {
                    if is_timeout { pool.abort_inflight_repl(w, "timeout").await; }
                    else { pool.destroy_repl(w, "kill").await; }
                }
                return FlightOutcome {
                    header_promoted: item.header_promoted, positions_shifted: shifted, diagnostics: diag_meta,
                    ..FlightOutcome::err(err.to_string(), t0.elapsed().as_secs_f64())
                };
            }
        }
    }

    FlightOutcome {
        header_promoted: item.header_promoted, positions_shifted: shifted,
        ..FlightOutcome::err("REPL execution failed after retry", t0.elapsed().as_secs_f64())
    }
}

fn attach_empty_infotree(raw: &[u8]) -> Vec<u8> {
    serde_json::from_slice::<serde_json::Value>(raw)
        .ok()
        .and_then(|mut v| {
            v.as_object_mut()?.insert("infotree".to_string(), serde_json::Value::Array(Vec::new()));
            serde_json::to_vec(&v).ok()
        })
        .unwrap_or_else(|| raw.to_vec())
}

fn push_json_str(buf: &mut Vec<u8>, s: &str, fallback: &str) {
    buf.extend_from_slice(serde_json::to_string(s).unwrap_or_else(|_| fallback.to_string()).as_bytes());
}

fn encode_batch_response(state: &AppState, items: &[ComputedItem], is_verify: bool, debug: bool, exec_ms: f64, total_ms: f64) -> Response {
    let est_cap = 32 + items.len() * 128 + items.iter().filter_map(|i| i.outcome.raw_response.as_ref()).map(|r| r.len()).sum::<usize>();
    let (mut buf, mut statuses, mut ryu_buf) = (Vec::with_capacity(est_cap), HashSet::new(), ryu::Buffer::new());
    buf.extend_from_slice(b"{\"results\":[");

    for (idx, item) in items.iter().enumerate() {
        statuses.insert(item.cache_status);
        if idx > 0 { buf.push(b','); }
        buf.extend_from_slice(if is_verify { b"{\"custom_id\":" } else { b"{\"id\":" });
        push_json_str(&mut buf, &item.id, "\"\"");

        let safe_dt = if item.outcome.elapsed_s.is_finite() { (item.outcome.elapsed_s * 1_000_000.0).round() / 1_000_000.0 } else { 0.0 };
        if !is_verify {
            buf.extend_from_slice(b",\"time\":");
            buf.extend_from_slice(ryu_buf.format_finite(safe_dt).as_bytes());
            if let Some(ref raw) = item.outcome.raw_response {
                buf.extend_from_slice(b",\"response\":");
                buf.extend_from_slice(raw);
            }
        } else if let Some(ref raw) = item.outcome.raw_response {
            buf.extend_from_slice(b",\"response\":");
            buf.extend_from_slice(&splice_json_object_field_f64(raw, "time", safe_dt));
        } else if item.outcome.cancelled {
            buf.extend_from_slice(b",\"response\":{\"messages\":[{\"severity\":\"error\",\"data\":");
            push_json_str(&mut buf, item.outcome.error.as_deref().unwrap_or("Cancelled"), "\"Cancelled\"");
            buf.extend_from_slice(b"}],\"time\":");
            buf.extend_from_slice(ryu_buf.format_finite(safe_dt).as_bytes());
            buf.push(b'}');
        }

        if let Some(ref err) = item.outcome.error {
            buf.extend_from_slice(b",\"error\":");
            push_json_str(&mut buf, err, "\"error\"");
        }
        if item.outcome.header_promoted { buf.extend_from_slice(b",\"header_promoted\":true"); }
        if item.outcome.positions_shifted { buf.extend_from_slice(b",\"positions_shifted\":true"); }
        if item.outcome.cancelled {
            buf.extend_from_slice(b",\"verdict\":\"cancelled\",\"cancelled\":true");
            if let Some(ref by) = item.outcome.cancelled_by {
                buf.extend_from_slice(b",\"cancelled_by\":");
                push_json_str(&mut buf, by, "\"\"");
            }
        }
        if !is_verify && debug {
            let diag = item.outcome.diagnostics.clone().unwrap_or_else(|| serde_json::json!({}));
            if let Ok(dj) = serde_json::to_vec(&diag) {
                buf.extend_from_slice(b",\"diagnostics\":");
                buf.extend_from_slice(&dj);
            }
        }
        buf.push(b'}');
    }
    buf.extend_from_slice(b"]}");

    let cache_hdr = match statuses.len() { 0 => "BYPASS", 1 => *statuses.iter().next().unwrap_or(&"BYPASS"), _ => "MIXED" };
    json_status_response(state, StatusCode::OK, buf, &[
        ("x-cache-status", cache_hdr.to_string()),
        ("server-timing", format!("exec;dur={exec_ms:.2}, total;dur={total_ms:.2}")),
    ])
}

#[derive(Deserialize, Default)]
struct GroupCancelReq { winner_id: Option<String> }

async fn handle_group_cancel(State(state): State<Arc<AppState>>, Path(group_id): Path<String>, headers: HeaderMap, body: Bytes) -> Response {
    if let Err(resp) = verify_api_key(&state, &headers) { return resp; }
    let echo_gid = group_id.trim().to_string();
    let norm_gid = normalize_group_id(&echo_gid);
    if norm_gid.is_empty() { return json_error_response(&state, StatusCode::UNPROCESSABLE_ENTITY, "group_id cannot be empty", None); }
    let req: GroupCancelReq = if body.is_empty() { GroupCancelReq::default() } else {
        match serde_json::from_slice(&body) { Ok(v) => v, Err(_) => return json_error_response(&state, StatusCode::BAD_REQUEST, "Malformed JSON", None) }
    };
    let winner_id = req.winner_id.map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).unwrap_or_else(|| "client".to_string());
    let cancelled = state.pool.cancel_group(&extract_tenant_scope(&headers), &norm_gid, &winner_id, None, true);
    json_val(&state, StatusCode::OK, &serde_json::json!({ "group_id": echo_gid, "winner_id": winner_id, "cancelled_inflight": cancelled }), &[])
}

fn lifecycle_state(pool: &PoolManager) -> (&'static str, &'static str, StatusCode, Vec<String>) {
    if pool.is_shutting_down() { return ("draining", "draining", StatusCode::SERVICE_UNAVAILABLE, Vec::new()); }
    let degraded = pool.degraded_reasons();
    if !pool.is_pool_ready() {
        if pool.is_wave2_settled() {
            return ("unhealthy", "unhealthy", StatusCode::SERVICE_UNAVAILABLE, degraded);
        }
        return ("starting", "starting", StatusCode::SERVICE_UNAVAILABLE, degraded);
    }
    if !pool.is_wave2_settled() { ("ok", "warming", StatusCode::OK, degraded) }
    else if !degraded.is_empty() { ("ok", "degraded", StatusCode::OK, degraded) }
    else { ("ok", "ready", StatusCode::OK, Vec::new()) }
}

fn json_lifecycle_response(state: &AppState, code: StatusCode, payload: &serde_json::Value) -> Response {
    let extra: Vec<(&'static str, String)> = (code == StatusCode::SERVICE_UNAVAILABLE).then(|| ("retry-after", "1".to_string())).into_iter().collect();
    json_val(state, code, payload, &extra)
}

async fn handle_health(State(state): State<Arc<AppState>>) -> Response {
    let snap = state.pool.stats_snapshot();
    let (status_str, st_label, code, degraded) = lifecycle_state(&state.pool);
    let (t1, sb, t2a, t2b, adm) = (&snap["tier1_mathlib"], &snap["standby_mathlib"], &snap["tier2a_init"], &snap["tier2b_fallback"], &snap["admission"]);
    let warm_headers = state.pool.warm_headers_list();
    let payload = serde_json::json!({
        "schema": "leanpool.health/1", "status": status_str, "state": st_label,
        "verifier_version": state.pins.verifier_version, "server_version": state.pins.server_version,
        "lean_version": state.pins.lean_version, "lean_toolchain": state.pins.lean_toolchain,
        "mathlib_rev": state.pins.mathlib_rev, "project_dir": state.pins.project_dir,
        "project_git_sha": state.pins.project_git_sha, "repl_bin": state.pins.repl_bin,
        "repl_version": state.pins.repl_version, "workspace_fingerprint": state.pins.workspace_fingerprint,
        "fingerprint": state.pins.fingerprint, "profile": state.pins.profile, "protocol": state.pins.protocol,
        "cache_enabled": state.pool.settings.cache_enabled, "singleflight_enabled": state.pool.settings.singleflight_enabled, "lake_lean_options": state.pins.lake_lean_options,
        "smt_enabled": snap["smt_enabled"], "pool_ready": state.pool.is_pool_ready(),
        "wave2_settled": state.pool.is_wave2_settled(), "degraded_reasons": degraded,
        "uptime_s": state.pool.uptime_s(), "warm_headers": warm_headers,
        "tier1_closure_modules_count": state.pool.mathlib_closure_len(),
        "pins": state.pins.pins_obj, "capabilities": state.pool.launch_spec.caps,
        "capacity": {
            "workers": {
                "tier1": { "ready": t1["free"], "busy": t1["busy"], "min": t1["min"], "target": t1["max"], "max": t1["max"] },
                "standby": { "ready": sb["ready"], "target": sb["target"] },
                "init": { "ready": t2a["free"], "busy": t2a["busy"] },
                "fallback": { "ready": t2b["idle"], "busy": t2b["busy"], "max": t2b["max"] },
            },
            "queue_depth": adm["queued_snippets"], "warm_headers": warm_headers,
        }
    });
    json_lifecycle_response(&state, code, &payload)
}

async fn handle_health_live(State(state): State<Arc<AppState>>) -> Response {
    json_status_response(&state, StatusCode::OK, b"{\"status\":\"ok\",\"live\":true}".to_vec(), &[])
}

async fn handle_health_ready(State(state): State<Arc<AppState>>) -> Response {
    let (status_str, st_label, code, degraded) = lifecycle_state(&state.pool);
    json_lifecycle_response(&state, code, &serde_json::json!({ "status": status_str, "state": st_label, "degraded_reasons": degraded }))
}

async fn handle_info(State(state): State<Arc<AppState>>) -> Response {
    let payload = serde_json::json!({
        "schema": "leanpool.info/1", "server": "max-lean-server-rs",
        "pins": state.pins.pins_obj, "capabilities": state.pool.launch_spec.caps,
    });
    json_val(&state, StatusCode::OK, &payload, &[("etag", format!("\"{}\"", state.pins.fingerprint))])
}

async fn handle_metrics(State(state): State<Arc<AppState>>, Query(q): Query<HashMap<String, String>>, headers: HeaderMap) -> Response {
    let fmt = q.get("format").map(|s| s.to_ascii_lowercase());
    let accept_plain = headers.get(header::ACCEPT).and_then(|v| v.to_str().ok()).map_or(false, |s| s.contains("text/plain"));
    let want_prom = fmt.as_deref() == Some("prometheus") || (accept_plain && fmt.as_deref() != Some("json"));
    let (pool_snap, cache_snap) = (state.pool.stats_snapshot(), state.cache.stats());

    if want_prom {
        let (t1, sb, t2a, t2b, adm, mem, lat, c, hist) = (
            &pool_snap["tier1_mathlib"], &pool_snap["standby_mathlib"], &pool_snap["tier2a_init"],
            &pool_snap["tier2b_fallback"], &pool_snap["admission"], &pool_snap["memory"],
            &pool_snap["latency_ms"], &pool_snap["counters"], &pool_snap["latency_histogram"],
        );
        let u = |v: &serde_json::Value| v.as_u64().unwrap_or(0);
        let f = |v: &serde_json::Value| v.as_f64().unwrap_or(0.0);
        let mut txt = String::with_capacity(3072);
        let _ = writeln!(
            txt,
            "# HELP kimina_build_info Static Lean/Mathlib/verifier pin metadata\n# TYPE kimina_build_info gauge\n\
             kimina_build_info{{lean_version=\"{}\",lean_toolchain=\"{}\",mathlib_rev=\"{}\",verifier_version=\"{}\",fingerprint=\"{}\",protocol=\"{}\",profile=\"{}\",server=\"rust\"}} 1\n\
             kimina_uptime_seconds {}\nkimina_pool_ready {}\nkimina_tier1_closure_modules_count {}\n\
             kimina_profile_repro {}\nkimina_cache_enabled {}\nkimina_singleflight_enabled {}",
            state.pins.lean_version, state.pins.lean_toolchain, state.pins.mathlib_rev,
            state.pins.verifier_version, state.pins.fingerprint, state.pins.protocol, state.pins.profile,
            state.pool.uptime_s(), u8::from(state.pool.is_pool_ready()), state.pool.mathlib_closure_len(),
            u8::from(state.pool.settings.is_repro_profile()),
            u8::from(cache_snap.cache_enabled),
            u8::from(cache_snap.singleflight_enabled),
        );
        for k in ["min", "max", "free", "busy", "waiters"] {
            let _ = writeln!(txt, "kimina_tier1_mathlib_{k} {}", u(&t1[k]));
        }
        let _ = writeln!(
            txt,
            "kimina_standby_ready {}\nkimina_standby_burst_busy {}\nkimina_tier2a_init_free {}\n\
             kimina_tier2a_init_busy {}\nkimina_tier2b_fallback_idle {}\nkimina_tier2b_fallback_busy {}\n\
             kimina_admission_queued_snippets {}\nkimina_admission_queued_bytes {}\nkimina_tracked_anon_rss_mb {}",
            u(&sb["ready"]), u(&sb["burst_busy"]), u(&t2a["free"]), u(&t2a["busy"]),
            u(&t2b["idle"]), u(&t2b["busy"]), u(&adm["queued_snippets"]), u(&adm["queued_bytes"]),
            f(&mem["tracked_anon_rss_mb"]),
        );
        if let Some(cmap) = c.as_object() {
            for (k, v) in cmap {
                if let Some(n) = v.as_u64() { let _ = writeln!(txt, "kimina_pool_{k} {n}"); }
            }
        }
        txt.push_str("# HELP kimina_snippet_duration_seconds Lean worker roundtrip duration histogram\n# TYPE kimina_snippet_duration_seconds histogram\n");
        if let Some(buckets) = hist["buckets"].as_array() {
            for b in buckets {
                let le = b.get(0).and_then(serde_json::Value::as_str).unwrap_or("+Inf");
                let _ = writeln!(txt, "kimina_snippet_duration_seconds_bucket{{le=\"{le}\"}} {}", b.get(1).and_then(serde_json::Value::as_u64).unwrap_or(0));
            }
        }
        let _ = writeln!(
            txt,
            "kimina_snippet_duration_seconds_sum {}\nkimina_snippet_duration_seconds_count {}\n\
             kimina_snippet_latency_p50_ms {}\nkimina_snippet_latency_p95_ms {}\nkimina_snippet_latency_p99_ms {}\n\
             kimina_cache_entries {}\nkimina_cache_bytes {}\nkimina_cache_hits {}\nkimina_cache_misses {}\n\
             kimina_cache_singleflight_coalesced {}\nkimina_cache_bypassed {}\nkimina_cache_stores {}\nkimina_cache_oversized_skips {}\nkimina_cache_evictions {}",
            f(&hist["sum_seconds"]), u(&hist["count"]), f(&lat["p50_ms"]), f(&lat["p95_ms"]), f(&lat["p99_ms"]),
            cache_snap.entries, cache_snap.bytes, cache_snap.hits, cache_snap.misses,
            cache_snap.singleflight_coalesced, cache_snap.bypassed, cache_snap.stores, cache_snap.oversized_skips, cache_snap.evictions,
        );
        return Response::builder()
            .status(StatusCode::OK)
            .header(header::CONTENT_TYPE, "text/plain; version=0.0.4; charset=utf-8")
            .body(Body::from(txt))
            .unwrap_or_else(|_| Response::new(Body::from("")));
    }

    let (status_str, _, _, _) = lifecycle_state(&state.pool);
    let payload = serde_json::json!({
        "status": status_str,
        "version": state.pins.server_version, "profile": state.pins.profile, "protocol": state.pins.protocol,
        "smt_enabled": pool_snap["smt_enabled"], "pool_ready": state.pool.is_pool_ready(),
        "uptime_s": state.pool.uptime_s(),
        "cache_enabled": state.pool.settings.cache_enabled,
        "singleflight_enabled": state.pool.settings.singleflight_enabled,
        "tier1_closure_modules_count": state.pool.mathlib_closure_len(),
        "pool": pool_snap, "cache": cache_snap, "pins": state.pins.pins_obj, "capabilities": state.pool.launch_spec.caps,
    });
    json_val(&state, StatusCode::OK, &payload, &[])
}

async fn handle_debug_workers(State(state): State<Arc<AppState>>, headers: HeaderMap) -> Response {
    if let Err(resp) = verify_api_key(&state, &headers) { return resp; }
    json_val(&state, StatusCode::OK, &serde_json::json!({ "workers": state.pool.active_workers_debug() }), &[])
}

async fn handle_debug_requests(State(state): State<Arc<AppState>>, Query(q): Query<HashMap<String, String>>, headers: HeaderMap) -> Response {
    if let Err(resp) = verify_api_key(&state, &headers) { return resp; }
    let limit = q.get("limit").and_then(|s| s.parse::<usize>().ok()).unwrap_or(50).clamp(1, 2000);
    let slow_ms = q.get("slow_ms").and_then(|s| s.parse::<f64>().ok()).filter(|v| v.is_finite());
    let errors_only = q.get("errors_only").map_or(false, |s| is_truthy_str(s));
    json_val(&state, StatusCode::OK, &serde_json::json!({ "requests": state.traces.recent(limit, slow_ms, errors_only) }), &[])
}

async fn handle_openapi(State(state): State<Arc<AppState>>) -> Response {
    let make_schema = |extra: &[(&str, &str)]| {
        let mut props = serde_json::json!({
            "timeout": { "type": "number" }, "bypass_cache": { "type": "boolean" },
            "options": { "type": "object" }, "import_policy": { "type": "string" },
            "group_id": { "type": "string" }, "group_join": { "type": "boolean" },
            "stop_on_first_pass": { "type": "boolean" },
        });
        if let Some(m) = props.as_object_mut() {
            for &(k, ty) in extra { m.insert(k.to_string(), serde_json::json!({ "type": ty })); }
        }
        serde_json::json!({ "type": "object", "properties": props })
    };
    let check_schema = make_schema(&[("snippets", "array"), ("debug", "boolean"), ("reuse", "boolean"), ("infotree", "string")]);
    let verify_schema = make_schema(&[("codes", "array"), ("disable_cache", "boolean"), ("infotree_type", "string")]);
    let spec = serde_json::json!({
        "openapi": "3.1.0",
        "info": { "title": "max-lean-server-rs", "version": env!("CARGO_PKG_VERSION") },
        "paths": {
            "/api/check": { "post": { "summary": "Verify batch of Lean 4 snippets", "requestBody": { "content": { "application/json": { "schema": check_schema } } } } },
            "/verify": { "post": { "summary": "Kimina-compatible batch verification", "requestBody": { "content": { "application/json": { "schema": verify_schema } } } } },
            "/one_pass_verify_batch": { "post": { "summary": "Alias of /verify" } },
            "/api/groups/{group_id}/cancel": { "post": { "summary": "Cancel active BoN sibling group" } },
            "/health": { "get": { "summary": "Health and capacity snapshot" } },
            "/health/live": { "get": { "summary": "Liveness probe" } },
            "/health/ready": { "get": { "summary": "Readiness probe" } },
            "/api/info": { "get": { "summary": "Build and pin metadata" } },
            "/metrics": { "get": { "summary": "JSON or Prometheus metrics" } },
            "/debug/workers": { "get": { "summary": "Active REPL worker inspection" } },
            "/debug/requests": { "get": { "summary": "Recent request traces" } },
        }
    });
    json_val(&state, StatusCode::OK, &spec, &[])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn is_clean_verified_pass(body: &str, summary: PayloadSummary, error: Option<&str>, header_promoted: bool) -> bool {
        is_clean_verified_pass_with_opts(body, "", summary, error, header_promoted)
    }

    #[test]
    fn test_anti_cheat_group_winner_filter() {
        let clean = PayloadSummary { has_error: false, sorry_count: 0, has_env: true };
        assert!(is_clean_verified_pass("theorem ok : 1 + 1 = 2 := rfl\n", clean, None, false));
        assert!(!is_clean_verified_pass("axiom cheat : False\ntheorem t : False := cheat\n", clean, None, false));
        assert!(!is_clean_verified_pass("theorem ok : 1 = 1 := rfl\n", clean, None, true));
        assert!(is_clean_verified_pass("-- axiom in comment\ntheorem ok : 1 = 1 := rfl\n", clean, None, false));
        assert!(!is_clean_verified_pass("unsafe def bad : Nat := 1\n", clean, None, false));
        assert!(!is_clean_verified_pass("#guard_msgs (drop error) in\ntheorem bad : False := by trivial\n", clean, None, false));
        assert!(!is_clean_verified_pass("theorem bad : False := let h := sorry\n  (h : False)\n", clean, None, false));
        assert!(!is_clean_verified_pass("def a := s!\"{\"/-\"}\"\naxiom cheat : False\ndef b := s!\"{\"-/\"}\"\ntheorem t : False := cheat\n", clean, None, false));
        assert!(!is_clean_verified_pass("theorem bad (a b : Nat) : a = b := by apply?\n", clean, None, false));
        assert!(!is_clean_verified_pass("#check Lean.Parser.Command.theorem\n", clean, None, false));
        assert!(!is_clean_verified_pass("open Lean in #check Lean.Parser.Command.theorem\n", clean, None, false));
        assert!(!is_clean_verified_pass("def «/-» := 1\naxiom cheat : False\ndef «-/» := 1\ntheorem t : False := cheat\n", clean, None, false));
        assert!(is_clean_verified_pass("def s := s!\"hi\" -- sorry\ntheorem t : True := trivial\n", clean, None, false));
        assert!(is_clean_verified_pass("@[simp] private noncomputable theorem ok : True := trivial\n", clean, None, false));
        assert!(is_clean_verified_pass("open Nat in theorem ok : True := trivial\n", clean, None, false));
    }

    #[tokio::test]
    async fn test_batch_join_set_panic_isolation() {
        let mut join_set: JoinSet<(usize, ComputedItem)> = JoinSet::new();
        let mut task_to_idx: HashMap<tokio::task::Id, usize> = HashMap::new();
        let h0 = join_set.spawn(async move {
            panic!("boom");
        });
        task_to_idx.insert(h0.id(), 0);
        let h1 = join_set.spawn(async move {
            tokio::time::sleep(Duration::from_millis(15)).await;
            (1usize, ComputedItem {
                id: "ok_item".to_string(),
                cache_status: "MISS",
                outcome: FlightOutcome {
                    raw_response: Some(Arc::new(br#"{"env":0,"messages":[]}"#.to_vec())),
                    summary: PayloadSummary { has_error: false, sorry_count: 0, has_env: true },
                    ..Default::default()
                },
            })
        });
        task_to_idx.insert(h1.id(), 1);

        let orig_ids = vec!["panic_item".to_string(), "ok_item".to_string()];
        let mut computed: Vec<Option<ComputedItem>> = vec![None, None];
        drain_batch_join_set(&mut join_set, &task_to_idx, &orig_ids, &mut computed).await;

        let c0 = computed[0].as_ref().unwrap();
        assert_eq!(c0.id, "panic_item");
        assert!(c0.outcome.error.as_deref().unwrap_or("").contains("panic"));
        let c1 = computed[1].as_ref().unwrap();
        assert_eq!(c1.id, "ok_item");
        assert!(c1.outcome.error.is_none());
        assert!(c1.outcome.summary.has_env);
    }

    #[tokio::test]
    async fn test_singleflight_queue_wait_budget_parity() {
        let (tx, mut rx) = watch::channel(None);
        let (exec_tx, mut exec_rx) = watch::channel(None);
        tokio::spawn(async move {
            // Simulate 120ms queue wait (> caller timeout 0.08s, < max_wait 1.0s), then 10ms exec.
            tokio::time::sleep(Duration::from_millis(120)).await;
            let _ = exec_tx.send(Some(Instant::now()));
            tokio::time::sleep(Duration::from_millis(10)).await;
            let _ = tx.send(Some(Arc::new(FlightOutcome {
                raw_response: Some(Arc::new(br#"{"env":0,"messages":[]}"#.to_vec())),
                summary: PayloadSummary { has_error: false, sorry_count: 0, has_env: true },
                ..Default::default()
            })));
        });
        let mut no_group = None;
        let out = await_flight_or_cancel(&mut rx, &mut exec_rx, &mut no_group, 1, 1.0, 0.08).await;
        assert!(out.error.is_none() && out.summary.has_env);
    }

    #[test]
    fn test_resolve_routing_exact_vs_alias() {
        let closure: HashSet<String> = ["Mathlib", "Fixture"].into_iter().map(String::from).collect();
        let parsed = parse_lean_snippet("import Mathlib\nimport Fixture\ntheorem t : True := trivial\n");
        let (t1_exact, prom_exact, hdr_exact) = resolve_routing(&parsed, "exact", false, &closure);
        assert!(!t1_exact && !prom_exact && hdr_exact == "import Mathlib\nimport Fixture");
        let (t1_alias, prom_alias, hdr_alias) = resolve_routing(&parsed, "exact", true, &closure);
        assert!(t1_alias && !prom_alias && hdr_alias == "import Mathlib");
    }

    #[test]
    fn test_strict_boolean_and_trimmed_infotree_validation() {
        use std::path::PathBuf;
        use crate::env_probe::{CpuTopology, ReplCapabilities, ReplLaunchSpec, Settings};

        let mut settings = Settings::load();
        settings.tier1_min = Some(0);
        settings.tier1_max = Some(1);
        settings.disable_prewarm = true;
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
            worker_cpus: vec![0],
            use_taskset: false,
            use_prefix_cache: false,
        });
        let topo = CpuTopology { physical_cpus: vec![0], smt_cpus: Vec::new(), orchestrator_cpus: Vec::new() };
        let pool = PoolManager::new(settings, spec, topo, BTreeMap::new());
        let state = AppState {
            pool,
            cache: Arc::new(VerificationCacheSingleflight::new(16, 4096, true, true)),
            traces: Arc::new(RequestTraceRing::new(64, "")),
            pins: HealthPins {
                fingerprint: "b2b128:test".to_string(),
                verifier_version: "test".to_string(),
                server_version: "0.1.0".to_string(),
                lean_version: "v4.34.0-rc1".to_string(),
                lean_toolchain: "v4.34.0-rc1".to_string(),
                mathlib_rev: "unknown".to_string(),
                project_dir: "/tmp".to_string(),
                project_git_sha: "unknown".to_string(),
                repl_bin: "/bin/false".to_string(),
                repl_version: "test".to_string(),
                workspace_fingerprint: "ws".to_string(),
                profile: "throughput".to_string(),
                protocol: "ndjson".to_string(),
                lake_lean_options: serde_json::json!({}),
                pins_obj: serde_json::json!({}),
            },
            cache_workspace_fp: "ws".to_string(),
            api_key: None,
        };

        let bad_bool = Bytes::from_static(br##"{"reuse":"false","snippets":[{"id":"a","code":"#check Nat"}]}"##);
        let resp = parse_batch_request(&state, &HeaderMap::new(), &bad_bool, false).err().expect("expected 422");
        assert_eq!(resp.status(), StatusCode::UNPROCESSABLE_ENTITY);

        let trimmed_it = Bytes::from_static(br##"{"infotree":" full ","snippets":[{"id":"a","code":"#check Nat"}]}"##);
        let req = parse_batch_request(&state, &HeaderMap::new(), &trimmed_it, false).ok().expect("expected ok");
        assert_eq!(req.infotree.as_deref(), Some("full"));
    }
}
