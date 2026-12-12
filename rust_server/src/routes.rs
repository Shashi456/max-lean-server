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
    splice_json_object_field_f64, validate_and_inspect_lean_payload, CacheLookup, CachedValue,
    FlightOutcome, FlightPhase, InflightFlight, OutcomeKind, PayloadSummary, RequestTrace,
    RequestTraceRing, VerificationCacheSingleflight,
};
use crate::env_probe::{blake2b_bytes, hex_encode, now_unix_s, HealthPins};
use crate::lexer::{
    extract_preamble_hashes, inject_options_into_aligned_body, inject_options_into_whole_file,
    parse_lean_snippet, predict_lean_cost_ms, strip_lean_comments_and_strings,
    validate_and_format_lean_options, OptionValue, ParsedSnippet, PreambleHashes, RoutingMode,
    CANONICAL_MATHLIB_HEADER,
};
use crate::pool::{
    ActiveWorkerGuard, AdmitError, GroupTicket, GroupWinner, PoolManager, PrepFailure,
};
use crate::repl::{ReplCmdOpts, ReplError, ReplWorker, RetireReason};

pub struct AppState {
    pub pool: Arc<PoolManager>,
    pub cache: Arc<VerificationCacheSingleflight>,
    pub traces: Arc<RequestTraceRing>,
    pub pins: HealthPins,
    pub cache_workspace_fp: String,
    pub api_key: Option<String>,
}

const VALID_INFOTREE_MODES: &[&str] = &["full", "tactics", "original", "substantive", "failure_goals"];
const DEFAULT_ALLOWED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

// Legacy lexer fallback proof-bearing declaration heads (excludes bare def/structure/inductive/class/abbrev/opaque).
const PROOF_WINNER_DECL_HEADS: &[&str] = &["theorem", "lemma", "example"];
const DECL_MODIFIERS: &[&str] = &[
    "private", "protected", "noncomputable", "partial", "unsafe", "nonrec", "local", "scoped", "public", "meta",
];
const IN_PREFIX_COMMANDS: &[&str] = &[
    "open", "set_option", "attribute", "variable", "universe", "include", "omit",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RoutePlan {
    Exact { header: String, use_tier1: bool },
    ClosureEquivalent { canonical_header: String },
    Promoted { original_header: String },
    Fresh,
}

impl RoutePlan {
    pub fn use_tier1(&self) -> bool {
        matches!(
            self,
            Self::Exact { use_tier1: true, .. }
                | Self::ClosureEquivalent { .. }
                | Self::Promoted { .. }
        )
    }

    pub fn is_promoted(&self) -> bool {
        matches!(self, Self::Promoted { .. })
    }

    pub fn is_closure_hit(&self) -> bool {
        matches!(self, Self::ClosureEquivalent { .. })
    }

    pub fn effective_header(&self) -> &str {
        match self {
            Self::Exact { header, .. } => header.as_str(),
            Self::ClosureEquivalent { .. } | Self::Promoted { .. } => CANONICAL_MATHLIB_HEADER,
            Self::Fresh => "",
        }
    }
}

#[derive(Debug, Clone, Deserialize)]
pub struct DeclEvidence {
    pub name: String,
    pub kind: String,
    #[serde(default, rename = "levelParams", alias = "level_params")]
    pub _level_params: Vec<String>,
    #[serde(default, rename = "typePp", alias = "type_pp")]
    pub _type_pp: String,
    #[serde(default)]
    pub axioms: Vec<String>,
    #[serde(default, rename = "hasSorryInType", alias = "has_sorry_in_type")]
    pub has_sorry_in_type: bool,
    #[serde(default, rename = "hasSorryInValue", alias = "has_sorry_in_value")]
    pub has_sorry_in_value: bool,
    #[serde(default, rename = "isUnsafe", alias = "is_unsafe")]
    pub is_unsafe: bool,
    #[serde(default, rename = "isPartial", alias = "is_partial")]
    pub is_partial: bool,
    #[serde(default, rename = "isAux", alias = "is_aux")]
    pub is_aux: bool,
}

#[derive(Deserialize)]
struct DeclsEnvelope {
    declarations: Option<Vec<DeclEvidence>>,
}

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
                || (!is_ident_char_lite(s[..i].chars().next_back().unwrap_or(' '))
                    && bytes[i - 1] != b'.');
            let next_ok = i + 2 == bytes.len()
                || (!is_ident_char_lite(s[i + 2..].chars().next().unwrap_or(' '))
                    && bytes[i + 2] != b'.');
            if prev_ok && next_ok {
                return Some(&s[i + 2..]);
            }
        }
        i += s[i..].chars().next().map_or(1, char::len_utf8);
    }
    None
}

fn line_proof_decl_head<'a>(line: &'a str) -> Option<(&'a str, Option<&'a str>)> {
    let mut s = line.trim_start();
    if s.is_empty() || s.starts_with('#') {
        return None;
    }
    loop {
        s = strip_leading_attrs(s);
        if s.is_empty() || s.starts_with('#') {
            return None;
        }
        let (word, rest) = take_head_word(s);
        if word.is_empty() || rest.starts_with('.') {
            return None;
        }
        if IN_PREFIX_COMMANDS.contains(&word) {
            let after_in = find_standalone_in_after(rest)?;
            s = after_in.trim_start();
            continue;
        }
        if DECL_MODIFIERS.contains(&word) && rest.starts_with(char::is_whitespace) {
            s = rest;
            continue;
        }
        if PROOF_WINNER_DECL_HEADS.contains(&word)
            && rest.chars().next().map_or(true, is_decl_boundary)
        {
            let name = if word == "example" {
                None
            } else {
                let after = rest.trim_start();
                let (nm, _) = take_head_word(after);
                (!nm.is_empty()).then_some(nm)
            };
            return Some((word, name));
        }
        return None;
    }
}

fn has_top_level_proof_decl_head(stripped: &str, target_name: Option<&str>) -> bool {
    stripped.lines().any(|ln| match line_proof_decl_head(ln) {
        Some((_, name_opt)) => match target_name {
            None => true,
            Some(want) => name_opt.map_or(false, |got| got == want || want.ends_with(&format!(".{got}"))),
        },
        None => false,
    })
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
            r"\brun_cmd\b|\brun_elab\b|\brun_meta\b|\brun_tac\b|\bby_elab\b|\belab(?:_rules)?\b)"
        ))
        .expect("valid cheat regex")
    })
}

fn verify_native_declarations(
    decls: &[DeclEvidence],
    target_name: Option<&str>,
    allowed_axioms: Option<&[String]>,
) -> bool {
    let allowed: HashSet<&str> = match allowed_axioms {
        Some(list) => list.iter().map(String::as_str).collect(),
        None => DEFAULT_ALLOWED_AXIOMS.iter().copied().collect(),
    };
    if decls
        .iter()
        .any(|d| d.kind == "axiom" && !allowed.contains(d.name.as_str()))
    {
        return false;
    }
    decls.iter().any(|d| {
        if d.is_aux || d.is_unsafe || d.is_partial || d.has_sorry_in_type || d.has_sorry_in_value {
            return false;
        }
        if !matches!(d.kind.as_str(), "thm" | "theorem" | "lemma" | "example") {
            return false;
        }
        if let Some(target) = target_name {
            if d.name != target {
                return false;
            }
        }
        d.axioms.iter().all(|ax| allowed.contains(ax.as_str()))
    })
}

fn is_clean_verified_pass_with_evidence(
    body: &str,
    opts_cmd_key: &str,
    summary: PayloadSummary,
    raw_response: Option<&[u8]>,
    error: Option<&str>,
    header_promoted: bool,
    target_name: Option<&str>,
    allowed_axioms: Option<&[String]>,
) -> bool {
    if error.is_some()
        || !summary.has_env
        || summary.has_error
        || summary.sorry_count > 0
        || header_promoted
    {
        return false;
    }
    if !opts_cmd_key.is_empty() && group_cheat_re().is_match(opts_cmd_key) {
        return false;
    }
    if let Some(raw) = raw_response {
        if let Ok(env) = serde_json::from_slice::<DeclsEnvelope>(raw) {
            if let Some(decls) = env.declarations {
                return verify_native_declarations(&decls, target_name, allowed_axioms);
            }
        }
    }
    let stripped = strip_lean_comments_and_strings(body);
    has_top_level_proof_decl_head(&stripped, target_name) && !group_cheat_re().is_match(&stripped)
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
    let auth = headers
        .get(header::AUTHORIZATION)
        .and_then(|v| v.to_str().ok())
        .unwrap_or("");
    let tenant = headers
        .get("x-tenant-id")
        .or_else(|| headers.get("x-client-id"))
        .and_then(|v| v.to_str().ok())
        .unwrap_or("");
    make_tenant_scope(auth, tenant)
}

fn verify_api_key(state: &AppState, headers: &HeaderMap) -> Result<(), Response> {
    let Some(ref expected) = state.api_key else {
        return Ok(());
    };
    let provided = headers
        .get(header::AUTHORIZATION)
        .and_then(|v| v.to_str().ok())
        .map(str::trim)
        .unwrap_or("");
    let token = if provided.len() >= 7 && provided[..7].eq_ignore_ascii_case("bearer ") {
        provided[7..].trim()
    } else {
        provided
    };
    let (a, b) = (token.as_bytes(), expected.as_bytes());
    if a.len() == b.len() && bool::from(a.ct_eq(b)) {
        Ok(())
    } else {
        Err(json_error_response(
            state,
            StatusCode::UNAUTHORIZED,
            "Invalid or missing API key",
            None,
        ))
    }
}

fn json_status_response(
    state: &AppState,
    status: StatusCode,
    bytes: Vec<u8>,
    extra: &[(&'static str, String)],
) -> Response {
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
        if let Ok(hv) = HeaderValue::from_str(v) {
            b = b.header(*k, hv);
        }
    }
    b.body(Body::from(bytes))
        .unwrap_or_else(|_| Response::new(Body::from("{}")))
}

fn json_val(
    state: &AppState,
    status: StatusCode,
    val: &serde_json::Value,
    extra: &[(&'static str, String)],
) -> Response {
    json_status_response(state, status, serde_json::to_vec(val).unwrap_or_default(), extra)
}

fn json_error_response(
    state: &AppState,
    status: StatusCode,
    detail: &str,
    retry_after: Option<&str>,
) -> Response {
    let extra: Vec<(&'static str, String)> = retry_after
        .map(|r| ("retry-after", r.to_string()))
        .into_iter()
        .collect();
    json_val(state, status, &serde_json::json!({ "detail": detail }), &extra)
}

struct NormalizedRequest {
    items: Vec<(String, String)>,
    timeout_s: f64,
    wall_deadline: Option<Instant>,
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
    include_decls: bool,
    target_name: Option<String>,
    allowed_axioms: Option<Vec<String>>,
    max_heartbeats: Option<u64>,
    tenant_scope: String,
    total_bytes: usize,
}

fn normalize_if_match_token(raw: &str) -> Option<&str> {
    let s = raw.trim();
    if s.is_empty() || s == "*" {
        return None;
    }
    let s = s.strip_prefix("W/").unwrap_or(s).trim();
    Some(s.trim_matches('"').trim())
}

fn parse_batch_request(
    state: &AppState,
    headers: &HeaderMap,
    raw_body: &Bytes,
    is_verify: bool,
) -> Result<NormalizedRequest, Response> {
    let e422 = |msg: &str| json_error_response(state, StatusCode::UNPROCESSABLE_ENTITY, msg, None);
    let val: serde_json::Value = serde_json::from_slice(raw_body)
        .map_err(|_| json_error_response(state, StatusCode::BAD_REQUEST, "Malformed JSON", None))?;
    let obj = val
        .as_object()
        .ok_or_else(|| e422("Request body must be a JSON object"))?;

    let body_expected_fp = match obj.get("expected_fingerprint") {
        None | Some(serde_json::Value::Null) => None,
        Some(serde_json::Value::String(s)) => {
            let t = s.trim();
            if t.is_empty() {
                return Err(e422("expected_fingerprint cannot be empty"));
            }
            Some(t.to_string())
        }
        _ => return Err(e422("expected_fingerprint must be a string")),
    };
    let hdr_if_match = headers
        .get(header::IF_MATCH)
        .and_then(|v| v.to_str().ok())
        .and_then(normalize_if_match_token)
        .map(str::to_string);
    for exp_fp in body_expected_fp.iter().chain(hdr_if_match.iter()) {
        if exp_fp != &state.pins.fingerprint {
            return Err(json_val(
                state,
                StatusCode::CONFLICT,
                &serde_json::json!({
                    "detail": "Server fingerprint mismatch",
                    "expected_fingerprint": exp_fp,
                    "actual_fingerprint": state.pins.fingerprint,
                }),
                &[],
            ));
        }
    }

    let timeout_s = match obj.get("timeout") {
        None | Some(serde_json::Value::Null) => if is_verify { 300.0 } else { 30.0 },
        Some(v) => v
            .as_f64()
            .filter(|f| f.is_finite() && *f > 0.0)
            .map(|f| f.min(86_400.0))
            .ok_or_else(|| e422("timeout must be a finite number > 0"))?,
    };
    let wall_timeout_body = match obj.get("wall_timeout") {
        None | Some(serde_json::Value::Null) => None,
        Some(v) => Some(
            v.as_f64()
                .filter(|f| f.is_finite() && *f > 0.0)
                .map(|f| f.clamp(0.05, 86_400.0))
                .ok_or_else(|| e422("wall_timeout must be a finite number > 0"))?,
        ),
    };
    let wall_timeout_hdr = headers
        .get("x-request-deadline-ms")
        .and_then(|v| v.to_str().ok())
        .and_then(|s| s.trim().parse::<f64>().ok())
        .filter(|v| v.is_finite() && *v > 0.0)
        .map(|ms| {
            if ms > 1_000_000_000_000.0 {
                ((ms / 1000.0) - now_unix_s()).clamp(0.0, 86_400.0)
            } else {
                (ms / 1000.0).clamp(0.0, 86_400.0)
            }
        });
    let wall_deadline = match (wall_timeout_body, wall_timeout_hdr) {
        (Some(a), Some(b)) => Some(Instant::now() + Duration::from_secs_f64(a.min(b))),
        (Some(a), None) | (None, Some(a)) => Some(Instant::now() + Duration::from_secs_f64(a)),
        (None, None) => None,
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

    let max_heartbeats = match obj.get("max_heartbeats") {
        None | Some(serde_json::Value::Null) => None,
        Some(v) => Some(
            v.as_u64()
                .filter(|&u| (1..=1_000_000_000_000).contains(&u))
                .ok_or_else(|| e422("max_heartbeats must be an integer in [1, 1e12]"))?,
        ),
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
    if let Some(hb) = max_heartbeats {
        if !state.pool.launch_spec.caps.max_heartbeats {
            options.insert("maxHeartbeats".to_string(), OptionValue::Int(hb));
        }
    }
    let opts_cmd_key = validate_and_format_lean_options(&options).map_err(|e| e422(&e))?;

    let (list_key, id_field) = if is_verify { ("codes", "custom_id") } else { ("snippets", "id") };
    let raw_arr = obj
        .get(list_key)
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| e422(&format!("Missing required array field '{list_key}'")))?;
    if raw_arr.is_empty() {
        return Err(e422(&format!("'{list_key}' must contain at least one item")));
    }

    let (mut items, mut seen_ids, mut total_bytes) = (
        Vec::with_capacity(raw_arr.len()),
        if !is_verify { HashSet::with_capacity(raw_arr.len()) } else { HashSet::new() },
        0usize,
    );
    for entry in raw_arr {
        let eobj = entry
            .as_object()
            .ok_or_else(|| e422("Batch item must be a JSON object"))?;
        let sid = match eobj.get(id_field) {
            Some(serde_json::Value::String(s)) => s.clone(),
            Some(serde_json::Value::Number(n)) => n.to_string(),
            _ => return Err(e422(&format!("Each item in '{list_key}' requires '{id_field}'"))),
        };
        let code = if is_verify {
            match eobj.get("proof") {
                Some(serde_json::Value::String(s)) => s.clone(),
                Some(serde_json::Value::Null) | None => eobj
                    .get("code")
                    .and_then(serde_json::Value::as_str)
                    .map(str::to_string)
                    .ok_or_else(|| e422("Each item in 'codes' requires 'proof' or 'code' string"))?,
                _ => return Err(e422("'proof' must be a string")),
            }
        } else {
            let c = eobj
                .get("code")
                .and_then(serde_json::Value::as_str)
                .map(str::to_string)
                .ok_or_else(|| e422("Each item in 'snippets' requires 'code' string"))?;
            if !seen_ids.insert(sid.clone()) {
                return Err(e422("`snippets` must have unique ids"));
            }
            c
        };
        total_bytes += sid.len() + code.len();
        items.push((sid, code));
    }

    let group_id = match obj.get("group_id") {
        None | Some(serde_json::Value::Null) => None,
        Some(serde_json::Value::String(s)) => {
            if s.trim().is_empty() {
                return Err(e422("group_id cannot be empty"));
            }
            Some(normalize_group_id(s.trim()))
        }
        _ => return Err(e422("group_id must be a string")),
    };

    let target_name = match obj.get("target_name") {
        None | Some(serde_json::Value::Null) => None,
        Some(serde_json::Value::String(s)) => {
            let t = s.trim();
            if t.is_empty() {
                return Err(e422("target_name cannot be empty"));
            }
            Some(t.to_string())
        }
        _ => return Err(e422("target_name must be a string")),
    };

    let allowed_axioms = match obj.get("allowed_axioms") {
        None | Some(serde_json::Value::Null) => None,
        Some(serde_json::Value::Array(arr)) => {
            let mut out = Vec::with_capacity(arr.len());
            for v in arr {
                let s = v
                    .as_str()
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| e422("allowed_axioms entries must be non-empty strings"))?;
                out.push(s.to_string());
            }
            Some(out)
        }
        _ => return Err(e422("allowed_axioms must be an array of strings")),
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
    let include_decls = bget("include_decls", false)?;
    let hdr_bypass = headers
        .get("x-bypass-cache")
        .and_then(|v| v.to_str().ok())
        .map_or(false, is_truthy_str);
    let cc_bypass = headers
        .get(header::CACHE_CONTROL)
        .and_then(|v| v.to_str().ok())
        .map_or(false, |s| {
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
        items,
        timeout_s,
        wall_deadline,
        infotree,
        debug,
        reuse,
        bypass_cache,
        import_policy,
        options,
        opts_cmd_key,
        group_id,
        group_join,
        stop_on_first_pass,
        include_decls,
        target_name,
        allowed_axioms,
        max_heartbeats,
        tenant_scope: extract_tenant_scope(headers),
        total_bytes,
    })
}

struct ComputedItem {
    id: String,
    cache_status: &'static str,
    header_promoted: bool,
    outcome: FlightOutcome,
}

struct DisconnectGuard {
    pool: Arc<PoolManager>,
    armed: bool,
}
impl Drop for DisconnectGuard {
    fn drop(&mut self) {
        if self.armed {
            self.pool.note_client_disconnect();
        }
    }
}

struct SnippetGroupGuard(Option<Arc<GroupTicket>>);
impl Drop for SnippetGroupGuard {
    fn drop(&mut self) {
        if let Some(t) = self.0.take() {
            t.release_one_snippet();
        }
    }
}

struct ScheduledItem {
    orig_idx: usize,
    member_token: u64,
    id: String,
    code: String,
    parsed: ParsedSnippet,
    route_plan: RoutePlan,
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
    wall_deadline: Option<Instant>,
    infotree: Option<String>,
    debug: bool,
    reuse: bool,
    bypass_cache: bool,
    import_policy: String,
    options: BTreeMap<String, OptionValue>,
    opts_cmd_key: String,
    group_id: Option<String>,
    group_wave: Option<u64>,
    stop_on_first_pass: bool,
    want_decls: bool,
    target_name: Option<String>,
    allowed_axioms: Option<Vec<String>>,
    max_heartbeats: Option<u64>,
    tenant_scope: String,
    route_label: &'static str,
    mathlib_closure: Arc<HashSet<String>>,
}

fn resolve_routing(
    parsed: &ParsedSnippet,
    reuse: bool,
    import_policy: &str,
    header_alias_enabled: bool,
    mathlib_closure: &HashSet<String>,
) -> RoutePlan {
    if !reuse || parsed.routing_mode == RoutingMode::WholeFileFresh {
        return RoutePlan::Fresh;
    }
    if parsed.routing_mode != RoutingMode::CachedHeader {
        return RoutePlan::Exact {
            header: parsed.canonical_header.clone(),
            use_tier1: false,
        };
    }
    if parsed.is_canonical_mathlib() {
        return RoutePlan::Exact {
            header: CANONICAL_MATHLIB_HEADER.to_string(),
            use_tier1: true,
        };
    }
    if import_policy == "promote_mathlib" && parsed.can_promote_to_mathlib(Some(mathlib_closure)) {
        return RoutePlan::Promoted {
            original_header: parsed.canonical_header.clone(),
        };
    }
    if header_alias_enabled && parsed.is_mathlib_closure_equivalent(Some(mathlib_closure)) {
        return RoutePlan::ClosureEquivalent {
            canonical_header: parsed.canonical_header.clone(),
        };
    }
    RoutePlan::Exact {
        header: parsed.canonical_header.clone(),
        use_tier1: false,
    }
}

fn build_scheduled_item(
    ctx: &BatchExecCtx,
    prefix_routing_on: bool,
    orig_idx: usize,
    id: String,
    code: String,
) -> ScheduledItem {
    let parsed = parse_lean_snippet(&code);
    let route_plan = resolve_routing(
        &parsed,
        ctx.reuse,
        &ctx.import_policy,
        ctx.state.pool.settings.header_alias_enabled,
        &ctx.mathlib_closure,
    );
    let use_tier1_mathlib = route_plan.use_tier1();
    let is_tainted = is_effectful_or_tainted_command(&code);
    let est = predict_lean_cost_ms(&parsed.body, ctx.timeout_s);
    let preamble = if use_tier1_mathlib && prefix_routing_on {
        extract_preamble_hashes(&parsed.line_aligned_body, &ctx.opts_cmd_key, ctx.timeout_s)
    } else {
        PreambleHashes::default()
    };
    let (band, cost_offset_s) = if est.is_unbounded {
        (3u8, 2.0)
    } else if !ctx.reuse || parsed.is_whole_file_fresh() {
        (2u8, 0.05)
    } else if !use_tier1_mathlib {
        (0u8, 0.0)
    } else if est.cost_ms < 95.0 && parsed.body.len() <= 2400 {
        (1u8, 0.0)
    } else {
        (1u8, ((est.cost_ms / 1000.0) * 0.25).min(0.5))
    };

    ScheduledItem {
        orig_idx,
        member_token: ctx.state.pool.next_group_member_token(),
        id,
        code,
        parsed,
        route_plan,
        is_tainted,
        cost_ms: est.cost_ms,
        is_unbounded: est.is_unbounded,
        preamble,
        band,
        cost_offset_s,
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
                            header_promoted: false,
                            outcome: FlightOutcome::err(msg, OutcomeKind::WorkerCrash, 0.0),
                        });
                    }
                }
            }
        }
    }
}

async fn handle_api_check(
    State(state): State<Arc<AppState>>,
    headers: HeaderMap,
    body: Bytes,
) -> Response {
    handle_check_impl(state, headers, body, false).await
}

async fn handle_verify(
    State(state): State<Arc<AppState>>,
    headers: HeaderMap,
    body: Bytes,
) -> Response {
    handle_check_impl(state, headers, body, true).await
}

async fn handle_check_impl(
    state: Arc<AppState>,
    headers: HeaderMap,
    body: Bytes,
    is_verify: bool,
) -> Response {
    if let Err(resp) = verify_api_key(&state, &headers) {
        return resp;
    }
    let req = match parse_batch_request(&state, &headers, &body, is_verify) {
        Ok(r) => r,
        Err(resp) => return resp,
    };
    let _admit = match state
        .pool
        .try_admit(req.items.len(), req.total_bytes, req.timeout_s)
    {
        Ok(g) => g,
        Err(AdmitError::Draining { retry_after_s }) => {
            let ra = retry_after_s.to_string();
            return json_val(
                &state,
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({
                    "detail": "Server is draining for shutdown",
                    "outcome_kind": OutcomeKind::ShuttingDown.as_str(),
                    "retryable": OutcomeKind::ShuttingDown.is_retryable(),
                }),
                &[("retry-after", ra)],
            );
        }
        Err(AdmitError::TooLarge { detail }) => {
            return json_error_response(&state, StatusCode::PAYLOAD_TOO_LARGE, &detail, None);
        }
        Err(AdmitError::Overloaded { detail, retry_after_s }) => {
            let ra = retry_after_s.to_string();
            return json_val(
                &state,
                StatusCode::TOO_MANY_REQUESTS,
                &serde_json::json!({
                    "detail": detail,
                    "outcome_kind": OutcomeKind::Overloaded.as_str(),
                    "retryable": OutcomeKind::Overloaded.is_retryable(),
                }),
                &[("retry-after", ra)],
            );
        }
    };

    let mut disc_guard = DisconnectGuard { pool: Arc::clone(&state.pool), armed: true };
    let (t_total, n) = (Instant::now(), req.items.len());
    let join_history = req.group_join && !req.bypass_cache;
    let group_ticket = req.group_id.as_ref().map(|gid| {
        Arc::new(state.pool.register_group_member(
            &req.tenant_scope,
            gid,
            req.group_join,
            req.bypass_cache,
            n,
        ))
    });

    if let Some(ref ticket) = group_ticket {
        if join_history {
            if let Some(ref prior) = ticket.prior_winner {
                let exact_winner_retry = !ticket.prior_is_active
                    && prior.winner_code.is_some()
                    && req.items.iter().any(|(sid, code)| {
                        sid == &prior.display_id && prior.winner_code.as_deref() == Some(code.as_str())
                    });
                if !exact_winner_retry {
                    let out: Vec<ComputedItem> = req
                        .items
                        .iter()
                        .map(|(sid, _)| ComputedItem {
                            id: sid.clone(),
                            cache_status: "BYPASS",
                            header_promoted: false,
                            outcome: cancelled_outcome(&prior.display_id),
                        })
                        .collect();
                    disc_guard.armed = false;
                    return encode_batch_response(
                        &state,
                        &out,
                        is_verify,
                        req.debug,
                        0.0,
                        t_total.elapsed().as_secs_f64() * 1000.0,
                    );
                }
            }
        }
    }

    let orig_ids: Vec<String> = req.items.iter().map(|(id, _)| id.clone()).collect();
    let mut computed: Vec<Option<ComputedItem>> = (0..n).map(|_| None).collect();
    let t_exec = Instant::now();
    let prefix_routing_on =
        state.pool.launch_spec.use_prefix_cache || state.pool.settings.prefix_affinity;
    let want_decls = req.include_decls
        || (req.stop_on_first_pass && state.pool.launch_spec.caps.declarations);
    let shared_ctx = Arc::new(BatchExecCtx {
        state: Arc::clone(&state),
        timeout_s: req.timeout_s,
        wall_deadline: req.wall_deadline,
        infotree: req.infotree,
        debug: req.debug,
        reuse: req.reuse,
        bypass_cache: req.bypass_cache,
        import_policy: req.import_policy,
        options: req.options,
        opts_cmd_key: req.opts_cmd_key,
        group_id: req.group_id,
        group_wave: group_ticket.as_ref().map(|t| t.wave),
        stop_on_first_pass: req.stop_on_first_pass,
        want_decls,
        target_name: req.target_name,
        allowed_axioms: req.allowed_axioms,
        max_heartbeats: req.max_heartbeats,
        tenant_scope: req.tenant_scope,
        route_label: if is_verify { "/verify" } else { "/api/check" },
        mathlib_closure: state.pool.mathlib_closure_snapshot(),
    });

    let is_exempt_winner_retry = |sid: &str, code: &str| -> bool {
        group_ticket.as_ref().map_or(false, |ticket| {
            join_history
                && !ticket.prior_is_active
                && ticket.prior_winner.as_ref().map_or(false, |prior| {
                    sid == prior.display_id && prior.winner_code.as_deref() == Some(code)
                })
        })
    };

    if n == 1 {
        let (sid, code) = req.items.into_iter().next().unwrap_or_default();
        let exempt = is_exempt_winner_retry(&sid, &code);
        let sched = build_scheduled_item(&shared_ctx, prefix_routing_on, 0, sid, code);
        let grx = (!exempt).then(|| group_ticket.as_ref().map(|t| t.rx.clone())).flatten();
        let gguard = SnippetGroupGuard(group_ticket.clone());
        computed[0] = Some(execute_one_item(Arc::clone(&shared_ctx), sched, grx, None, gguard).await);
    } else if n > 1 {
        let mut scheduled: Vec<ScheduledItem> = req
            .items
            .into_iter()
            .enumerate()
            .map(|(i, (id, code))| build_scheduled_item(&shared_ctx, prefix_routing_on, i, id, code))
            .collect();
        let cmp_f = |a: f64, b: f64| a.partial_cmp(&b).unwrap_or(std::cmp::Ordering::Equal);
        if shared_ctx.group_id.is_some() && shared_ctx.stop_on_first_pass {
            scheduled.sort_by(|a, b| {
                a.is_unbounded
                    .cmp(&b.is_unbounded)
                    .then_with(|| cmp_f(a.cost_ms, b.cost_ms))
                    .then_with(|| a.orig_idx.cmp(&b.orig_idx))
            });
            for s in &mut scheduled {
                s.cost_offset_s = 0.0;
            }
        } else {
            scheduled.sort_by(|a, b| {
                a.band
                    .cmp(&b.band)
                    .then_with(|| {
                        if a.band == 3 {
                            cmp_f(a.cost_ms, b.cost_ms)
                        } else {
                            cmp_f(b.cost_ms, a.cost_ms)
                        }
                    })
                    .then_with(|| a.orig_idx.cmp(&b.orig_idx))
            });
        }

        let mut prefix_sems = HashMap::new();
        if n >= 4 && shared_ctx.reuse && state.pool.launch_spec.use_prefix_cache {
            let cohort_k = state.pool.settings.prefix_batch_k.max(1);
            let mut counts: HashMap<u64, usize> = HashMap::new();
            for s in &scheduled {
                if s.preamble.root_anchor != 0 {
                    *counts.entry(s.preamble.root_anchor).or_insert(0) += 1;
                }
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
            let exempt = is_exempt_winner_retry(&item.id, &item.code);
            let grx = (!exempt).then(|| group_ticket.as_ref().map(|t| t.rx.clone())).flatten();
            let gguard = SnippetGroupGuard(group_ticket.clone());
            let psem = (item.preamble.root_anchor != 0)
                .then(|| prefix_sems.get(&item.preamble.root_anchor).cloned())
                .flatten();
            let handle = join_set.spawn(async move {
                (orig_idx, execute_one_item(ctx, item, grx, psem, gguard).await)
            });
            task_to_idx.insert(handle.id(), orig_idx);
        }
        drain_batch_join_set(&mut join_set, &task_to_idx, &orig_ids, &mut computed).await;
    }

    let (exec_ms, total_ms) = (
        t_exec.elapsed().as_secs_f64() * 1000.0,
        t_total.elapsed().as_secs_f64() * 1000.0,
    );
    let final_items: Vec<ComputedItem> = computed
        .into_iter()
        .enumerate()
        .map(|(idx, opt)| {
            opt.unwrap_or_else(|| ComputedItem {
                id: orig_ids.get(idx).cloned().unwrap_or_default(),
                cache_status: "BYPASS",
                header_promoted: false,
                outcome: FlightOutcome::err("Internal scheduling error", OutcomeKind::WorkerCrash, 0.0),
            })
        })
        .collect();
    disc_guard.armed = false;
    encode_batch_response(&state, &final_items, is_verify, shared_ctx.debug, exec_ms, total_ms)
}

fn cancelled_outcome(winner_id: &str) -> FlightOutcome {
    FlightOutcome {
        error: Some(format!("Cancelled after sibling '{winner_id}' verified")),
        outcome_kind: OutcomeKind::Cancelled,
        retryable: true,
        cancelled: true,
        cancelled_by: Some(winner_id.to_string()),
        ..Default::default()
    }
}

fn outcome_from_l1_hit(
    hit: CachedValue,
    timeout_s: f64,
    wall_elapsed_s: f64,
    debug: bool,
) -> (&'static str, FlightOutcome) {
    if hit.exec_s > timeout_s {
        return (
            "HIT",
            FlightOutcome {
                error: Some(format!("Lean REPL command timed out in {timeout_s:?} seconds")),
                outcome_kind: OutcomeKind::LeanTimeout,
                retryable: false,
                elapsed_s: timeout_s,
                exec_s: hit.exec_s,
                heartbeats: hit.heartbeats,
                positions_shifted: hit.positions_shifted,
                diagnostics: debug.then(|| {
                    serde_json::json!({
                        "repl_uuid": "cache-hit",
                        "cached": true,
                        "cached_exec_s": hit.exec_s,
                        "heartbeats": hit.heartbeats,
                        "cpu_ms": 0.0,
                        "memory_max": 0,
                    })
                }),
                ..Default::default()
            },
        );
    }
    let outcome_kind = hit.summary.classify_outcome();
    (
        "HIT",
        FlightOutcome {
            raw_response: Some(hit.raw_response),
            outcome_kind,
            retryable: false,
            summary: hit.summary,
            elapsed_s: wall_elapsed_s,
            exec_s: hit.exec_s,
            heartbeats: hit.heartbeats,
            cacheable: true,
            positions_shifted: hit.positions_shifted,
            diagnostics: debug.then(|| {
                serde_json::json!({
                    "repl_uuid": "cache-hit",
                    "cached": true,
                    "heartbeats": hit.heartbeats,
                    "cpu_ms": 0.0,
                    "memory_max": 0,
                })
            }),
            ..Default::default()
        },
    )
}

async fn race_group_cancel<T>(
    group_rx: &mut Option<watch::Receiver<Option<GroupWinner>>>,
    self_token: u64,
    fut: impl Future<Output = T>,
) -> Result<T, String> {
    let Some(grx) = group_rx.as_mut() else {
        return Ok(fut.await);
    };
    let cancel_fut = async {
        loop {
            if let Some(w) = grx.borrow().clone() {
                if w.member_token != Some(self_token) {
                    return w.display_id;
                }
            }
            if grx.changed().await.is_err() {
                std::future::pending::<()>().await;
            }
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
    _group_guard: SnippetGroupGuard,
) -> ComputedItem {
    let (t_item, item) = (Instant::now(), Arc::new(item));
    let self_token = item.member_token;
    let header_promoted = item.route_plan.is_promoted();

    if let Some(w) = group_rx
        .as_ref()
        .and_then(|rx| rx.borrow().clone())
        .filter(|w| w.member_token != Some(self_token))
    {
        return ComputedItem {
            id: item.id.clone(),
            cache_status: "BYPASS",
            header_promoted,
            outcome: cancelled_outcome(&w.display_id),
        };
    }

    if let Some(wd) = ctx.wall_deadline {
        if Instant::now() >= wd {
            return ComputedItem {
                id: item.id.clone(),
                cache_status: "BYPASS",
                header_promoted,
                outcome: FlightOutcome::err(
                    "Request wall_timeout exceeded before execution",
                    OutcomeKind::QueueTimeout,
                    t_item.elapsed().as_secs_f64(),
                ),
            };
        }
    }

    if item.route_plan.is_closure_hit() {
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
        && !item.route_plan.use_tier1()
        && item.parsed.raw_header.trim_end_matches([' ', '\n', '\r']) != item.parsed.canonical_header;
    let eff_hdr = item.route_plan.effective_header();
    let routing_hdr_tag = if raw_hdr_differs {
        let raw_h = hex_encode(&blake2b_bytes(item.parsed.raw_header.as_bytes(), 8));
        format!("{}:{eff_hdr}:raw={raw_h}", item.parsed.routing_mode.as_str())
    } else {
        format!("{}:{eff_hdr}", item.parsed.routing_mode.as_str())
    };
    let mut extra_tags = String::new();
    if ctx.infotree.as_deref() == Some("failure_goals") {
        extra_tags.push_str("|fg=1");
    }
    if ctx.want_decls {
        extra_tags.push_str("|decls=1");
    }
    if let Some(hb) = ctx.max_heartbeats {
        let _ = write!(extra_tags, "|hb={hb}");
    }
    // Engine result cache key is independent of caller's import_policy provenance (`RoutePlan` is per caller).
    let cache_key = make_cache_key(
        &ctx.state.cache_workspace_fp,
        &routing_hdr_tag,
        &item.parsed.line_aligned_body,
        ctx.infotree.as_deref(),
        "engine",
        &ctx.opts_cmd_key,
        &extra_tags,
    );

    let eff_timeout_s = ctx
        .wall_deadline
        .map(|wd| wd.saturating_duration_since(Instant::now()).as_secs_f64().min(ctx.timeout_s))
        .unwrap_or(ctx.timeout_s)
        .max(0.05);

    let (cache_status, outcome) = if !use_l1 && !use_sf {
        ctx.state.cache.note_bypass();
        let out = race_group_cancel(
            &mut group_rx,
            self_token,
            execute_uncached_lean(&ctx, &item, eff_timeout_s, None, prefix_sem),
        )
        .await
        .unwrap_or_else(|w| cancelled_outcome(&w));
        ("BYPASS", out)
    } else if !use_sf {
        if let Some(hit) = ctx.state.cache.get_l1(&cache_key) {
            outcome_from_l1_hit(hit, eff_timeout_s, t_item.elapsed().as_secs_f64(), ctx.debug)
        } else {
            ctx.state.cache.note_miss();
            let out = race_group_cancel(
                &mut group_rx,
                self_token,
                execute_uncached_lean(&ctx, &item, eff_timeout_s, None, prefix_sem),
            )
            .await
            .unwrap_or_else(|w| cancelled_outcome(&w));
            ctx.state.cache.store_l1(cache_key, &out);
            (if out.cancelled { "BYPASS" } else { "MISS" }, out)
        }
    } else {
        match ctx.state.cache.lookup_or_register(cache_key) {
            CacheLookup::Hit(hit) => {
                outcome_from_l1_hit(hit, eff_timeout_s, t_item.elapsed().as_secs_f64(), ctx.debug)
            }
            CacheLookup::Coalesced(wait_guard) => {
                let mut out = await_flight_or_cancel(
                    wait_guard.flight(),
                    &mut group_rx,
                    self_token,
                    max_wait_s,
                    eff_timeout_s,
                    ctx.wall_deadline,
                )
                .await;
                if ctx.debug {
                    let hb = out.heartbeats;
                    if out.diagnostics.is_none() {
                        out.diagnostics = Some(serde_json::json!({
                            "repl_uuid": "singleflight-coalesced",
                            "cached": true,
                            "heartbeats": hb,
                            "cpu_ms": 0.0,
                            "memory_max": 0,
                        }));
                    }
                }
                let st = if out.cancelled { "BYPASS" } else { "COALESCE" };
                (st, out)
            }
            CacheLookup::Leader(flight, leader_guard, wait_guard) => {
                let (ctx_bg, item_bg, flight_bg) = (Arc::clone(&ctx), Arc::clone(&item), Arc::clone(&flight));
                let handle = tokio::spawn(async move {
                    let out =
                        execute_uncached_lean(&ctx_bg, &item_bg, hard_max_s, Some(&flight_bg), prefix_sem).await;
                    ctx_bg
                        .state
                        .cache
                        .finish_flight(cache_key, leader_guard, Arc::new(out));
                });
                flight.set_abort_handle(handle.abort_handle());
                let out = await_flight_or_cancel(
                    wait_guard.flight(),
                    &mut group_rx,
                    self_token,
                    max_wait_s,
                    eff_timeout_s,
                    ctx.wall_deadline,
                )
                .await;
                (if out.cancelled { "BYPASS" } else { "MISS" }, out)
            }
        }
    };

    if let Some(ref gid) = ctx.group_id {
        if ctx.stop_on_first_pass
            && !outcome.cancelled
            && is_clean_verified_pass_with_evidence(
                &item.parsed.body,
                &ctx.opts_cmd_key,
                outcome.summary,
                outcome.raw_response.as_deref().map(Vec::as_slice),
                outcome.error.as_deref(),
                header_promoted,
                ctx.target_name.as_deref(),
                ctx.allowed_axioms.as_deref(),
            )
        {
            ctx.state.pool.cancel_group(
                &ctx.tenant_scope,
                gid,
                &item.id,
                Some(self_token),
                Some(item.code.clone()),
                ctx.group_wave,
                false,
            );
        }
    }

    ctx.state.traces.record(RequestTrace {
        ts: now_unix_s(),
        snippet_id: item.id.clone(),
        route: ctx.route_label.to_string(),
        cache_status: cache_status.to_string(),
        outcome_kind: outcome.outcome_kind,
        duration_ms: (outcome.elapsed_s * 100_000.0).round() / 100.0,
        has_error: outcome.summary.has_error || outcome.error.is_some(),
        sorries: outcome.summary.sorry_count,
        cancelled: outcome.cancelled,
        error: outcome.error.clone(),
    });
    ComputedItem { id: item.id.clone(), cache_status, header_promoted, outcome }
}

async fn await_flight_or_cancel(
    flight: &Arc<InflightFlight>,
    group_rx: &mut Option<watch::Receiver<Option<GroupWinner>>>,
    self_token: u64,
    max_wait_s: f64,
    timeout_s: f64,
    wall_deadline: Option<Instant>,
) -> FlightOutcome {
    let q_wait_s = max_wait_s.max(timeout_s).clamp(0.05, 86_400.0);
    let exec_dur = Duration::from_secs_f64(timeout_s.clamp(0.05, 86_400.0));
    let mut gen_rx = flight.subscribe();

    let wait_fut = async {
        let mut q_deadline = Instant::now() + Duration::from_secs_f64(q_wait_s);
        if let Some(wd) = wall_deadline {
            q_deadline = q_deadline.min(wd);
        }
        let started_at = loop {
            match flight.phase() {
                FlightPhase::Done(out) | FlightPhase::Failed(out) => {
                    return finalize_awaited_outcome((*out).clone(), timeout_s);
                }
                FlightPhase::Abandoned => {
                    return FlightOutcome::err(
                        "Singleflight leader terminated",
                        OutcomeKind::WorkerCrash,
                        0.0,
                    );
                }
                FlightPhase::Running { started } => break started,
                FlightPhase::Spawning | FlightPhase::Queued => {
                    let rem = q_deadline.saturating_duration_since(Instant::now());
                    if rem.is_zero() {
                        return FlightOutcome::err(
                            format!("Timed out after {q_wait_s:.1}s waiting in queue"),
                            OutcomeKind::QueueTimeout,
                            q_wait_s,
                        );
                    }
                    match tokio::time::timeout(rem, gen_rx.changed()).await {
                        Ok(Ok(())) => continue,
                        Ok(Err(_)) => {
                            return FlightOutcome::err(
                                "Singleflight leader terminated",
                                OutcomeKind::WorkerCrash,
                                0.0,
                            );
                        }
                        Err(_) => {
                            return FlightOutcome::err(
                                format!("Timed out after {q_wait_s:.1}s waiting in queue"),
                                OutcomeKind::QueueTimeout,
                                q_wait_s,
                            );
                        }
                    }
                }
            }
        };

        let mut exec_deadline = started_at + exec_dur;
        if let Some(wd) = wall_deadline {
            exec_deadline = exec_deadline.min(wd);
        }
        loop {
            match flight.phase() {
                FlightPhase::Done(out) | FlightPhase::Failed(out) => {
                    return finalize_awaited_outcome((*out).clone(), timeout_s);
                }
                FlightPhase::Abandoned => {
                    return FlightOutcome::err(
                        "Singleflight leader terminated",
                        OutcomeKind::WorkerCrash,
                        0.0,
                    );
                }
                _ => {
                    let rem = exec_deadline.saturating_duration_since(Instant::now());
                    if rem.is_zero() {
                        return FlightOutcome::err(
                            format!("Lean REPL command timed out in {timeout_s:?} seconds"),
                            OutcomeKind::LeanTimeout,
                            timeout_s,
                        );
                    }
                    match tokio::time::timeout(rem, gen_rx.changed()).await {
                        Ok(Ok(())) => continue,
                        Ok(Err(_)) => {
                            return FlightOutcome::err(
                                "Singleflight leader terminated",
                                OutcomeKind::WorkerCrash,
                                0.0,
                            );
                        }
                        Err(_) => {
                            return FlightOutcome::err(
                                format!("Lean REPL command timed out in {timeout_s:?} seconds"),
                                OutcomeKind::LeanTimeout,
                                timeout_s,
                            );
                        }
                    }
                }
            }
        }
    };

    match race_group_cancel(group_rx, self_token, wait_fut).await {
        Err(winner) => cancelled_outcome(&winner),
        Ok(out) => out,
    }
}

fn finalize_awaited_outcome(out: FlightOutcome, caller_timeout_s: f64) -> FlightOutcome {
    if out.error.is_none() && !out.cancelled && out.exec_s > caller_timeout_s {
        return FlightOutcome {
            error: Some(format!(
                "Lean REPL command timed out in {caller_timeout_s:?} seconds"
            )),
            outcome_kind: OutcomeKind::LeanTimeout,
            retryable: false,
            elapsed_s: caller_timeout_s,
            exec_s: out.exec_s,
            heartbeats: out.heartbeats,
            positions_shifted: out.positions_shifted,
            diagnostics: out.diagnostics,
            ..Default::default()
        };
    }
    out
}

fn build_worker_diag(
    w: &ReplWorker,
    heartbeats: Option<u64>,
    cpu_ms: f64,
    memory_max: u64,
    prefix_reused_cmds: Option<u64>,
    failure_goals_truncated: bool,
) -> serde_json::Value {
    let mut map = serde_json::Map::new();
    map.insert("repl_uuid".to_string(), serde_json::Value::String(w.uuid.clone()));
    map.insert("tier".to_string(), serde_json::Value::String(w.role.as_str().to_string()));
    if let Some(r) = w.core_rank {
        map.insert("core_rank".to_string(), serde_json::Value::from(r));
    }
    if let Some(c) = w.cpu_core {
        map.insert("cpu_core".to_string(), serde_json::Value::from(c));
    }
    if let Some(hb) = heartbeats {
        map.insert("heartbeats".to_string(), serde_json::Value::from(hb));
    }
    map.insert(
        "cpu_ms".to_string(),
        serde_json::Value::from((cpu_ms * 100.0).round() / 100.0),
    );
    map.insert("memory_max".to_string(), serde_json::Value::from(memory_max));
    if let Some(reused) = prefix_reused_cmds {
        map.insert("prefix_reused_cmds".to_string(), serde_json::Value::from(reused));
    }
    if failure_goals_truncated {
        map.insert(
            "failure_goals_status".to_string(),
            serde_json::Value::String("truncated_overrun".to_string()),
        );
    }
    serde_json::Value::Object(map)
}

fn outcome_from_validated(
    raw: Arc<Vec<u8>>,
    dt: f64,
    heartbeats: Option<u64>,
    positions_shifted: bool,
    diagnostics: Option<serde_json::Value>,
    allow_cache: bool,
    failure_goals_truncated: bool,
) -> (FlightOutcome, bool) {
    match validate_and_inspect_lean_payload(&raw) {
        Ok((summary, cacheable, patched)) => {
            let outcome_kind = summary.classify_outcome();
            (
                FlightOutcome {
                    raw_response: Some(patched.map(Arc::new).unwrap_or(raw)),
                    outcome_kind,
                    retryable: false,
                    summary,
                    elapsed_s: dt,
                    exec_s: dt,
                    heartbeats,
                    cacheable: allow_cache && cacheable && !failure_goals_truncated,
                    positions_shifted,
                    diagnostics,
                    failure_goals_truncated,
                    ..Default::default()
                },
                true,
            )
        }
        Err(proto_err) => (
            FlightOutcome {
                error: Some(proto_err),
                outcome_kind: OutcomeKind::ProtocolError,
                retryable: true,
                summary: PayloadSummary {
                    has_error: true,
                    sorry_count: 0,
                    has_env: false,
                    has_heartbeat_limit: false,
                },
                elapsed_s: dt,
                exec_s: dt,
                heartbeats,
                positions_shifted,
                diagnostics,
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
    if item.route_plan.use_tier1() {
        pool.acquire_mathlib_repl(exec_timeout_s, is_fast_lane, cost_offset_s, item.preamble)
            .await
    } else if item.parsed.is_empty_header() {
        pool.acquire_init_repl(exec_timeout_s).await
    } else {
        pool.acquire_fallback_repl(item.route_plan.effective_header(), exec_timeout_s)
            .await
    }
}

async fn finish_worker_outcome(
    pool: &Arc<PoolManager>,
    mut guard: ActiveWorkerGuard,
    raw: Arc<Vec<u8>>,
    dt: f64,
    heartbeats: Option<u64>,
    item: &ScheduledItem,
    shifted: bool,
    diag_meta: Option<serde_json::Value>,
    is_tainted: bool,
    record_prefix: bool,
    allow_cache: bool,
    failure_goals_truncated: bool,
) -> FlightOutcome {
    // Check for trailing unread frame bytes BEFORE validating, publishing, or caching!
    let has_unread = guard
        .worker_ref()
        .map_or(false, ReplWorker::has_unread_stdout_bytes);
    if has_unread {
        guard.set_abort_reason("kill");
        if let Some(mut w) = guard.take() {
            w.mark_poisoned(RetireReason::UnreadStdout);
            pool.destroy_repl(w, "kill").await;
        }
        return FlightOutcome {
            error: Some("REPL protocol violation: trailing unread frame bytes".to_string()),
            outcome_kind: OutcomeKind::ProtocolError,
            retryable: true,
            summary: PayloadSummary {
                has_error: true,
                sorry_count: 0,
                has_env: false,
                has_heartbeat_limit: false,
            },
            elapsed_s: dt,
            exec_s: dt,
            heartbeats,
            positions_shifted: shifted,
            diagnostics: diag_meta,
            ..Default::default()
        };
    }

    pool.record_latency_s(dt);
    let (out, valid) = outcome_from_validated(
        raw,
        dt,
        heartbeats,
        shifted,
        diag_meta,
        allow_cache,
        failure_goals_truncated,
    );
    if valid {
        if let Some(mut w) = guard.take() {
            if is_tainted {
                w.request_retire(RetireReason::Tainted);
            } else if record_prefix && item.preamble.root_anchor != 0 {
                w.record_warm_prefix(item.preamble.root_anchor, item.preamble.full_prefix);
            }
            pool.release_repl(w).await;
        }
    } else {
        guard.set_abort_reason("kill");
        if let Some(mut w) = guard.take() {
            w.mark_poisoned(RetireReason::ProtocolViolation);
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
        Err(e) => return FlightOutcome::err(e, OutcomeKind::LeanError, t0.elapsed().as_secs_f64()),
    };
    let cmd_opts = ReplCmdOpts {
        infotree: ctx.infotree.as_deref(),
        include_decls: ctx.want_decls,
        max_heartbeats: ctx.max_heartbeats,
        force_no_env: true,
        is_user_query: true,
    };
    match pool
        .run_whole_file_fresh(&cmd_code, exec_timeout_s, cmd_opts, flight)
        .await
    {
        Ok(out) => {
            pool.record_latency_s(out.elapsed_s);
            let diag = ctx.debug.then(|| {
                serde_json::json!({
                    "tier": "oneshot",
                    "heartbeats": out.heartbeats,
                    "cpu_ms": (out.cpu_ms * 100.0).round() / 100.0,
                    "memory_max": out.memory_max_bytes,
                })
            });
            outcome_from_validated(
                Arc::new(out.raw_json),
                out.elapsed_s,
                out.heartbeats,
                shifted,
                diag,
                allow_cache,
                false,
            )
            .0
        }
        Err((e, kind)) => FlightOutcome {
            positions_shifted: shifted,
            ..FlightOutcome::err(e.to_string(), kind, t0.elapsed().as_secs_f64())
        },
    }
}

async fn execute_uncached_lean(
    ctx: &BatchExecCtx,
    item: &ScheduledItem,
    exec_timeout_s: f64,
    flight: Option<&InflightFlight>,
    prefix_sem: Option<Arc<tokio::sync::Semaphore>>,
) -> FlightOutcome {
    let (t0, pool) = (Instant::now(), &ctx.state.pool);
    // Bounded prefix cohort semaphore lives inside uncached execution (never blocks L1/singleflight hits).
    let _prefix_permit = if let Some(ref sem) = prefix_sem {
        let q_wait = pool.settings.max_wait_s.max(exec_timeout_s);
        let mut wait_dur = Duration::from_secs_f64(q_wait);
        if let Some(wd) = ctx.wall_deadline {
            wait_dur = wait_dur.min(wd.saturating_duration_since(Instant::now()));
        }
        match tokio::time::timeout(wait_dur, sem.acquire()).await {
            Ok(Ok(p)) => Some(p),
            Ok(Err(_)) => {
                return FlightOutcome::err(
                    "Prefix cohort semaphore closed",
                    OutcomeKind::ShuttingDown,
                    t0.elapsed().as_secs_f64(),
                );
            }
            Err(_) => {
                return FlightOutcome::err(
                    format!("Timed out after {q_wait:.1}s waiting for prefix cohort slot"),
                    OutcomeKind::QueueTimeout,
                    t0.elapsed().as_secs_f64(),
                );
            }
        }
    } else {
        None
    };

    if !ctx.reuse || item.parsed.is_whole_file_fresh() {
        return run_whole_file_helper(ctx, item, exec_timeout_s, t0, flight, ctx.reuse).await;
    }

    let empty_opts = BTreeMap::new();
    let baked = if item.parsed.is_empty_header() {
        &pool.default_options
    } else {
        &empty_opts
    };
    let (cmd_body, shifted) =
        match inject_options_into_aligned_body(&item.parsed, &ctx.options, baked) {
            Ok(v) => v,
            Err(e) => return FlightOutcome::err(e, OutcomeKind::LeanError, t0.elapsed().as_secs_f64()),
        };
    let is_fast_lane = !item.is_unbounded && item.cost_ms < 95.0 && item.parsed.body.len() <= 2400;

    for attempt in 0..2usize {
        let worker =
            match acquire_tier_worker(pool, item, exec_timeout_s, is_fast_lane, item.cost_offset_s)
                .await
            {
                Ok(w) => w,
                Err(fail) => {
                    if let Some(raw) = fail.raw_response {
                        if !item.route_plan.use_tier1()
                            && !item.parsed.is_empty_header()
                            && item.parsed.raw_header.trim_end_matches([' ', '\n', '\r'])
                                != item.parsed.canonical_header
                        {
                            return run_whole_file_helper(ctx, item, exec_timeout_s, t0, flight, false)
                                .await;
                        }
                        pool.record_latency_s(fail.elapsed_s);
                        return outcome_from_validated(
                            raw,
                            fail.elapsed_s,
                            None,
                            shifted,
                            None,
                            false,
                            false,
                        )
                        .0;
                    }
                    return FlightOutcome {
                        positions_shifted: shifted,
                        ..FlightOutcome::err(fail.error, fail.kind.to_outcome_kind(), fail.elapsed_s)
                    };
                }
            };

        if let Some(f) = flight {
            f.mark_exec_started();
        }
        let mut guard = ActiveWorkerGuard::new(worker, Arc::clone(pool));
        if item.is_tainted {
            if let Some(w) = guard.worker_mut() {
                w.request_retire(RetireReason::Tainted);
            }
        }
        let base_diag = ctx.debug.then(|| {
            guard.worker_ref().map(|w| {
                serde_json::json!({
                    "repl_uuid": w.uuid,
                    "tier": w.role.as_str(),
                    "core_rank": w.core_rank,
                    "cpu_core": w.cpu_core,
                })
            })
        }).flatten();

        let cmd_opts = ReplCmdOpts {
            infotree: ctx.infotree.as_deref(),
            include_decls: ctx.want_decls,
            max_heartbeats: ctx.max_heartbeats,
            force_no_env: false,
            is_user_query: true,
        };
        let cmd_res = match guard.worker_mut() {
            Some(w) => w.send_command(&cmd_body, exec_timeout_s, cmd_opts).await,
            None => Err(ReplError::Io("Missing worker".to_string())),
        };
        let is_tainted = item.is_tainted;

        match cmd_res {
            Ok(out) => {
                let diag_meta = ctx.debug.then(|| {
                    guard.worker_ref().map(|w| {
                        build_worker_diag(
                            w,
                            out.heartbeats,
                            out.cpu_ms,
                            out.memory_max_bytes,
                            out.prefix_reused_cmds,
                            false,
                        )
                    })
                }).flatten();
                return finish_worker_outcome(
                    pool,
                    guard,
                    Arc::new(out.raw_json),
                    out.elapsed_s,
                    out.heartbeats,
                    item,
                    shifted,
                    diag_meta,
                    is_tainted,
                    true,
                    true,
                    false,
                )
                .await;
            }
            Err(ReplError::StaleFrame(_)) if attempt == 0 => {
                guard.set_abort_reason("kill");
                if let Some(w) = guard.take() {
                    pool.destroy_repl(w, "kill").await;
                }
                continue;
            }
            Err(ReplError::LimitOverrun(msg)) if ctx.infotree.as_deref() == Some("failure_goals") => {
                guard.set_abort_reason("kill");
                if let Some(w) = guard.take() {
                    pool.destroy_repl(w, "kill").await;
                }
                if let Ok(retry_w) = acquire_tier_worker(pool, item, exec_timeout_s, true, 0.0).await {
                    let mut rg = ActiveWorkerGuard::new(retry_w, Arc::clone(pool));
                    if item.is_tainted {
                        if let Some(w) = rg.worker_mut() {
                            w.request_retire(RetireReason::Tainted);
                        }
                    }
                    let retry_opts = ReplCmdOpts {
                        infotree: None,
                        include_decls: ctx.want_decls,
                        max_heartbeats: ctx.max_heartbeats,
                        force_no_env: false,
                        is_user_query: true,
                    };
                    let res2 = match rg.worker_mut() {
                        Some(w) => w.send_command(&cmd_body, exec_timeout_s, retry_opts).await,
                        None => Err(ReplError::Io("Missing worker".to_string())),
                    };
                    if let Ok(out2) = res2 {
                        let retry_diag = ctx.debug.then(|| {
                            rg.worker_ref().map(|w| {
                                build_worker_diag(
                                    w,
                                    out2.heartbeats,
                                    out2.cpu_ms,
                                    out2.memory_max_bytes,
                                    out2.prefix_reused_cmds,
                                    true,
                                )
                            })
                        }).flatten();
                        let patched = Arc::new(attach_empty_infotree(&out2.raw_json));
                        return finish_worker_outcome(
                            pool,
                            rg,
                            patched,
                            out2.elapsed_s,
                            out2.heartbeats,
                            item,
                            shifted,
                            retry_diag,
                            is_tainted,
                            false,
                            false,
                            true,
                        )
                        .await;
                    }
                    rg.set_abort_reason("kill");
                    if let Some(w) = rg.take() {
                        pool.destroy_repl(w, "kill").await;
                    }
                }
                return FlightOutcome {
                    positions_shifted: shifted,
                    diagnostics: base_diag,
                    ..FlightOutcome::err(msg, OutcomeKind::ProtocolError, t0.elapsed().as_secs_f64())
                };
            }
            Err(err) => {
                let (is_timeout, kind) = match err {
                    ReplError::Timeout(_) => (true, OutcomeKind::LeanTimeout),
                    ReplError::ProtocolViolation(_) | ReplError::StaleFrame(_) | ReplError::LimitOverrun(_) => {
                        (false, OutcomeKind::ProtocolError)
                    }
                    ReplError::ProcessDied(_) | ReplError::Io(_) => (false, OutcomeKind::WorkerCrash),
                };
                guard.set_abort_reason(if is_timeout { "timeout" } else { "kill" });
                if let Some(w) = guard.take() {
                    if is_timeout {
                        pool.abort_inflight_repl(w, "timeout").await;
                    } else {
                        pool.destroy_repl(w, "kill").await;
                    }
                }
                return FlightOutcome {
                    positions_shifted: shifted,
                    diagnostics: base_diag,
                    ..FlightOutcome::err(err.to_string(), kind, t0.elapsed().as_secs_f64())
                };
            }
        }
    }

    FlightOutcome {
        positions_shifted: shifted,
        ..FlightOutcome::err(
            "REPL execution failed after retry",
            OutcomeKind::WorkerCrash,
            t0.elapsed().as_secs_f64(),
        )
    }
}

fn attach_empty_infotree(raw: &[u8]) -> Vec<u8> {
    serde_json::from_slice::<serde_json::Value>(raw)
        .ok()
        .and_then(|mut v| {
            v.as_object_mut()?
                .insert("infotree".to_string(), serde_json::Value::Array(Vec::new()));
            serde_json::to_vec(&v).ok()
        })
        .unwrap_or_else(|| raw.to_vec())
}

fn push_json_str(buf: &mut Vec<u8>, s: &str, fallback: &str) {
    buf.extend_from_slice(
        serde_json::to_string(s)
            .unwrap_or_else(|_| fallback.to_string())
            .as_bytes(),
    );
}

fn encode_batch_response(
    state: &AppState,
    items: &[ComputedItem],
    is_verify: bool,
    debug: bool,
    exec_ms: f64,
    total_ms: f64,
) -> Response {
    let est_cap = 32
        + items.len() * 192
        + items
            .iter()
            .filter_map(|i| i.outcome.raw_response.as_ref())
            .map(|r| r.len())
            .sum::<usize>();
    let (mut buf, mut statuses, mut ryu_buf) =
        (Vec::with_capacity(est_cap), HashSet::new(), ryu::Buffer::new());
    buf.extend_from_slice(b"{\"results\":[");

    for (idx, item) in items.iter().enumerate() {
        statuses.insert(item.cache_status);
        if idx > 0 {
            buf.push(b',');
        }
        buf.extend_from_slice(if is_verify { b"{\"custom_id\":" } else { b"{\"id\":" });
        push_json_str(&mut buf, &item.id, "\"\"");

        let safe_dt = if item.outcome.elapsed_s.is_finite() {
            (item.outcome.elapsed_s * 1_000_000.0).round() / 1_000_000.0
        } else {
            0.0
        };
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
        }

        if let Some(ref err) = item.outcome.error {
            buf.extend_from_slice(b",\"error\":");
            push_json_str(&mut buf, err, "\"error\"");
        }
        buf.extend_from_slice(b",\"outcome_kind\":");
        push_json_str(&mut buf, item.outcome.outcome_kind.as_str(), "\"worker_crash\"");
        buf.extend_from_slice(if item.outcome.retryable {
            b",\"retryable\":true"
        } else {
            b",\"retryable\":false"
        });

        if item.header_promoted {
            buf.extend_from_slice(b",\"header_promoted\":true");
        }
        if item.outcome.positions_shifted {
            buf.extend_from_slice(b",\"positions_shifted\":true");
        }
        if item.outcome.cancelled {
            buf.extend_from_slice(b",\"verdict\":\"cancelled\",\"cancelled\":true");
            if let Some(ref by) = item.outcome.cancelled_by {
                buf.extend_from_slice(b",\"cancelled_by\":");
                push_json_str(&mut buf, by, "\"\"");
            }
        }
        if !is_verify && debug {
            let diag = item
                .outcome
                .diagnostics
                .clone()
                .unwrap_or_else(|| serde_json::json!({}));
            if let Ok(dj) = serde_json::to_vec(&diag) {
                buf.extend_from_slice(b",\"diagnostics\":");
                buf.extend_from_slice(&dj);
            }
        }
        buf.push(b'}');
    }
    buf.extend_from_slice(b"]}");

    let cache_hdr = match statuses.len() {
        0 => "BYPASS",
        1 => *statuses.iter().next().unwrap_or(&"BYPASS"),
        _ => "MIXED",
    };
    json_status_response(
        state,
        StatusCode::OK,
        buf,
        &[
            ("x-cache-status", cache_hdr.to_string()),
            ("server-timing", format!("exec;dur={exec_ms:.2}, total;dur={total_ms:.2}")),
        ],
    )
}

#[derive(Deserialize, Default)]
struct GroupCancelReq {
    winner_id: Option<String>,
}

async fn handle_group_cancel(
    State(state): State<Arc<AppState>>,
    Path(group_id): Path<String>,
    headers: HeaderMap,
    body: Bytes,
) -> Response {
    if let Err(resp) = verify_api_key(&state, &headers) {
        return resp;
    }
    let echo_gid = group_id.trim().to_string();
    let norm_gid = normalize_group_id(&echo_gid);
    if norm_gid.is_empty() {
        return json_error_response(
            &state,
            StatusCode::UNPROCESSABLE_ENTITY,
            "group_id cannot be empty",
            None,
        );
    }
    let req: GroupCancelReq = if body.is_empty() {
        GroupCancelReq::default()
    } else {
        match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(_) => return json_error_response(&state, StatusCode::BAD_REQUEST, "Malformed JSON", None),
        }
    };
    let winner_id = req
        .winner_id
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "client".to_string());
    let cancelled = state.pool.cancel_group(
        &extract_tenant_scope(&headers),
        &norm_gid,
        &winner_id,
        None,
        None,
        None,
        true,
    );
    json_val(
        &state,
        StatusCode::OK,
        &serde_json::json!({
            "group_id": echo_gid,
            "winner_id": winner_id,
            "cancelled_inflight": cancelled,
        }),
        &[],
    )
}

fn json_lifecycle_response(
    state: &AppState,
    code: StatusCode,
    retry_after_s: Option<u64>,
    payload: &serde_json::Value,
) -> Response {
    let extra: Vec<(&'static str, String)> = retry_after_s
        .map(|s| ("retry-after", s.to_string()))
        .into_iter()
        .collect();
    json_val(state, code, payload, &extra)
}

async fn handle_health(State(state): State<Arc<AppState>>) -> Response {
    let hs = state.pool.health_snapshot();
    let snap = &hs.stats_json;
    let (t1, sb, t2a, t2b, adm) = (
        &snap["tier1_mathlib"],
        &snap["standby_mathlib"],
        &snap["tier2a_init"],
        &snap["tier2b_fallback"],
        &snap["admission"],
    );
    let payload = serde_json::json!({
        "schema": "leanpool.health/1",
        "status": hs.status_str,
        "state": hs.state_label,
        "verifier_version": state.pins.verifier_version,
        "server_version": state.pins.server_version,
        "lean_version": state.pins.lean_version,
        "lean_toolchain": state.pins.lean_toolchain,
        "mathlib_rev": state.pins.mathlib_rev,
        "project_dir": state.pins.project_dir,
        "project_git_sha": state.pins.project_git_sha,
        "repl_bin": state.pins.repl_bin,
        "repl_version": state.pins.repl_version,
        "workspace_fingerprint": state.pins.workspace_fingerprint,
        "fingerprint": state.pins.fingerprint,
        "profile": state.pins.profile,
        "protocol": state.pins.protocol,
        "sandbox_active": state.pool.launch_spec.sandbox_active,
        "cache_enabled": state.pool.settings.cache_enabled,
        "singleflight_enabled": state.pool.settings.singleflight_enabled,
        "lake_lean_options": state.pins.lake_lean_options,
        "smt_enabled": snap["smt_enabled"],
        "pool_ready": hs.pool_ready,
        "draining": hs.lifecycle.is_draining(),
        "wave2_settled": hs.wave2_settled,
        "degraded_reasons": hs.degraded_reasons,
        "uptime_s": hs.uptime_s,
        "warm_headers": hs.warm_headers,
        "tier1_closure_modules_count": hs.tier1_closure_modules_count,
        "pins": state.pins.pins_obj,
        "capabilities": state.pool.launch_spec.caps,
        "capacity": {
            "workers": {
                "tier1": { "ready": t1["free"], "busy": t1["busy"], "soft_cancelling": t1["soft_cancelling"], "min": t1["min"], "target": t1["max"], "max": t1["max"] },
                "standby": { "ready": sb["ready"], "target": sb["target"] },
                "init": { "ready": t2a["free"], "busy": t2a["busy"] },
                "fallback": { "ready": t2b["idle"], "busy": t2b["busy"], "max": t2b["max"] },
            },
            "queue_depth": adm["queued_snippets"],
            "warm_headers": hs.warm_headers,
        }
    });
    json_lifecycle_response(&state, hs.http_status, hs.retry_after_s, &payload)
}

async fn handle_health_live(State(state): State<Arc<AppState>>) -> Response {
    json_status_response(&state, StatusCode::OK, b"{\"status\":\"ok\",\"live\":true}".to_vec(), &[])
}

async fn handle_health_ready(State(state): State<Arc<AppState>>) -> Response {
    let hs = state.pool.health_snapshot();
    json_lifecycle_response(
        &state,
        hs.http_status,
        hs.retry_after_s,
        &serde_json::json!({
            "status": hs.status_str,
            "state": hs.state_label,
            "pool_ready": hs.pool_ready,
            "draining": hs.lifecycle.is_draining(),
            "sandbox_active": state.pool.launch_spec.sandbox_active,
            "degraded_reasons": hs.degraded_reasons,
        }),
    )
}

async fn handle_info(State(state): State<Arc<AppState>>) -> Response {
    let payload = serde_json::json!({
        "schema": "leanpool.info/1",
        "server": "max-lean-server-rs",
        "pins": state.pins.pins_obj,
        "capabilities": state.pool.launch_spec.caps,
    });
    json_val(
        &state,
        StatusCode::OK,
        &payload,
        &[("etag", format!("\"{}\"", state.pins.fingerprint))],
    )
}

fn prom_escape_label(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            _ => out.push(ch),
        }
    }
    out
}

async fn handle_metrics(
    State(state): State<Arc<AppState>>,
    Query(q): Query<HashMap<String, String>>,
    headers: HeaderMap,
) -> Response {
    let fmt = q.get("format").map(|s| s.to_ascii_lowercase());
    let accept_plain = headers
        .get(header::ACCEPT)
        .and_then(|v| v.to_str().ok())
        .map_or(false, |s| s.contains("text/plain"));
    let want_prom = fmt.as_deref() == Some("prometheus") || (accept_plain && fmt.as_deref() != Some("json"));
    let hs = state.pool.health_snapshot();
    let pool_snap = &hs.stats_json;
    let cache_snap = state.cache.stats();
    let trace_snap = state.traces.stats();

    if want_prom {
        let (t1, sb, t2a, t2b, adm, mem, lat, c, hist) = (
            &pool_snap["tier1_mathlib"],
            &pool_snap["standby_mathlib"],
            &pool_snap["tier2a_init"],
            &pool_snap["tier2b_fallback"],
            &pool_snap["admission"],
            &pool_snap["memory"],
            &pool_snap["latency_ms"],
            &pool_snap["counters"],
            &pool_snap["latency_histogram"],
        );
        let u = |v: &serde_json::Value| v.as_u64().unwrap_or(0);
        let f = |v: &serde_json::Value| v.as_f64().unwrap_or(0.0);
        let mut txt = String::with_capacity(4096);
        let _ = writeln!(
            txt,
            "# HELP kimina_build_info Static Lean/Mathlib/verifier pin metadata\n\
             # TYPE kimina_build_info gauge\n\
             kimina_build_info{{lean_version=\"{}\",lean_toolchain=\"{}\",mathlib_rev=\"{}\",verifier_version=\"{}\",fingerprint=\"{}\",protocol=\"{}\",profile=\"{}\",server=\"rust\"}} 1\n\
             # HELP kimina_uptime_seconds Server process uptime in seconds\n\
             # TYPE kimina_uptime_seconds gauge\n\
             kimina_uptime_seconds {}\n\
             # HELP kimina_pool_ready Whether the Lean worker pool is ready to serve\n\
             # TYPE kimina_pool_ready gauge\n\
             kimina_pool_ready {}\n\
             # HELP kimina_tier1_closure_modules_count Live Mathlib closure module count\n\
             # TYPE kimina_tier1_closure_modules_count gauge\n\
             kimina_tier1_closure_modules_count {}\n\
             # HELP kimina_profile_repro Whether repro profile is active\n\
             # TYPE kimina_profile_repro gauge\n\
             kimina_profile_repro {}\n\
             # HELP kimina_cache_enabled Whether L1 cache is enabled\n\
             # TYPE kimina_cache_enabled gauge\n\
             kimina_cache_enabled {}\n\
             # HELP kimina_singleflight_enabled Whether singleflight coalescing is enabled\n\
             # TYPE kimina_singleflight_enabled gauge\n\
             kimina_singleflight_enabled {}",
            prom_escape_label(&state.pins.lean_version),
            prom_escape_label(&state.pins.lean_toolchain),
            prom_escape_label(&state.pins.mathlib_rev),
            prom_escape_label(&state.pins.verifier_version),
            prom_escape_label(&state.pins.fingerprint),
            prom_escape_label(&state.pins.protocol),
            prom_escape_label(&state.pins.profile),
            hs.uptime_s,
            u8::from(hs.pool_ready),
            hs.tier1_closure_modules_count,
            u8::from(state.pool.settings.is_repro_profile()),
            u8::from(cache_snap.cache_enabled),
            u8::from(cache_snap.singleflight_enabled),
        );
        for k in ["min", "max", "free", "busy", "soft_cancelling", "waiters"] {
            let _ = writeln!(
                txt,
                "# TYPE kimina_tier1_mathlib_{k} gauge\nkimina_tier1_mathlib_{k} {}",
                u(&t1[k])
            );
        }
        let _ = writeln!(
            txt,
            "# TYPE kimina_standby_ready gauge\nkimina_standby_ready {}\n\
             # TYPE kimina_standby_burst_busy gauge\nkimina_standby_burst_busy {}\n\
             # TYPE kimina_tier2a_init_free gauge\nkimina_tier2a_init_free {}\n\
             # TYPE kimina_tier2a_init_busy gauge\nkimina_tier2a_init_busy {}\n\
             # TYPE kimina_tier2b_fallback_idle gauge\nkimina_tier2b_fallback_idle {}\n\
             # TYPE kimina_tier2b_fallback_busy gauge\nkimina_tier2b_fallback_busy {}\n\
             # TYPE kimina_admission_queued_snippets gauge\nkimina_admission_queued_snippets {}\n\
             # TYPE kimina_admission_queued_bytes gauge\nkimina_admission_queued_bytes {}\n\
             # TYPE kimina_tracked_anon_rss_mb gauge\nkimina_tracked_anon_rss_mb {}",
            u(&sb["ready"]),
            u(&sb["burst_busy"]),
            u(&t2a["free"]),
            u(&t2a["busy"]),
            u(&t2b["idle"]),
            u(&t2b["busy"]),
            u(&adm["queued_snippets"]),
            u(&adm["queued_bytes"]),
            f(&mem["tracked_anon_rss_mb"]),
        );
        if let Some(cmap) = c.as_object() {
            for (k, v) in cmap {
                if let Some(n) = v.as_u64() {
                    let _ = writeln!(txt, "# TYPE kimina_pool_{k} counter\nkimina_pool_{k} {n}");
                }
            }
        }
        txt.push_str("# HELP kimina_snippet_duration_seconds Lean worker roundtrip duration histogram\n# TYPE kimina_snippet_duration_seconds histogram\n");
        if let Some(buckets) = hist["buckets"].as_array() {
            for b in buckets {
                let le = b.get(0).and_then(serde_json::Value::as_str).unwrap_or("+Inf");
                let _ = writeln!(
                    txt,
                    "kimina_snippet_duration_seconds_bucket{{le=\"{}\"}} {}",
                    prom_escape_label(le),
                    b.get(1).and_then(serde_json::Value::as_u64).unwrap_or(0)
                );
            }
        }
        let _ = writeln!(
            txt,
            "kimina_snippet_duration_seconds_sum {}\n\
             kimina_snippet_duration_seconds_count {}\n\
             # TYPE kimina_snippet_latency_p50_ms gauge\nkimina_snippet_latency_p50_ms {}\n\
             # TYPE kimina_snippet_latency_p95_ms gauge\nkimina_snippet_latency_p95_ms {}\n\
             # TYPE kimina_snippet_latency_p99_ms gauge\nkimina_snippet_latency_p99_ms {}\n\
             # TYPE kimina_cache_entries gauge\nkimina_cache_entries {}\n\
             # TYPE kimina_cache_bytes gauge\nkimina_cache_bytes {}\n\
             # TYPE kimina_cache_hits counter\nkimina_cache_hits {}\n\
             # TYPE kimina_cache_misses counter\nkimina_cache_misses {}\n\
             # TYPE kimina_cache_singleflight_coalesced counter\nkimina_cache_singleflight_coalesced {}\n\
             # TYPE kimina_cache_bypassed counter\nkimina_cache_bypassed {}\n\
             # TYPE kimina_cache_stores counter\nkimina_cache_stores {}\n\
             # TYPE kimina_cache_oversized_skips counter\nkimina_cache_oversized_skips {}\n\
             # TYPE kimina_cache_evictions counter\nkimina_cache_evictions {}\n\
             # HELP kimina_traces_dropped_total Telemetry traces dropped due to backpressure\n\
             # TYPE kimina_traces_dropped_total counter\nkimina_traces_dropped_total {}\n\
             # HELP kimina_traces_write_errors_total Telemetry JSONL sink open/write/rotate errors\n\
             # TYPE kimina_traces_write_errors_total counter\nkimina_traces_write_errors_total {}",
            f(&hist["sum_seconds"]),
            u(&hist["count"]),
            f(&lat["p50_ms"]),
            f(&lat["p95_ms"]),
            f(&lat["p99_ms"]),
            cache_snap.entries,
            cache_snap.bytes,
            cache_snap.hits,
            cache_snap.misses,
            cache_snap.singleflight_coalesced,
            cache_snap.bypassed,
            cache_snap.stores,
            cache_snap.oversized_skips,
            cache_snap.evictions,
            trace_snap.dropped_traces_total,
            trace_snap.write_errors_total,
        );
        return Response::builder()
            .status(StatusCode::OK)
            .header(header::CONTENT_TYPE, "text/plain; version=0.0.4; charset=utf-8")
            .body(Body::from(txt))
            .unwrap_or_else(|_| Response::new(Body::from("")));
    }

    let payload = serde_json::json!({
        "status": hs.status_str,
        "version": state.pins.server_version,
        "profile": state.pins.profile,
        "protocol": state.pins.protocol,
        "smt_enabled": pool_snap["smt_enabled"],
        "pool_ready": hs.pool_ready,
        "uptime_s": hs.uptime_s,
        "cache_enabled": state.pool.settings.cache_enabled,
        "singleflight_enabled": state.pool.settings.singleflight_enabled,
        "tier1_closure_modules_count": hs.tier1_closure_modules_count,
        "pool": pool_snap,
        "cache": cache_snap,
        "traces": trace_snap,
        "pins": state.pins.pins_obj,
        "capabilities": state.pool.launch_spec.caps,
    });
    json_val(&state, StatusCode::OK, &payload, &[])
}

async fn handle_debug_workers(State(state): State<Arc<AppState>>, headers: HeaderMap) -> Response {
    if let Err(resp) = verify_api_key(&state, &headers) {
        return resp;
    }
    json_val(
        &state,
        StatusCode::OK,
        &serde_json::json!({ "workers": state.pool.active_workers_debug() }),
        &[],
    )
}

async fn handle_debug_requests(
    State(state): State<Arc<AppState>>,
    Query(q): Query<HashMap<String, String>>,
    headers: HeaderMap,
) -> Response {
    if let Err(resp) = verify_api_key(&state, &headers) {
        return resp;
    }
    let limit = q
        .get("limit")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(50)
        .clamp(1, 2000);
    let slow_ms = q
        .get("slow_ms")
        .and_then(|s| s.parse::<f64>().ok())
        .filter(|v| v.is_finite());
    let errors_only = q.get("errors_only").map_or(false, |s| is_truthy_str(s));
    json_val(
        &state,
        StatusCode::OK,
        &serde_json::json!({
            "requests": state.traces.recent(limit, slow_ms, errors_only),
            "stats": state.traces.stats(),
        }),
        &[],
    )
}

async fn handle_openapi(State(state): State<Arc<AppState>>) -> Response {
    let make_schema = |extra: &[(&str, &str)]| {
        let mut props = serde_json::json!({
            "timeout": { "type": "number" }, "wall_timeout": { "type": "number" },
            "bypass_cache": { "type": "boolean" }, "options": { "type": "object" },
            "import_policy": { "type": "string" }, "group_id": { "type": "string" },
            "group_join": { "type": "boolean" }, "stop_on_first_pass": { "type": "boolean" },
            "include_decls": { "type": "boolean" }, "target_name": { "type": "string" },
            "allowed_axioms": { "type": "array" }, "max_heartbeats": { "type": "integer" },
            "expected_fingerprint": { "type": "string" },
        });
        if let Some(m) = props.as_object_mut() {
            for &(k, ty) in extra {
                m.insert(k.to_string(), serde_json::json!({ "type": ty }));
            }
        }
        serde_json::json!({ "type": "object", "properties": props })
    };
    let check_schema = make_schema(&[
        ("snippets", "array"),
        ("debug", "boolean"),
        ("reuse", "boolean"),
        ("infotree", "string"),
    ]);
    let verify_schema = make_schema(&[
        ("codes", "array"),
        ("disable_cache", "boolean"),
        ("infotree_type", "string"),
    ]);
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
    use std::path::PathBuf;
    use crate::env_probe::{CpuTopology, ReplCapabilities, ReplLaunchSpec, Settings};

    fn is_clean_verified_pass(
        body: &str,
        summary: PayloadSummary,
        error: Option<&str>,
        header_promoted: bool,
    ) -> bool {
        is_clean_verified_pass_with_evidence(body, "", summary, None, error, header_promoted, None, None)
    }

    fn make_test_state() -> AppState {
        let mut settings = Settings::load();
        settings.tier1_min = Some(0);
        settings.tier1_max = Some(1);
        settings.disable_prewarm = true;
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
            worker_cpus: vec![0],
            use_taskset: false,
            use_prefix_cache: false,
            use_result_fd: false,
        });
        let topo = CpuTopology {
            physical_cpus: vec![0],
            smt_cpus: Vec::new(),
            orchestrator_cpus: Vec::new(),
        };
        let pool = PoolManager::new(settings, spec, topo, BTreeMap::new());
        AppState {
            pool,
            cache: Arc::new(VerificationCacheSingleflight::new(16, 65_536, true, true)),
            traces: Arc::new(RequestTraceRing::new(64, "", 0)),
            pins: HealthPins {
                fingerprint: "b2b128:testfp".to_string(),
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
        }
    }

    #[test]
    fn test_anti_cheat_group_winner_filter_and_native_decls() {
        let clean = PayloadSummary {
            has_error: false,
            sorry_count: 0,
            has_env: true,
            has_heartbeat_limit: false,
        };
        assert!(is_clean_verified_pass("theorem ok : 1 + 1 = 2 := rfl\n", clean, None, false));
        assert!(!is_clean_verified_pass("def helper : Nat := 1\n", clean, None, false));
        assert!(!is_clean_verified_pass("structure Foo where x : Nat\n", clean, None, false));
        assert!(!is_clean_verified_pass("axiom cheat : False\ntheorem t : False := cheat\n", clean, None, false));
        assert!(!is_clean_verified_pass("theorem ok : 1 = 1 := rfl\n", clean, None, true));
        assert!(is_clean_verified_pass("-- axiom in comment\ntheorem ok : 1 = 1 := rfl\n", clean, None, false));
        assert!(!is_clean_verified_pass("unsafe def bad : Nat := 1\n", clean, None, false));
        assert!(!is_clean_verified_pass("#guard_msgs (drop error) in\ntheorem bad : False := by trivial\n", clean, None, false));
        assert!(!is_clean_verified_pass("theorem bad : False := let h := sorry\n  (h : False)\n", clean, None, false));
        assert!(!is_clean_verified_pass("def a := s!\"{\"/-\"}\"\naxiom cheat : False\ndef b := s!\"{\"-/\"}\"\ntheorem t : False := cheat\n", clean, None, false));
        assert!(!is_clean_verified_pass("def a := r\"\\\"\naxiom cheat : False\ndef b := \"end\"\ntheorem t : False := cheat\n", clean, None, false));
        assert!(!is_clean_verified_pass("def x := !\"{\"\naxiom cheat : False\ndef y := \"}\"\ntheorem t : False := cheat\n", clean, None, false));
        assert!(!is_clean_verified_pass("def «a\n/-» := 1\naxiom cheat : False\ndef «-/» := 1\ntheorem t : False := cheat\n", clean, None, false));
        assert!(!is_clean_verified_pass("theorem bad (a b : Nat) : a = b := by apply?\n", clean, None, false));
        assert!(!is_clean_verified_pass("#check Lean.Parser.Command.theorem\n", clean, None, false));
        assert!(is_clean_verified_pass("def s := s!\"hi\" -- sorry\ntheorem t : True := trivial\n", clean, None, false));
        assert!(is_clean_verified_pass("@[simp] private noncomputable theorem ok : True := trivial\n", clean, None, false));
        assert!(is_clean_verified_pass("open Nat in theorem ok : True := trivial\n", clean, None, false));

        // Native declarations evidence: rejects bare def, rejects forbidden axiom, accepts clean theorem matching target_name!
        let def_only = br#"{"env":0,"messages":[],"declarations":[{"name":"helper","kind":"defn","axioms":[],"hasSorryInType":false,"hasSorryInValue":false,"isUnsafe":false,"isPartial":false,"isAux":false}]}"#;
        assert!(!is_clean_verified_pass_with_evidence(
            "def helper := 1", "", clean, Some(def_only), None, false, Some("helper"), None
        ));

        let bad_axiom = br#"{"env":0,"messages":[],"declarations":[{"name":"my_thm","kind":"thm","axioms":["propext","Lean.ofReduceBool"],"hasSorryInType":false,"hasSorryInValue":false,"isUnsafe":false,"isPartial":false,"isAux":false}]}"#;
        assert!(!is_clean_verified_pass_with_evidence(
            "theorem my_thm : True := trivial", "", clean, Some(bad_axiom), None, false, Some("my_thm"), None
        ));

        let clean_thm = br#"{"env":0,"messages":[],"declarations":[{"name":"my_thm","kind":"thm","axioms":["propext","Classical.choice"],"hasSorryInType":false,"hasSorryInValue":false,"isUnsafe":false,"isPartial":false,"isAux":false}]}"#;
        assert!(is_clean_verified_pass_with_evidence(
            "theorem my_thm : True := trivial", "", clean, Some(clean_thm), None, false, Some("my_thm"), None
        ));
        assert!(!is_clean_verified_pass_with_evidence(
            "theorem my_thm : True := trivial", "", clean, Some(clean_thm), None, false, Some("other_thm"), None
        ));
    }

    #[tokio::test]
    async fn test_header_promoted_l1_and_singleflight_isolation_both_warm_orders() {
        let closure: HashSet<String> = ["Mathlib", "Mathlib.Data.Nat.Basic"]
            .into_iter()
            .map(String::from)
            .collect();
        let canonical = parse_lean_snippet("import Mathlib\ntheorem ok : True := trivial\n");
        let narrow = parse_lean_snippet("import Mathlib.Data.Nat.Basic\ntheorem ok : True := trivial\n");

        let rp_canon = resolve_routing(&canonical, true, "promote_mathlib", true, &closure);
        let rp_narrow = resolve_routing(&narrow, true, "promote_mathlib", true, &closure);
        assert!(!rp_canon.is_promoted() && rp_canon.use_tier1());
        assert!(rp_narrow.is_promoted() && rp_narrow.use_tier1());

        // Both map to the same engine cache key, yet provenance NEVER leaks across callers in either warm order!
        let cache = VerificationCacheSingleflight::new(16, 65_536, true, true);
        let key = make_cache_key("ws", "cached_header:import Mathlib", &canonical.line_aligned_body, None, "engine", "", "");
        assert_eq!(
            key,
            make_cache_key("ws", "cached_header:import Mathlib", &narrow.line_aligned_body, None, "engine", "", "")
        );

        // Warm order 1: narrow (promoted) warms L1 -> canonical reads L1 -> canonical gets header_promoted=false!
        let engine_out = FlightOutcome {
            raw_response: Some(Arc::new(br#"{"env":0,"messages":[]}"#.to_vec())),
            summary: PayloadSummary { has_error: false, sorry_count: 0, has_env: true, has_heartbeat_limit: false },
            exec_s: 0.1,
            elapsed_s: 0.1,
            heartbeats: Some(77),
            cacheable: true,
            ..Default::default()
        };
        cache.store_l1(key, &engine_out);
        let hit_a = cache.get_l1(&key).unwrap();
        let (_, out_a) = outcome_from_l1_hit(hit_a, 30.0, 0.001, true);
        assert!(is_clean_verified_pass_with_evidence(
            &canonical.body, "", out_a.summary, out_a.raw_response.as_deref().map(Vec::as_slice),
            out_a.error.as_deref(), rp_canon.is_promoted(), None, None
        ));

        // Warm order 2: canonical warms singleflight -> narrow coalesces -> narrow still gets header_promoted=true!
        let sf_cache = VerificationCacheSingleflight::new(16, 65_536, true, true);
        let (flight, leader, w_canon) = match sf_cache.lookup_or_register(key) {
            CacheLookup::Leader(f, l, w) => (f, l, w),
            _ => panic!("expected leader"),
        };
        let w_narrow = match sf_cache.lookup_or_register(key) {
            CacheLookup::Coalesced(w) => w,
            _ => panic!("expected coalesced"),
        };
        flight.mark_exec_started();
        sf_cache.finish_flight(key, leader, Arc::new(engine_out));
        let mut no_g = None;
        let res_c = await_flight_or_cancel(w_canon.flight(), &mut no_g, 1, 5.0, 30.0, None).await;
        let res_n = await_flight_or_cancel(w_narrow.flight(), &mut no_g, 2, 5.0, 30.0, None).await;
        assert!(res_c.error.is_none() && res_n.error.is_none());
        // Provenance computed per caller: canonical can win, promoted narrow cannot!
        assert!(!rp_canon.is_promoted());
        assert!(rp_narrow.is_promoted());
    }

    #[test]
    fn test_l1_exec_s_timeout_budget_enforced() {
        let hit = CachedValue {
            raw_response: Arc::new(br#"{"env":0,"messages":[]}"#.to_vec()),
            summary: PayloadSummary { has_error: false, sorry_count: 0, has_env: true, has_heartbeat_limit: false },
            exec_s: 45.0,
            heartbeats: Some(500_000),
            positions_shifted: false,
        };
        // Caller with timeout=30.0 MUST get typed lean_timeout, NOT cached pass!
        let (_, timed_out) = outcome_from_l1_hit(hit.clone(), 30.0, 0.001, true);
        assert_eq!(timed_out.outcome_kind, OutcomeKind::LeanTimeout);
        assert!(!timed_out.retryable);
        assert!(timed_out.raw_response.is_none());
        assert!(timed_out.error.is_some());

        // Caller with timeout=60.0 gets valid cached pass with persisted heartbeats!
        let (_, ok) = outcome_from_l1_hit(hit, 60.0, 0.001, true);
        assert_eq!(ok.outcome_kind, OutcomeKind::Valid);
        assert!(ok.raw_response.is_some());
        assert_eq!(ok.diagnostics.as_ref().unwrap()["heartbeats"], 500_000);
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
                header_promoted: false,
                outcome: FlightOutcome {
                    raw_response: Some(Arc::new(br#"{"env":0,"messages":[]}"#.to_vec())),
                    outcome_kind: OutcomeKind::Valid,
                    summary: PayloadSummary { has_error: false, sorry_count: 0, has_env: true, has_heartbeat_limit: false },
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
        assert_eq!(c0.outcome.outcome_kind, OutcomeKind::WorkerCrash);
        let c1 = computed[1].as_ref().unwrap();
        assert_eq!(c1.id, "ok_item");
        assert!(c1.outcome.error.is_none());
        assert!(c1.outcome.summary.has_env);
    }

    #[tokio::test]
    async fn test_singleflight_queue_wait_budget_parity() {
        let cache = VerificationCacheSingleflight::new(16, 65_536, true, true);
        let key = [9u8; 16];
        let (flight, leader, wait_guard) = match cache.lookup_or_register(key) {
            CacheLookup::Leader(f, l, w) => (f, l, w),
            _ => panic!("expected leader"),
        };
        let f_bg = Arc::clone(&flight);
        tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(120)).await;
            f_bg.mark_exec_started();
            tokio::time::sleep(Duration::from_millis(10)).await;
            cache.finish_flight(
                key,
                leader,
                Arc::new(FlightOutcome {
                    raw_response: Some(Arc::new(br#"{"env":0,"messages":[]}"#.to_vec())),
                    outcome_kind: OutcomeKind::Valid,
                    summary: PayloadSummary { has_error: false, sorry_count: 0, has_env: true, has_heartbeat_limit: false },
                    exec_s: 0.01,
                    cacheable: true,
                    ..Default::default()
                }),
            );
        });
        let mut no_group = None;
        let out = await_flight_or_cancel(wait_guard.flight(), &mut no_group, 1, 1.0, 0.08, None).await;
        assert!(out.error.is_none() && out.summary.has_env);
    }

    #[test]
    fn test_resolve_routing_exact_vs_alias() {
        let closure: HashSet<String> = ["Mathlib", "Fixture"].into_iter().map(String::from).collect();
        let parsed = parse_lean_snippet("import Mathlib\nimport Fixture\ntheorem t : True := trivial\n");
        let rp_exact = resolve_routing(&parsed, true, "exact", false, &closure);
        assert!(!rp_exact.use_tier1() && !rp_exact.is_promoted() && rp_exact.effective_header() == "import Mathlib\nimport Fixture");
        let rp_alias = resolve_routing(&parsed, true, "exact", true, &closure);
        assert!(rp_alias.use_tier1() && !rp_alias.is_promoted() && rp_alias.effective_header() == "import Mathlib");
    }

    #[test]
    fn test_strict_validation_fingerprint_409_and_verify_cancel_encoding() {
        let state = make_test_state();

        let bad_bool = Bytes::from_static(br##"{"reuse":"false","snippets":[{"id":"a","code":"#check Nat"}]}"##);
        let resp = parse_batch_request(&state, &HeaderMap::new(), &bad_bool, false).err().expect("expected 422");
        assert_eq!(resp.status(), StatusCode::UNPROCESSABLE_ENTITY);

        let trimmed_it = Bytes::from_static(br##"{"infotree":" full ","snippets":[{"id":"a","code":"#check Nat"}]}"##);
        let req = parse_batch_request(&state, &HeaderMap::new(), &trimmed_it, false).ok().expect("expected ok");
        assert_eq!(req.infotree.as_deref(), Some("full"));

        // Mismatched expected_fingerprint and If-Match -> HTTP 409 Conflict!
        let bad_fp = Bytes::from_static(br##"{"expected_fingerprint":"b2b128:wrong","snippets":[{"id":"a","code":"#check Nat"}]}"##);
        let resp_409 = parse_batch_request(&state, &HeaderMap::new(), &bad_fp, false).err().expect("expected 409");
        assert_eq!(resp_409.status(), StatusCode::CONFLICT);

        let mut hdrs = HeaderMap::new();
        hdrs.insert(header::IF_MATCH, HeaderValue::from_static("\"b2b128:wrong\""));
        let ok_body = Bytes::from_static(br##"{"snippets":[{"id":"a","code":"#check Nat"}]}"##);
        let resp_hdr_409 = parse_batch_request(&state, &hdrs, &ok_body, false).err().expect("expected 409");
        assert_eq!(resp_hdr_409.status(), StatusCode::CONFLICT);

        // Prometheus label escaping handles quotes, backslashes, and newlines.
        assert_eq!(prom_escape_label("a\"b\\c\nd"), "a\\\"b\\\\c\\nd");
    }

    #[tokio::test]
    async fn test_verify_cancelled_item_does_not_emit_both_response_and_error() {
        let state = make_test_state();
        let items = vec![ComputedItem {
            id: "c1".to_string(),
            cache_status: "BYPASS",
            header_promoted: false,
            outcome: cancelled_outcome("winner0"),
        }];
        let resp = encode_batch_response(&state, &items, true, false, 0.0, 1.0);
        assert_eq!(resp.status(), StatusCode::OK);
        let bytes = axum::body::to_bytes(resp.into_body(), 1024 * 1024).await.unwrap();
        let v: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        let item = &v["results"][0];
        assert_eq!(item["custom_id"], "c1");
        assert!(item.get("response").is_none(), "cancelled /verify item must not synthesize response alongside error");
        assert!(item.get("error").is_some());
        assert_eq!(item["outcome_kind"], "cancelled");
        assert_eq!(item["retryable"], true);
        assert_eq!(item["cancelled"], true);
        assert_eq!(item["cancelled_by"], "winner0");
    }
}
