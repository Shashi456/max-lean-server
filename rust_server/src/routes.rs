use std::collections::{BTreeMap, HashMap, HashSet};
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
use tokio::task::JoinSet;

use crate::cache::{
    is_deterministic_for_cache, make_cache_key, make_tenant_scope, normalize_group_id,
    splice_json_object_field_f64, validate_and_inspect_lean_payload, CacheLookup, FlightOutcome,
    PayloadSummary, RequestTrace, RequestTraceRing, VerificationCacheSingleflight,
};
use crate::env_probe::{now_unix_s, HealthPins};
use crate::lexer::{
    extract_preamble_hashes, inject_options_into_aligned_body, inject_options_into_whole_file,
    parse_lean_snippet, predict_lean_cost_ms, strip_lean_comments_and_strings,
    validate_and_format_lean_options, OptionValue, ParsedSnippet, PreambleHashes, RoutingMode,
    CANONICAL_MATHLIB_HEADER,
};
use crate::pool::{ActiveWorkerGuard, GroupWinner, PoolManager};
use crate::repl::ReplError;

pub struct AppState {
    pub pool: Arc<PoolManager>,
    pub cache: Arc<VerificationCacheSingleflight>,
    pub traces: Arc<RequestTraceRing>,
    pub pins: HealthPins,
    pub cache_workspace_fp: String,
    pub api_key: Option<String>,
}

const VALID_INFOTREE_MODES: &[&str] = &["full", "tactics", "original", "substantive", "failure_goals"];

fn decl_kw_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"\b(?:theorem|lemma|def|example|instance|structure|inductive|class|opaque|abbrev)\b")
            .expect("valid decl regex")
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
            r"\brun_cmd\b|\brun_elab\b|\brun_meta\b|\brun_tac\b|\bby_elab\b)"
        ))
        .expect("valid cheat regex")
    })
}

fn worker_taint_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(concat!(
            r"(?:#eval\b|\brun_(?:cmd|elab|meta|tac)\b|\bby_elab\b|\belab(?:_rules)?\b|",
            r"\bd?simproc_decl\b|\bdeclare_aesop_rule_sets\b|",
            r"\bregister_(?:simp_attr|label_attr|option)\b|\b(?:builtin_)?initialize\b|",
            r"\blintersRef\b|\binheritedTraceOptions\b|\bpersistentEnvExtensionsRef\b|",
            r"\bIO\.asTask\b|\bTask\.spawn\b|«(?:IO|Lean|Elab|System|elab|run_|initialize))"
        ))
        .expect("valid taint regex")
    })
}

pub fn is_clean_verified_pass_with_opts(
    body: &str,
    opts_cmd_key: &str,
    summary: PayloadSummary,
    error: Option<&str>,
    header_promoted: bool,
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
    let stripped = strip_lean_comments_and_strings(body);
    if !decl_kw_re().is_match(&stripped) {
        return false;
    }
    if group_cheat_re().is_match(&stripped) {
        return false;
    }
    if (body.contains("r\"")
        || body.contains("r#")
        || body.contains('«')
        || body.contains("'\"")
        || body.contains("!\""))
        && group_cheat_re().is_match(body)
    {
        return false;
    }
    true
}

pub fn is_clean_verified_pass(
    body: &str,
    summary: PayloadSummary,
    error: Option<&str>,
    header_promoted: bool,
) -> bool {
    is_clean_verified_pass_with_opts(body, "", summary, error, header_promoted)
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
    let a = token.as_bytes();
    let b = expected.as_bytes();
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

fn json_error_response(
    state: &AppState,
    status: StatusCode,
    detail: &str,
    retry_after: Option<&str>,
) -> Response {
    let body = serde_json::json!({ "detail": detail }).to_string();
    let mut builder = Response::builder()
        .status(status)
        .header(header::CONTENT_TYPE, "application/json")
        .header(
            HeaderName::from_static("x-leanpool-fingerprint"),
            HeaderValue::from_str(&state.pins.fingerprint)
                .unwrap_or_else(|_| HeaderValue::from_static("")),
        )
        .header(
            HeaderName::from_static("x-lean-version"),
            HeaderValue::from_str(&state.pins.lean_version)
                .unwrap_or_else(|_| HeaderValue::from_static("")),
        );
    if let Some(ra) = retry_after {
        builder = builder.header(header::RETRY_AFTER, ra);
    }
    builder
        .body(Body::from(body))
        .unwrap_or_else(|_| Response::new(Body::from("{\"detail\":\"internal error\"}")))
}

fn json_status_response(
    state: &AppState,
    status: StatusCode,
    bytes: Vec<u8>,
    extra_headers: &[(&'static str, String)],
) -> Response {
    let mut builder = Response::builder()
        .status(status)
        .header(header::CONTENT_TYPE, "application/json")
        .header(
            HeaderName::from_static("x-leanpool-fingerprint"),
            HeaderValue::from_str(&state.pins.fingerprint)
                .unwrap_or_else(|_| HeaderValue::from_static("")),
        )
        .header(
            HeaderName::from_static("x-lean-version"),
            HeaderValue::from_str(&state.pins.lean_version)
                .unwrap_or_else(|_| HeaderValue::from_static("")),
        );
    for (k, v) in extra_headers {
        if let Ok(hv) = HeaderValue::from_str(v) {
            builder = builder.header(*k, hv);
        }
    }
    builder
        .body(Body::from(bytes))
        .unwrap_or_else(|_| Response::new(Body::from("{}")))
}

fn json_ok_response(
    state: &AppState,
    bytes: Vec<u8>,
    extra_headers: &[(&'static str, String)],
) -> Response {
    json_status_response(state, StatusCode::OK, bytes, extra_headers)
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

fn parse_batch_request(
    state: &AppState,
    headers: &HeaderMap,
    raw_body: &Bytes,
    is_verify: bool,
) -> Result<NormalizedRequest, Response> {
    let val: serde_json::Value = serde_json::from_slice(raw_body)
        .map_err(|_| json_error_response(state, StatusCode::BAD_REQUEST, "Malformed JSON", None))?;
    let Some(obj) = val.as_object() else {
        return Err(json_error_response(
            state,
            StatusCode::UNPROCESSABLE_ENTITY,
            "Request body must be a JSON object",
            None,
        ));
    };

    let default_timeout = if is_verify { 300.0 } else { 30.0 };
    let timeout_s = match obj.get("timeout") {
        None | Some(serde_json::Value::Null) => default_timeout,
        Some(v) => match v.as_f64() {
            Some(f) if f.is_finite() && f > 0.0 => f.min(86_400.0),
            _ => {
                return Err(json_error_response(
                    state,
                    StatusCode::UNPROCESSABLE_ENTITY,
                    "timeout must be a finite number > 0",
                    None,
                ))
            }
        },
    };

    let it_key = if is_verify { "infotree_type" } else { "infotree" };
    let infotree = match obj.get(it_key) {
        None | Some(serde_json::Value::Null) => None,
        Some(serde_json::Value::String(s)) => {
            if VALID_INFOTREE_MODES.contains(&s.as_str()) {
                Some(s.clone())
            } else {
                return Err(json_error_response(
                    state,
                    StatusCode::UNPROCESSABLE_ENTITY,
                    "Unsupported infotree mode",
                    None,
                ));
            }
        }
        _ => {
            return Err(json_error_response(
                state,
                StatusCode::UNPROCESSABLE_ENTITY,
                "Unsupported infotree mode",
                None,
            ))
        }
    };

    let import_policy = match obj.get("import_policy") {
        None | Some(serde_json::Value::Null) => "exact".to_string(),
        Some(serde_json::Value::String(s)) if s == "exact" || s == "promote_mathlib" => s.clone(),
        _ => {
            return Err(json_error_response(
                state,
                StatusCode::UNPROCESSABLE_ENTITY,
                "Unsupported import_policy",
                None,
            ))
        }
    };

    let mut options: BTreeMap<String, OptionValue> = state.pool.default_options.clone();
    match obj.get("options") {
        None | Some(serde_json::Value::Null) => {}
        Some(serde_json::Value::Object(map)) => {
            for (k, v) in map {
                let ov = OptionValue::from_json(v).map_err(|e| {
                    json_error_response(state, StatusCode::UNPROCESSABLE_ENTITY, &e, None)
                })?;
                options.insert(k.clone(), ov);
            }
        }
        _ => {
            return Err(json_error_response(
                state,
                StatusCode::UNPROCESSABLE_ENTITY,
                "options must be a JSON object",
                None,
            ))
        }
    }
    let opts_cmd_key = validate_and_format_lean_options(&options)
        .map_err(|e| json_error_response(state, StatusCode::UNPROCESSABLE_ENTITY, &e, None))?;

    let list_key = if is_verify { "codes" } else { "snippets" };
    let Some(raw_arr) = obj.get(list_key).and_then(|v| v.as_array()) else {
        return Err(json_error_response(
            state,
            StatusCode::UNPROCESSABLE_ENTITY,
            &format!("Missing required array field '{list_key}'"),
            None,
        ));
    };
    if raw_arr.is_empty() {
        return Err(json_error_response(
            state,
            StatusCode::UNPROCESSABLE_ENTITY,
            &format!("'{list_key}' must contain at least one item"),
            None,
        ));
    }

    let mut items = Vec::with_capacity(raw_arr.len());
    let mut seen_check_ids: HashSet<String> = if !is_verify {
        HashSet::with_capacity(raw_arr.len())
    } else {
        HashSet::new()
    };
    let mut total_bytes: usize = 0;
    for entry in raw_arr {
        let Some(eobj) = entry.as_object() else {
            return Err(json_error_response(
                state,
                StatusCode::UNPROCESSABLE_ENTITY,
                "Batch item must be a JSON object",
                None,
            ));
        };
        let (sid, code) = if is_verify {
            let sid = match eobj.get("custom_id") {
                Some(serde_json::Value::String(s)) => s.clone(),
                Some(serde_json::Value::Number(n)) => n.to_string(),
                _ => {
                    return Err(json_error_response(
                        state,
                        StatusCode::UNPROCESSABLE_ENTITY,
                        "Each item in 'codes' requires 'custom_id'",
                        None,
                    ))
                }
            };
            let code = match eobj.get("proof") {
                Some(serde_json::Value::String(s)) => s.clone(),
                Some(serde_json::Value::Null) | None => match eobj.get("code") {
                    Some(serde_json::Value::String(s)) => s.clone(),
                    _ => {
                        return Err(json_error_response(
                            state,
                            StatusCode::UNPROCESSABLE_ENTITY,
                            "Each item in 'codes' requires 'proof' or 'code' string",
                            None,
                        ))
                    }
                },
                _ => {
                    return Err(json_error_response(
                        state,
                        StatusCode::UNPROCESSABLE_ENTITY,
                        "'proof' must be a string",
                        None,
                    ))
                }
            };
            (sid, code)
        } else {
            let sid = match eobj.get("id") {
                Some(serde_json::Value::String(s)) => s.clone(),
                Some(serde_json::Value::Number(n)) => n.to_string(),
                _ => {
                    return Err(json_error_response(
                        state,
                        StatusCode::UNPROCESSABLE_ENTITY,
                        "Each item in 'snippets' requires 'id'",
                        None,
                    ))
                }
            };
            let code = match eobj.get("code") {
                Some(serde_json::Value::String(s)) => s.clone(),
                _ => {
                    return Err(json_error_response(
                        state,
                        StatusCode::UNPROCESSABLE_ENTITY,
                        "Each item in 'snippets' requires 'code' string",
                        None,
                    ))
                }
            };
            if !seen_check_ids.insert(sid.clone()) {
                return Err(json_error_response(
                    state,
                    StatusCode::UNPROCESSABLE_ENTITY,
                    "`snippets` must have unique ids",
                    None,
                ));
            }
            (sid, code)
        };
        total_bytes += sid.len() + code.len();
        items.push((sid, code));
    }

    let group_id = match obj.get("group_id") {
        None | Some(serde_json::Value::Null) => None,
        Some(serde_json::Value::String(s)) => {
            let t = s.trim();
            if t.is_empty() {
                return Err(json_error_response(
                    state,
                    StatusCode::UNPROCESSABLE_ENTITY,
                    "group_id cannot be empty",
                    None,
                ));
            }
            Some(normalize_group_id(t))
        }
        _ => {
            return Err(json_error_response(
                state,
                StatusCode::UNPROCESSABLE_ENTITY,
                "group_id must be a string",
                None,
            ))
        }
    };

    let debug = !is_verify
        && obj
            .get("debug")
            .and_then(|v| v.as_bool())
            .unwrap_or(false);
    let reuse = if is_verify {
        !obj.get("disable_cache")
            .and_then(|v| v.as_bool())
            .unwrap_or(false)
    } else {
        obj.get("reuse").and_then(|v| v.as_bool()).unwrap_or(true)
    };
    let hdr_bypass = headers
        .get("x-bypass-cache")
        .and_then(|v| v.to_str().ok())
        .map(|s| matches!(s.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"))
        .unwrap_or(false);
    let cc_bypass = headers
        .get(header::CACHE_CONTROL)
        .and_then(|v| v.to_str().ok())
        .map(|s| {
            let low = s.to_ascii_lowercase();
            low.contains("no-cache") || low.contains("no-store")
        })
        .unwrap_or(false);
    let body_bypass = obj
        .get("bypass_cache")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);
    let bypass_cache = body_bypass || !reuse || hdr_bypass || cc_bypass;

    let group_join = obj
        .get("group_join")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);
    let stop_on_first_pass = match obj.get("stop_after_first_verified").and_then(|v| v.as_bool()) {
        Some(b) => b,
        None => obj
            .get("stop_on_first_pass")
            .and_then(|v| v.as_bool())
            .unwrap_or(false),
    };

    let auth_hdr = headers
        .get(header::AUTHORIZATION)
        .and_then(|v| v.to_str().ok())
        .unwrap_or("");
    let tenant_hdr = headers
        .get("x-tenant-id")
        .or_else(|| headers.get("x-client-id"))
        .and_then(|v| v.to_str().ok())
        .unwrap_or("");
    let tenant_scope = make_tenant_scope(auth_hdr, tenant_hdr);

    Ok(NormalizedRequest {
        items,
        timeout_s,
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
        tenant_scope,
        total_bytes,
    })
}

struct ComputedItem {
    id: String,
    cache_status: &'static str,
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

struct ScheduledItem {
    orig_idx: usize,
    member_token: u64,
    id: String,
    code: String,
    parsed: ParsedSnippet,
    use_tier1_mathlib: bool,
    header_promoted: bool,
    eff_hdr: String,
    cost_ms: f64,
    is_unbounded: bool,
    preamble: PreambleHashes,
    band: u8,
    cost_offset_s: f64,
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

    let _admit = match state.pool.try_admit(req.items.len(), req.total_bytes) {
        Ok(g) => g,
        Err(msg) => {
            return json_error_response(&state, StatusCode::TOO_MANY_REQUESTS, &msg, Some("1"));
        }
    };

    let mut disc_guard = DisconnectGuard {
        pool: Arc::clone(&state.pool),
        armed: true,
    };

    let t_total = Instant::now();
    let n = req.items.len();
    let route_label = if is_verify { "/verify" } else { "/api/check" };

    let group_ticket = req.group_id.as_ref().map(|gid| {
        state
            .pool
            .register_group_member(&req.tenant_scope, gid, req.group_join)
    });

    if let Some(ref ticket) = group_ticket {
        if let Some(ref prior_winner) = ticket.prior_winner {
            if req.group_join && !req.bypass_cache {
                let mut items_out = Vec::with_capacity(n);
                for (sid, _) in &req.items {
                    items_out.push(ComputedItem {
                        id: sid.clone(),
                        cache_status: "BYPASS",
                        outcome: cancelled_outcome(prior_winner),
                    });
                }
                disc_guard.armed = false;
                return encode_batch_response(
                    &state,
                    &items_out,
                    is_verify,
                    req.debug,
                    0.0,
                    t_total.elapsed().as_secs_f64() * 1000.0,
                );
            }
        }
    }

    let orig_ids: Vec<String> = req.items.iter().map(|(id, _)| id.clone()).collect();
    let mut computed: Vec<Option<ComputedItem>> = (0..n).map(|_| None).collect();
    let t_exec = Instant::now();
    let prefix_routing_on =
        state.pool.launch_spec.use_prefix_cache || state.pool.settings.prefix_affinity;
    let shared_ctx = Arc::new(BatchExecCtx {
        state: Arc::clone(&state),
        timeout_s: req.timeout_s,
        infotree: req.infotree,
        debug: req.debug,
        reuse: req.reuse,
        bypass_cache: req.bypass_cache,
        import_policy: req.import_policy,
        options: req.options,
        opts_cmd_key: req.opts_cmd_key,
        group_id: req.group_id,
        stop_on_first_pass: req.stop_on_first_pass,
        tenant_scope: req.tenant_scope,
        route_label,
        mathlib_closure: state.pool.mathlib_closure_snapshot(),
    });

    let build_sched = |orig_idx: usize, id: String, code: String| -> ScheduledItem {
        let parsed = parse_lean_snippet(&code);
        let (use_tier1_mathlib, header_promoted, eff_hdr) = resolve_routing(
            &parsed,
            &shared_ctx.import_policy,
            state.pool.settings.header_alias_enabled,
            &shared_ctx.mathlib_closure,
        );
        let est = predict_lean_cost_ms(&parsed.body, shared_ctx.timeout_s);
        let preamble = if use_tier1_mathlib && prefix_routing_on {
            extract_preamble_hashes(
                &parsed.line_aligned_body,
                &shared_ctx.opts_cmd_key,
                shared_ctx.timeout_s,
            )
        } else {
            PreambleHashes::default()
        };
        let (band, cost_offset_s) = if est.is_unbounded {
            (3u8, 2.0)
        } else if !shared_ctx.reuse || parsed.is_whole_file_fresh() {
            (2u8, 0.05)
        } else if !use_tier1_mathlib {
            (0u8, 0.0)
        } else {
            let off = if est.cost_ms < 95.0 && parsed.body.len() <= 2400 {
                0.0
            } else {
                ((est.cost_ms / 1000.0) * 0.25).min(0.5)
            };
            (1u8, off)
        };
        ScheduledItem {
            orig_idx,
            member_token: state.pool.next_group_member_token(),
            id,
            code,
            parsed,
            use_tier1_mathlib,
            header_promoted,
            eff_hdr,
            cost_ms: est.cost_ms,
            is_unbounded: est.is_unbounded,
            preamble,
            band,
            cost_offset_s,
        }
    };

    if n == 1 {
        let (sid, code) = req.items.into_iter().next().unwrap_or_default();
        let sched = build_sched(0, sid, code);
        let group_rx = group_ticket.as_ref().map(|t| t.rx.clone());
        let item = execute_one_item(Arc::clone(&shared_ctx), sched, group_rx, None).await;
        computed[0] = Some(item);
    } else if n > 1 {
        let mut scheduled: Vec<ScheduledItem> = req
            .items
            .into_iter()
            .enumerate()
            .map(|(i, (id, code))| build_sched(i, id, code))
            .collect();

        if shared_ctx.group_id.is_some() && shared_ctx.stop_on_first_pass {
            scheduled.sort_by(|a, b| {
                a.is_unbounded
                    .cmp(&b.is_unbounded)
                    .then_with(|| {
                        a.cost_ms
                            .partial_cmp(&b.cost_ms)
                            .unwrap_or(std::cmp::Ordering::Equal)
                    })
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
                            a.cost_ms
                                .partial_cmp(&b.cost_ms)
                                .unwrap_or(std::cmp::Ordering::Equal)
                        } else {
                            b.cost_ms
                                .partial_cmp(&a.cost_ms)
                                .unwrap_or(std::cmp::Ordering::Equal)
                        }
                    })
                    .then_with(|| a.orig_idx.cmp(&b.orig_idx))
            });
        }

        let mut prefix_sems: HashMap<u64, Arc<tokio::sync::Semaphore>> = HashMap::new();
        if n >= 4 && shared_ctx.reuse && state.pool.launch_spec.use_prefix_cache {
            let cohort_k = state.pool.settings.prefix_batch_k.max(1);
            let mut anchor_counts: HashMap<u64, usize> = HashMap::new();
            for s in &scheduled {
                if s.preamble.root_anchor != 0 {
                    *anchor_counts.entry(s.preamble.root_anchor).or_insert(0) += 1;
                }
            }
            for (anchor, cnt) in anchor_counts {
                if cnt >= 4 && cnt > cohort_k {
                    prefix_sems.insert(anchor, Arc::new(tokio::sync::Semaphore::new(cohort_k)));
                }
            }
        }

        let mut join_set: JoinSet<(usize, ComputedItem)> = JoinSet::new();
        for item in scheduled {
            let orig_idx = item.orig_idx;
            let ctx = Arc::clone(&shared_ctx);
            let grx = group_ticket.as_ref().map(|t| t.rx.clone());
            let psem = if item.preamble.root_anchor != 0 {
                prefix_sems.get(&item.preamble.root_anchor).cloned()
            } else {
                None
            };
            join_set.spawn(async move {
                let res = execute_one_item(ctx, item, grx, psem).await;
                (orig_idx, res)
            });
        }
        while let Some(joined) = join_set.join_next().await {
            if let Ok((orig_idx, item)) = joined {
                if orig_idx < computed.len() {
                    computed[orig_idx] = Some(item);
                }
            }
        }
    }

    let exec_ms = t_exec.elapsed().as_secs_f64() * 1000.0;
    let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    let final_items: Vec<ComputedItem> = computed
        .into_iter()
        .enumerate()
        .map(|(idx, opt)| {
            opt.unwrap_or_else(|| ComputedItem {
                id: orig_ids.get(idx).cloned().unwrap_or_default(),
                cache_status: "BYPASS",
                outcome: FlightOutcome {
                    raw_response: None,
                    error: Some("Internal scheduling error".to_string()),
                    summary: PayloadSummary::default(),
                    elapsed_s: 0.0,
                    cacheable: false,
                    header_promoted: false,
                    positions_shifted: false,
                    diagnostics: None,
                    cancelled: false,
                    cancelled_by: None,
                },
            })
        })
        .collect();

    disc_guard.armed = false;
    encode_batch_response(
        &state,
        &final_items,
        is_verify,
        shared_ctx.debug,
        exec_ms,
        total_ms,
    )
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

fn cancelled_outcome(winner_id: &str) -> FlightOutcome {
    FlightOutcome {
        raw_response: None,
        error: Some(format!("Cancelled after sibling '{winner_id}' verified")),
        summary: PayloadSummary::default(),
        elapsed_s: 0.0,
        cacheable: false,
        header_promoted: false,
        positions_shifted: false,
        diagnostics: None,
        cancelled: true,
        cancelled_by: Some(winner_id.to_string()),
    }
}

async fn execute_one_item(
    ctx: Arc<BatchExecCtx>,
    item: ScheduledItem,
    mut group_rx: Option<tokio::sync::watch::Receiver<Option<GroupWinner>>>,
    prefix_sem: Option<Arc<tokio::sync::Semaphore>>,
) -> ComputedItem {
    let t_item = Instant::now();
    let self_token = item.member_token;
    if let Some(ref rx) = group_rx {
        if let Some(winner) = rx.borrow().clone() {
            if winner.member_token != Some(self_token) {
                return ComputedItem {
                    id: item.id,
                    cache_status: "BYPASS",
                    outcome: cancelled_outcome(&winner.display_id),
                };
            }
        }
    }

    let _prefix_permit = if let Some(ref sem) = prefix_sem {
        if let Some(grx) = group_rx.as_mut() {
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
                winner_id = cancel_fut => {
                    return ComputedItem {
                        id: item.id,
                        cache_status: "BYPASS",
                        outcome: cancelled_outcome(&winner_id),
                    };
                }
                p = sem.acquire() => p.ok(),
            }
        } else {
            sem.acquire().await.ok()
        }
    } else {
        None
    };

    let use_tier1_mathlib = item.use_tier1_mathlib;
    let header_promoted = item.header_promoted;
    let eff_hdr = item.eff_hdr.clone();

    if use_tier1_mathlib && !item.parsed.is_canonical_mathlib() && !header_promoted {
        ctx.state.pool.note_tier1_closure_hit();
    }

    let deterministic = is_deterministic_for_cache(&item.code);
    let can_cache = !ctx.bypass_cache && ctx.reuse && deterministic;
    let routing_hdr_tag = format!("{}:{eff_hdr}", item.parsed.routing_mode.as_str());
    let fg_tag = if ctx.infotree.as_deref() == Some("failure_goals") {
        "|fg=1"
    } else {
        ""
    };
    let cache_key = make_cache_key(
        &ctx.state.cache_workspace_fp,
        &routing_hdr_tag,
        &item.parsed.line_aligned_body,
        ctx.infotree.as_deref(),
        &ctx.import_policy,
        &ctx.opts_cmd_key,
        fg_tag,
    );

    let (cache_status, mut outcome) = if !can_cache {
        ctx.state.cache.note_bypass();
        let out = run_with_group_cancel(
            Arc::clone(&ctx),
            &item,
            use_tier1_mathlib,
            header_promoted,
            &eff_hdr,
            &mut group_rx,
        )
        .await;
        ("BYPASS", out)
    } else {
        match ctx.state.cache.lookup_or_register(cache_key) {
            CacheLookup::Hit(hit) => (
                "HIT",
                FlightOutcome {
                    raw_response: Some(hit.raw_response),
                    error: None,
                    summary: hit.summary,
                    elapsed_s: t_item.elapsed().as_secs_f64(),
                    cacheable: true,
                    header_promoted,
                    positions_shifted: hit.positions_shifted,
                    diagnostics: ctx
                        .debug
                        .then(|| serde_json::json!({ "repl_uuid": "cache-hit", "cached": true })),
                    cancelled: false,
                    cancelled_by: None,
                },
            ),
            CacheLookup::Coalesced(wait_guard) => {
                let mut rx = wait_guard.rx();
                let mut out =
                    await_flight_or_cancel(&mut rx, &mut group_rx, self_token, ctx.timeout_s).await;
                if ctx.debug && out.diagnostics.is_none() {
                    out.diagnostics =
                        Some(serde_json::json!({ "repl_uuid": "singleflight-coalesced", "cached": true }));
                }
                let st = if out.cancelled {
                    "BYPASS"
                } else if out.cacheable && out.error.is_none() {
                    "HIT"
                } else {
                    "MISS"
                };
                (st, out)
            }
            CacheLookup::Leader(flight, leader_guard, wait_guard) => {
                let ctx_bg = Arc::clone(&ctx);
                let code_bg = item.code.clone();
                let parsed_bg = item.parsed.clone();
                let preamble_bg = item.preamble;
                let cost_ms_bg = item.cost_ms;
                let is_unbounded_bg = item.is_unbounded;
                let cost_off_bg = item.cost_offset_s;
                let eff_hdr_bg = eff_hdr.clone();
                let flight_timeout_s = ctx_bg.timeout_s.max(300.0);

                let handle = tokio::spawn(async move {
                    let out = execute_uncached_lean(
                        &ctx_bg,
                        &code_bg,
                        &parsed_bg,
                        use_tier1_mathlib,
                        header_promoted,
                        &eff_hdr_bg,
                        cost_ms_bg,
                        is_unbounded_bg,
                        cost_off_bg,
                        preamble_bg,
                        flight_timeout_s,
                    )
                    .await;
                    ctx_bg
                        .state
                        .cache
                        .finish_flight(cache_key, leader_guard, Arc::new(out));
                });
                flight.set_abort_handle(handle.abort_handle());

                let mut rx = wait_guard.rx();
                let out =
                    await_flight_or_cancel(&mut rx, &mut group_rx, self_token, ctx.timeout_s).await;
                let st = if out.cancelled { "BYPASS" } else { "MISS" };
                (st, out)
            }
        }
    };

    outcome.header_promoted = header_promoted;

    if let Some(ref gid) = ctx.group_id {
        if ctx.stop_on_first_pass
            && !outcome.cancelled
            && is_clean_verified_pass_with_opts(
                &item.parsed.body,
                &ctx.opts_cmd_key,
                outcome.summary,
                outcome.error.as_deref(),
                outcome.header_promoted,
            )
        {
            ctx.state.pool.cancel_group(
                &ctx.tenant_scope,
                gid,
                &item.id,
                Some(self_token),
                false,
            );
        }
    }

    ctx.state.traces.record(RequestTrace {
        ts: now_unix_s(),
        snippet_id: item.id.clone(),
        route: ctx.route_label.to_string(),
        cache_status: cache_status.to_string(),
        duration_ms: (outcome.elapsed_s * 1000.0 * 100.0).round() / 100.0,
        has_error: outcome.summary.has_error || outcome.error.is_some(),
        sorries: outcome.summary.sorry_count,
        cancelled: outcome.cancelled,
        error: outcome.error.clone(),
    });

    ComputedItem {
        id: item.id,
        cache_status,
        outcome,
    }
}

async fn await_flight_or_cancel(
    rx: &mut tokio::sync::watch::Receiver<Option<Arc<FlightOutcome>>>,
    group_rx: &mut Option<tokio::sync::watch::Receiver<Option<GroupWinner>>>,
    self_token: u64,
    timeout_s: f64,
) -> FlightOutcome {
    let wait_dur = Duration::from_secs_f64(timeout_s.clamp(0.05, 86_400.0));
    let wait_fut = async {
        loop {
            if let Some(out) = rx.borrow().clone() {
                return (*out).clone();
            }
            if rx.changed().await.is_err() {
                return FlightOutcome {
                    raw_response: None,
                    error: Some("Singleflight leader terminated".to_string()),
                    summary: PayloadSummary::default(),
                    elapsed_s: 0.0,
                    cacheable: false,
                    header_promoted: false,
                    positions_shifted: false,
                    diagnostics: None,
                    cancelled: false,
                    cancelled_by: None,
                };
            }
        }
    };

    if let Some(grx) = group_rx.as_mut() {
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
            winner = cancel_fut => cancelled_outcome(&winner),
            res = tokio::time::timeout(wait_dur, wait_fut) => {
                res.unwrap_or_else(|_| FlightOutcome {
                    raw_response: None,
                    error: Some(format!("Lean REPL command timed out in {timeout_s:?} seconds")),
                    summary: PayloadSummary::default(),
                    elapsed_s: timeout_s,
                    cacheable: false,
                    header_promoted: false,
                    positions_shifted: false,
                    diagnostics: None,
                    cancelled: false,
                    cancelled_by: None,
                })
            }
        }
    } else {
        tokio::time::timeout(wait_dur, wait_fut)
            .await
            .unwrap_or_else(|_| FlightOutcome {
                raw_response: None,
                error: Some(format!("Lean REPL command timed out in {timeout_s:?} seconds")),
                summary: PayloadSummary::default(),
                elapsed_s: timeout_s,
                cacheable: false,
                header_promoted: false,
                positions_shifted: false,
                diagnostics: None,
                cancelled: false,
                cancelled_by: None,
            })
    }
}

async fn run_with_group_cancel(
    ctx: Arc<BatchExecCtx>,
    item: &ScheduledItem,
    use_tier1_mathlib: bool,
    header_promoted: bool,
    eff_hdr: &str,
    group_rx: &mut Option<tokio::sync::watch::Receiver<Option<GroupWinner>>>,
) -> FlightOutcome {
    let run_fut = execute_uncached_lean(
        &ctx,
        &item.code,
        &item.parsed,
        use_tier1_mathlib,
        header_promoted,
        eff_hdr,
        item.cost_ms,
        item.is_unbounded,
        item.cost_offset_s,
        item.preamble,
        ctx.timeout_s,
    );
    if let Some(grx) = group_rx.as_mut() {
        let self_token = item.member_token;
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
            winner = cancel_fut => cancelled_outcome(&winner),
            out = run_fut => out,
        }
    } else {
        run_fut.await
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

async fn run_whole_file_helper(
    ctx: &BatchExecCtx,
    raw_code: &str,
    parsed: &ParsedSnippet,
    header_promoted: bool,
    exec_timeout_s: f64,
    t0: Instant,
) -> FlightOutcome {
    let pool = &ctx.state.pool;
    let (cmd_code, shifted) = match inject_options_into_whole_file(raw_code, parsed, &ctx.options) {
        Ok(v) => v,
        Err(e) => {
            return FlightOutcome {
                raw_response: None,
                error: Some(e),
                summary: PayloadSummary::default(),
                elapsed_s: t0.elapsed().as_secs_f64(),
                cacheable: false,
                header_promoted,
                positions_shifted: false,
                diagnostics: None,
                cancelled: false,
                cancelled_by: None,
            };
        }
    };
    match pool
        .run_whole_file_fresh(&cmd_code, exec_timeout_s, ctx.infotree.as_deref())
        .await
    {
        Ok((raw, dt)) => {
            pool.record_latency_s(dt);
            match validate_and_inspect_lean_payload(&raw) {
                Ok((summary, cacheable, patched)) => FlightOutcome {
                    raw_response: Some(Arc::new(patched.unwrap_or(raw))),
                    error: None,
                    summary,
                    elapsed_s: dt,
                    cacheable,
                    header_promoted,
                    positions_shifted: shifted,
                    diagnostics: ctx
                        .debug
                        .then(|| serde_json::json!({ "tier": "oneshot" })),
                    cancelled: false,
                    cancelled_by: None,
                },
                Err(proto_err) => FlightOutcome {
                    raw_response: None,
                    error: Some(proto_err),
                    summary: PayloadSummary {
                        has_error: true,
                        sorry_count: 0,
                        has_env: false,
                    },
                    elapsed_s: dt,
                    cacheable: false,
                    header_promoted,
                    positions_shifted: shifted,
                    diagnostics: ctx
                        .debug
                        .then(|| serde_json::json!({ "tier": "oneshot" })),
                    cancelled: false,
                    cancelled_by: None,
                },
            }
        }
        Err(e) => FlightOutcome {
            raw_response: None,
            error: Some(e.to_string()),
            summary: PayloadSummary::default(),
            elapsed_s: t0.elapsed().as_secs_f64(),
            cacheable: false,
            header_promoted,
            positions_shifted: shifted,
            diagnostics: None,
            cancelled: false,
            cancelled_by: None,
        },
    }
}

async fn execute_uncached_lean(
    ctx: &BatchExecCtx,
    raw_code: &str,
    parsed: &ParsedSnippet,
    use_tier1_mathlib: bool,
    header_promoted: bool,
    eff_hdr: &str,
    cost_ms: f64,
    is_unbounded: bool,
    cost_offset_s: f64,
    preamble: PreambleHashes,
    exec_timeout_s: f64,
) -> FlightOutcome {
    let t0 = Instant::now();
    let pool = &ctx.state.pool;

    if !ctx.reuse || parsed.is_whole_file_fresh() {
        return run_whole_file_helper(ctx, raw_code, parsed, header_promoted, exec_timeout_s, t0)
            .await;
    }

    let baked = if parsed.is_empty_header() {
        &pool.default_options
    } else {
        static EMPTY_OPTS: OnceLock<BTreeMap<String, OptionValue>> = OnceLock::new();
        EMPTY_OPTS.get_or_init(BTreeMap::new)
    };
    let (cmd_body, shifted) = match inject_options_into_aligned_body(parsed, &ctx.options, baked) {
        Ok(v) => v,
        Err(e) => {
            return FlightOutcome {
                raw_response: None,
                error: Some(e),
                summary: PayloadSummary::default(),
                elapsed_s: t0.elapsed().as_secs_f64(),
                cacheable: false,
                header_promoted,
                positions_shifted: false,
                diagnostics: None,
                cancelled: false,
                cancelled_by: None,
            };
        }
    };

    let is_fast_lane = !is_unbounded && cost_ms < 95.0 && parsed.body.len() <= 2400;

    for attempt in 0..2usize {
        let worker_res = if use_tier1_mathlib {
            pool.acquire_mathlib_repl(exec_timeout_s, is_fast_lane, cost_offset_s, preamble)
                .await
        } else if parsed.is_empty_header() {
            pool.acquire_init_repl(exec_timeout_s).await
        } else {
            pool.acquire_fallback_repl(eff_hdr, exec_timeout_s).await
        };

        let worker = match worker_res {
            Ok(w) => w,
            Err(fail) => {
                if let Some(raw) = fail.raw_response {
                    if !use_tier1_mathlib
                        && !parsed.is_empty_header()
                        && parsed.raw_header.trim_end_matches([' ', '\n', '\r'])
                            != parsed.canonical_header
                    {
                        return run_whole_file_helper(
                            ctx,
                            raw_code,
                            parsed,
                            header_promoted,
                            exec_timeout_s,
                            t0,
                        )
                        .await;
                    }
                    pool.record_latency_s(fail.elapsed_s);
                    return match validate_and_inspect_lean_payload(&raw) {
                        Ok((summary, _, patched)) => FlightOutcome {
                            raw_response: Some(patched.map(Arc::new).unwrap_or(raw)),
                            error: None,
                            summary,
                            elapsed_s: fail.elapsed_s,
                            cacheable: false,
                            header_promoted,
                            positions_shifted: shifted,
                            diagnostics: None,
                            cancelled: false,
                            cancelled_by: None,
                        },
                        Err(proto_err) => FlightOutcome {
                            raw_response: None,
                            error: Some(proto_err),
                            summary: PayloadSummary {
                                has_error: true,
                                sorry_count: 0,
                                has_env: false,
                            },
                            elapsed_s: fail.elapsed_s,
                            cacheable: false,
                            header_promoted,
                            positions_shifted: shifted,
                            diagnostics: None,
                            cancelled: false,
                            cancelled_by: None,
                        },
                    };
                }
                return FlightOutcome {
                    raw_response: None,
                    error: Some(fail.error),
                    summary: PayloadSummary::default(),
                    elapsed_s: fail.elapsed_s,
                    cacheable: false,
                    header_promoted,
                    positions_shifted: shifted,
                    diagnostics: None,
                    cancelled: false,
                    cancelled_by: None,
                };
            }
        };

        let mut guard = ActiveWorkerGuard::new(worker, Arc::clone(pool));
        let diag_meta = if ctx.debug {
            guard.worker_ref().map(|w| {
                serde_json::json!({
                    "repl_uuid": w.uuid,
                    "tier": w.tier,
                    "core_rank": w.core_rank,
                    "cpu_core": w.cpu_core,
                })
            })
        } else {
            None
        };

        let cmd_res = match guard.worker_mut() {
            Some(w) => {
                w.send_command(&cmd_body, exec_timeout_s, ctx.infotree.as_deref(), false, true)
                    .await
            }
            None => Err(ReplError::Io("Missing worker".to_string())),
        };

        let is_tainted = worker_taint_re().is_match(&parsed.body);
        match cmd_res {
            Ok((raw, dt, _env)) => {
                pool.record_latency_s(dt);
                match validate_and_inspect_lean_payload(&raw) {
                    Ok((summary, cacheable, patched)) => {
                        if let Some(mut w) = guard.take() {
                            if is_tainted {
                                w.retire_requested = true;
                            } else if preamble.root_anchor != 0 {
                                w.record_warm_prefix(preamble.root_anchor, preamble.full_prefix);
                            }
                            pool.release_repl(w).await;
                        }
                        return FlightOutcome {
                            raw_response: Some(Arc::new(patched.unwrap_or(raw))),
                            error: None,
                            summary,
                            elapsed_s: dt,
                            cacheable,
                            header_promoted,
                            positions_shifted: shifted,
                            diagnostics: diag_meta,
                            cancelled: false,
                            cancelled_by: None,
                        };
                    }
                    Err(proto_err) => {
                        guard.set_abort_reason("kill");
                        if let Some(mut w) = guard.take() {
                            w.protocol_violation = true;
                            w.retire_requested = true;
                            pool.destroy_repl(w, "kill").await;
                        }
                        return FlightOutcome {
                            raw_response: None,
                            error: Some(proto_err),
                            summary: PayloadSummary {
                                has_error: true,
                                sorry_count: 0,
                                has_env: false,
                            },
                            elapsed_s: dt,
                            cacheable: false,
                            header_promoted,
                            positions_shifted: shifted,
                            diagnostics: diag_meta,
                            cancelled: false,
                            cancelled_by: None,
                        };
                    }
                }
            }
            Err(ReplError::StaleFrame(_)) if attempt == 0 => {
                guard.set_abort_reason("kill");
                if let Some(w) = guard.take() {
                    pool.destroy_repl(w, "kill").await;
                }
                continue;
            }
            Err(ReplError::LimitOverrun(msg))
                if ctx.infotree.as_deref() == Some("failure_goals") =>
            {
                guard.set_abort_reason("kill");
                if let Some(w) = guard.take() {
                    pool.destroy_repl(w, "kill").await;
                }
                if let Ok(retry_w) = if use_tier1_mathlib {
                    pool.acquire_mathlib_repl(exec_timeout_s, true, 0.0, preamble)
                        .await
                } else if parsed.is_empty_header() {
                    pool.acquire_init_repl(exec_timeout_s).await
                } else {
                    pool.acquire_fallback_repl(eff_hdr, exec_timeout_s).await
                } {
                    let mut rg = ActiveWorkerGuard::new(retry_w, Arc::clone(pool));
                    let retry_res = match rg.worker_mut() {
                        Some(w) => {
                            w.send_command(&cmd_body, exec_timeout_s, None, false, true)
                                .await
                        }
                        None => Err(ReplError::Io("Missing worker".to_string())),
                    };
                    match (retry_res, rg.take()) {
                        (Ok((raw2, dt2, _)), Some(mut w)) => {
                            pool.record_latency_s(dt2);
                            let patched = attach_empty_infotree(&raw2);
                            match validate_and_inspect_lean_payload(&patched) {
                                Ok((summary, cacheable, norm_opt)) => {
                                    if is_tainted {
                                        w.retire_requested = true;
                                    }
                                    pool.release_repl(w).await;
                                    return FlightOutcome {
                                        raw_response: Some(Arc::new(norm_opt.unwrap_or(patched))),
                                        error: None,
                                        summary,
                                        elapsed_s: dt2,
                                        cacheable,
                                        header_promoted,
                                        positions_shifted: shifted,
                                        diagnostics: diag_meta,
                                        cancelled: false,
                                        cancelled_by: None,
                                    };
                                }
                                Err(proto_err) => {
                                    w.protocol_violation = true;
                                    w.retire_requested = true;
                                    pool.destroy_repl(w, "kill").await;
                                    return FlightOutcome {
                                        raw_response: None,
                                        error: Some(proto_err),
                                        summary: PayloadSummary {
                                            has_error: true,
                                            sorry_count: 0,
                                            has_env: false,
                                        },
                                        elapsed_s: dt2,
                                        cacheable: false,
                                        header_promoted,
                                        positions_shifted: shifted,
                                        diagnostics: diag_meta,
                                        cancelled: false,
                                        cancelled_by: None,
                                    };
                                }
                            }
                        }
                        (_, Some(w)) => {
                            pool.destroy_repl(w, "kill").await;
                        }
                        _ => {}
                    }
                }
                return FlightOutcome {
                    raw_response: None,
                    error: Some(msg),
                    summary: PayloadSummary::default(),
                    elapsed_s: t0.elapsed().as_secs_f64(),
                    cacheable: false,
                    header_promoted,
                    positions_shifted: shifted,
                    diagnostics: diag_meta,
                    cancelled: false,
                    cancelled_by: None,
                };
            }
            Err(err) => {
                let reason = match err {
                    ReplError::Timeout(_) => "timeout",
                    _ => "kill",
                };
                guard.set_abort_reason(reason);
                if let Some(w) = guard.take() {
                    if reason == "timeout" {
                        pool.abort_inflight_repl(w, "timeout").await;
                    } else {
                        pool.destroy_repl(w, "kill").await;
                    }
                }
                return FlightOutcome {
                    raw_response: None,
                    error: Some(err.to_string()),
                    summary: PayloadSummary::default(),
                    elapsed_s: t0.elapsed().as_secs_f64(),
                    cacheable: false,
                    header_promoted,
                    positions_shifted: shifted,
                    diagnostics: diag_meta,
                    cancelled: false,
                    cancelled_by: None,
                };
            }
        }
    }

    FlightOutcome {
        raw_response: None,
        error: Some("REPL execution failed after retry".to_string()),
        summary: PayloadSummary::default(),
        elapsed_s: t0.elapsed().as_secs_f64(),
        cacheable: false,
        header_promoted,
        positions_shifted: shifted,
        diagnostics: None,
        cancelled: false,
        cancelled_by: None,
    }
}

fn attach_empty_infotree(raw: &[u8]) -> Vec<u8> {
    if let Ok(mut v) = serde_json::from_slice::<serde_json::Value>(raw) {
        if let Some(obj) = v.as_object_mut() {
            obj.insert("infotree".to_string(), serde_json::Value::Array(Vec::new()));
            if let Ok(bytes) = serde_json::to_vec(&v) {
                return bytes;
            }
        }
    }
    raw.to_vec()
}

fn encode_batch_response(
    state: &AppState,
    items: &[ComputedItem],
    is_verify: bool,
    debug: bool,
    exec_ms: f64,
    total_ms: f64,
) -> Response {
    let mut est_cap = 32 + items.len() * 128;
    for it in items {
        if let Some(ref r) = it.outcome.raw_response {
            est_cap += r.len();
        }
    }
    let mut buf = Vec::with_capacity(est_cap);
    buf.extend_from_slice(b"{\"results\":[");

    let mut statuses: HashSet<&'static str> = HashSet::new();
    let mut ryu_buf = ryu::Buffer::new();

    for (idx, item) in items.iter().enumerate() {
        statuses.insert(item.cache_status);
        if idx > 0 {
            buf.push(b',');
        }
        buf.push(b'{');
        let id_key = if is_verify { "\"custom_id\":" } else { "\"id\":" };
        buf.extend_from_slice(id_key.as_bytes());
        let id_json = serde_json::to_string(&item.id).unwrap_or_else(|_| "\"\"".to_string());
        buf.extend_from_slice(id_json.as_bytes());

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
            let spliced = splice_json_object_field_f64(raw, "time", safe_dt);
            buf.extend_from_slice(b",\"response\":");
            buf.extend_from_slice(&spliced);
        } else if item.outcome.cancelled {
            let msg = item.outcome.error.as_deref().unwrap_or("Cancelled");
            let msg_json = serde_json::to_string(msg).unwrap_or_else(|_| "\"Cancelled\"".to_string());
            buf.extend_from_slice(b",\"response\":{\"messages\":[{\"severity\":\"error\",\"data\":");
            buf.extend_from_slice(msg_json.as_bytes());
            buf.extend_from_slice(b"}],\"time\":");
            buf.extend_from_slice(ryu_buf.format_finite(safe_dt).as_bytes());
            buf.push(b'}');
        }

        if let Some(ref err) = item.outcome.error {
            buf.extend_from_slice(b",\"error\":");
            let err_json = serde_json::to_string(err).unwrap_or_else(|_| "\"error\"".to_string());
            buf.extend_from_slice(err_json.as_bytes());
        }
        if item.outcome.header_promoted {
            buf.extend_from_slice(b",\"header_promoted\":true");
        }
        if item.outcome.positions_shifted {
            buf.extend_from_slice(b",\"positions_shifted\":true");
        }
        if item.outcome.cancelled {
            buf.extend_from_slice(b",\"verdict\":\"cancelled\",\"cancelled\":true");
            if let Some(ref by) = item.outcome.cancelled_by {
                buf.extend_from_slice(b",\"cancelled_by\":");
                let by_json = serde_json::to_string(by).unwrap_or_else(|_| "\"\"".to_string());
                buf.extend_from_slice(by_json.as_bytes());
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

    let cache_hdr = if statuses.is_empty() {
        "BYPASS"
    } else if statuses.len() == 1 {
        *statuses.iter().next().unwrap_or(&"BYPASS")
    } else {
        "MIXED"
    };
    let timing = format!("exec;dur={exec_ms:.2}, total;dur={total_ms:.2}");
    json_ok_response(
        state,
        buf,
        &[
            ("x-cache-status", cache_hdr.to_string()),
            ("server-timing", timing),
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
            Err(_) => {
                return json_error_response(&state, StatusCode::BAD_REQUEST, "Malformed JSON", None)
            }
        }
    };
    let winner_id = req
        .winner_id
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "client".to_string());
    let auth_hdr = headers
        .get(header::AUTHORIZATION)
        .and_then(|v| v.to_str().ok())
        .unwrap_or("");
    let tenant_hdr = headers
        .get("x-tenant-id")
        .or_else(|| headers.get("x-client-id"))
        .and_then(|v| v.to_str().ok())
        .unwrap_or("");
    let scope = make_tenant_scope(auth_hdr, tenant_hdr);
    let cancelled_inflight = state
        .pool
        .cancel_group(&scope, &norm_gid, &winner_id, None, true);
    let out = serde_json::json!({
        "group_id": echo_gid,
        "winner_id": winner_id,
        "cancelled_inflight": cancelled_inflight,
    });
    json_ok_response(&state, serde_json::to_vec(&out).unwrap_or_default(), &[])
}

fn lifecycle_state(pool: &PoolManager) -> (&'static str, &'static str, StatusCode, Vec<String>) {
    if pool.is_shutting_down() {
        return ("draining", "draining", StatusCode::SERVICE_UNAVAILABLE, Vec::new());
    }
    let ready = pool.is_pool_ready();
    if !ready {
        return ("starting", "starting", StatusCode::SERVICE_UNAVAILABLE, Vec::new());
    }
    let degraded = pool.degraded_reasons();
    if !pool.is_wave2_settled() {
        return ("ok", "warming", StatusCode::OK, degraded);
    }
    if !degraded.is_empty() {
        ("ok", "degraded", StatusCode::OK, degraded)
    } else {
        ("ok", "ready", StatusCode::OK, Vec::new())
    }
}

async fn handle_health(State(state): State<Arc<AppState>>) -> Response {
    let snap = state.pool.stats_snapshot();
    let (status_str, st_label, code, degraded) = lifecycle_state(&state.pool);
    let ready = state.pool.is_pool_ready();
    let w2 = state.pool.is_wave2_settled();
    let t1 = &snap["tier1_mathlib"];
    let sb = &snap["standby_mathlib"];
    let t2a = &snap["tier2a_init"];
    let t2b = &snap["tier2b_fallback"];
    let adm = &snap["admission"];
    let warm_headers = state.pool.warm_headers_list();

    let payload = serde_json::json!({
        "schema": "leanpool.health/1",
        "status": status_str,
        "state": st_label,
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
        "cache_enabled": true,
        "singleflight_enabled": true,
        "lake_lean_options": state.pins.lake_lean_options,
        "smt_enabled": snap["smt_enabled"],
        "pool_ready": ready,
        "wave2_settled": w2,
        "degraded_reasons": degraded,
        "uptime_s": state.pool.uptime_s(),
        "warm_headers": warm_headers,
        "tier1_closure_modules_count": state.pool.mathlib_closure_len(),
        "pins": state.pins.pins_obj,
        "capabilities": state.pool.launch_spec.caps,
        "capacity": {
            "workers": {
                "tier1": {
                    "ready": t1["free"],
                    "busy": t1["busy"],
                    "min": t1["min"],
                    "target": t1["max"],
                    "max": t1["max"],
                },
                "standby": {
                    "ready": sb["ready"],
                    "target": sb["target"],
                },
                "init": {
                    "ready": t2a["free"],
                    "busy": t2a["busy"],
                },
                "fallback": {
                    "ready": t2b["idle"],
                    "busy": t2b["busy"],
                    "max": t2b["max"],
                },
            },
            "queue_depth": adm["queued_snippets"],
            "warm_headers": warm_headers,
        }
    });
    let mut extra = Vec::new();
    if code == StatusCode::SERVICE_UNAVAILABLE {
        extra.push(("retry-after", "1".to_string()));
    }
    json_status_response(&state, code, serde_json::to_vec(&payload).unwrap_or_default(), &extra)
}

async fn handle_health_live(State(state): State<Arc<AppState>>) -> Response {
    json_ok_response(&state, b"{\"status\":\"ok\",\"live\":true}".to_vec(), &[])
}

async fn handle_health_ready(State(state): State<Arc<AppState>>) -> Response {
    let (status_str, st_label, code, degraded) = lifecycle_state(&state.pool);
    let payload = serde_json::json!({
        "status": status_str,
        "state": st_label,
        "degraded_reasons": degraded,
    });
    let mut extra = Vec::new();
    if code == StatusCode::SERVICE_UNAVAILABLE {
        extra.push(("retry-after", "1".to_string()));
    }
    json_status_response(&state, code, serde_json::to_vec(&payload).unwrap_or_default(), &extra)
}

async fn handle_info(State(state): State<Arc<AppState>>) -> Response {
    let payload = serde_json::json!({
        "schema": "leanpool.info/1",
        "server": "max-lean-server-rs",
        "pins": state.pins.pins_obj,
        "capabilities": state.pool.launch_spec.caps,
    });
    let etag = format!("\"{}\"", state.pins.fingerprint);
    json_ok_response(
        &state,
        serde_json::to_vec(&payload).unwrap_or_default(),
        &[("etag", etag)],
    )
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
        .map(|s| s.contains("text/plain"))
        .unwrap_or(false);
    let want_prom = fmt.as_deref() == Some("prometheus")
        || (accept_plain && fmt.as_deref() != Some("json"));

    let pool_snap = state.pool.stats_snapshot();
    let cache_snap = state.cache.stats();

    if want_prom {
        let ready_i = if state.pool.is_pool_ready() { 1 } else { 0 };
        let t1 = &pool_snap["tier1_mathlib"];
        let sb = &pool_snap["standby_mathlib"];
        let t2a = &pool_snap["tier2a_init"];
        let t2b = &pool_snap["tier2b_fallback"];
        let adm = &pool_snap["admission"];
        let mem = &pool_snap["memory"];
        let lat = &pool_snap["latency_ms"];
        let c = &pool_snap["counters"];
        let hist = &pool_snap["latency_histogram"];
        let mut txt = String::with_capacity(3072);
        txt.push_str("# HELP kimina_build_info Static Lean/Mathlib/verifier pin metadata\n");
        txt.push_str("# TYPE kimina_build_info gauge\n");
        txt.push_str(&format!(
            "kimina_build_info{{lean_version=\"{}\",lean_toolchain=\"{}\",mathlib_rev=\"{}\",verifier_version=\"{}\",fingerprint=\"{}\",protocol=\"{}\",profile=\"{}\",server=\"rust\"}} 1\n",
            state.pins.lean_version,
            state.pins.lean_toolchain,
            state.pins.mathlib_rev,
            state.pins.verifier_version,
            state.pins.fingerprint,
            state.pins.protocol,
            state.pins.profile,
        ));
        txt.push_str(&format!("kimina_uptime_seconds {}\n", state.pool.uptime_s()));
        txt.push_str(&format!("kimina_pool_ready {ready_i}\n"));
        txt.push_str(&format!(
            "kimina_tier1_closure_modules_count {}\n",
            state.pool.mathlib_closure_len()
        ));
        for k in ["min", "max", "free", "busy", "waiters"] {
            txt.push_str(&format!(
                "kimina_tier1_mathlib_{k} {}\n",
                t1[k].as_u64().unwrap_or(0)
            ));
        }
        txt.push_str(&format!(
            "kimina_standby_ready {}\nkimina_standby_burst_busy {}\nkimina_tier2a_init_free {}\nkimina_tier2a_init_busy {}\nkimina_tier2b_fallback_idle {}\nkimina_tier2b_fallback_busy {}\nkimina_admission_queued_snippets {}\nkimina_admission_queued_bytes {}\nkimina_tracked_anon_rss_mb {}\n",
            sb["ready"].as_u64().unwrap_or(0),
            sb["burst_busy"].as_u64().unwrap_or(0),
            t2a["free"].as_u64().unwrap_or(0),
            t2a["busy"].as_u64().unwrap_or(0),
            t2b["idle"].as_u64().unwrap_or(0),
            t2b["busy"].as_u64().unwrap_or(0),
            adm["queued_snippets"].as_u64().unwrap_or(0),
            adm["queued_bytes"].as_u64().unwrap_or(0),
            mem["tracked_anon_rss_mb"].as_f64().unwrap_or(0.0),
        ));
        if let Some(cmap) = c.as_object() {
            for (k, v) in cmap {
                if let Some(u) = v.as_u64() {
                    txt.push_str(&format!("kimina_pool_{k} {u}\n"));
                }
            }
        }
        txt.push_str("# HELP kimina_snippet_duration_seconds Lean worker roundtrip duration histogram\n");
        txt.push_str("# TYPE kimina_snippet_duration_seconds histogram\n");
        if let Some(buckets) = hist["buckets"].as_array() {
            for b in buckets {
                let le = b.get(0).and_then(|v| v.as_str()).unwrap_or("+Inf");
                let cnt = b.get(1).and_then(|v| v.as_u64()).unwrap_or(0);
                txt.push_str(&format!(
                    "kimina_snippet_duration_seconds_bucket{{le=\"{le}\"}} {cnt}\n"
                ));
            }
        }
        txt.push_str(&format!(
            "kimina_snippet_duration_seconds_sum {}\n",
            hist["sum_seconds"].as_f64().unwrap_or(0.0)
        ));
        txt.push_str(&format!(
            "kimina_snippet_duration_seconds_count {}\n",
            hist["count"].as_u64().unwrap_or(0)
        ));
        for p in ["p50", "p95", "p99"] {
            txt.push_str(&format!(
                "kimina_snippet_latency_{p}_ms {}\n",
                lat[format!("{p}_ms")].as_f64().unwrap_or(0.0)
            ));
        }
        txt.push_str(&format!(
            "kimina_cache_entries {}\nkimina_cache_bytes {}\nkimina_cache_hits {}\nkimina_cache_misses {}\nkimina_cache_singleflight_coalesced {}\nkimina_cache_bypassed {}\nkimina_cache_stores {}\nkimina_cache_evictions {}\n",
            cache_snap.entries,
            cache_snap.bytes,
            cache_snap.hits,
            cache_snap.misses,
            cache_snap.singleflight_coalesced,
            cache_snap.bypassed,
            cache_snap.stores,
            cache_snap.evictions,
        ));

        return Response::builder()
            .status(StatusCode::OK)
            .header(
                header::CONTENT_TYPE,
                "text/plain; version=0.0.4; charset=utf-8",
            )
            .body(Body::from(txt))
            .unwrap_or_else(|_| Response::new(Body::from("")));
    }

    let payload = serde_json::json!({
        "status": if state.pool.is_pool_ready() { "ok" } else { "starting" },
        "version": state.pins.server_version,
        "profile": state.pins.profile,
        "protocol": state.pins.protocol,
        "smt_enabled": pool_snap["smt_enabled"],
        "pool_ready": state.pool.is_pool_ready(),
        "uptime_s": state.pool.uptime_s(),
        "cache_enabled": true,
        "singleflight_enabled": true,
        "tier1_closure_modules_count": state.pool.mathlib_closure_len(),
        "pool": pool_snap,
        "cache": cache_snap,
        "pins": state.pins.pins_obj,
        "capabilities": state.pool.launch_spec.caps,
    });
    json_ok_response(&state, serde_json::to_vec(&payload).unwrap_or_default(), &[])
}

async fn handle_debug_workers(
    State(state): State<Arc<AppState>>,
    headers: HeaderMap,
) -> Response {
    if let Err(resp) = verify_api_key(&state, &headers) {
        return resp;
    }
    let workers = state.pool.active_workers_debug();
    let payload = serde_json::json!({ "workers": workers });
    json_ok_response(&state, serde_json::to_vec(&payload).unwrap_or_default(), &[])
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
    let errors_only = q
        .get("errors_only")
        .map(|s| matches!(s.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"))
        .unwrap_or(false);
    let requests = state.traces.recent(limit, slow_ms, errors_only);
    let payload = serde_json::json!({ "requests": requests });
    json_ok_response(&state, serde_json::to_vec(&payload).unwrap_or_default(), &[])
}

async fn handle_openapi(State(state): State<Arc<AppState>>) -> Response {
    let check_schema = serde_json::json!({
        "type": "object",
        "properties": {
            "snippets": { "type": "array" },
            "timeout": { "type": "number" },
            "debug": { "type": "boolean" },
            "reuse": { "type": "boolean" },
            "infotree": { "type": "string" },
            "bypass_cache": { "type": "boolean" },
            "options": { "type": "object" },
            "import_policy": { "type": "string" },
            "group_id": { "type": "string" },
            "group_join": { "type": "boolean" },
            "stop_on_first_pass": { "type": "boolean" },
        }
    });
    let verify_schema = serde_json::json!({
        "type": "object",
        "properties": {
            "codes": { "type": "array" },
            "timeout": { "type": "number" },
            "disable_cache": { "type": "boolean" },
            "infotree_type": { "type": "string" },
            "bypass_cache": { "type": "boolean" },
            "options": { "type": "object" },
            "import_policy": { "type": "string" },
            "group_id": { "type": "string" },
            "group_join": { "type": "boolean" },
            "stop_on_first_pass": { "type": "boolean" },
        }
    });
    let spec = serde_json::json!({
        "openapi": "3.1.0",
        "info": {
            "title": "max-lean-server-rs",
            "version": env!("CARGO_PKG_VERSION"),
        },
        "paths": {
            "/api/check": {
                "post": {
                    "summary": "Verify batch of Lean 4 snippets",
                    "requestBody": {
                        "content": { "application/json": { "schema": check_schema } }
                    }
                }
            },
            "/verify": {
                "post": {
                    "summary": "Kimina-compatible batch verification",
                    "requestBody": {
                        "content": { "application/json": { "schema": verify_schema } }
                    }
                }
            },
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
    json_ok_response(&state, serde_json::to_vec(&spec).unwrap_or_default(), &[])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_anti_cheat_group_winner_filter() {
        let clean = PayloadSummary {
            has_error: false,
            sorry_count: 0,
            has_env: true,
        };
        assert!(is_clean_verified_pass(
            "theorem ok : 1 + 1 = 2 := rfl\n",
            clean,
            None,
            false
        ));
        assert!(!is_clean_verified_pass(
            "axiom cheat : False\ntheorem t : False := cheat\n",
            clean,
            None,
            false
        ));
        assert!(!is_clean_verified_pass(
            "theorem ok : 1 = 1 := rfl\n",
            clean,
            None,
            true
        ));
        assert!(is_clean_verified_pass(
            "-- axiom in comment\ntheorem ok : 1 = 1 := rfl\n",
            clean,
            None,
            false
        ));
        assert!(!is_clean_verified_pass(
            "unsafe def bad : Nat := 1\n",
            clean,
            None,
            false
        ));
        assert!(!is_clean_verified_pass(
            "#guard_msgs (drop error) in\ntheorem bad : False := by trivial\n",
            clean,
            None,
            false
        ));
        assert!(!is_clean_verified_pass(
            "theorem bad : False := let h := sorry\n  (h : False)\n",
            clean,
            None,
            false
        ));
        assert!(!is_clean_verified_pass(
            "def a := s!\"{\"/-\"}\"\naxiom cheat : False\ndef b := s!\"{\"-/\"}\"\ntheorem t : False := cheat\n",
            clean,
            None,
            false
        ));
        assert!(!is_clean_verified_pass(
            "theorem bad (a b : Nat) : a = b := by apply?\n",
            clean,
            None,
            false
        ));
    }
}
