mod cache;
mod env_probe;
mod lexer;
mod pool;
mod repl;
mod routes;

use std::sync::Arc;
use std::time::{Duration, Instant};
use tracing::{info, warn};

use crate::cache::{RequestTraceRing, VerificationCacheSingleflight};
use crate::env_probe::{
    discover_cpu_topology, resolve_static_health_pins, set_current_process_affinity,
    ReplLaunchSpec, Settings,
};
use crate::pool::PoolManager;
use crate::routes::{build_router, AppState};

fn raise_nofile_limit(target: u64) {
    #[cfg(unix)]
    unsafe {
        let mut rlim = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
        if libc::getrlimit(libc::RLIMIT_NOFILE, &mut rlim) == 0 {
            let want = target.min(rlim.rlim_max as u64).max(rlim.rlim_cur as u64);
            let next = libc::rlimit { rlim_cur: want as libc::rlim_t, rlim_max: rlim.rlim_max };
            let _ = libc::setrlimit(libc::RLIMIT_NOFILE, &next);
        }
    }
}

fn disable_core_dumps() {
    #[cfg(target_os = "linux")]
    unsafe {
        let _ = libc::prctl(libc::PR_SET_DUMPABLE, 0);
    }
}

fn main() {
    let settings = Settings::load();
    tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env()
                .unwrap_or_else(|_| tracing_subscriber::EnvFilter::new(settings.log_level.clone())),
        )
        .init();

    disable_core_dumps();
    raise_nofile_limit(65_536);

    let topology = discover_cpu_topology(
        &settings.cpu_list,
        &settings.orchestrator_cpus,
        !settings.is_repro_profile(),
    );
    if !topology.orchestrator_cpus.is_empty() {
        let pinned = set_current_process_affinity(&topology.orchestrator_cpus);
        info!(
            cpus = ?topology.orchestrator_cpus,
            pinned,
            worker_phys = topology.physical_cpus.len(),
            worker_smt = topology.smt_cpus.len(),
            "Configured orchestrator CPU affinity"
        );
    }

    let worker_threads = topology.orchestrator_cpus.len().clamp(2, 4);
    let rt = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(worker_threads)
        .thread_name("max-lean-rs")
        .enable_all()
        .build()
        .expect("Failed to initialize Tokio runtime");

    rt.block_on(async_main(settings, topology));
}

async fn async_main(settings: Settings, topology: env_probe::CpuTopology) {
    let default_options = match settings.resolve_default_options() {
        Ok(opts) => opts,
        Err(e) => {
            warn!(error = %e, "Invalid LEAN_SERVER_DEFAULT_OPTIONS; refusing to start");
            std::process::exit(1);
        }
    };
    let launch_spec = match ReplLaunchSpec::build(&settings, &topology) {
        Ok(spec) => Arc::new(spec),
        Err(e) => {
            warn!(error = %e, "Failed to build REPL launch specification; refusing to start");
            std::process::exit(1);
        }
    };
    if !settings.allow_legacy_repl
        && !(launch_spec.caps.ndjson && launch_spec.caps.rid_echo && launch_spec.caps.ephemeral)
    {
        warn!(
            repl = %launch_spec.repl_path.display(),
            ndjson = launch_spec.caps.ndjson,
            rid_echo = launch_spec.caps.rid_echo,
            ephemeral = launch_spec.caps.ephemeral,
            "Refusing to start without verified REPL ndjson + rid_echo + ephemeral capabilities (set LEAN_SERVER_ALLOW_LEGACY_REPL=1 to override)"
        );
        std::process::exit(1);
    }
    let (pins, cache_workspace_fp) =
        resolve_static_health_pins(&settings, &launch_spec, &default_options);

    info!(
        fingerprint = %pins.fingerprint,
        lean_version = %pins.lean_version,
        profile = %pins.profile,
        ndjson = launch_spec.caps.ndjson,
        ephemeral = launch_spec.caps.ephemeral,
        declarations = launch_spec.caps.declarations,
        result_fd = launch_spec.use_result_fd,
        sandbox_active = launch_spec.sandbox_active,
        native_tactics = launch_spec.caps.native_tactics,
        hugetext = launch_spec.caps.hugetext_active,
        prefix_cache = launch_spec.use_prefix_cache,
        "Booting max-lean-server-rs"
    );

    let listener = match tokio::net::TcpListener::bind((settings.host.as_str(), settings.port)).await {
        Ok(l) => l,
        Err(e) => {
            warn!("Failed to bind {}:{}: {e}", settings.host, settings.port);
            std::process::exit(1);
        }
    };
    let bound_addr = listener
        .local_addr()
        .map(|a| a.to_string())
        .unwrap_or_else(|_| format!("{}:{}", settings.host, settings.port));

    let drain_timeout_s = settings.drain_timeout_s;
    let cache = Arc::new(VerificationCacheSingleflight::new(
        settings.cache_max_entries,
        settings.cache_max_bytes,
        settings.cache_enabled,
        settings.singleflight_enabled,
    ));
    let traces = Arc::new(RequestTraceRing::new(
        16_384,
        &settings.telemetry_jsonl_path,
        settings.telemetry_max_bytes,
    ));
    let api_key = settings.api_key.clone();
    let pool = PoolManager::new(settings, launch_spec, topology, default_options);

    let pool_boot = Arc::clone(&pool);
    tokio::spawn(async move {
        pool_boot.start_prewarm().await;
    });

    let app_state = Arc::new(AppState {
        pool: Arc::clone(&pool),
        cache,
        traces: Arc::clone(&traces),
        pins,
        cache_workspace_fp,
        api_key,
    });

    info!("Listening on http://{bound_addr}");
    let (drain_started_tx, drain_started_rx) = tokio::sync::oneshot::channel::<Instant>();
    let pool_shutdown = Arc::clone(&pool);
    let server = axum::serve(listener, build_router(app_state)).with_graceful_shutdown(async move {
        shutdown_signal().await;
        info!(
            drain_timeout_s,
            "Shutdown signal received; entering Draining state for in-flight batches"
        );
        let started = Instant::now();
        pool_shutdown.begin_drain(Duration::from_secs_f64(drain_timeout_s));
        let _ = drain_started_tx.send(started);
    });

    let server = std::future::IntoFuture::into_future(server);
    tokio::pin!(server);
    tokio::select! {
        res = &mut server => {
            if let Err(e) = res {
                warn!("HTTP server error: {e}");
            }
        }
        started = drain_started_rx => {
            let drain_dur = Duration::from_secs_f64(drain_timeout_s);
            let rem = started
                .map(|s| drain_dur.saturating_sub(s.elapsed()))
                .unwrap_or(drain_dur);
            match tokio::time::timeout(rem, &mut server).await {
                Ok(Ok(())) => info!("In-flight HTTP batches drained cleanly"),
                Ok(Err(e)) => warn!("HTTP server error during graceful drain: {e}"),
                Err(_) => warn!(drain_timeout_s, "Graceful drain timeout reached; proceeding to worker cleanup"),
            }
        }
    }

    info!("Stopping REPL pool and awaiting tracked cleanup tasks");
    pool.cleanup().await;
    traces.flush_and_shutdown();
}

async fn shutdown_signal() {
    let ctrl_c = async {
        if let Err(e) = tokio::signal::ctrl_c().await {
            warn!(error = %e, "Failed to install SIGINT handler");
            std::future::pending::<()>().await;
        }
    };
    #[cfg(unix)]
    let terminate = async {
        match tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()) {
            Ok(mut sig) => {
                if sig.recv().await.is_none() {
                    std::future::pending::<()>().await;
                }
            }
            Err(e) => {
                warn!(error = %e, "Failed to install SIGTERM handler");
                std::future::pending::<()>().await;
            }
        }
    };
    #[cfg(not(unix))]
    let terminate = std::future::pending::<()>();
    tokio::select! {
        _ = ctrl_c => {},
        _ = terminate => {},
    }
}
