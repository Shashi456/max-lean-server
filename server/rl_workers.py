"""Warm two-tier RL checker workers (`leancheck_register`, `leancheck_tier1`, `leancheck_tier2`)."""

from __future__ import annotations

import asyncio
from collections import OrderedDict, deque
from dataclasses import dataclass, field
from enum import Enum
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import signal
import sys
import threading
import time
from typing import Any, Callable

try:
    import psutil
except ImportError:  # pragma: no cover
    psutil = None  # type: ignore[assignment]

from .header_parser import parse_lean_snippet, strip_lean_comments_and_strings
from .lean_env import (
    ALLOWED_BASE_ENV_KEYS,
    DEFAULT_MIMALLOC_ENV,
    CpuPlan,
    build_bwrap_prefix,
    build_cpu_plan,
    capture_initial_allowed_cpus,
    safe_close_fds,
    verify_hugetext_binary,
)
from .manager import splitmix64
from .rl_models import (
    DEFAULT_ALLOWED_AXIOMS,
    RLCandidateIn,
    RLCheckItemResult,
    RLCheckRequest,
    RLLimitKind,
    RLOutcome,
    RLRegisterRequest,
)
from .rl_registry import (
    ProblemState,
    RegisteredProblem,
    TargetRegistry,
    build_rl_receipt,
    canonicalize_allowed_axioms,
    canonicalize_lean_name,
    compute_spec_digest,
    normalize_effective_options,
)
from .settings import ENV_OFF_TOKENS, dumps_bytes, get_env, loads_bytes, logger

MAX_EXPORT_BYTES = 16 * 1024 * 1024
MAX_FRAME_BYTES = MAX_EXPORT_BYTES + 1024 * 1024
_MAX_OLEAN_CACHE_ENTRIES = 65536
_NEVER_ALLOWED_AXIOMS = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"})

_HEAVY_RE = re.compile(
    r"\bmaxHeartbeats\b|\bwhile\b|\bIO\.sleep\b|\bpartial\s+def\b|"
    r"\brepeat\s*\(|\bByteArray\b|\bArray\.(?:mkArray|replicate)\b|\bList\.replicate\b|"
    r"#eval\b|\brun_elab\b|\brun_cmd\b|\brun_meta\b|\bIO\.Process\b"
)
_UNSAFE_SOFT_CANCEL_RE = re.compile(
    r"#eval\b|\b(?:run_elab|run_cmd|run_tac|run_meta|by_elab|initialize|builtin_initialize|"
    r"IO|BaseIO|EIO|System|modifyEnv|setEnv|addDecl)\b"
)
_COSTLY_TACTIC_RE = re.compile(
    r"\b(?:omega|linarith|nlinarith|ring|ring_nf|aesop|decide|norm_num|simp|field_simp|positivity|polyrith|grind)\b"
)
_SAFE_OPT_EXACT = frozenset({"autoImplicit", "relaxedAutoImplicit", "maxHeartbeats", "maxRecDepth"})
_SAFE_OPT_PREFIXES = ("linter.", "pp.", "synthInstance.", "tactic.")
_BOOL_CAND_OPT_EXACT = frozenset({"autoImplicit", "relaxedAutoImplicit"})
_NAT_CAND_OPT_EXACT = frozenset({
    "maxHeartbeats",
    "maxRecDepth",
    "synthInstance.maxHeartbeats",
    "synthInstance.maxSize",
    "pp.maxSteps",
    "pp.maxDepth",
    "pp.deepTerms.threshold",
    "pp.Raw.maxDepth",
})
_OPT_SEG_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
_EXPECTED_TIER2_POLICY_PREFIXES = (
    "disallowed_axiom:",
    "locked_",
    "open_hole_",
    "target_type_mismatch:",
    "target_kind_mismatch:",
    "target_lparams_mismatch:",
    "target_not_theorem:",
    "missing_target:",
    "opaque_decl_disallowed:",
    "forbidden_decl_kind:",
    "unsafe_decl:",
    "forbidden_compiler_attr:",
    "forbidden_primitive_before_replay:",
)


class RLServiceState(str, Enum):
    DISABLED = "disabled"
    UNSTARTED = "unstarted"
    BOOTING_TCB = "booting_tcb"
    BOOTING_POOLS = "booting_pools"
    READY = "ready"
    DRAINING = "draining"
    STOPPED = "stopped"


class RLWorkerError(Exception):
    pass


class RLProtocolError(RLWorkerError):
    pass


class RLMemoryLimitError(RLWorkerError):
    pass


class RLQueueTimeoutError(RLWorkerError):
    pass


class RLBackpressureError(RLWorkerError):
    def __init__(self, message: str, *, retry_after_s: int = 1) -> None:
        super().__init__(message)
        self.retry_after_s = max(1, int(retry_after_s))


class RLServiceDrainingError(RuntimeError):
    pass


class RLTargetRejectedError(ValueError):
    pass


class RLConflictError(Exception):
    pass


class _StaleSpecError(Exception):
    pass


OleanCacheKey = tuple[int, int, int, int]


def _is_heavy_stripped(stripped_code: str, raw_len: int, options: dict[str, Any] | None = None) -> bool:
    return (
        raw_len > 8192
        or _HEAVY_RE.search(stripped_code) is not None
        or bool(options and options.get("maxHeartbeats") == 0)
    )


def _has_unsafe_soft_cancel_tokens(stripped_code: str) -> bool:
    return _UNSAFE_SOFT_CANCEL_RE.search(stripped_code) is not None


def _hrw_score(scope_key: str, worker_id: int) -> int:
    anchor = int.from_bytes(hashlib.blake2b(scope_key.encode("utf-8"), digest_size=8).digest(), "little")
    return splitmix64(anchor ^ ((worker_id + 1) * 0x9E3779B97F4A7C15))


def _bounded_lpt_band_key(cand: RLCandidateIn, idx: int) -> tuple[int, int, int]:
    """4-band Bounded-LPT batch order keeping light work ahead of heavy candidates."""
    if cand.raw_export is not None:
        return (0, -(len(cand.raw_export) if isinstance(cand.raw_export, str) else 4096), idx)
    code, opts = cand.code or "", cand.options
    stripped = strip_lean_comments_and_strings(code)
    cost = len(stripped) + 40 * code.count("\n") + len(_COSTLY_TACTIC_RE.findall(stripped)) * 800
    if opts and isinstance(hb := opts.get("maxHeartbeats"), int) and not isinstance(hb, bool) and hb > 400000:
        cost += 4000
    heavy = _is_heavy_stripped(stripped, len(code), opts)
    return (3 if heavy else (1 if cost >= 2400 else 2), -cost, idx)


def _estimate_batch_bytes(req: RLCheckRequest) -> int:
    total = 256
    for c in req.candidates:
        if c.code is not None:
            total += len(c.code.encode("utf-8"))
        elif isinstance(c.raw_export, str):
            total += len(c.raw_export.encode("utf-8"))
        elif isinstance(c.raw_export, dict):
            total += len(dumps_bytes(c.raw_export))
        total += 128
    return total


def _json_depth_exceeds(obj: Any, max_depth: int = 2048) -> bool:
    stack: list[tuple[Any, int]] = [(obj, 1)]
    while stack:
        cur, depth = stack.pop()
        if depth > max_depth:
            return True
        children = cur.values() if isinstance(cur, dict) else (cur if isinstance(cur, list) else ())
        stack.extend((v, depth + 1) for v in children if isinstance(v, (dict, list)))
    return False


def _sanitize_candidate_options(
    prob_opts: dict[str, Any], cand_opts: dict[str, Any] | None, max_heartbeats: int
) -> tuple[dict[str, Any], str | None]:
    merged = dict(prob_opts)
    for k, v in (cand_opts or {}).items():
        if not isinstance(k, str) or not k or k.startswith(".") or k.endswith(".") or any(not _OPT_SEG_RE.match(p) for p in k.split(".")):
            return {}, f"invalid_option_key:{k}"
        if k not in _SAFE_OPT_EXACT and not k.startswith(_SAFE_OPT_PREFIXES):
            return {}, f"forbidden_option:{k}"
        if k == "maxHeartbeats":
            if isinstance(v, bool) or not isinstance(v, int) or v < 0:
                return {}, f"invalid_option_value:{k}"
            merged[k] = max_heartbeats if v == 0 else min(v, max_heartbeats)
        elif k == "maxRecDepth":
            if isinstance(v, bool) or not isinstance(v, int) or v < 1:
                return {}, f"invalid_option_value:{k}"
            merged[k] = max(64, min(v, 4096))
        elif k in _BOOL_CAND_OPT_EXACT or k.startswith("linter."):
            if not isinstance(v, bool):
                return {}, f"invalid_option_type:{k}:expected_bool"
            merged[k] = v
        elif k in _NAT_CAND_OPT_EXACT:
            if isinstance(v, bool) or not isinstance(v, int) or v < 0:
                return {}, f"invalid_option_type:{k}:expected_nat"
            merged[k] = v
        elif isinstance(v, (bool, str)) or (isinstance(v, int) and not isinstance(v, bool) and v >= 0):
            merged[k] = v
        else:
            return {}, f"invalid_option_value:{k}"
    return merged, None


def _infer_limit_kind(reasons: list[str], default: RLLimitKind = "heartbeats") -> RLLimitKind:
    joined = " ".join(reasons).lower()
    if any(tok in joined for tok in ("memory", "rss", "oom", "excessive_memory")):
        return "memory"
    if any(tok in joined for tok in ("rec_depth", "maxrecdepth", "deep_recursion", "recursion depth")):
        return "rec_depth"
    if any(tok in joined for tok in ("tier1_timeout", "tier2_timeout", "wall_clock")):
        return "wall_clock"
    if any(tok in joined for tok in ("heartbeat", "deterministic_timeout", "deterministic timeout", "budget_exceeded")):
        return "heartbeats"
    return default


def _is_expected_tier2_policy_reject(status: str, reasons: list[str]) -> bool:
    if status != "rejected" or not reasons:
        return False
    return all(any(r.startswith(pref) for pref in _EXPECTED_TIER2_POLICY_PREFIXES) for r in reasons)


def _proc_descendant_pids(root_pid: int) -> list[int]:
    pids, seen, stack = [root_pid], {root_pid}, [root_pid]
    while stack:
        if not (task_dir := Path(f"/proc/{stack.pop()}/task")).is_dir():
            continue
        try:
            for tid_entry in task_dir.iterdir():
                try:
                    raw = (tid_entry / "children").read_text(encoding="ascii")
                except OSError:
                    continue
                for tok in raw.split():
                    if tok.isdigit() and (cpid := int(tok)) not in seen:
                        seen.add(cpid)
                        pids.append(cpid)
                        stack.append(cpid)
        except OSError:
            continue
    return pids


def _read_proc_status_anon_kb(pid: int) -> int | None:
    try:
        raw = Path(f"/proc/{pid}/status").read_bytes()
    except OSError:
        return None
    for line in raw.splitlines():
        if line.startswith(b"RssAnon:"):
            parts = line.split()
            if len(parts) >= 2 and parts[1].isdigit():
                return int(parts[1])
    return None


def _read_rss_kb(pid: int) -> int:
    """Measure private anonymous RSS (`RssAnon:` / `res - shr`) across `pid` and descendants."""
    if Path(f"/proc/{pid}").is_dir():
        page_sz = os.sysconf("SC_PAGE_SIZE")
        total_kb = 0
        for p in _proc_descendant_pids(pid):
            anon_kb = _read_proc_status_anon_kb(p)
            if anon_kb is not None:
                total_kb += anon_kb
                continue
            try:
                parts = Path(f"/proc/{p}/statm").read_bytes().split()
                pages = max(0, int(parts[1]) - int(parts[2])) if len(parts) > 2 else (int(parts[1]) if len(parts) > 1 else 0)
                total_kb += (pages * page_sz) // 1024
            except (OSError, ValueError):
                continue
        return total_kb
    if psutil is not None:
        try:
            proc = psutil.Process(pid)
            total = proc.memory_info().rss
            for child in proc.children(recursive=True):
                try:
                    total += child.memory_info().rss
                except Exception:
                    pass
            return total // 1024
        except Exception:
            pass
    return 0


def _is_dir(p: str | Path) -> bool:
    try:
        return bool(p) and os.path.isdir(p)
    except OSError:
        return False


def _prepend_path(env: dict[str, str], bin_dir: str) -> None:
    old = env.get("PATH", "")
    if bin_dir not in old.split(":"):
        env["PATH"] = f"{bin_dir}:{old}" if old else bin_dir


def _build_stock_env(launch_spec: Any | None, lean_version: str) -> dict[str, str]:
    """Build stripped environment for stock TCB roles (`leancheck_tier2`, `leancheck_register`)."""
    src = launch_spec.env if (launch_spec is not None and isinstance(getattr(launch_spec, "env", None), dict)) else os.environ
    env = {k: str(v) for k, v in src.items() if v is not None and (k in ALLOWED_BASE_ENV_KEYS or k.startswith("MIMALLOC_"))}
    for k in ("LD_PRELOAD", "LD_LIBRARY_PATH", "DYLD_INSERT_LIBRARIES", "LEAN_SERVER_API_KEY", "LEAN_RL_ADMIN_KEY"):
        env.pop(k, None)
    tc = lean_version.split(":")[-1].strip() or "v4.34.0-rc1"
    cands = (
        (get_env("LEAN_RL_STOCK_SYSROOT", "") or "").strip(),
        str(Path.home() / ".elan" / "toolchains" / f"leanprover--lean4---{tc}"),
        str(src.get("LEAN_SYSROOT", "")).strip() if isinstance(src, dict) else "",
        (get_env("LEAN_SYSROOT", "") or "").strip(),
    )
    if stock_sys := next((c for c in cands if _is_dir(c)), ""):
        env["LEAN_SYSROOT"] = stock_sys
        _prepend_path(env, str(Path(stock_sys) / "bin"))
    for mk, mv in DEFAULT_MIMALLOC_ENV.items():
        env.setdefault(mk, get_env(mk, mv) or mv)
    env["LEAN_NUM_THREADS"] = "1"
    return env


def _build_tier1_env(launch_spec: Any | None, lean_version: str) -> dict[str, str]:
    """Build isolated environment for sandboxed `leancheck_tier1`."""
    env = _build_stock_env(launch_spec, lean_version)
    if _is_dir(t1_sys := (get_env("LEAN_RL_TIER1_SYSROOT", "") or "").strip()):
        env["LEAN_SYSROOT"] = t1_sys
        _prepend_path(env, str(Path(t1_sys) / "bin"))
        if _is_dir(lib_lean := str(Path(t1_sys) / "lib" / "lean")):
            env["LD_LIBRARY_PATH"] = lib_lean
    if (t1_preload := (get_env("LEAN_RL_TIER1_LD_PRELOAD", "") or "").strip()) and os.path.isfile(t1_preload):
        env["LD_PRELOAD"] = t1_preload
    for key in (
        "LEAN_RL_PRECOMPILED_SO",
        "LEAN_SERVER_PRECOMPILED_SO",
        "LEAN_RL_PROFILE",
        "LEAN_RL_PREFIX_CACHE_DOCS",
        "LEAN_RL_PREFIX_CACHE_RSS_MB",
    ):
        if v := (get_env(key, "") or "").strip():
            env[key] = v
    return env


def _sha256_file(path: Path | None) -> str:
    if path is None:
        return ""
    h = hashlib.sha256()
    try:
        with open(path, "rb") as fh:
            while chunk := fh.read(1024 * 1024):
                h.update(chunk)
        return h.hexdigest()
    except OSError:
        return ""


def _blake2b_16_file(path: Path) -> str:
    h = hashlib.blake2b(digest_size=16)
    try:
        with open(path, "rb") as fh:
            while chunk := fh.read(1024 * 1024):
                h.update(chunk)
        return h.hexdigest()
    except OSError:
        return ""


def _hash_single_file_cached(
    path: Path, cache: dict[OleanCacheKey, str], lock: threading.Lock | None = None
) -> str:
    try:
        real_p = os.path.realpath(path)
        st = os.stat(real_p)
    except OSError:
        return ""
    key: OleanCacheKey = (int(st.st_dev), int(st.st_ino), int(st.st_size), int(st.st_ctime_ns))
    if lock is not None:
        with lock:
            cached = cache.get(key)
    else:
        cached = cache.get(key)
    if cached is not None:
        return cached
    dig = _blake2b_16_file(Path(real_p))
    if not dig:
        return ""
    if lock is not None:
        with lock:
            if len(cache) >= _MAX_OLEAN_CACHE_ENTRIES:
                cache.clear()
            cache[key] = dig
    else:
        if len(cache) >= _MAX_OLEAN_CACHE_ENTRIES:
            cache.clear()
        cache[key] = dig
    return dig


def _hash_olean_bundle(
    path_str: str, cache: dict[OleanCacheKey, str], lock: threading.Lock | None = None
) -> str:
    if not path_str:
        return ""
    base = Path(path_str)
    parts: list[str] = []
    for suf in ("", ".private", ".server"):
        p = Path(f"{base}{suf}") if suf else base
        if p.is_file():
            h = _hash_single_file_cached(p, cache, lock)
            if not h:
                return ""
            parts.append(f"{suf}:{h}")
    return "|".join(parts)


def _resolve_base_import_oleans(base_imports: tuple[str, ...], env: dict[str, str], project_dir: Path) -> list[tuple[str, str]]:
    roots: list[Path] = []
    for raw in env.get("LEAN_PATH", "").split(":"):
        if raw.strip():
            roots.append(Path(raw.strip()))
    roots.append(project_dir / ".lake" / "build" / "lib" / "lean")
    if sysroot := env.get("LEAN_SYSROOT", "").strip():
        roots.append(Path(sysroot) / "lib" / "lean")
    out: list[tuple[str, str]] = []
    for mod in base_imports:
        rel = Path(*mod.split(".")).with_suffix(".olean")
        found = ""
        for root in roots:
            cand = root / rel
            if cand.is_file():
                found = str(cand.resolve())
                break
        out.append((mod, found))
    return out


def _compute_rl_env_id(
    *,
    lean_version: str,
    lean_githash: str,
    tier2_sha256: str,
    register_sha256: str,
    base_imports: tuple[str, ...],
    olean_paths: list[tuple[str, str]],
    hash_cache: dict[OleanCacheKey, str],
    cache_lock: threading.Lock | None = None,
) -> tuple[str, str]:
    closure_h = hashlib.blake2b(digest_size=16)
    for mod_name, path_str in sorted(olean_paths):
        bundle = _hash_olean_bundle(path_str, hash_cache, cache_lock)
        entry = f"{mod_name}={bundle}\n".encode("utf-8")
        closure_h.update(len(entry).to_bytes(4, "little") + entry)
    olean_closure_digest = closure_h.hexdigest()
    manifest = {
        "schema": "lean_rl_env/1",
        "lean_version": lean_version,
        "lean_githash": lean_githash,
        "tier2_sha256": tier2_sha256,
        "register_sha256": register_sha256,
        "base_imports": list(base_imports),
        "olean_closure": olean_closure_digest,
    }
    raw = json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return "b2b128:" + hashlib.blake2b(raw, digest_size=16).hexdigest(), olean_closure_digest


def _discover_rl_bins(repo_root: Path) -> tuple[Path | None, Path | None, Path | None]:
    default_dir = repo_root / "lean_rl" / ".lake" / "build" / "bin"
    use_huge = (get_env("LEAN_RL_USE_HUGETEXT", "1") or "1").strip().lower() not in ENV_OFF_TOKENS
    huge_dir = Path(get_env("LEAN_RL_HUGETEXT_DIR", "/opt/leanhuge") or "/opt/leanhuge")

    def _resolve(env_key: str, name: str) -> Path | None:
        if raw := (get_env(env_key, "") or "").strip():
            return p if ((p := Path(raw)).is_file() and os.access(p, os.X_OK)) else None
        src_p = default_dir / name
        src_exists = src_p.is_file()
        if use_huge and huge_dir.is_dir():
            if src_exists and (b2b := _blake2b_16_file(src_p)):
                ca_hp = huge_dir / b2b[:16] / name
                if verify_hugetext_binary(ca_hp, src_path=src_p):
                    return ca_hp
            flat_hp = huge_dir / name
            if verify_hugetext_binary(flat_hp, src_path=src_p if src_exists else None):
                return flat_hp
        return src_p if (src_exists and os.access(src_p, os.X_OK)) else None

    return (
        _resolve("LEAN_RL_TIER1_BIN", "leancheck_tier1"),
        _resolve("LEAN_RL_TIER2_BIN", "leancheck_tier2"),
        _resolve("LEAN_RL_REGISTER_BIN", "leancheck_register"),
    )


def _resolve_bwrap_policy() -> tuple[bool, bool]:
    if (get_env("LEAN_RL_REQUIRE_BWRAP", "0") or "0").strip() == "1":
        return True, True
    raw = get_env("LEAN_RL_BWRAP")
    if raw is None:
        raw = get_env("LEAN_SERVER_USE_BWRAP")
    if raw is not None:
        val = raw.strip().lower()
        if val in ("1", "true", "yes", "on", "required"):
            return True, True
        if val in ("0", "false", "no", "off"):
            return False, False
    if sys.platform.startswith("linux"):
        if shutil.which("bwrap"):
            return True, True
        insecure_ok = (get_env("LEAN_RL_INSECURE_NO_SANDBOX", "0") or "0").strip().lower() in ("1", "true", "yes", "on")
        return (False, False) if insecure_ok else (True, True)
    return False, False


@dataclass(slots=True)
class _IdempotencyEntry:
    req_sha256: str
    payload: dict[str, Any]
    expires_at: float


@dataclass(slots=True)
class RLMetrics:
    checks_total: int = 0
    register_total: int = 0
    tier1_fast_rejects_total: int = 0
    tier2_checks_total: int = 0
    tier2_policy_rejects_total: int = 0
    tier1_tier2_soundness_disagreements_total: int = 0
    tier1_accepted_tier2_rejected_total: int = 0
    tier1_kills_total: int = 0
    tier2_kills_total: int = 0
    tier2_respawns_total: int = 0
    tier2_retries_total: int = 0
    protocol_violations_total: int = 0
    backpressure_rejects_total: int = 0
    quarantined_total: int = 0
    outcomes: dict[str, int] = field(
        default_factory=lambda: dict.fromkeys(
            ("accepted", "rejected", "invalid_export", "resource_limit", "cancelled", "infra_error", "stale_spec"),
            0,
        )
    )

    def record_outcome(self, status: RLOutcome) -> None:
        self.checks_total += 1
        self.outcomes[status] = self.outcomes.get(status, 0) + 1


class RLSubprocessWorker:
    def __init__(
        self,
        *,
        role: str,
        bin_path: Path,
        base_imports: tuple[str, ...],
        env: dict[str, str],
        cwd: str | None = None,
        use_leak_env: bool = False,
        use_result_fd: bool = False,
        use_cancel_fd: bool = False,
        use_bwrap: bool = False,
        bwrap_required: bool = False,
        project_dir: str | None = None,
        is_burst: bool = False,
        worker_id: int = 0,
        slot_id: int | None = None,
        load_dynlibs: tuple[str, ...] = (),
        prefix_cache_docs: int | None = None,
        cpu_affinity: tuple[int, ...] | None = None,
    ) -> None:
        self.role, self.bin_path, self.base_imports, self.env, self.cwd = role, bin_path, base_imports, env, cwd
        self.use_leak_env, self.use_result_fd, self.use_cancel_fd = use_leak_env, use_result_fd, use_cancel_fd
        self.use_bwrap, self.bwrap_required, self.project_dir = use_bwrap, bwrap_required, project_dir
        self.is_burst, self.worker_id, self.slot_id, self.load_dynlibs = is_burst, worker_id, slot_id, load_dynlibs
        self.prefix_cache_docs, self.cpu_affinity = prefix_cache_docs, cpu_affinity

        self.proc: asyncio.subprocess.Process | None = None
        self.pid: int | None = None
        self.observed_cpu_affinity: tuple[int, ...] = ()
        self._cancel_w: int | None = None
        self._stdin: asyncio.StreamWriter | None = None
        self._resp_reader: asyncio.StreamReader | None = None
        self._resp_transport: asyncio.BaseTransport | None = None
        self._drain_tasks: list[asyncio.Task[None]] = []
        self._stderr_tail: deque[bytes] = deque(maxlen=16)
        self.last_rid: str | None = None
        self.last_scope_key: str | None = None
        self.last_returncode: int | None = None
        self.peak_rss_kb: int = 0
        self.consecutive_soft_cancels: int = 0
        self.burst_reuses: int = 0
        self.force_retire: bool = False
        self._closed = self.protocol_violation = self._retired = self._slot_released = False
        self.lean_version: str = ""
        self.lean_githash: str = ""
        self.olean_paths: list[tuple[str, str]] = []
        self.synced_targets: dict[str, tuple[str, int]] = {}
        self.pending_unregisters: dict[str, int] = {}

    @property
    def is_alive(self) -> bool:
        return not self._closed and self.proc is not None and self.proc.returncode is None

    async def start(self, startup_timeout: float = 60.0, *, include_olean_paths: bool = False) -> None:
        loop = asyncio.get_running_loop()
        self._closed = self.protocol_violation = self.force_retire = False
        self.last_scope_key = None
        self.last_returncode = None
        self.peak_rss_kb = 0
        self.consecutive_soft_cancels = 0
        self.burst_reuses = 0
        self.observed_cpu_affinity = ()
        self.synced_targets.clear()
        self.pending_unregisters.clear()

        cmd = [
            str(self.bin_path),
            "--imports",
            ",".join(self.base_imports),
            *(["--leak-env"] if self.use_leak_env else []),
            *(x for lp in self.load_dynlibs for x in ("--load-dynlib", lp)),
            *(["--prefix-cache-docs", str(self.prefix_cache_docs)] if self.prefix_cache_docs is not None else []),
        ]
        res_r = res_w = cancel_r = cancel_w = None
        pass_fds: list[int] = []
        try:
            if self.use_cancel_fd:
                cancel_r, cancel_w = os.pipe()
                os.set_blocking(cancel_w, False)
                os.set_inheritable(cancel_r, True)
                os.set_inheritable(cancel_w, False)
                cmd.extend(["--cancel-fd", str(cancel_r)])
                pass_fds.append(cancel_r)
            if self.use_result_fd:
                res_r, res_w = os.pipe()
                os.set_inheritable(res_r, False)
                os.set_inheritable(res_w, True)
                if cancel_r is not None and res_w == cancel_r:
                    raise RLWorkerError("cancel_fd collided with result_fd")
                cmd.extend(["--result-fd", str(res_w)])
                pass_fds.append(res_w)
            if self.use_bwrap:
                bwrap_prefix: list[str] | None = None
                if shutil.which("bwrap") and self.project_dir:
                    extra_ro = (
                        *([stock_sys] if (stock_sys := (get_env("LEAN_RL_STOCK_SYSROOT", "") or "").strip()) else ()),
                        *(os.path.dirname(os.path.realpath(lp)) for lp in self.load_dynlibs),
                    )
                    bwrap_prefix = build_bwrap_prefix(
                        project_dir=self.project_dir,
                        repl_bin=str(self.bin_path),
                        lean_sysroot=self.env.get("LEAN_SYSROOT", ""),
                        lean_path=self.env.get("LEAN_PATH", ""),
                        ld_library_path=self.env.get("LD_LIBRARY_PATH", ""),
                        extra_ro_paths=extra_ro,
                        unshare_pid=True,
                    )
                if not bwrap_prefix:
                    if self.bwrap_required:
                        raise RLWorkerError("bwrap_required_but_unavailable")
                else:
                    cmd = [*bwrap_prefix, *cmd]

            aff_set = set(self.cpu_affinity) if (self.cpu_affinity and hasattr(os, "sched_setaffinity")) else None
            is_linux = sys.platform.startswith("linux")
            oom_bytes = b"800\n" if self.role == "tier1" else b"300\n"
            preexec: Any = None
            if aff_set is not None or is_linux:
                def _child_setup() -> None:
                    if aff_set is not None:
                        try:
                            os.sched_setaffinity(0, aff_set)
                        except OSError:
                            pass
                    if is_linux:
                        try:
                            fd = os.open("/proc/self/oom_score_adj", os.O_WRONLY)
                            try:
                                os.write(fd, oom_bytes)
                            finally:
                                os.close(fd)
                        except OSError:
                            pass

                preexec = _child_setup

            self.proc = await asyncio.create_subprocess_exec(
                *cmd,
                cwd=self.cwd,
                env=self.env,
                stdin=asyncio.subprocess.PIPE,
                stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE,
                start_new_session=True,
                limit=MAX_FRAME_BYTES,
                pass_fds=tuple(pass_fds),
                preexec_fn=preexec,
            )
        except BaseException:
            safe_close_fds(res_r, cancel_w)
            raise
        finally:
            safe_close_fds(res_w, cancel_r)

        self.pid, self._stdin, self._cancel_w = self.proc.pid, self.proc.stdin, cancel_w
        if self.pid is not None and hasattr(os, "sched_getaffinity"):
            try:
                self.observed_cpu_affinity = tuple(sorted(os.sched_getaffinity(self.pid)))
            except OSError:
                self.observed_cpu_affinity = ()

        if res_r is not None:
            reader = asyncio.StreamReader(limit=MAX_FRAME_BYTES)
            pipe_file = os.fdopen(res_r, "rb", buffering=0)
            try:
                transport, _ = await loop.connect_read_pipe(lambda: asyncio.StreamReaderProtocol(reader), pipe_file)
            except BaseException:
                pipe_file.close()
                raise
            self._resp_reader, self._resp_transport = reader, transport
            if self.proc.stdout is not None:
                self._drain_tasks.append(loop.create_task(self._drain_stream(self.proc.stdout, keep_tail=False)))
        else:
            self._resp_reader = self.proc.stdout
        if self.proc.stderr is not None:
            self._drain_tasks.append(loop.create_task(self._drain_stream(self.proc.stderr, keep_tail=True)))

        ping_payload: dict[str, Any] = {"op": "ping"}
        if include_olean_paths:
            ping_payload["include_olean_paths"] = True
        pong = await self.request(ping_payload, timeout=startup_timeout, expected_op="ping")
        if not pong.get("ok"):
            raise RLWorkerError(f"{self.role} ping failed: {pong}")
        if isinstance(lv := pong.get("lean_version"), str):
            self.lean_version = lv
        if isinstance(gh := pong.get("lean_githash"), str):
            self.lean_githash = gh
        if isinstance(raw_paths := pong.get("olean_paths"), list):
            self.olean_paths = [
                (str(item[0]), str(item[1]))
                for item in raw_paths
                if isinstance(item, list) and len(item) >= 2
            ]

    async def await_exit_code(self, grace_s: float = 0.1) -> int | None:
        if self.proc is None:
            return self.last_returncode
        if self.proc.returncode is None and grace_s > 0:
            try:
                await asyncio.wait_for(self.proc.wait(), timeout=grace_s)
            except (asyncio.TimeoutError, Exception):
                pass
        self.last_returncode = self.proc.returncode
        return self.last_returncode

    async def _drain_stream(self, stream: asyncio.StreamReader, *, keep_tail: bool) -> None:
        try:
            while chunk := await stream.read(4096 if keep_tail else 8192):
                if keep_tail:
                    self._stderr_tail.append(chunk)
        except (asyncio.CancelledError, Exception):
            pass

    def recent_stderr(self) -> str:
        return b"".join(self._stderr_tail).decode("utf-8", errors="replace").strip()[-2048:]

    async def _read_reply_line(self) -> bytes:
        if (reader := self._resp_reader) is None:
            raise RLWorkerError(f"{self.role} reader closed")
        try:
            while True:
                if stripped := (await reader.readuntil(b"\n")).strip():
                    return stripped
        except (asyncio.LimitOverrunError, ValueError) as exc:
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} response exceeded frame limit") from exc
        except asyncio.IncompleteReadError as exc:
            rc = await self.await_exit_code(grace_s=0.1)
            err = self.recent_stderr()
            raise RLWorkerError(f"{self.role} EOF (rc={rc}){f': {err}' if err else ''}") from exc

    async def _await_with_rss_guard(self, coro: Any, *, timeout: float, max_rss_kb: int) -> Any:
        if max_rss_kb <= 0 or self.pid is None:
            return await asyncio.wait_for(coro, timeout=timeout)
        pid, work_task = self.pid, asyncio.create_task(coro)

        async def _watch_rss() -> None:
            while True:
                await asyncio.sleep(0.05)
                rss_kb = await asyncio.to_thread(_read_rss_kb, pid)
                if rss_kb > self.peak_rss_kb:
                    self.peak_rss_kb = rss_kb
                if rss_kb > max_rss_kb:
                    raise RLMemoryLimitError(f"RSS {rss_kb // 1024} MiB exceeded {max_rss_kb // 1024} MiB")

        watch_task = asyncio.create_task(_watch_rss())
        try:
            done, _ = await asyncio.wait({work_task, watch_task}, timeout=timeout, return_when=asyncio.FIRST_COMPLETED)
            if not done:
                raise asyncio.TimeoutError()
            if watch_task in done and (exc := watch_task.exception()) is not None:
                raise exc
            return work_task.result()
        finally:
            for t in (work_task, watch_task):
                if not t.done():
                    t.cancel()
                    try:
                        await t
                    except (asyncio.CancelledError, Exception):
                        pass

    async def request(
        self, payload: dict[str, Any], *, timeout: float, max_rss_kb: int = 0, expected_op: str | None = None
    ) -> dict[str, Any]:
        if not self.is_alive or self._stdin is None:
            raise RLWorkerError(f"{self.role} worker not running")
        rid = self.last_rid = os.urandom(16).hex()
        raw_body = dumps_bytes({"rid": rid, **payload})
        if b"\n" in raw_body or b"\r" in raw_body:
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} ndjson_frame_injection_blocked")

        async def _roundtrip() -> bytes:
            assert self._stdin is not None
            try:
                self._stdin.write(raw_body + b"\n")
                await self._stdin.drain()
            except Exception as exc:
                await self.await_exit_code(grace_s=0.1)
                raise RLWorkerError(f"{self.role} write failed (rc={self.last_returncode}): {exc}") from exc
            return await self._read_reply_line()

        raw_in = await self._await_with_rss_guard(_roundtrip(), timeout=timeout, max_rss_kb=max_rss_kb)
        try:
            resp = loads_bytes(raw_in)
        except Exception as exc:
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} invalid JSON frame") from exc
        if not isinstance(resp, dict) or resp.get("rid") != rid:
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} rid mismatch: expected={rid} got={resp.get('rid') if isinstance(resp, dict) else None}")
        if expected_op is not None and (
            (resp.get("ok") is True and resp.get("op") != expected_op)
            or (resp.get("op") is not None and resp.get("op") != expected_op)
        ):
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} op mismatch: expected={expected_op} got={resp.get('op')}")
        self.consecutive_soft_cancels = 0
        return resp

    async def try_soft_cancel(self, rid: str | None, *, ack_timeout: float = 0.15) -> bool:
        if not rid or self._cancel_w is None or not self.is_alive or self.consecutive_soft_cancels >= 2:
            return False
        frame = dumps_bytes({"op": "cancel", "rid": rid}) + b"\n"
        try:
            written = os.write(self._cancel_w, frame)
            if written != len(frame):
                return False
            resp = loads_bytes(await asyncio.wait_for(self._read_reply_line(), timeout=ack_timeout))
            if (
                isinstance(resp, dict)
                and resp.get("rid") == rid
                and resp.get("cancelled") is True
                and resp.get("dirty") is not True
                and resp.get("tainted") is not True
                and self._resp_reader is not None
                and len(getattr(self._resp_reader, "_buffer", b"")) == 0
            ):
                self.consecutive_soft_cancels += 1
                self.last_scope_key = None
                return True
        except (BlockingIOError, BrokenPipeError, OSError, Exception):
            return False
        return False

    async def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        for t in self._drain_tasks:
            t.cancel()
        self._drain_tasks.clear()
        safe_close_fds(self._cancel_w)
        self._cancel_w = None
        for closable in (self._stdin, self._resp_transport):
            if closable is not None:
                try:
                    closable.close()
                except Exception:
                    pass
        self._resp_transport = None
        if self.proc is not None and self.proc.returncode is not None:
            self.last_returncode = self.proc.returncode
        elif self.pid is not None:
            for killer in (lambda p: os.killpg(p, signal.SIGKILL), lambda p: os.kill(p, signal.SIGKILL)):
                try:
                    killer(self.pid)
                    break
                except OSError:
                    continue
        if self.proc is not None:
            try:
                await asyncio.wait_for(self.proc.wait(), timeout=2.0)
                if self.last_returncode is None:
                    self.last_returncode = self.proc.returncode
            except Exception:
                pass


class RLCheckerService:
    def __init__(
        self,
        *,
        repo_root: Path,
        project_dir: Path,
        lean_version: str = "v4.34.0-rc1",
        launch_spec: Any | None = None,
        base_imports: tuple[str, ...] | None = None,
        tier1_bin: Path | None = None,
        tier2_bin: Path | None = None,
        register_bin: Path | None = None,
        tier1_workers: int | None = None,
        tier2_workers: int | None = None,
        mathlib_closure_modules: frozenset[str] | set[str] | None = None,
        closure_provider: Callable[[], frozenset[str]] | None = None,
        cpu_plan: CpuPlan | None = None,
        worker_cpus: tuple[int, ...] | None = None,
        persist_dir: str | Path | None = None,
    ) -> None:
        self.repo_root, self.project_dir, self.lean_version, self.launch_spec = repo_root, project_dir, lean_version, launch_spec
        if base_imports:
            self.base_imports = base_imports
        elif (env_imp := (get_env("LEAN_RL_BASE_IMPORTS", "") or "").strip()) and (
            mods := tuple(m.strip() for m in env_imp.split(",") if m.strip())
        ):
            self.base_imports = mods
        elif (project_dir / "Mathlib.lean").is_file() or (
            launch_spec is not None and (Path(launch_spec.project_dir) / "Mathlib.lean").is_file()
        ):
            self.base_imports = ("Mathlib",)
        else:
            self.base_imports = ("Init",)
        self.mathlib_closure_modules: frozenset[str] = frozenset(mathlib_closure_modules or ())
        self._closure_provider = closure_provider

        disc_t1, disc_t2, disc_reg = _discover_rl_bins(repo_root)
        self.tier1_bin, self.tier2_bin, self.register_bin = tier1_bin or disc_t1, tier2_bin or disc_t2, register_bin or disc_reg
        self.stock_env = _build_stock_env(launch_spec, lean_version)
        self.tier1_env = _build_tier1_env(launch_spec, lean_version)
        self.use_bwrap, self.bwrap_required = _resolve_bwrap_policy()
        self.tier1_one_shot = (get_env("LEAN_RL_TIER1_ONE_SHOT", "0") or "0").strip() == "1"
        self.allow_raw_export = (get_env("LEAN_RL_ALLOW_RAW_EXPORT", "0") or "0").strip() == "1"
        self.queue_timeout = float(get_env("LEAN_RL_QUEUE_TIMEOUT_S", "20.0") or "20.0")
        self.drain_timeout = float(get_env("LEAN_RL_DRAIN_TIMEOUT_S", "30.0") or "30.0")
        dynlibs = [
            os.path.realpath(p)
            for k in ("LEAN_RL_PRECOMPILED_SO", "LEAN_SERVER_PRECOMPILED_SO")
            for e in (get_env(k, "") or "").split(":")
            if (p := e.strip()) and os.path.isfile(p)
        ]
        self.tier1_dynlibs = tuple(dict.fromkeys(dynlibs))
        rl_profile = (get_env("LEAN_RL_PROFILE", "") or "").strip().lower()
        raw_pc = (get_env("LEAN_RL_PREFIX_CACHE_DOCS", "8") or "8").strip()
        self.tier1_prefix_cache_docs = 0 if rl_profile in ("strict", "repro", "reproducible") else (int(raw_pc) if raw_pc.isdigit() else 8)

        cpu_cnt = os.cpu_count() or 4
        raw_t1_w = get_env("LEAN_RL_TIER1_WORKERS", str(max(4, min(8, cpu_cnt)))) or str(max(4, min(8, cpu_cnt)))
        raw_t2_w = get_env("LEAN_RL_TIER2_WORKERS", str(max(2, min(4, cpu_cnt // 2)))) or str(max(2, min(4, cpu_cnt // 2)))
        self.tier1_max = int(tier1_workers if tier1_workers is not None else raw_t1_w)
        self.tier2_max = int(tier2_workers if tier2_workers is not None else raw_t2_w)
        self.fast_lane_reserve = max(2, self.tier1_max // 3) if self.tier1_max >= 4 else (1 if self.tier1_max >= 2 else 0)
        default_t1_rss = str(4096 if "Mathlib" in self.base_imports else 1536)
        default_t2_rss = str(4096 if "Mathlib" in self.base_imports else 1536)
        self.tier1_max_rss_kb = int(get_env("LEAN_RL_TIER1_MAX_RSS_MB", default_t1_rss) or default_t1_rss) * 1024
        self.tier2_max_rss_kb = int(get_env("LEAN_RL_TIER2_MAX_RSS_MB", default_t2_rss) or default_t2_rss) * 1024
        self.startup_timeout = float(get_env("LEAN_RL_STARTUP_TIMEOUT_S", "90") or "90")

        self.max_queued_candidates = max(1, int(get_env("LEAN_RL_MAX_QUEUED_CANDIDATES", "4096") or "4096"))
        self.max_queued_bytes = max(4096, int(get_env("LEAN_RL_MAX_QUEUED_BYTES", str(256 * 1024 * 1024)) or str(256 * 1024 * 1024)))
        max_conc = max(2, int(get_env("LEAN_RL_MAX_CONCURRENT_CANDIDATES", str(max(4, self.tier1_max * 2))) or str(max(4, self.tier1_max * 2))))
        self._dispatch_sem = asyncio.Semaphore(max_conc)
        self._queued_candidates = 0
        self._queued_bytes = 0
        self._inflight_batches = 0
        self._drain_idle_event = asyncio.Event()
        self._drain_idle_event.set()

        self._tier2_sha256 = _sha256_file(self.tier2_bin)
        self._register_sha256 = _sha256_file(self.register_bin)
        self._olean_hash_cache: dict[OleanCacheKey, str] = {}
        self._olean_cache_lock = threading.Lock()
        self._lean_githash = ""
        self._imported_modules_closure: frozenset[str] = frozenset()
        self._env_id_verified = False
        base_oleans = _resolve_base_import_oleans(self.base_imports, self.stock_env, self.project_dir)
        self.env_id, self._olean_closure_digest = _compute_rl_env_id(
            lean_version=self.lean_version,
            lean_githash="",
            tier2_sha256=self._tier2_sha256,
            register_sha256=self._register_sha256,
            base_imports=self.base_imports,
            olean_paths=base_oleans,
            hash_cache=self._olean_hash_cache,
            cache_lock=self._olean_cache_lock,
        )

        eff_persist = persist_dir if persist_dir is not None else ((get_env("LEAN_RL_REGISTRY_DIR", "") or "").strip() or None)
        self.registry = TargetRegistry(persist_dir=eff_persist)
        self.metrics = RLMetrics()
        self._state: RLServiceState = RLServiceState.UNSTARTED if self.enabled else RLServiceState.DISABLED
        self._started = self._starting = self._draining = self._closing = False
        self._startup_errors: dict[str, str] = {}
        self._prewarm_t1 = 0
        self._prewarm_t2 = 0
        self._reg_lock = asyncio.Lock()
        self._reg_worker: RLSubprocessWorker | None = None

        self._t1_idle: list[RLSubprocessWorker] = []
        self._t1_cond = asyncio.Condition()
        self._t1_waiters = 0
        self._t1_next_id = self._t2_next_id = 0
        self._t1_free_slots: list[int] = list(range(max(0, self.tier1_max)))
        self._t2_free_slots: list[int] = list(range(max(0, self.tier2_max)))
        heapq.heapify(self._t1_free_slots)
        heapq.heapify(self._t2_free_slots)

        self._cpu_plan: CpuPlan | None = cpu_plan
        self._cpu_plan_explicit = cpu_plan is not None or worker_cpus is not None
        self._worker_cpus: tuple[int, ...] = ()
        if worker_cpus is not None:
            self._worker_cpus = tuple(worker_cpus)
        elif cpu_plan is not None:
            self._worker_cpus = tuple(cpu_plan.worker_cpus)
        elif hasattr(os, "sched_setaffinity"):
            topo = getattr(launch_spec, "topology", None) if launch_spec is not None else None
            topo_phys = list(getattr(topo, "physical_worker_cpus", None) or getattr(topo, "physical_cpus", ()) or ())
            topo_smt = list(getattr(topo, "smt_worker_cpus", None) or getattr(topo, "smt_cpus", ()) or ())
            topo_workers = [c for c in (topo_phys + topo_smt) if c != 0]
            if topo_workers:
                self._worker_cpus = tuple(dict.fromkeys(topo_workers))
            else:
                inferred = build_cpu_plan(capture_initial_allowed_cpus(get_env("LEAN_SERVER_CPU_LIST", "")), launch_spec)
                self._cpu_plan = inferred
                self._worker_cpus = inferred.worker_cpus

        self._t1_all: set[RLSubprocessWorker] = set()
        self._t1_burst_all: set[RLSubprocessWorker] = set()
        raw_burst_max = (get_env("LEAN_RL_TIER1_BURST_MAX", "") or "").strip()
        if raw_burst_max.lstrip("-").isdigit():
            self._t1_burst_max = max(0, int(raw_burst_max))
        else:
            self._t1_burst_max = 0 if "Mathlib" in self.base_imports else min(2, max(1, self.fast_lane_reserve))
        self._burst_cooldown_s = max(0.0, float(get_env("LEAN_RL_BURST_COOLDOWN_S", "0.25") or "0.25"))
        self._last_burst_spawn_ts = 0.0

        self._t1_spawn_lock = asyncio.Lock()
        self._t1_heavy_sem = asyncio.Semaphore(max(1, self.tier1_max - self.fast_lane_reserve))
        self._t2_idle: asyncio.Queue[RLSubprocessWorker] = asyncio.Queue()
        self._t2_wait_tasks: set[asyncio.Task[Any]] = set()
        self._t2_all: set[RLSubprocessWorker] = set()
        self._t2_spawn_lock = asyncio.Lock()
        self._bg_tasks: set[asyncio.Task[Any]] = set()
        self._cleanup_tasks: set[asyncio.Task[Any]] = set()

        self._idem_lock = asyncio.Lock()
        self._idem_cache: OrderedDict[str, _IdempotencyEntry] = OrderedDict()
        self._idem_inflight: dict[str, tuple[str, asyncio.Future[dict[str, Any]]]] = {}
        self._idem_max_entries = max(16, int(get_env("LEAN_RL_IDEMPOTENCY_MAX_ENTRIES", "1024") or "1024"))
        self._idem_ttl_s = max(1.0, float(get_env("LEAN_RL_IDEMPOTENCY_TTL_S", "300.0") or "300.0"))

    def apply_cpu_plan(self, cpu_plan: CpuPlan) -> None:
        self._cpu_plan = cpu_plan
        if hasattr(os, "sched_setaffinity") or cpu_plan.worker_cpus:
            if hasattr(os, "sched_setaffinity") or self._cpu_plan_explicit:
                self._worker_cpus = tuple(cpu_plan.worker_cpus)

    @property
    def enabled(self) -> bool:
        return self.tier1_bin is not None and self.tier2_bin is not None and self.register_bin is not None

    @property
    def sandbox_active(self) -> bool:
        return bool(self.use_bwrap and shutil.which("bwrap") is not None)

    @property
    def service_state(self) -> RLServiceState:
        if not self.enabled:
            return RLServiceState.DISABLED
        return self._state

    @property
    def register_ready(self) -> bool:
        return self._reg_worker is not None and self._reg_worker.is_alive

    @property
    def tier1_ready(self) -> int:
        return sum(1 for w in self._t1_all if w.is_alive)

    @property
    def tier2_ready(self) -> int:
        return sum(1 for w in self._t2_all if w.is_alive)

    def readiness_state(self) -> tuple[bool, str, list[str]]:
        if not self.enabled:
            return False, "disabled", ["rl_binaries_unavailable"]
        if self._draining or self._closing or self._state in (RLServiceState.DRAINING, RLServiceState.STOPPED):
            return False, "draining", ["rl_draining"]
        if self._state == RLServiceState.BOOTING_TCB:
            return False, "starting", ["rl_booting_tcb"]
        if self._state == RLServiceState.BOOTING_POOLS or self._starting:
            return False, "starting", ["rl_booting_pools"]
        if not self._started or self._state == RLServiceState.UNSTARTED:
            return False, "unstarted", ["rl_unstarted"]
        reasons: list[str] = []
        if not self.register_ready:
            reasons.append("rl_register_unavailable")
        if (self._prewarm_t1 > 0 or "tier1" in self._startup_errors) and self.tier1_ready == 0:
            reasons.append("rl_tier1_unavailable")
        if (self._prewarm_t2 > 0 or "tier2" in self._startup_errors) and self.tier2_ready == 0:
            reasons.append("rl_tier2_unavailable")
        if not self._env_id_verified and not reasons:
            reasons.append("rl_tcb_unverified")
        if reasons:
            return False, "unhealthy", reasons
        return True, "ready", []

    def _spawn_bg(self, coro: Any) -> None:
        if not self._closing:
            t = asyncio.create_task(coro)
            self._bg_tasks.add(t)
            t.add_done_callback(self._bg_tasks.discard)

    def _spawn_cleanup(self, coro: Any) -> asyncio.Task[Any]:
        t = asyncio.create_task(coro)
        self._cleanup_tasks.add(t)
        t.add_done_callback(self._cleanup_tasks.discard)
        return t

    def _pick_cpu(self, slot: int) -> tuple[int, ...] | None:
        return (self._worker_cpus[slot % len(self._worker_cpus)],) if self._worker_cpus else None

    def _alloc_slot(self, role: str, *, is_burst: bool = False) -> int | None:
        if is_burst:
            return None
        heap = self._t1_free_slots if role == "tier1" else (self._t2_free_slots if role == "tier2" else None)
        if heap is None or not heap:
            return None
        return heapq.heappop(heap)

    def _release_slot(self, w: RLSubprocessWorker) -> None:
        if w._slot_released or w.slot_id is None or w.is_burst:
            return
        w._slot_released = True
        if w.role == "tier1":
            if w.slot_id not in self._t1_free_slots:
                heapq.heappush(self._t1_free_slots, w.slot_id)
        elif w.role == "tier2":
            if w.slot_id not in self._t2_free_slots:
                heapq.heappush(self._t2_free_slots, w.slot_id)

    async def _verify_worker_env(self, w: RLSubprocessWorker) -> None:
        if w.role in ("register", "tier2"):
            if not w.lean_githash:
                raise RLWorkerError(f"{w.role} missing_lean_githash")
            if not w.olean_paths or any(not mod or not p or not os.path.isfile(p) for mod, p in w.olean_paths):
                raise RLWorkerError(f"{w.role} missing_or_empty_olean_paths")
            cand_env_id, cand_closure = await asyncio.to_thread(
                _compute_rl_env_id,
                lean_version=w.lean_version or self.lean_version,
                lean_githash=w.lean_githash,
                tier2_sha256=self._tier2_sha256,
                register_sha256=self._register_sha256,
                base_imports=self.base_imports,
                olean_paths=w.olean_paths,
                hash_cache=self._olean_hash_cache,
                cache_lock=self._olean_cache_lock,
            )
            if not self._env_id_verified:
                self.env_id = cand_env_id
                self._olean_closure_digest = cand_closure
                self._lean_githash = w.lean_githash
                self._imported_modules_closure = frozenset(m for m, _ in w.olean_paths if m)
                self._env_id_verified = True
            elif cand_env_id != self.env_id:
                raise RLWorkerError(f"{w.role} env_id mismatch: expected={self.env_id} got={cand_env_id}")
        elif w.role == "tier1":
            if self._lean_githash and w.lean_githash != self._lean_githash:
                raise RLWorkerError(f"tier1 lean_githash mismatch: expected={self._lean_githash} got={w.lean_githash}")

    def _new_worker(self, role: str, *, is_burst: bool = False) -> RLSubprocessWorker:
        cwd = str(self.project_dir) if self.project_dir.is_dir() else None
        if role == "tier1":
            assert self.tier1_bin is not None
            wid = self._t1_next_id
            self._t1_next_id += 1
            slot = self._alloc_slot("tier1", is_burst=is_burst)
            cpu_slot = slot if slot is not None else (wid % max(1, self.tier1_max))
            return RLSubprocessWorker(
                role="tier1",
                bin_path=self.tier1_bin,
                base_imports=self.base_imports,
                env=self.tier1_env,
                cwd=cwd,
                use_leak_env=True,
                use_result_fd=True,
                use_cancel_fd=True,
                use_bwrap=self.use_bwrap,
                bwrap_required=self.bwrap_required,
                project_dir=str(self.project_dir),
                is_burst=is_burst,
                worker_id=wid,
                slot_id=slot,
                load_dynlibs=self.tier1_dynlibs,
                prefix_cache_docs=self.tier1_prefix_cache_docs,
                cpu_affinity=self._pick_cpu(cpu_slot),
            )
        if role == "tier2":
            assert self.tier2_bin is not None
            tid = self._t2_next_id
            self._t2_next_id += 1
            slot = self._alloc_slot("tier2")
            cpu_slot = slot if slot is not None else (tid % max(1, self.tier2_max))
            return RLSubprocessWorker(
                role="tier2",
                bin_path=self.tier2_bin,
                base_imports=self.base_imports,
                env=self.stock_env,
                cwd=cwd,
                worker_id=tid,
                slot_id=slot,
                cpu_affinity=self._pick_cpu(self.tier1_max + cpu_slot),
            )
        assert self.register_bin is not None
        return RLSubprocessWorker(
            role="register",
            bin_path=self.register_bin,
            base_imports=self.base_imports,
            env=self.stock_env,
            cwd=cwd,
            use_leak_env=True,
            cpu_affinity=self._worker_cpus or None,
        )

    async def _push_tier1_idle(self, w: RLSubprocessWorker) -> None:
        if self._closing or not w.is_alive or w.force_retire:
            self._retire_tier1_task(w, count_kill=bool(w.force_retire))
            return
        async with self._t1_cond:
            self._t1_idle.append(w)
            self._t1_cond.notify(1)

    def _pop_best_tier1_idle_locked(self, scope_key: str) -> tuple[RLSubprocessWorker | None, list[RLSubprocessWorker]]:
        dead: list[RLSubprocessWorker] = []
        alive: list[RLSubprocessWorker] = []
        for w in self._t1_idle:
            if w.is_alive and not w.force_retire:
                alive.append(w)
            else:
                dead.append(w)
        if not alive:
            self._t1_idle = []
            return None, dead
        best_idx = (
            max(
                range(len(alive)),
                key=lambda i: (1 if alive[i].last_scope_key == scope_key else 0, _hrw_score(scope_key, alive[i].worker_id)),
            )
            if scope_key
            else 0
        )
        chosen = alive.pop(best_idx)
        self._t1_idle = alive
        return chosen, dead

    async def _try_spawn_pool_worker(
        self,
        role: str,
        pool: set[RLSubprocessWorker],
        cap: int,
        lock: asyncio.Lock,
        start_timeout: float,
        *,
        is_burst: bool = False,
    ) -> RLSubprocessWorker | None:
        if cap <= 0:
            return None
        async with lock:
            if self._closing or self._draining or len(pool) >= cap:
                return None
            if is_burst:
                now = time.monotonic()
                if now - self._last_burst_spawn_ts < self._burst_cooldown_s:
                    return None
                self._last_burst_spawn_ts = now
            w = self._new_worker(role, is_burst=is_burst)
            pool.add(w)
        try:
            await w.start(startup_timeout=start_timeout, include_olean_paths=(role == "tier2"))
            await self._verify_worker_env(w)
            if self._closing:
                pool.discard(w)
                self._release_slot(w)
                self._spawn_cleanup(w.close())
                return None
            self._startup_errors.pop(role, None)
            return w
        except BaseException:
            pool.discard(w)
            self._release_slot(w)
            self._spawn_cleanup(w.close())
            raise

    async def start(self, *, on_tcb_verified: Callable[[], Any] | None = None) -> None:
        if self._started or not self.enabled:
            return
        self._started, self._starting, self._draining, self._closing = True, True, False, False
        self._state = RLServiceState.BOOTING_TCB
        self._startup_errors.clear()
        raw_pw_t1 = get_env("LEAN_RL_PREWARM_TIER1", "2") or "2"
        raw_pw_t2 = get_env("LEAN_RL_PREWARM_TIER2", "2") or "2"
        self._prewarm_t1 = min(self.tier1_max, max(0, int(raw_pw_t1)))
        self._prewarm_t2 = min(self.tier2_max, max(0, int(raw_pw_t2)))

        async def _boot_pool(role: str, pool: set[RLSubprocessWorker], cap: int, lock: asyncio.Lock, on_ready: Any) -> None:
            try:
                if (w := await self._try_spawn_pool_worker(role, pool, cap, lock, self.startup_timeout)) is not None:
                    await on_ready(w)
            except Exception as exc:
                self._startup_errors[role] = str(exc)
                logger.warning("RL checker {} warmup warning: {}", role, exc)

        async def _boot_reg() -> None:
            try:
                async with self._reg_lock:
                    await self._ensure_register_worker()
            except Exception as exc:
                self._startup_errors["register"] = str(exc)
                logger.warning("RL checker register warmup warning: {}", exc)

        try:
            # Phase 1 (BOOTING_TCB): Boot stock Register + 1 stock Tier-2 anchor FIRST to freeze verified env_id & lean_githash.
            await _boot_reg()
            t2_anchor_cnt = 1 if (self._prewarm_t2 >= 1 and self.tier2_max >= 1) else 0
            if t2_anchor_cnt:
                await _boot_pool("tier2", self._t2_all, self.tier2_max, self._t2_spawn_lock, self._t2_idle.put)

            if self._env_id_verified:
                if self.registry.persist_dir is not None:
                    loaded = await asyncio.to_thread(
                        self.registry.load_persisted_problems,
                        expected_env_id=self.env_id,
                        expected_base_imports=self.base_imports,
                    )
                    for prob in loaded:
                        self.registry.put(prob, overwrite=True, persist=False)
                if on_tcb_verified is not None:
                    on_tcb_verified()

                # Phase 2 (BOOTING_POOLS): Boot remaining stock Tier-2 and sandboxed Tier-1 workers against frozen TCB pins.
                self._state = RLServiceState.BOOTING_POOLS
                rem_t2 = max(0, self._prewarm_t2 - t2_anchor_cnt)
                pool_tasks = [
                    *(_boot_pool("tier2", self._t2_all, self.tier2_max, self._t2_spawn_lock, self._t2_idle.put) for _ in range(rem_t2)),
                    *(_boot_pool("tier1", self._t1_all, self.tier1_max, self._t1_spawn_lock, self._push_tier1_idle) for _ in range(self._prewarm_t1)),
                ]
                if pool_tasks:
                    await asyncio.gather(*pool_tasks, return_exceptions=True)
            else:
                if self._prewarm_t1 > 0:
                    self._startup_errors.setdefault("tier1", "tcb_unverified")
        finally:
            self._starting = False
            if not self._closing and not self._draining:
                self._state = RLServiceState.READY

    async def begin_drain(self, timeout: float | None = None) -> bool:
        if not self.enabled or self._state in (RLServiceState.DISABLED, RLServiceState.STOPPED):
            return True
        self._draining = True
        self._state = RLServiceState.DRAINING
        eff_to = self.drain_timeout if timeout is None else max(0.0, timeout)
        if self._inflight_batches <= 0:
            return True
        try:
            await asyncio.wait_for(self._drain_idle_event.wait(), timeout=eff_to)
            return True
        except asyncio.TimeoutError:
            logger.warning("RL checker drain deadline ({:.1f}s) expired with {} in-flight batches", eff_to, self._inflight_batches)
            return False

    async def close(self) -> None:
        self._draining = True
        self._closing = True
        self._state = RLServiceState.STOPPED

        for wt in list(self._t2_wait_tasks):
            wt.cancel()
        self._t2_wait_tasks.clear()

        bg = list(self._bg_tasks)
        for t in bg:
            t.cancel()
        if bg:
            await asyncio.gather(*bg, return_exceptions=True)
        self._bg_tasks.clear()

        reg_w = self._reg_worker
        self._reg_worker = None
        workers = [*self._t1_all, *self._t1_burst_all, *self._t2_all, *([reg_w] if reg_w is not None else [])]
        self._t1_all.clear()
        self._t1_burst_all.clear()
        self._t2_all.clear()
        while not self._t2_idle.empty():
            try:
                w_q = self._t2_idle.get_nowait()
                if w_q not in workers:
                    workers.append(w_q)
            except asyncio.QueueEmpty:
                break
        async with self._t1_cond:
            for w_i in self._t1_idle:
                if w_i not in workers:
                    workers.append(w_i)
            self._t1_idle.clear()
            self._t1_cond.notify_all()
        await asyncio.gather(*(w.close() for w in workers), return_exceptions=True)
        cleanups = list(self._cleanup_tasks)
        if cleanups:
            await asyncio.gather(*cleanups, return_exceptions=True)
        self._cleanup_tasks.clear()

    async def _ensure_register_worker(self) -> RLSubprocessWorker:
        if self._closing or self._draining:
            raise RLServiceDrainingError("RL checker service is draining")
        if self._reg_worker is not None and self._reg_worker.is_alive:
            return self._reg_worker
        if self._reg_worker is not None:
            await self._reg_worker.close()
            self._reg_worker = None
        w = self._new_worker("register")
        try:
            await w.start(startup_timeout=self.startup_timeout, include_olean_paths=True)
            await self._verify_worker_env(w)
            self._startup_errors.pop("register", None)
        except BaseException:
            await w.close()
            raise
        self._reg_worker = w
        return w

    async def _ensure_env_id_verified(self) -> None:
        if self._env_id_verified:
            return
        t2_w = await self._acquire_tier2(timeout=30.0)
        await self._t2_idle.put(t2_w)

    async def _wait_tier1_idle(self, scope_key: str, deadline: float) -> RLSubprocessWorker | None:
        while True:
            async with self._t1_cond:
                if self._closing:
                    return None
                w, dead = self._pop_best_tier1_idle_locked(scope_key)
                for dw in dead:
                    self._retire_tier1_task(dw, count_kill=False)
                if w is not None:
                    return w
                if (rem := deadline - time.monotonic()) <= 0:
                    return None
                self._t1_waiters += 1
                try:
                    await asyncio.wait_for(self._t1_cond.wait(), timeout=rem)
                except asyncio.TimeoutError:
                    return None
                finally:
                    self._t1_waiters = max(0, self._t1_waiters - 1)

    async def _acquire_tier1(self, timeout: float, *, scope_key: str = "", allow_burst: bool = False) -> RLSubprocessWorker:
        async with self._t1_cond:
            w, dead = self._pop_best_tier1_idle_locked(scope_key)
            for dw in dead:
                self._retire_tier1_task(dw, count_kill=False)
        if w is not None:
            return w
        start_to = min(self.startup_timeout, max(timeout, 15.0))
        if (spawn_w := await self._try_spawn_pool_worker("tier1", self._t1_all, self.tier1_max, self._t1_spawn_lock, start_to)) is not None:
            return spawn_w

        deadline = time.monotonic() + max(0.05, timeout)
        if allow_burst and self._t1_burst_max > 0:
            if (w_brief := await self._wait_tier1_idle(scope_key, min(deadline, time.monotonic() + 0.25))) is not None:
                return w_brief
            if (
                burst_w := await self._try_spawn_pool_worker(
                    "tier1", self._t1_burst_all, self._t1_burst_max, self._t1_spawn_lock, start_to, is_burst=True
                )
            ) is not None:
                return burst_w
        if (w_waited := await self._wait_tier1_idle(scope_key, deadline)) is not None:
            return w_waited
        raise RLQueueTimeoutError("tier1_queue_timeout")

    def _schedule_replenish(self, role: str, pool: set[RLSubprocessWorker], cap: int, lock: asyncio.Lock, on_ready: Any) -> None:
        async def _replenish() -> None:
            try:
                if (nw := await self._try_spawn_pool_worker(role, pool, cap, lock, self.startup_timeout)) is not None:
                    if self._closing:
                        pool.discard(nw)
                        self._release_slot(nw)
                        await nw.close()
                    else:
                        await on_ready(nw)
            except BaseException as exc:
                if not isinstance(exc, asyncio.CancelledError):
                    logger.warning("{} replenish failed: {}", role, exc)
                    if role == "tier1":
                        async with self._t1_cond:
                            self._t1_cond.notify_all()

        self._spawn_bg(_replenish())

    def _retire_tier1_task(self, w: RLSubprocessWorker, *, count_kill: bool = True) -> asyncio.Task[None]:
        if w._retired:
            return self._spawn_cleanup(asyncio.sleep(0))
        w._retired = True
        if count_kill:
            self.metrics.tier1_kills_total += 1

        async def _do_retire() -> None:
            try:
                await w.close()
            finally:
                (self._t1_burst_all if w.is_burst else self._t1_all).discard(w)
                self._release_slot(w)
                if not w.is_burst and not self._closing and not self._draining:
                    self._schedule_replenish("tier1", self._t1_all, self.tier1_max, self._t1_spawn_lock, self._push_tier1_idle)

        return self._spawn_cleanup(_do_retire())

    async def _retire_tier1(self, w: RLSubprocessWorker, *, count_kill: bool = True) -> None:
        await asyncio.shield(self._retire_tier1_task(w, count_kill=count_kill))

    async def _retire_tier1_by_worker(self, w: RLSubprocessWorker) -> None:
        w.force_retire = True
        removed = False
        async with self._t1_cond:
            if w in self._t1_idle:
                self._t1_idle = [x for x in self._t1_idle if x is not w]
                removed = True
        if removed:
            self._retire_tier1_task(w, count_kill=True)

    async def _release_tier1(self, w: RLSubprocessWorker, *, tainted: bool = False) -> None:
        must_retire = (
            tainted
            or w.force_retire
            or self.tier1_one_shot
            or not w.is_alive
            or w.protocol_violation
            or self._closing
        )
        if w.is_burst:
            if not must_retire and not self._draining and self._t1_waiters > 0 and w.burst_reuses < 8:
                w.burst_reuses += 1
                await self._push_tier1_idle(w)
            else:
                await self._retire_tier1(w, count_kill=bool(tainted or w.force_retire or w.protocol_violation))
        elif must_retire:
            await self._retire_tier1(w)
        else:
            await self._push_tier1_idle(w)

    async def _acquire_tier2(self, timeout: float) -> RLSubprocessWorker:
        while not self._t2_idle.empty():
            try:
                w = self._t2_idle.get_nowait()
            except asyncio.QueueEmpty:
                break
            if w.is_alive and not w.force_retire:
                return w
            self._retire_tier2_task(w, count_kill=False)
        start_to = min(self.startup_timeout, max(timeout, 15.0))
        if (spawn_w := await self._try_spawn_pool_worker("tier2", self._t2_all, self.tier2_max, self._t2_spawn_lock, start_to)) is not None:
            return spawn_w

        deadline = time.monotonic() + max(0.05, timeout)
        while (rem := deadline - time.monotonic()) > 0:
            if self._closing:
                raise RLServiceDrainingError("RL checker service closed")
            get_task = asyncio.create_task(self._t2_idle.get())
            self._t2_wait_tasks.add(get_task)
            get_task.add_done_callback(self._t2_wait_tasks.discard)
            w_got: RLSubprocessWorker | None = None
            try:
                w_got = await asyncio.wait_for(asyncio.shield(get_task), timeout=rem)
            except asyncio.TimeoutError as exc:
                if not get_task.done():
                    get_task.cancel()
                    try:
                        await get_task
                    except (asyncio.CancelledError, Exception):
                        pass
                elif not get_task.cancelled() and get_task.exception() is None:
                    w_got = get_task.result()
                if w_got is None:
                    raise RLQueueTimeoutError("tier2_queue_timeout") from exc
            except BaseException:
                if not get_task.done():
                    get_task.cancel()
                elif not get_task.cancelled() and get_task.exception() is None:
                    rescued = get_task.result()
                    if rescued.is_alive and not self._closing:
                        self._t2_idle.put_nowait(rescued)
                    else:
                        self._retire_tier2_task(rescued, count_kill=False)
                if self._closing:
                    raise RLServiceDrainingError("RL checker service closed") from None
                raise
            if w_got.is_alive and not w_got.force_retire:
                return w_got
            self._retire_tier2_task(w_got, count_kill=False)
        raise RLQueueTimeoutError("tier2_queue_timeout")

    def _retire_tier2_task(self, w: RLSubprocessWorker, *, count_kill: bool = True) -> asyncio.Task[None]:
        if w._retired:
            return self._spawn_cleanup(asyncio.sleep(0))
        w._retired = True
        if count_kill:
            self.metrics.tier2_kills_total += 1

        async def _on_t2_ready(nw: RLSubprocessWorker) -> None:
            self.metrics.tier2_respawns_total += 1
            await self._t2_idle.put(nw)

        async def _do_retire() -> None:
            try:
                await w.close()
            finally:
                self._t2_all.discard(w)
                self._release_slot(w)
                if not self._closing and not self._draining:
                    self._schedule_replenish("tier2", self._t2_all, self.tier2_max, self._t2_spawn_lock, _on_t2_ready)

        return self._spawn_cleanup(_do_retire())

    async def _retire_tier2(self, w: RLSubprocessWorker, *, count_kill: bool = True) -> None:
        await asyncio.shield(self._retire_tier2_task(w, count_kill=count_kill))

    async def _flush_worker_unregisters(self, w: RLSubprocessWorker, timeout: float) -> None:
        for pid, del_rev in list(w.pending_unregisters.items()):
            synced = w.synced_targets.get(pid)
            if synced is not None and synced[1] > del_rev:
                w.pending_unregisters.pop(pid, None)
                continue
            resp = await w.request(
                {"op": "unregister_target", "problem_id": pid},
                timeout=min(timeout, 5.0),
                max_rss_kb=self.tier2_max_rss_kb,
                expected_op="unregister_target",
            )
            if not resp.get("ok"):
                raise RLWorkerError(f"Tier-2 unregister_target failed: {resp}")
            w.pending_unregisters.pop(pid, None)
            if synced is None or synced[1] <= del_rev:
                w.synced_targets.pop(pid, None)

    async def _sync_target_on_tier2(
        self,
        w: RLSubprocessWorker,
        problem_id: str,
        spec_digest: str,
        spec_json: dict[str, Any],
        timeout: float,
        *,
        revision: int = 0,
        require_current: bool = False,
        replace: bool = True,
        force: bool = False,
    ) -> dict[str, Any] | None:
        await self._flush_worker_unregisters(w, timeout)
        if require_current and not self.registry.is_current(problem_id, revision):
            raise _StaleSpecError("problem_superseded_or_deleted")
        if not force:
            synced = w.synced_targets.get(problem_id)
            if synced is not None and synced[0] == spec_digest and (revision <= 0 or synced[1] == revision):
                return None
        resp = await w.request(
            {"op": "register_target", "spec": spec_json, "replace": replace},
            timeout=timeout,
            max_rss_kb=self.tier2_max_rss_kb,
            expected_op="register_target",
        )
        if not resp.get("ok"):
            reasons = [str(r) for r in (resp.get("reasons") or [resp.get("error") or "register_target_failed"])]
            if any(r.startswith("target_already_registered:") for r in reasons):
                raise RLConflictError("; ".join(reasons))
            raise RLTargetRejectedError(f"Tier-2 register_target rejected: {reasons}")
        if require_current and not self.registry.is_current(problem_id, revision):
            w.synced_targets.pop(problem_id, None)
            w.pending_unregisters[problem_id] = max(revision, 1)
            await self._flush_worker_unregisters(w, min(timeout, 5.0))
            raise _StaleSpecError("problem_superseded_or_deleted")
        w.synced_targets[problem_id] = (spec_digest, revision)
        return resp

    def _allowed_imports_for_base(self, base_imports: tuple[str, ...]) -> frozenset[str]:
        allowed = set(base_imports) | {"Init"}
        if self._imported_modules_closure and base_imports == self.base_imports:
            allowed |= self._imported_modules_closure
        if "Mathlib" in base_imports:
            closure = self._closure_provider() if self._closure_provider is not None else self.mathlib_closure_modules
            allowed |= closure
        return frozenset(allowed)

    def _validate_imports(self, parsed: Any, base_imports: tuple[str, ...], *, context: str) -> str | None:
        if getattr(parsed, "is_whole_file_fresh", False):
            return "malformed_or_unsupported_challenge_header" if context == "challenge" else "malformed_or_unsupported_header"
        allowed = self._allowed_imports_for_base(base_imports)
        prefix = "challenge_import_not_in_base" if context == "challenge" else "unauthorized_import"
        return next((f"{prefix}:{imp}" for imp in parsed.imports if imp not in allowed), None)

    def _validate_candidate_imports(self, parsed: Any, prob: RegisteredProblem) -> str | None:
        return self._validate_imports(parsed, prob.base_imports, context="candidate")

    async def get_or_hydrate_problem(
        self, problem_id: str, *, expected_spec_digest: str | None = None
    ) -> RegisteredProblem | None:
        if (prob := self.registry.get(problem_id)) is not None:
            return prob
        if self.registry.persist_dir is None or self.registry.get_state(problem_id) == ProblemState.DELETED:
            return None
        async with self._reg_lock:
            if (prob := self.registry.get(problem_id)) is not None:
                return prob
            if self.registry.get_state(problem_id) == ProblemState.DELETED:
                return None
            await self._ensure_env_id_verified()
            persisted = await asyncio.to_thread(
                self.registry.load_persisted_single,
                problem_id,
                expected_spec_digest=expected_spec_digest,
                expected_env_id=self.env_id,
                expected_base_imports=self.base_imports,
            )
            if persisted is None:
                return None
            t2_w = await self._acquire_tier2(timeout=30.0)
            try:
                t2_resp = await self._sync_target_on_tier2(
                    t2_w, persisted.problem_id, persisted.spec_digest, persisted.spec_json,
                    timeout=30.0, replace=True, force=True,
                )
                self._validate_tier2_register_reply(
                    t2_resp=t2_resp,
                    problem_id=persisted.problem_id,
                    spec_digest=persisted.spec_digest,
                    expected_axioms=list(persisted.allowed_axioms),
                    expected_allow_opaque=persisted.allow_opaque,
                    expected_has_def_holes=persisted.has_def_holes,
                )
                committed = self.registry.put(persisted, overwrite=True, persist=False)
                t2_w.synced_targets[committed.problem_id] = (committed.spec_digest, committed.revision)
            except BaseException:
                self._retire_tier2_task(t2_w)
                return None
            else:
                await self._t2_idle.put(t2_w)
                return committed

    def _validate_tier2_register_reply(
        self,
        *,
        t2_resp: dict[str, Any] | None,
        problem_id: str,
        spec_digest: str,
        expected_axioms: list[str],
        expected_allow_opaque: bool,
        expected_has_def_holes: bool,
    ) -> tuple[str, ...]:
        if not isinstance(t2_resp, dict) or t2_resp.get("ok") is not True:
            raise RLProtocolError(f"Tier-2 register_target invalid response: {t2_resp}")
        if t2_resp.get("problem_id") != problem_id:
            raise RLProtocolError(f"Tier-2 problem_id mismatch: expected={problem_id} got={t2_resp.get('problem_id')}")
        if t2_resp.get("spec_digest") != spec_digest:
            raise RLProtocolError(f"Tier-2 spec_digest mismatch: expected={spec_digest} got={t2_resp.get('spec_digest')}")
        t2_targets = t2_resp.get("targets")
        if not isinstance(t2_targets, list) or not t2_targets:
            raise RLProtocolError("Tier-2 register_target returned empty targets")
        if bool(t2_resp.get("allow_opaque", False)) != bool(expected_allow_opaque):
            raise RLProtocolError("Tier-2 allow_opaque mismatch")
        if bool(t2_resp.get("has_def_holes", False)) != bool(expected_has_def_holes):
            raise RLProtocolError("Tier-2 has_def_holes mismatch")
        if "allowed_axioms" not in t2_resp or not isinstance(t2_resp["allowed_axioms"], list):
            raise RLProtocolError("Tier-2 register_target omitted allowed_axioms")
        try:
            t2_canon = canonicalize_allowed_axioms(t2_resp["allowed_axioms"])
        except ValueError as exc:
            raise RLProtocolError(f"Tier-2 invalid allowed_axioms: {exc}") from exc
        if len(t2_resp["allowed_axioms"]) != len(expected_axioms) or set(t2_canon) != set(expected_axioms):
            raise RLProtocolError(f"Tier-2 allowed_axioms mismatch: expected={expected_axioms} got={t2_resp['allowed_axioms']}")
        return tuple(t2_canon)

    async def register_problem(self, req: RLRegisterRequest) -> RegisteredProblem:
        if not self.enabled:
            raise RuntimeError("RL checker binaries are not built/available")
        if self._draining or self._closing or self._state in (RLServiceState.DRAINING, RLServiceState.STOPPED):
            raise RLServiceDrainingError("RL checker service is draining")
        async with self._reg_lock:
            if self._draining or self._closing:
                raise RLServiceDrainingError("RL checker service is draining")
            return await self._register_problem_locked(req)

    async def _register_problem_locked(self, req: RLRegisterRequest) -> RegisteredProblem:
        if req.base_imports is not None and tuple(req.base_imports) != self.base_imports:
            raise ValueError(f"base_imports_mismatch:expected={list(self.base_imports)}:got={list(req.base_imports)}")
        raw_req_axioms = list(req.allowed_axioms if req.allowed_axioms is not None else DEFAULT_ALLOWED_AXIOMS)
        for ax in raw_req_axioms:
            ax_name = canonicalize_lean_name(ax)
            if ax_name in _NEVER_ALLOWED_AXIOMS:
                raise ValueError(f"forbidden_allowed_axiom:{ax}")
        canon_req_axioms = canonicalize_allowed_axioms(raw_req_axioms)

        if req.spec is not None:
            if not isinstance(req.spec, dict) or req.spec.get("protocol") != "lean_rl_delta/1":
                raise ValueError("invalid_spec_protocol")
            await self._ensure_env_id_verified()
            spec_json = {**req.spec, "problem_id": req.problem_id}
            spec_env_id = spec_json.get("env_id")
            if spec_env_id is not None and str(spec_env_id) != "" and str(spec_env_id) != self.env_id:
                raise ValueError(f"spec_env_id_mismatch:expected={self.env_id}:got={spec_env_id}")
            spec_json["env_id"] = self.env_id
            raw_spec_opts = spec_json.get("options")
            if raw_spec_opts is not None and not isinstance(raw_spec_opts, dict):
                raise ValueError("invalid_options_object")
            if req.options is not None:
                req_opts = normalize_effective_options(req.options)
                if raw_spec_opts is not None:
                    norm_spec_opts = normalize_effective_options(raw_spec_opts)
                    if norm_spec_opts != req_opts:
                        raise ValueError("spec_options_mismatch")
            else:
                req_opts = normalize_effective_options(raw_spec_opts)
            spec_json["options"] = req_opts

            raw_spec_axioms = spec_json.get("allowed_axioms")
            if raw_spec_axioms is not None and not isinstance(raw_spec_axioms, list):
                raise ValueError("invalid_allowed_axioms")
            if req.allowed_axioms is not None:
                if raw_spec_axioms is not None and canonicalize_allowed_axioms(raw_spec_axioms) != canon_req_axioms:
                    raise ValueError("spec_allowed_axioms_mismatch")
                expected_axioms = canon_req_axioms
            elif raw_spec_axioms is not None:
                for ax in raw_spec_axioms:
                    if canonicalize_lean_name(ax) in _NEVER_ALLOWED_AXIOMS:
                        raise ValueError(f"forbidden_allowed_axiom:{ax}")
                expected_axioms = canonicalize_allowed_axioms(raw_spec_axioms)
            else:
                expected_axioms = canonicalize_allowed_axioms(DEFAULT_ALLOWED_AXIOMS)
            for ax_c in expected_axioms:
                if ax_c in _NEVER_ALLOWED_AXIOMS:
                    raise ValueError(f"forbidden_allowed_axiom:{ax_c}")
            spec_json["allowed_axioms"] = expected_axioms

            spec_digest = compute_spec_digest(
                base_imports=self.base_imports,
                spec_json=spec_json,
                problem_id=req.problem_id,
                options=req_opts,
                env_id=self.env_id,
            )
            if spec_json.get("allow_opaque") is True and not req.allow_opaque:
                raise ValueError("spec_allow_opaque_disallowed")
            eff_allow_opaque = bool(spec_json.get("allow_opaque", False))
            spec_json["allow_opaque"] = eff_allow_opaque
            spec_holes, spec_targets = spec_json.get("open_holes") or [], spec_json.get("targets") or []
            if not req.allow_def_holes and spec_holes:
                raise ValueError("def_holes_not_allowed")
            has_defn_target = any(isinstance(t, dict) and t.get("kind") in ("def", "defn", "definition") for t in spec_targets)
            if (spec_holes or has_defn_target) and any(isinstance(t, dict) and t.get("allow_negation") is True for t in spec_targets):
                raise ValueError("allow_negation_forbidden_with_holes_or_def_target")
            eff_has_holes = bool(spec_holes)
            spec_json["has_def_holes"] = eff_has_holes
            spec_json["spec_digest"] = spec_digest
        else:
            assert req.challenge_code is not None
            norm_req_opts = normalize_effective_options(req.options)
            parsed = parse_lean_snippet(req.challenge_code)
            reg_w = await self._ensure_register_worker()
            if (imp_err := self._validate_imports(parsed, self.base_imports, context="challenge")) is not None:
                raise ValueError(imp_err)

            targets_payload = (
                [{"name": t.name, "kind": t.kind, "allow_negation": t.allow_negation} for t in req.targets]
                if req.targets
                else ([{"name": req.target_name, "kind": req.target_kind, "allow_negation": req.allow_negation}] if req.target_name else [])
            )
            compile_req: dict[str, Any] = {
                "op": "compile_target",
                "problem_id": req.problem_id,
                "code": parsed.line_aligned_body,
                "targets": targets_payload,
                "allowed_axioms": canon_req_axioms,
                "allow_opaque": req.allow_opaque,
                "allow_def_holes": req.allow_def_holes,
                "options": dict(req.options or {}),
                **({"locked_defs": list(req.locked_defs)} if req.locked_defs is not None else {}),
            }
            try:
                resp = await reg_w.request(compile_req, timeout=60.0, max_rss_kb=self.tier2_max_rss_kb, expected_op="compile_target")
            except BaseException:
                await reg_w.close()
                self._reg_worker = None
                raise
            if not resp.get("ok"):
                raise ValueError(str(resp.get("error") or "compile_target_failed"))
            spec_json = dict(resp["spec"])
            raw_eff = resp.get("effective_options")
            req_opts = normalize_effective_options(raw_eff if isinstance(raw_eff, dict) else norm_req_opts)
            spec_json["options"] = req_opts
            spec_json["env_id"] = self.env_id
            resolved_src_axioms = (
                canonicalize_allowed_axioms(spec_json["allowed_axioms"])
                if isinstance(spec_json.get("allowed_axioms"), list)
                else canon_req_axioms
            )
            spec_json["allowed_axioms"] = resolved_src_axioms
            expected_axioms = resolved_src_axioms
            eff_allow_opaque = bool(spec_json.get("allow_opaque", req.allow_opaque))
            spec_json["allow_opaque"] = eff_allow_opaque
            eff_has_holes = bool(spec_json.get("open_holes"))
            spec_json["has_def_holes"] = eff_has_holes
            spec_digest = compute_spec_digest(
                base_imports=self.base_imports,
                spec_json=spec_json,
                problem_id=req.problem_id,
                options=req_opts,
                env_id=self.env_id,
            )
            spec_json["spec_digest"] = spec_digest

        existing = self.registry.get(req.problem_id)
        if existing is not None and not req.overwrite and (existing.spec_digest != spec_digest or existing.options != req_opts):
            raise RLConflictError(f"Problem already registered with different spec: {req.problem_id}")

        t2_w = await self._acquire_tier2(timeout=30.0)
        t2_owned: RLSubprocessWorker | None = t2_w
        try:
            t2_resp = await self._sync_target_on_tier2(
                t2_owned, req.problem_id, spec_digest, spec_json, timeout=30.0, replace=True, force=True
            )
            t2_axioms_tuple = self._validate_tier2_register_reply(
                t2_resp=t2_resp,
                problem_id=req.problem_id,
                spec_digest=spec_digest,
                expected_axioms=expected_axioms,
                expected_allow_opaque=eff_allow_opaque,
                expected_has_def_holes=eff_has_holes,
            )
            assert t2_resp is not None
            draft_prob = RegisteredProblem(
                problem_id=req.problem_id,
                spec_digest=spec_digest,
                base_imports=self.base_imports,
                targets=tuple(t2_resp.get("targets") or ()),
                locked_defs=tuple(str(x) for x in (t2_resp.get("locked_defs") or ())),
                open_holes=tuple(str(x) for x in (t2_resp.get("open_holes") or ())),
                has_def_holes=bool(t2_resp.get("has_def_holes", False)),
                allowed_axioms=t2_axioms_tuple,
                allow_opaque=bool(t2_resp.get("allow_opaque", eff_allow_opaque)),
                spec_json=spec_json,
                options=req_opts,
                env_id=self.env_id,
            )
            try:
                prob = self.registry.put(draft_prob, overwrite=req.overwrite)
            except KeyError as exc:
                raise RLConflictError(str(exc)) from exc

            t2_owned.synced_targets[prob.problem_id] = (prob.spec_digest, prob.revision)
            t2_owned.pending_unregisters.pop(prob.problem_id, None)
            for other in list(self._t2_all):
                if other is not t2_owned:
                    other.pending_unregisters.pop(prob.problem_id, None)
                    if other.synced_targets.get(prob.problem_id) != (prob.spec_digest, prob.revision):
                        other.synced_targets.pop(prob.problem_id, None)

            w_rel, t2_owned = t2_owned, None
            await self._t2_idle.put(w_rel)
        except (RLTargetRejectedError, RLConflictError):
            if t2_owned is not None:
                w_rel, t2_owned = t2_owned, None
                if w_rel.is_alive and not w_rel.protocol_violation:
                    w_rel.synced_targets.pop(req.problem_id, None)
                    await self._t2_idle.put(w_rel)
                else:
                    await self._retire_tier2(w_rel)
            raise
        except BaseException:
            if t2_owned is not None:
                w_ret, t2_owned = t2_owned, None
                self._retire_tier2_task(w_ret)
            raise

        self.metrics.register_total += 1
        return prob

    async def _run_tier2_with_retry(
        self,
        *,
        prob: RegisteredProblem,
        export_obj: dict[str, Any] | None = None,
        raw_export_str: str | None = None,
        timeout: float,
        max_heartbeats: int,
        max_rec_depth: int,
    ) -> tuple[RLOutcome, list[str], list[str], dict[str, str], int | None, float]:
        self.metrics.tier2_checks_total += 1
        attempts = 0
        while True:
            attempts += 1
            if not self.registry.is_current(prob.problem_id, prob.revision):
                return "stale_spec", ["problem_superseded_or_deleted"], [], {}, None, 0.0

            try:
                w = await self._acquire_tier2(timeout=self.queue_timeout)
            except RLQueueTimeoutError as exc:
                return "infra_error", [str(exc)], [], {}, None, 0.0
            except RLServiceDrainingError as exc:
                return "infra_error", [f"service_draining:{exc}"], [], {}, None, 0.0
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                if attempts < 2 and not self._closing and not self._draining:
                    self.metrics.tier2_retries_total += 1
                    continue
                return "infra_error", [f"tier2_unavailable:{exc}"], [], {}, None, 0.0

            t2_start = time.perf_counter()
            w_owned: RLSubprocessWorker | None = w
            try:
                # Phase A: Spec sync (strictly separated from replay timeout!)
                try:
                    await self._sync_target_on_tier2(
                        w_owned,
                        prob.problem_id,
                        prob.spec_digest,
                        prob.spec_json,
                        timeout=min(max(timeout, 5.0), 15.0),
                        revision=prob.revision,
                        require_current=True,
                        replace=True,
                    )
                except _StaleSpecError as exc:
                    t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                    w_rel, w_owned = w_owned, None
                    if w_rel.is_alive and not w_rel.protocol_violation:
                        self._t2_idle.put_nowait(w_rel)
                    else:
                        self._retire_tier2_task(w_rel, count_kill=False)
                    return "stale_spec", [str(exc)], [], {}, None, t2_ms
                except (RLTargetRejectedError, RLConflictError) as exc:
                    t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                    w_rel, w_owned = w_owned, None
                    if w_rel.is_alive and not w_rel.protocol_violation:
                        self._t2_idle.put_nowait(w_rel)
                    else:
                        await self._retire_tier2(w_rel)
                    if not self.registry.is_current(prob.problem_id, prob.revision):
                        return "stale_spec", ["problem_superseded_or_deleted"], [], {}, None, t2_ms
                    return "infra_error", [f"tier2_sync_rejected:{exc}"], [], {}, None, t2_ms
                except asyncio.CancelledError:
                    raise
                except Exception as exc:
                    t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                    w_ret, w_owned = w_owned, None
                    await self._retire_tier2(w_ret)
                    if attempts < 2 and not self._closing and not self._draining:
                        self.metrics.tier2_retries_total += 1
                        continue
                    tag = "tier2_sync_timeout" if isinstance(exc, asyncio.TimeoutError) else "tier2_sync_failed"
                    return "infra_error", [f"{tag}:{exc}"], [], {}, None, t2_ms

                # Phase B: Kernel delta replay (`check_delta`)
                payload: dict[str, Any] = {
                    "op": "check_delta",
                    "problem_id": prob.problem_id,
                    "spec_digest": prob.spec_digest,
                    "max_heartbeats": max_heartbeats,
                    "max_rec_depth": max_rec_depth,
                    **({"raw_export_str": raw_export_str} if raw_export_str is not None else {"export": export_obj}),
                }
                resp = await w_owned.request(
                    payload, timeout=timeout, max_rss_kb=self.tier2_max_rss_kb, expected_op="check_delta"
                )
                t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                w_rel, w_owned = w_owned, None
                if w_rel.is_alive and not w_rel.protocol_violation and not w_rel.force_retire and not self._closing:
                    self._t2_idle.put_nowait(w_rel)
                else:
                    self._retire_tier2_task(w_rel, count_kill=False)

                raw_status = str(resp.get("status", ""))
                reasons = [str(r) for r in (resp.get("reasons") or [])]
                axioms = [str(a) for a in (resp.get("axioms") or [])]
                raw_pol = resp.get("matched_polarities")
                polarities = (
                    {str(k): str(v) for k, v in raw_pol.items() if isinstance(k, str) and isinstance(v, str)}
                    if isinstance(raw_pol, dict)
                    else {}
                )
                t2_hb = resp.get("tier2_heartbeats") if isinstance(resp.get("tier2_heartbeats"), int) and not isinstance(resp.get("tier2_heartbeats"), bool) else None

                if (
                    resp.get("ok") is True
                    and raw_status == "accepted"
                    and resp.get("problem_id") == prob.problem_id
                    and resp.get("spec_digest") == prob.spec_digest
                ):
                    if not self.registry.is_current(prob.problem_id, prob.revision):
                        return "stale_spec", ["problem_superseded_or_deleted"], [], {}, t2_hb, t2_ms
                    return "accepted", [], axioms, polarities, t2_hb, t2_ms

                if raw_status in ("rejected", "invalid_export", "resource_limit"):
                    if raw_status == "rejected" and any("spec_digest_mismatch" in r for r in reasons):
                        if not self.registry.is_current(prob.problem_id, prob.revision):
                            return "stale_spec", ["problem_superseded_or_deleted"], [], {}, t2_hb, t2_ms
                    return raw_status, reasons or [raw_status], axioms, polarities, t2_hb, t2_ms  # type: ignore[return-value]

                if raw_status == "infra_error":
                    if not self.registry.is_current(prob.problem_id, prob.revision):
                        return "stale_spec", ["problem_superseded_or_deleted"], [], {}, t2_hb, t2_ms
                    w_rel.synced_targets.pop(prob.problem_id, None)
                    if attempts < 2 and not self._closing and not self._draining:
                        self.metrics.tier2_retries_total += 1
                        continue
                    return "infra_error", reasons or ["tier2_infra_error"], [], {}, t2_hb, t2_ms

                return "infra_error", reasons or [f"unexpected_tier2_status:{raw_status}"], [], {}, t2_hb, t2_ms
            except BaseException as exc:
                t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                if w_owned is not None:
                    w_ret, w_owned = w_owned, None
                    if isinstance(exc, RLProtocolError) and "ndjson_frame_injection_blocked" in str(exc) and w_ret.is_alive:
                        w_ret.protocol_violation = False
                        self._t2_idle.put_nowait(w_ret)
                    elif isinstance(exc, asyncio.CancelledError):
                        self._retire_tier2_task(w_ret)
                    else:
                        await self._retire_tier2(w_ret)
                if isinstance(exc, asyncio.CancelledError):
                    raise
                if isinstance(exc, asyncio.TimeoutError):
                    return "resource_limit", ["tier2_timeout"], [], {}, None, t2_ms
                if isinstance(exc, RLMemoryLimitError):
                    return "resource_limit", [f"tier2_memory_limit:{exc}"], [], {}, None, t2_ms
                if isinstance(exc, RLProtocolError):
                    self.metrics.protocol_violations_total += 1
                    if "ndjson_frame_injection_blocked" in str(exc):
                        return "invalid_export", [str(exc)], [], {}, None, t2_ms
                    return "invalid_export", [str(exc)], [], {}, None, t2_ms
                if isinstance(exc, Exception) and attempts < 2 and not self._closing and not self._draining:
                    self.metrics.tier2_retries_total += 1
                    continue
                if isinstance(exc, Exception):
                    return "infra_error", [f"tier2_unavailable:{exc}"], [], {}, None, t2_ms
                raise
            finally:
                if w_owned is not None:
                    self._retire_tier2_task(w_owned)
                    w_owned = None

    def _finish_item(
        self,
        cand_id: str,
        status: RLOutcome,
        stage: str,
        reasons: list[str],
        *,
        prob: RegisteredProblem | None = None,
        t0: float | None = None,
        total_ms: float = 0.0,
        tier1_ms: float = 0.0,
        tier2_ms: float = 0.0,
        limit_kind: RLLimitKind | None = None,
        axioms: list[str] | None = None,
        matched_polarities: dict[str, str] | None = None,
        source_sha256: str | None = None,
        delta_sha256: str | None = None,
        heartbeats: int | None = None,
        tier1_actual_heartbeats: int | None = None,
        tier1_reused_heartbeats: int | None = None,
        tier2_heartbeats: int | None = None,
        messages: list[dict[str, Any]] | None = None,
    ) -> RLCheckItemResult:
        self.metrics.record_outcome(status)
        verified = status == "accepted"
        if status == "accepted":
            reward: float | None = 1.0
            reward_eligible = True
            retryable = False
            eff_limit_kind: RLLimitKind | None = None
        elif status in ("rejected", "invalid_export"):
            reward = 0.0
            reward_eligible = True
            retryable = False
            eff_limit_kind = None
        elif status == "resource_limit":
            reward = 0.0
            reward_eligible = True
            retryable = False
            eff_limit_kind = limit_kind if limit_kind is not None else _infer_limit_kind(reasons)
        elif status in ("infra_error", "cancelled"):
            reward = None
            reward_eligible = False
            retryable = True
            eff_limit_kind = None
        else:  # stale_spec
            reward = None
            reward_eligible = False
            retryable = False
            eff_limit_kind = None

        eff_axioms = list(axioms or []) if verified else []
        eff_pol = dict(matched_polarities or {}) if verified else {}
        eff_total = (time.perf_counter() - t0) * 1000.0 if t0 is not None else total_ms

        receipt: dict[str, Any] | None = None
        if (receipt_key := (get_env("LEAN_RL_RECEIPT_KEY", "") or "").strip()) and prob is not None:
            receipt = build_rl_receipt(
                secret_key=receipt_key,
                env_id=prob.env_id or self.env_id,
                problem_id=prob.problem_id,
                spec_digest=prob.spec_digest,
                candidate_id=cand_id,
                status=status,
                verified=verified,
                reward=reward,
                reward_eligible=reward_eligible,
                source_sha256=source_sha256,
                delta_sha256=delta_sha256,
                axioms=eff_axioms,
                matched_polarities=eff_pol,
                tier2_binary_sha256=self._tier2_sha256,
                tier2_heartbeats=tier2_heartbeats,
            )

        return RLCheckItemResult(
            id=cand_id,
            status=status,
            verified=verified,
            reward=reward,
            reward_eligible=reward_eligible,
            retryable=retryable,
            limit_kind=eff_limit_kind,
            stage=stage,  # type: ignore[arg-type]
            reasons=reasons,
            axioms=eff_axioms,
            matched_polarities=eff_pol,
            source_sha256=source_sha256,
            delta_sha256=delta_sha256,
            tier1_ms=round(tier1_ms, 3),
            tier2_ms=round(tier2_ms, 3),
            total_ms=round(eff_total, 3),
            heartbeats=heartbeats,
            tier1_actual_heartbeats=tier1_actual_heartbeats,
            tier1_reused_heartbeats=tier1_reused_heartbeats,
            tier2_heartbeats=tier2_heartbeats,
            messages=messages,
            receipt=receipt,
        )

    def _write_quarantine_bundle_sync(self, qdir: Path, payload: dict[str, Any], max_files: int) -> bool:
        try:
            qdir.mkdir(parents=True, exist_ok=True)
            existing = sorted(qdir.glob("disagreement_*.json"))
            if len(existing) >= max_files:
                for old_p in existing[: max(1, len(existing) - max_files + 1)]:
                    try:
                        old_p.unlink(missing_ok=True)
                    except OSError:
                        pass
            safe_pid = re.sub(r"[^A-Za-z0-9_.-]+", "_", str(payload.get("problem_id", "prob")))[:48]
            safe_cid = re.sub(r"[^A-Za-z0-9_.-]+", "_", str(payload.get("candidate_id", "cand")))[:48]
            fname = f"disagreement_{time.time_ns()}_{safe_pid}_{safe_cid}.json"
            target = qdir / fname
            tmp = qdir / f".{fname}.{os.getpid()}.tmp"
            tmp.write_bytes(dumps_bytes(payload))
            os.replace(tmp, target)
            return True
        except OSError as exc:
            logger.warning("Failed to write RL disagreement quarantine bundle: {}", exc)
            return False

    async def _handle_tier1_tier2_disagreement(
        self,
        *,
        prob: RegisteredProblem,
        cand: RLCandidateIn,
        status: str,
        reasons: list[str],
        origin_t1_worker: RLSubprocessWorker | None = None,
        export_payload: Any = None,
    ) -> None:
        if status not in ("rejected", "invalid_export"):
            return
        if _is_expected_tier2_policy_reject(status, reasons):
            self.metrics.tier2_policy_rejects_total += 1
            return

        self.metrics.tier1_accepted_tier2_rejected_total += 1
        self.metrics.tier1_tier2_soundness_disagreements_total += 1
        logger.warning(
            "[RL-ALARM] tier1_tier2_soundness_disagreement problem_id={} id={} status={} worker_id={} reasons={}",
            prob.problem_id,
            cand.id,
            status,
            origin_t1_worker.worker_id if origin_t1_worker is not None else None,
            reasons,
        )
        if origin_t1_worker is not None:
            await self._retire_tier1_by_worker(origin_t1_worker)
        if qdir_raw := (get_env("LEAN_RL_QUARANTINE_DIR", "") or "").strip():
            max_q = max(8, int(get_env("LEAN_RL_QUARANTINE_MAX_FILES", "1024") or "1024"))
            bundle = {
                "schema": "lean_rl_disagreement_quarantine/1",
                "timestamp": time.time(),
                "env_id": prob.env_id or self.env_id,
                "problem_id": prob.problem_id,
                "spec_digest": prob.spec_digest,
                "candidate_id": cand.id,
                "status": status,
                "reasons": reasons,
                "origin_tier1_worker_id": origin_t1_worker.worker_id if origin_t1_worker is not None else None,
                "simulate_tier1_pass": bool(cand.simulate_tier1_pass),
                "code": cand.code,
                "export": export_payload if isinstance(export_payload, (dict, str)) and len(str(export_payload)) <= 262144 else None,
                "tier2_sha256": self._tier2_sha256,
            }
            if await asyncio.to_thread(self._write_quarantine_bundle_sync, Path(qdir_raw), bundle, max_q):
                self.metrics.quarantined_total += 1

    async def check_candidate(self, prob: RegisteredProblem, cand: RLCandidateIn, req: RLCheckRequest) -> RLCheckItemResult:
        t0 = time.perf_counter()
        if cand.raw_export is not None:
            if not self.allow_raw_export:
                return self._finish_item(cand.id, "rejected", "broker", ["raw_export_disabled"], prob=prob, t0=t0)

            async def _reject_raw(reason: str, raw_delta_sha: str | None = None) -> RLCheckItemResult:
                if cand.simulate_tier1_pass:
                    await self._handle_tier1_tier2_disagreement(
                        prob=prob, cand=cand, status="invalid_export", reasons=[reason], export_payload=cand.raw_export
                    )
                return self._finish_item(
                    cand.id, "invalid_export", "tier2", [reason], prob=prob, t0=t0, delta_sha256=raw_delta_sha
                )

            use_export_obj: dict[str, Any] | None = None
            use_raw_str: str | None = None
            delta_sha: str | None = None
            if isinstance(cand.raw_export, str):
                raw_utf8 = cand.raw_export.encode("utf-8")
                delta_sha = hashlib.sha256(raw_utf8).hexdigest()
                if len(raw_utf8) > MAX_EXPORT_BYTES or len(dumps_bytes(cand.raw_export)) > MAX_FRAME_BYTES - 4096:
                    return await _reject_raw("export_too_large", delta_sha)
                use_raw_str = cand.raw_export
            else:
                raw_bytes = dumps_bytes(cand.raw_export)
                delta_sha = hashlib.sha256(raw_bytes).hexdigest()
                if len(raw_bytes) > MAX_EXPORT_BYTES:
                    return await _reject_raw("export_too_large", delta_sha)
                raw_str = raw_bytes.decode("utf-8")
                if len(dumps_bytes(raw_str)) <= MAX_FRAME_BYTES - 4096:
                    use_raw_str = raw_str
                elif _json_depth_exceeds(cand.raw_export, 2048):
                    return await _reject_raw("depth_limit_exceeded:json", delta_sha)
                else:
                    use_export_obj = cand.raw_export

            status, reasons, axioms, polarities, t2_hb, t2_ms = await self._run_tier2_with_retry(
                prob=prob,
                export_obj=use_export_obj,
                raw_export_str=use_raw_str,
                timeout=req.tier2_timeout,
                max_heartbeats=req.tier2_max_heartbeats,
                max_rec_depth=req.tier2_max_rec_depth,
            )
            if status in ("rejected", "invalid_export") and cand.simulate_tier1_pass:
                await self._handle_tier1_tier2_disagreement(
                    prob=prob, cand=cand, status=status, reasons=reasons, export_payload=cand.raw_export
                )
            return self._finish_item(
                cand.id,
                status,
                "tier2",
                reasons,
                prob=prob,
                t0=t0,
                tier2_ms=t2_ms,
                axioms=axioms,
                matched_polarities=polarities,
                delta_sha256=delta_sha,
                tier2_heartbeats=t2_hb,
            )

        assert cand.code is not None
        src_sha = hashlib.sha256(cand.code.encode("utf-8")).hexdigest()
        parsed = parse_lean_snippet(cand.code)
        if (imp_err := self._validate_candidate_imports(parsed, prob)) is not None:
            self.metrics.tier1_fast_rejects_total += 1
            return self._finish_item(cand.id, "rejected", "broker", [imp_err], prob=prob, t0=t0, source_sha256=src_sha)
        merged_opts, opt_err = _sanitize_candidate_options(prob.options, cand.options, req.max_heartbeats)
        if opt_err is not None:
            self.metrics.tier1_fast_rejects_total += 1
            return self._finish_item(cand.id, "rejected", "broker", [opt_err], prob=prob, t0=t0, source_sha256=src_sha)

        scope_key = f"{prob.problem_id}:{prob.spec_digest}"
        stripped_code = strip_lean_comments_and_strings(cand.code)
        heavy = _is_heavy_stripped(stripped_code, len(cand.code), cand.options)
        unsafe_soft_cancel = _has_unsafe_soft_cancel_tokens(stripped_code)

        w1: RLSubprocessWorker | None = None
        acquired_heavy = False
        acq_deadline = time.monotonic() + self.queue_timeout

        try:
            if heavy:
                try:
                    await asyncio.wait_for(self._t1_heavy_sem.acquire(), timeout=max(0.05, acq_deadline - time.monotonic()))
                    acquired_heavy = True
                except asyncio.TimeoutError as exc:
                    raise RLQueueTimeoutError("tier1_heavy_queue_timeout") from exc
            if (rem_w := acq_deadline - time.monotonic()) <= 0:
                raise RLQueueTimeoutError("tier1_queue_timeout")
            w1 = await self._acquire_tier1(timeout=rem_w, scope_key=scope_key, allow_burst=not heavy)
        except BaseException as exc:
            if acquired_heavy:
                self._t1_heavy_sem.release()
            if isinstance(exc, asyncio.CancelledError):
                self.metrics.record_outcome("cancelled")
                raise
            if isinstance(exc, RLQueueTimeoutError):
                return self._finish_item(cand.id, "infra_error", "broker", [str(exc)], prob=prob, t0=t0, source_sha256=src_sha)
            if isinstance(exc, Exception):
                return self._finish_item(
                    cand.id, "infra_error", "broker", [f"tier1_spawn_failed:{exc}"], prob=prob, t0=t0, source_sha256=src_sha
                )
            raise

        t1_start = time.perf_counter()
        w_owned: RLSubprocessWorker | None = w1
        origin_t1 = w1
        try:
            try:
                t1_resp = await w_owned.request(
                    {
                        "op": "elab_export",
                        "code": parsed.line_aligned_body,
                        "target_names": prob.target_names,
                        "options": merged_opts,
                        "max_heartbeats": req.max_heartbeats,
                        "allow_opaque": prob.allow_opaque,
                        "scope_key": scope_key,
                        "prefix_cache": not req.bypass_cache,
                    },
                    timeout=req.timeout,
                    max_rss_kb=self.tier1_max_rss_kb,
                    expected_op="elab_export",
                )
            except BaseException as exc:
                t1_ms = (time.perf_counter() - t1_start) * 1000.0
                crash_rc: int | None = None
                crash_peak_rss: int = 0
                if not isinstance(exc, (asyncio.CancelledError, asyncio.TimeoutError, RLMemoryLimitError, RLProtocolError)):
                    crash_rc = await w_owned.await_exit_code(grace_s=0.1)
                    live_rss = await asyncio.to_thread(_read_rss_kb, w_owned.pid) if w_owned.pid is not None else 0
                    crash_peak_rss = max(w_owned.peak_rss_kb, live_rss)

                if (
                    isinstance(exc, asyncio.TimeoutError)
                    and not unsafe_soft_cancel
                    and not self.tier1_one_shot
                    and not w_owned.is_burst
                ):
                    try:
                        soft_ok = await w_owned.try_soft_cancel(w_owned.last_rid, ack_timeout=0.15)
                    except BaseException:
                        w_ret, w_owned = w_owned, None
                        self._retire_tier1_task(w_ret)
                        raise
                    if soft_ok:
                        w_rel, w_owned = w_owned, None
                        await asyncio.shield(self._spawn_cleanup(self._release_tier1(w_rel, tainted=False)))
                    else:
                        w_ret, w_owned = w_owned, None
                        await self._retire_tier1(w_ret)
                else:
                    w_ret, w_owned = w_owned, None
                    if isinstance(exc, asyncio.CancelledError):
                        self._retire_tier1_task(w_ret)
                    else:
                        await self._retire_tier1(w_ret)

                if isinstance(exc, asyncio.CancelledError):
                    self.metrics.record_outcome("cancelled")
                    raise
                if isinstance(exc, asyncio.TimeoutError):
                    return self._finish_item(
                        cand.id,
                        "resource_limit",
                        "tier1",
                        ["tier1_timeout"],
                        prob=prob,
                        t0=t0,
                        tier1_ms=t1_ms,
                        limit_kind="wall_clock",
                        source_sha256=src_sha,
                    )
                if isinstance(exc, RLMemoryLimitError):
                    return self._finish_item(
                        cand.id,
                        "resource_limit",
                        "tier1",
                        [f"tier1_memory_limit:{exc}"],
                        prob=prob,
                        t0=t0,
                        tier1_ms=t1_ms,
                        limit_kind="memory",
                        source_sha256=src_sha,
                    )
                if isinstance(exc, RLProtocolError):
                    self.metrics.protocol_violations_total += 1
                    return self._finish_item(
                        cand.id,
                        "invalid_export",
                        "tier1",
                        [f"tier1_protocol_violation:{exc}"],
                        prob=prob,
                        t0=t0,
                        tier1_ms=t1_ms,
                        source_sha256=src_sha,
                    )
                if isinstance(exc, Exception):
                    err_s = str(exc)
                    is_oom_sigkill = crash_rc in (-9, 137) and (
                        (self.tier1_max_rss_kb > 0 and crash_peak_rss >= int(self.tier1_max_rss_kb * 0.8))
                        or "out of memory" in err_s.lower()
                    )
                    if is_oom_sigkill:
                        return self._finish_item(
                            cand.id,
                            "resource_limit",
                            "tier1",
                            [f"tier1_oom_killed:rc={crash_rc}:peak_rss_kb={crash_peak_rss}"],
                            prob=prob,
                            t0=t0,
                            tier1_ms=t1_ms,
                            limit_kind="memory",
                            source_sha256=src_sha,
                        )
                    return self._finish_item(
                        cand.id,
                        "infra_error",
                        "tier1",
                        [f"tier1_worker_crash:rc={crash_rc}:{err_s}"],
                        prob=prob,
                        t0=t0,
                        tier1_ms=t1_ms,
                        source_sha256=src_sha,
                    )
                raise
            else:
                t1_ms = (time.perf_counter() - t1_start) * 1000.0
                eff_tainted = bool(t1_resp.get("tainted")) or bool(t1_resp.get("dirty"))
                if not eff_tainted:
                    w_owned.last_scope_key = scope_key
                w_rel, w_owned = w_owned, None
                await asyncio.shield(self._spawn_cleanup(self._release_tier1(w_rel, tainted=eff_tainted)))
        finally:
            if w_owned is not None:
                self._retire_tier1_task(w_owned)
                w_owned = None
            if acquired_heavy:
                self._t1_heavy_sem.release()

        msgs = t1_resp.get("messages") if req.include_messages else None
        hb = t1_resp.get("heartbeats") if isinstance(t1_resp.get("heartbeats"), int) and not isinstance(t1_resp.get("heartbeats"), bool) else None
        act_hb = (
            t1_resp.get("actual_heartbeats")
            if isinstance(t1_resp.get("actual_heartbeats"), int) and not isinstance(t1_resp.get("actual_heartbeats"), bool)
            else None
        )
        reu_hb = (
            t1_resp.get("reused_heartbeats")
            if isinstance(t1_resp.get("reused_heartbeats"), int) and not isinstance(t1_resp.get("reused_heartbeats"), bool)
            else None
        )

        if t1_resp.get("resource_limit") is True:
            self.metrics.tier1_fast_rejects_total += 1
            rl_reason = str(t1_resp.get("fast_reject_reason") or "tier1_resource_limit")
            return self._finish_item(
                cand.id,
                "resource_limit",
                "tier1",
                [rl_reason],
                prob=prob,
                t0=t0,
                tier1_ms=t1_ms,
                limit_kind=_infer_limit_kind([rl_reason]),
                source_sha256=src_sha,
                heartbeats=hb,
                tier1_actual_heartbeats=act_hb,
                tier1_reused_heartbeats=reu_hb,
                messages=msgs,
            )
        if exp_err := t1_resp.get("export_error"):
            return self._finish_item(
                cand.id,
                "invalid_export",
                "tier1",
                [str(exp_err)],
                prob=prob,
                t0=t0,
                tier1_ms=t1_ms,
                source_sha256=src_sha,
                heartbeats=hb,
                tier1_actual_heartbeats=act_hb,
                tier1_reused_heartbeats=reu_hb,
                messages=msgs,
            )
        if not t1_resp.get("tier1_passed"):
            self.metrics.tier1_fast_rejects_total += 1
            return self._finish_item(
                cand.id,
                "rejected",
                "tier1",
                [str(t1_resp.get("fast_reject_reason") or "tier1_rejected")],
                prob=prob,
                t0=t0,
                tier1_ms=t1_ms,
                source_sha256=src_sha,
                heartbeats=hb,
                tier1_actual_heartbeats=act_hb,
                tier1_reused_heartbeats=reu_hb,
                messages=msgs,
            )
        if not isinstance(export_obj := t1_resp.get("export"), dict):
            await self._handle_tier1_tier2_disagreement(
                prob=prob,
                cand=cand,
                status="invalid_export",
                reasons=["missing_tier1_export"],
                origin_t1_worker=origin_t1,
            )
            return self._finish_item(
                cand.id,
                "invalid_export",
                "tier2",
                ["missing_tier1_export"],
                prob=prob,
                t0=t0,
                tier1_ms=t1_ms,
                source_sha256=src_sha,
                heartbeats=hb,
                tier1_actual_heartbeats=act_hb,
                tier1_reused_heartbeats=reu_hb,
                messages=msgs,
            )

        delta_sha = hashlib.sha256(dumps_bytes(export_obj)).hexdigest()
        status, reasons, axioms, polarities, t2_hb, t2_ms = await self._run_tier2_with_retry(
            prob=prob,
            export_obj=export_obj,
            timeout=req.tier2_timeout,
            max_heartbeats=req.tier2_max_heartbeats,
            max_rec_depth=req.tier2_max_rec_depth,
        )
        if status in ("rejected", "invalid_export"):
            await self._handle_tier1_tier2_disagreement(
                prob=prob,
                cand=cand,
                status=status,
                reasons=reasons,
                origin_t1_worker=origin_t1,
                export_payload=export_obj,
            )
        return self._finish_item(
            cand.id,
            status,
            "tier2",
            reasons,
            prob=prob,
            t0=t0,
            tier1_ms=t1_ms,
            tier2_ms=t2_ms,
            axioms=axioms,
            matched_polarities=polarities,
            source_sha256=src_sha,
            delta_sha256=delta_sha,
            heartbeats=hb,
            tier1_actual_heartbeats=act_hb,
            tier1_reused_heartbeats=reu_hb,
            tier2_heartbeats=t2_hb,
            messages=msgs,
        )

    async def check_batch_idempotent(self, req: RLCheckRequest, idempotency_key: str) -> tuple[dict[str, Any], bool]:
        key = idempotency_key.strip()
        if not key or len(key) > 256:
            raise ValueError("invalid_idempotency_key")
        req_sha = hashlib.sha256(dumps_bytes(req.model_dump(mode="json"))).hexdigest()
        now = time.monotonic()
        wait_fut: asyncio.Future[dict[str, Any]] | None = None
        own_fut: asyncio.Future[dict[str, Any]] | None = None

        async with self._idem_lock:
            while self._idem_cache:
                oldest_k, oldest_v = next(iter(self._idem_cache.items()))
                if oldest_v.expires_at <= now:
                    self._idem_cache.pop(oldest_k, None)
                else:
                    break
            if (cached := self._idem_cache.get(key)) is not None:
                if cached.expires_at > now:
                    if cached.req_sha256 != req_sha:
                        raise RLConflictError("idempotency_key_payload_mismatch")
                    self._idem_cache.move_to_end(key)
                    return cached.payload, True
                self._idem_cache.pop(key, None)

            if (inflight := self._idem_inflight.get(key)) is not None:
                in_sha, wait_fut = inflight
                if in_sha != req_sha:
                    raise RLConflictError("idempotency_key_payload_mismatch")
            else:
                own_fut = asyncio.get_running_loop().create_future()
                self._idem_inflight[key] = (req_sha, own_fut)

        if wait_fut is not None:
            return await asyncio.shield(wait_fut), True

        assert own_fut is not None
        try:
            prob, results = await self.check_batch(req)
            payload = {
                "problem_id": prob.problem_id,
                "spec_digest": prob.spec_digest,
                "env_id": prob.env_id or self.env_id,
                "results": [r.model_dump() for r in results],
            }
            cacheable = not any(r.retryable for r in results)
            async with self._idem_lock:
                self._idem_inflight.pop(key, None)
                if cacheable:
                    self._idem_cache[key] = _IdempotencyEntry(
                        req_sha256=req_sha,
                        payload=payload,
                        expires_at=time.monotonic() + self._idem_ttl_s,
                    )
                    self._idem_cache.move_to_end(key)
                    while len(self._idem_cache) > self._idem_max_entries:
                        self._idem_cache.popitem(last=False)
            if not own_fut.done():
                own_fut.set_result(payload)
            return payload, False
        except BaseException as exc:
            async with self._idem_lock:
                self._idem_inflight.pop(key, None)
            if not own_fut.done():
                own_fut.set_exception(exc)
                own_fut.exception()
            raise

    async def check_batch(self, req: RLCheckRequest) -> tuple[RegisteredProblem, list[RLCheckItemResult]]:
        if not self.enabled:
            raise RuntimeError("RL checker binaries are not built/available")
        if self._draining or self._closing or self._state in (RLServiceState.DRAINING, RLServiceState.STOPPED):
            raise RLServiceDrainingError("RL checker service is draining")

        n = len(req.candidates)
        batch_bytes = _estimate_batch_bytes(req)
        if (
            self._queued_candidates + n > self.max_queued_candidates
            or self._queued_bytes + batch_bytes > self.max_queued_bytes
        ):
            self.metrics.backpressure_rejects_total += 1
            retry_s = max(1, min(30, (self._queued_candidates // max(1, self.tier1_max)) + 1))
            raise RLBackpressureError(
                f"rl_queue_saturated:queued_candidates={self._queued_candidates}:max={self.max_queued_candidates}",
                retry_after_s=retry_s,
            )

        self._queued_candidates += n
        self._queued_bytes += batch_bytes
        self._inflight_batches += 1
        self._drain_idle_event.clear()
        try:
            prob = await self.get_or_hydrate_problem(req.problem_id, expected_spec_digest=req.expected_spec_digest)
            if prob is None:
                raise KeyError(f"Unknown problem_id: {req.problem_id}")
            if (get_env("LEAN_RL_REQUIRE_SPEC_DIGEST", "0") or "0").strip() == "1" and not req.expected_spec_digest:
                raise RLConflictError("missing_expected_spec_digest")
            if req.expected_spec_digest and req.expected_spec_digest != prob.spec_digest:
                raise RLConflictError(f"spec_digest_mismatch:expected={req.expected_spec_digest}:actual={prob.spec_digest}")

            async def _run_item(c: RLCandidateIn) -> RLCheckItemResult:
                async with self._dispatch_sem:
                    return await self.check_candidate(prob, c, req)

            tasks: list[asyncio.Task[RLCheckItemResult] | None] = [None] * n
            for idx in sorted(range(n), key=lambda i: _bounded_lpt_band_key(req.candidates[i], i)):
                tasks[idx] = asyncio.create_task(_run_item(req.candidates[idx]))

            try:
                raw = await asyncio.gather(*(t for t in tasks if t is not None), return_exceptions=True)
            except asyncio.CancelledError:
                for t in tasks:
                    if t is not None and not t.done():
                        t.cancel()
                await asyncio.gather(*(t for t in tasks if t is not None), return_exceptions=True)
                raise

            out: list[RLCheckItemResult] = []
            for idx, res in enumerate(raw):
                if isinstance(res, BaseException):
                    if isinstance(res, asyncio.CancelledError):
                        for t in tasks:
                            if t is not None and not t.done():
                                t.cancel()
                        raise res
                    out.append(self._finish_item(req.candidates[idx].id, "infra_error", "broker", [f"internal_error:{res}"], prob=prob))
                else:
                    out.append(res)
            return prob, out
        finally:
            self._queued_candidates = max(0, self._queued_candidates - n)
            self._queued_bytes = max(0, self._queued_bytes - batch_bytes)
            self._inflight_batches = max(0, self._inflight_batches - 1)
            if self._inflight_batches == 0:
                self._drain_idle_event.set()

    async def delete_problem(self, problem_id: str) -> bool:
        if self._draining or self._closing or self._state in (RLServiceState.DRAINING, RLServiceState.STOPPED):
            raise RLServiceDrainingError("RL checker service is draining")
        async with self._reg_lock:
            deleted, del_rev = self.registry.delete_versioned(problem_id)
            if not deleted:
                return False
            for w in list(self._t2_all):
                w.synced_targets.pop(problem_id, None)
                w.pending_unregisters[problem_id] = del_rev
            for _ in range(self._t2_idle.qsize()):
                try:
                    w = self._t2_idle.get_nowait()
                except asyncio.QueueEmpty:
                    break
                if not w.is_alive or w.force_retire:
                    self._retire_tier2_task(w, count_kill=False)
                    continue
                try:
                    await self._flush_worker_unregisters(w, timeout=5.0)
                except BaseException as exc:
                    if isinstance(exc, asyncio.CancelledError):
                        self._retire_tier2_task(w)
                        raise
                    await self._retire_tier2(w)
                    if not isinstance(exc, Exception):
                        raise
                else:
                    await self._t2_idle.put(w)
            return True

    def stats_snapshot(self) -> dict[str, Any]:
        m = self.metrics
        rl_ready, rl_state, rl_reasons = self.readiness_state()
        t1_idle = sum(1 for w in self._t1_idle if w.is_alive)
        t1_live = self.tier1_ready
        t2_idle = self._t2_idle.qsize()
        t2_live = self.tier2_ready
        obs_t1 = sorted({c for w in self._t1_all if w.is_alive for c in w.observed_cpu_affinity})
        obs_t2 = sorted({c for w in self._t2_all if w.is_alive for c in w.observed_cpu_affinity})
        obs_reg = list(self._reg_worker.observed_cpu_affinity) if (self._reg_worker is not None and self._reg_worker.is_alive) else []
        return {
            "enabled": self.enabled,
            "ready": rl_ready,
            "state": rl_state,
            "phase": self.service_state.value,
            "sandbox_active": self.sandbox_active,
            "degraded_reasons": rl_reasons,
            "env_id": self.env_id,
            "env_id_verified": self._env_id_verified,
            "lean_githash": self._lean_githash,
            "base_imports": list(self.base_imports),
            "registered_targets": len(self.registry),
            "register_ready": self.register_ready,
            "tier1_ready": t1_live,
            "tier1_max": self.tier1_max,
            "tier2_ready": t2_live,
            "tier2_max": self.tier2_max,
            "queued_candidates": self._queued_candidates,
            "queued_bytes": self._queued_bytes,
            "max_queued_candidates": self.max_queued_candidates,
            "max_queued_bytes": self.max_queued_bytes,
            "roles": {
                "register": {
                    "live": int(self.register_ready),
                    "observed_cpus": obs_reg,
                    "error": self._startup_errors.get("register"),
                },
                "tier1": {
                    "live": t1_live,
                    "idle": t1_idle,
                    "checked_out": max(0, t1_live - t1_idle),
                    "max": self.tier1_max,
                    "observed_cpus": obs_t1,
                    "error": self._startup_errors.get("tier1"),
                },
                "tier2": {
                    "live": t2_live,
                    "idle": t2_idle,
                    "checked_out": max(0, t2_live - t2_idle),
                    "max": self.tier2_max,
                    "observed_cpus": obs_t2,
                    "error": self._startup_errors.get("tier2"),
                },
            },
            "orchestrator_cpu": self._cpu_plan.orchestrator_cpu if self._cpu_plan is not None else None,
            "worker_cpus": list(self._worker_cpus),
            "observed_worker_cpus": sorted(set(obs_t1) | set(obs_t2) | set(obs_reg)),
            "checks_total": m.checks_total,
            "register_total": m.register_total,
            "tier1_fast_rejects_total": m.tier1_fast_rejects_total,
            "tier2_checks_total": m.tier2_checks_total,
            "tier2_policy_rejects_total": m.tier2_policy_rejects_total,
            "tier1_tier2_soundness_disagreements_total": m.tier1_tier2_soundness_disagreements_total,
            "tier1_accepted_tier2_rejected_total": m.tier1_accepted_tier2_rejected_total,
            "tier1_kills_total": m.tier1_kills_total,
            "tier2_kills_total": m.tier2_kills_total,
            "tier2_respawns_total": m.tier2_respawns_total,
            "tier2_retries_total": m.tier2_retries_total,
            "protocol_violations_total": m.protocol_violations_total,
            "backpressure_rejects_total": m.backpressure_rejects_total,
            "quarantined_total": m.quarantined_total,
            "outcomes": dict(m.outcomes),
        }
