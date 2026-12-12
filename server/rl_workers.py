"""Warm two-tier RL checker workers (`leancheck_register`, `leancheck_tier1`, `leancheck_tier2`)."""

from __future__ import annotations

import asyncio
from collections import deque
from dataclasses import dataclass, field
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import signal
import sys
import time
from typing import Any, Callable

try:
    import psutil
except ImportError:  # pragma: no cover
    psutil = None  # type: ignore[assignment]

from .header_parser import parse_lean_snippet
from .lean_env import ALLOWED_BASE_ENV_KEYS, DEFAULT_MIMALLOC_ENV, build_bwrap_prefix, safe_close_fds, verify_hugetext_binary
from .manager import splitmix64
from .rl_models import DEFAULT_ALLOWED_AXIOMS, RLCandidateIn, RLCheckItemResult, RLCheckRequest, RLOutcome, RLRegisterRequest
from .rl_registry import RegisteredProblem, TargetRegistry, compute_spec_digest, normalize_effective_options
from .settings import ENV_OFF_TOKENS, dumps_bytes, loads_bytes, logger

MAX_EXPORT_BYTES = 16 * 1024 * 1024
MAX_FRAME_BYTES = MAX_EXPORT_BYTES + 1024 * 1024
_NEVER_ALLOWED_AXIOMS = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"})

_TAINT_RE = re.compile(
    r"\b(?:run_elab|run_cmd|run_tac|run_meta|by_elab|term_elab|command_elab|tactic|"
    r"simproc|simproc_decl|dsimproc|dsimproc_decl|declare_aesop_rule_sets|"
    r"register_simp_attr|register_label_attr|register_option|inheritedTraceOptions|lintersRef|"
    r"elab|elab_rules|macro|macro_rules|syntax|initialize|builtin_initialize|unsafe|extern|"
    r"implemented_by|csimp|modifyEnv|setEnv|addDecl|IO|BaseIO|System)\b|"
    r"#eval\b|debug\.skipKernelTC|/dev/|/proc/|"
    r"@\[[^\]]*\b(?:(?:builtin_)?init|delab|norm_num|export)\b|"
    r"\battribute\s*\[[^\]]*\b(?:builtin_)?init\b"
)
_HEAVY_RE = re.compile(
    r"\bmaxHeartbeats\b|\bwhile\b|\bIO\.sleep\b|\bpartial\s+def\b|"
    r"\brepeat\s*\(|\bByteArray\b|\bArray\.(?:mkArray|replicate)\b|\bList\.replicate\b|"
    r"#eval\b|\brun_elab\b|\bIO\.Process\b"
)
_COSTLY_TACTIC_RE = re.compile(
    r"\b(?:omega|linarith|nlinarith|ring|ring_nf|aesop|decide|norm_num|simp|field_simp|positivity|polyrith|grind)\b"
)
_SAFE_OPT_EXACT = frozenset({"autoImplicit", "relaxedAutoImplicit", "maxHeartbeats", "maxRecDepth"})
_SAFE_OPT_PREFIXES = ("linter.", "pp.", "synthInstance.", "tactic.")
_OPT_SEG_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")


class RLWorkerError(Exception):
    pass


class RLProtocolError(RLWorkerError):
    pass


class RLMemoryLimitError(RLWorkerError):
    pass


class RLQueueTimeoutError(RLWorkerError):
    pass


class RLTargetRejectedError(ValueError):
    pass


class RLConflictError(Exception):
    pass


def _is_tainted(code: str) -> bool:
    return _TAINT_RE.search(code) is not None


def _is_heavy(code: str, options: dict[str, Any] | None = None, *, tainted: bool = False) -> bool:
    return tainted or len(code) > 8192 or _HEAVY_RE.search(code) is not None or bool(options and options.get("maxHeartbeats") == 0)


def _hrw_score(scope_key: str, worker_id: int) -> int:
    anchor = int.from_bytes(hashlib.blake2b(scope_key.encode("utf-8"), digest_size=8).digest(), "little")
    return splitmix64(anchor ^ ((worker_id + 1) * 0x9E3779B97F4A7C15))


def _bounded_lpt_band_key(cand: RLCandidateIn, idx: int) -> tuple[int, int, int]:
    """4-band Bounded-LPT batch order keeping light work ahead of heavy/tainted candidates."""
    if cand.raw_export is not None:
        return (0, -(len(cand.raw_export) if isinstance(cand.raw_export, str) else 4096), idx)
    code, opts = cand.code or "", cand.options
    cost = len(code) + 40 * code.count("\n") + len(_COSTLY_TACTIC_RE.findall(code)) * 800
    if opts and isinstance(hb := opts.get("maxHeartbeats"), int) and not isinstance(hb, bool) and hb > 400000:
        cost += 4000
    tainted = _is_tainted(code)
    return (3 if _is_heavy(code, opts, tainted=tainted) else (1 if cost >= 2400 else 2), -cost, idx)


def _json_depth_exceeds(obj: Any, max_depth: int = 64) -> bool:
    stack: list[tuple[Any, int]] = [(obj, 1)]
    while stack:
        cur, depth = stack.pop()
        if depth > max_depth:
            return True
        children = cur.values() if isinstance(cur, dict) else (cur if isinstance(cur, list) else ())
        stack.extend((v, depth + 1) for v in children if isinstance(v, (dict, list)))
    return False


def _sanitize_candidate_options(prob_opts: dict[str, Any], cand_opts: dict[str, Any] | None, max_heartbeats: int) -> tuple[dict[str, Any], str | None]:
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
        else:
            merged[k] = v
    return merged, None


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


def _read_rss_kb(pid: int) -> int:
    """Measure private anonymous RSS (`res - shr`) across `pid` and descendants."""
    if Path(f"/proc/{pid}/statm").is_file():
        page_sz, total_kb = os.sysconf("SC_PAGE_SIZE"), 0
        for p in _proc_descendant_pids(pid):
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
        os.environ.get("LEAN_RL_STOCK_SYSROOT", "").strip(),
        str(Path.home() / ".elan" / "toolchains" / f"leanprover--lean4---{tc}"),
        str(src.get("LEAN_SYSROOT", "")).strip() if isinstance(src, dict) else "",
        os.environ.get("LEAN_SYSROOT", "").strip(),
    )
    if stock_sys := next((c for c in cands if _is_dir(c)), ""):
        env["LEAN_SYSROOT"] = stock_sys
        _prepend_path(env, str(Path(stock_sys) / "bin"))
    for mk, mv in DEFAULT_MIMALLOC_ENV.items():
        env.setdefault(mk, os.environ.get(mk, mv))
    env["LEAN_NUM_THREADS"] = "1"
    return env


def _build_tier1_env(launch_spec: Any | None, lean_version: str) -> dict[str, str]:
    """Build isolated environment for sandboxed `leancheck_tier1`."""
    env = _build_stock_env(launch_spec, lean_version)
    if _is_dir(t1_sys := os.environ.get("LEAN_RL_TIER1_SYSROOT", "").strip()):
        env["LEAN_SYSROOT"] = t1_sys
        _prepend_path(env, str(Path(t1_sys) / "bin"))
        if _is_dir(lib_lean := str(Path(t1_sys) / "lib" / "lean")):
            env["LD_LIBRARY_PATH"] = lib_lean
    if (t1_preload := os.environ.get("LEAN_RL_TIER1_LD_PRELOAD", "").strip()) and os.path.isfile(t1_preload):
        env["LD_PRELOAD"] = t1_preload
    for key in ("LEAN_RL_PRECOMPILED_SO", "LEAN_SERVER_PRECOMPILED_SO", "LEAN_RL_PROFILE", "LEAN_RL_PREFIX_CACHE_DOCS", "LEAN_RL_PREFIX_CACHE_RSS_MB"):
        if v := os.environ.get(key, "").strip():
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


def _hash_single_file_cached(path: Path, cache: dict[tuple[str, int, int], str]) -> str:
    try:
        real_p = os.path.realpath(path)
        st = os.stat(real_p)
    except OSError:
        return ""
    key = (real_p, st.st_size, st.st_mtime_ns)
    if (cached := cache.get(key)) is not None:
        return cached
    h = hashlib.blake2b(digest_size=16)
    try:
        with open(real_p, "rb") as fh:
            while chunk := fh.read(1024 * 1024):
                h.update(chunk)
        dig = h.hexdigest()
    except OSError:
        return ""
    cache[key] = dig
    return dig


def _hash_olean_bundle(path_str: str, cache: dict[tuple[str, int, int], str]) -> str:
    if not path_str:
        return ""
    base = Path(path_str)
    parts: list[str] = []
    for suf in ("", ".private", ".server"):
        p = Path(f"{base}{suf}") if suf else base
        if p.is_file():
            parts.append(f"{suf}:{_hash_single_file_cached(p, cache)}")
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
    hash_cache: dict[tuple[str, int, int], str],
) -> tuple[str, str]:
    closure_h = hashlib.blake2b(digest_size=16)
    for mod_name, path_str in sorted(olean_paths):
        bundle = _hash_olean_bundle(path_str, hash_cache)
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
    use_huge = os.environ.get("LEAN_RL_USE_HUGETEXT", "1").strip().lower() not in ENV_OFF_TOKENS
    huge_dir = Path(os.environ.get("LEAN_RL_HUGETEXT_DIR", "/opt/leanhuge"))

    def _resolve(env_key: str, name: str) -> Path | None:
        if raw := os.environ.get(env_key, "").strip():
            return p if ((p := Path(raw)).is_file() and os.access(p, os.X_OK)) else None
        src_p = default_dir / name
        if use_huge and huge_dir.is_dir() and verify_hugetext_binary(hp := huge_dir / name, src_path=src_p if src_p.is_file() else None):
            return hp
        return src_p if (src_p.is_file() and os.access(src_p, os.X_OK)) else None

    return _resolve("LEAN_RL_TIER1_BIN", "leancheck_tier1"), _resolve("LEAN_RL_TIER2_BIN", "leancheck_tier2"), _resolve("LEAN_RL_REGISTER_BIN", "leancheck_register")


def _resolve_bwrap_policy() -> tuple[bool, bool]:
    raw = os.environ.get("LEAN_RL_BWRAP")
    if raw is None:
        raw = os.environ.get("LEAN_SERVER_USE_BWRAP")
    if raw is not None:
        val = raw.strip().lower()
        if val in ("1", "true", "yes", "on", "required"):
            return True, True
        if val in ("0", "false", "no", "off"):
            return False, False
    on = (sys.platform.startswith("linux") and bool(shutil.which("bwrap"))) or os.environ.get("LEAN_RL_REQUIRE_BWRAP", "0").strip() == "1"
    return (True, True) if on else (False, False)


@dataclass(slots=True)
class RLMetrics:
    checks_total: int = 0
    register_total: int = 0
    tier1_fast_rejects_total: int = 0
    tier2_checks_total: int = 0
    tier1_accepted_tier2_rejected_total: int = 0
    tier1_kills_total: int = 0
    tier2_kills_total: int = 0
    tier2_respawns_total: int = 0
    tier2_retries_total: int = 0
    protocol_violations_total: int = 0
    outcomes: dict[str, int] = field(default_factory=lambda: dict.fromkeys(("accepted", "rejected", "invalid_export", "resource_limit", "cancelled", "infra_error"), 0))

    def record_outcome(self, status: RLOutcome) -> None:
        self.checks_total += 1
        self.outcomes[status] = self.outcomes.get(status, 0) + 1


class RLSubprocessWorker:
    def __init__(
        self, *, role: str, bin_path: Path, base_imports: tuple[str, ...], env: dict[str, str],
        cwd: str | None = None, use_leak_env: bool = False, use_result_fd: bool = False, use_cancel_fd: bool = False,
        use_bwrap: bool = False, bwrap_required: bool = False, project_dir: str | None = None,
        is_burst: bool = False, worker_id: int = 0, slot_id: int | None = None, load_dynlibs: tuple[str, ...] = (),
        prefix_cache_docs: int | None = None, cpu_affinity: tuple[int, ...] | None = None,
    ) -> None:
        self.role, self.bin_path, self.base_imports, self.env, self.cwd = role, bin_path, base_imports, env, cwd
        self.use_leak_env, self.use_result_fd, self.use_cancel_fd = use_leak_env, use_result_fd, use_cancel_fd
        self.use_bwrap, self.bwrap_required, self.project_dir = use_bwrap, bwrap_required, project_dir
        self.is_burst, self.worker_id, self.slot_id, self.load_dynlibs = is_burst, worker_id, slot_id, load_dynlibs
        self.prefix_cache_docs, self.cpu_affinity = prefix_cache_docs, cpu_affinity

        self.proc: asyncio.subprocess.Process | None = None
        self.pid: int | None = None
        self._cancel_w: int | None = None
        self._stdin: asyncio.StreamWriter | None = None
        self._resp_reader: asyncio.StreamReader | None = None
        self._resp_transport: asyncio.BaseTransport | None = None
        self._drain_tasks: list[asyncio.Task[None]] = []
        self._stderr_tail: deque[bytes] = deque(maxlen=16)
        self.last_rid: str | None = None
        self.last_scope_key: str | None = None
        self._closed = self.protocol_violation = self._retired = self._slot_released = False
        self.lean_version: str = ""
        self.lean_githash: str = ""
        self.olean_paths: list[tuple[str, str]] = []
        self.synced_targets: dict[str, str] = {}
        self.pending_unregisters: set[str] = set()

    @property
    def is_alive(self) -> bool:
        return not self._closed and self.proc is not None and self.proc.returncode is None

    async def start(self, startup_timeout: float = 60.0, *, include_olean_paths: bool = False) -> None:
        loop = asyncio.get_running_loop()
        self._closed = self.protocol_violation = False
        self.last_scope_key = None
        self.synced_targets.clear()
        self.pending_unregisters.clear()

        cmd = [
            str(self.bin_path), "--imports", ",".join(self.base_imports),
            *(["--leak-env"] if self.use_leak_env else []),
            *(x for lp in self.load_dynlibs for x in ("--load-dynlib", lp)),
            *(["--prefix-cache-docs", str(self.prefix_cache_docs)] if self.prefix_cache_docs is not None else []),
        ]
        res_r = res_w = cancel_r = cancel_w = None
        pass_fds: list[int] = []
        try:
            if self.use_cancel_fd:
                cancel_r, cancel_w = os.pipe()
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
                        *([stock_sys] if (stock_sys := os.environ.get("LEAN_RL_STOCK_SYSROOT", "").strip()) else ()),
                        *(os.path.dirname(os.path.realpath(lp)) for lp in self.load_dynlibs),
                    )
                    bwrap_prefix = build_bwrap_prefix(
                        project_dir=self.project_dir, repl_bin=str(self.bin_path),
                        lean_sysroot=self.env.get("LEAN_SYSROOT", ""), lean_path=self.env.get("LEAN_PATH", ""),
                        ld_library_path=self.env.get("LD_LIBRARY_PATH", ""), extra_ro_paths=extra_ro, unshare_pid=True,
                    )
                if not bwrap_prefix:
                    if self.bwrap_required:
                        raise RLWorkerError("bwrap_required_but_unavailable")
                else:
                    cmd = [*bwrap_prefix, *cmd]

            preexec: Any = None
            if self.cpu_affinity and hasattr(os, "sched_setaffinity"):
                aff_set = set(self.cpu_affinity)

                def _pin_cpus() -> None:
                    try:
                        os.sched_setaffinity(0, aff_set)
                    except OSError:
                        pass

                preexec = _pin_cpus

            self.proc = await asyncio.create_subprocess_exec(
                *cmd, cwd=self.cwd, env=self.env,
                stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE,
                start_new_session=True, limit=MAX_FRAME_BYTES, pass_fds=tuple(pass_fds), preexec_fn=preexec,
            )
        except BaseException:
            safe_close_fds(res_r, cancel_w)
            raise
        finally:
            safe_close_fds(res_w, cancel_r)

        self.pid, self._stdin, self._cancel_w = self.proc.pid, self.proc.stdin, cancel_w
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
            err = self.recent_stderr()
            raise RLWorkerError(f"{self.role} EOF (rc={self.proc.returncode if self.proc else None}){f': {err}' if err else ''}") from exc

    async def _await_with_rss_guard(self, coro: Any, *, timeout: float, max_rss_kb: int) -> Any:
        if max_rss_kb <= 0 or self.pid is None:
            return await asyncio.wait_for(coro, timeout=timeout)
        pid, work_task = self.pid, asyncio.create_task(coro)

        async def _watch_rss() -> None:
            while True:
                await asyncio.sleep(0.05)
                if (rss_kb := _read_rss_kb(pid)) > max_rss_kb:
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

    async def request(self, payload: dict[str, Any], *, timeout: float, max_rss_kb: int = 0, expected_op: str | None = None) -> dict[str, Any]:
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
                raise RLWorkerError(f"{self.role} write failed: {exc}") from exc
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
        if expected_op is not None and ((resp.get("ok") is True and resp.get("op") != expected_op) or (resp.get("op") is not None and resp.get("op") != expected_op)):
            self.protocol_violation = True
            raise RLProtocolError(f"{self.role} op mismatch: expected={expected_op} got={resp.get('op')}")
        return resp

    async def try_soft_cancel(self, rid: str | None, *, ack_timeout: float = 0.15) -> bool:
        if not rid or self._cancel_w is None or not self.is_alive:
            return False
        try:
            os.write(self._cancel_w, dumps_bytes({"op": "cancel", "rid": rid}) + b"\n")
            resp = loads_bytes(await asyncio.wait_for(self._read_reply_line(), timeout=ack_timeout))
            if isinstance(resp, dict) and resp.get("rid") == rid and resp.get("cancelled") is True and resp.get("dirty") is not True:
                self.last_scope_key = None
                return True
        except Exception:
            pass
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
        if self.pid is not None:
            for killer in (lambda p: os.killpg(p, signal.SIGKILL), lambda p: os.kill(p, signal.SIGKILL)):
                try:
                    killer(self.pid)
                    break
                except OSError:
                    continue
        if self.proc is not None:
            try:
                await asyncio.wait_for(self.proc.wait(), timeout=2.0)
            except Exception:
                pass


class RLCheckerService:
    def __init__(
        self, *, repo_root: Path, project_dir: Path, lean_version: str = "v4.34.0-rc1",
        launch_spec: Any | None = None, base_imports: tuple[str, ...] | None = None,
        tier1_bin: Path | None = None, tier2_bin: Path | None = None, register_bin: Path | None = None,
        tier1_workers: int | None = None, tier2_workers: int | None = None,
        mathlib_closure_modules: frozenset[str] | set[str] | None = None,
        closure_provider: Callable[[], frozenset[str]] | None = None,
    ) -> None:
        self.repo_root, self.project_dir, self.lean_version, self.launch_spec = repo_root, project_dir, lean_version, launch_spec
        if base_imports:
            self.base_imports = base_imports
        elif (env_imp := os.environ.get("LEAN_RL_BASE_IMPORTS", "").strip()) and (mods := tuple(m.strip() for m in env_imp.split(",") if m.strip())):
            self.base_imports = mods
        elif (project_dir / "Mathlib.lean").is_file() or (launch_spec is not None and (Path(launch_spec.project_dir) / "Mathlib.lean").is_file()):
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
        self.tier1_one_shot = os.environ.get("LEAN_RL_TIER1_ONE_SHOT", "0") == "1"
        self.allow_raw_export = os.environ.get("LEAN_RL_ALLOW_RAW_EXPORT", "0") == "1"
        self.queue_timeout = float(os.environ.get("LEAN_RL_QUEUE_TIMEOUT_S", "20.0"))
        dynlibs = [
            os.path.realpath(p)
            for k in ("LEAN_RL_PRECOMPILED_SO", "LEAN_SERVER_PRECOMPILED_SO")
            for e in os.environ.get(k, "").split(":")
            if (p := e.strip()) and os.path.isfile(p)
        ]
        self.tier1_dynlibs = tuple(dict.fromkeys(dynlibs))
        rl_profile = os.environ.get("LEAN_RL_PROFILE", "").strip().lower()
        raw_pc = os.environ.get("LEAN_RL_PREFIX_CACHE_DOCS", "8").strip()
        self.tier1_prefix_cache_docs = 0 if rl_profile in ("strict", "repro", "reproducible") else (int(raw_pc) if raw_pc.isdigit() else 8)

        cpu_cnt = os.cpu_count() or 4
        self.tier1_max = int(tier1_workers if tier1_workers is not None else os.environ.get("LEAN_RL_TIER1_WORKERS", str(max(4, min(8, cpu_cnt)))))
        self.tier2_max = int(tier2_workers if tier2_workers is not None else os.environ.get("LEAN_RL_TIER2_WORKERS", str(max(2, min(4, cpu_cnt // 2)))))
        self.fast_lane_reserve = max(2, self.tier1_max // 3) if self.tier1_max >= 4 else (1 if self.tier1_max >= 2 else 0)
        self.tier1_max_rss_kb = int(os.environ.get("LEAN_RL_TIER1_MAX_RSS_MB", str(4096 if "Mathlib" in self.base_imports else 1536))) * 1024
        self.startup_timeout = float(os.environ.get("LEAN_RL_STARTUP_TIMEOUT_S", "90"))

        self._tier2_sha256 = _sha256_file(self.tier2_bin)
        self._register_sha256 = _sha256_file(self.register_bin)
        self._olean_hash_cache: dict[tuple[str, int, int], str] = {}
        self._lean_githash = ""
        self._imported_modules_closure: frozenset[str] = frozenset()
        self._env_id_verified = False
        base_oleans = _resolve_base_import_oleans(self.base_imports, self.stock_env, self.project_dir)
        self.env_id, self._olean_closure_digest = _compute_rl_env_id(
            lean_version=self.lean_version, lean_githash="", tier2_sha256=self._tier2_sha256,
            register_sha256=self._register_sha256, base_imports=self.base_imports,
            olean_paths=base_oleans, hash_cache=self._olean_hash_cache,
        )

        self.registry = TargetRegistry()
        self.metrics = RLMetrics()
        self._started = self._starting = self._closing = False
        self._startup_errors: dict[str, str] = {}
        self._prewarm_t1 = 0
        self._prewarm_t2 = 0
        self._reg_lock = asyncio.Lock()
        self._reg_worker: RLSubprocessWorker | None = None

        self._t1_idle: list[RLSubprocessWorker] = []
        self._t1_cond = asyncio.Condition()
        self._t1_next_id = self._t2_next_id = 0
        self._t1_free_slots: list[int] = list(range(max(0, self.tier1_max)))
        self._t2_free_slots: list[int] = list(range(max(0, self.tier2_max)))
        heapq.heapify(self._t1_free_slots)
        heapq.heapify(self._t2_free_slots)
        self._worker_cpus: tuple[int, ...] = ()
        if hasattr(os, "sched_setaffinity"):
            allowed_mask: list[int] = []
            if hasattr(os, "sched_getaffinity"):
                try:
                    allowed_mask = sorted(os.sched_getaffinity(0))
                except OSError:
                    allowed_mask = []
            allowed_set = set(allowed_mask)
            topo = getattr(launch_spec, "topology", None)
            phys = list(getattr(topo, "physical_worker_cpus", None) or getattr(topo, "physical_cpus", ()) or ())
            smt = list(getattr(topo, "smt_worker_cpus", None) or getattr(topo, "smt_cpus", ()) or ())
            topo_cpus = [c for c in (phys + smt) if c != 0 and (not allowed_set or c in allowed_set)]
            fallback_cpus = [c for c in allowed_mask if c != 0] or allowed_mask or list(range(1, max(2, os.cpu_count() or 2)))
            self._worker_cpus = tuple(topo_cpus or fallback_cpus)

        self._t1_all: set[RLSubprocessWorker] = set()
        self._t1_burst_all: set[RLSubprocessWorker] = set()
        self._t1_burst_max = max(1, self.fast_lane_reserve)
        self._t1_spawn_lock = asyncio.Lock()
        self._t1_heavy_sem = asyncio.Semaphore(max(1, self.tier1_max - self.fast_lane_reserve))
        self._t2_idle: asyncio.Queue[RLSubprocessWorker] = asyncio.Queue()
        self._t2_all: set[RLSubprocessWorker] = set()
        self._t2_spawn_lock = asyncio.Lock()
        self._bg_tasks: set[asyncio.Task[Any]] = set()
        self._cleanup_tasks: set[asyncio.Task[Any]] = set()

    @property
    def enabled(self) -> bool:
        return self.tier1_bin is not None and self.tier2_bin is not None and self.register_bin is not None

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
        if self._closing:
            return False, "draining", ["rl_draining"]
        if self._starting:
            return False, "starting", ["rl_starting"]
        if not self._started:
            return False, "unstarted", ["rl_unstarted"]
        reasons: list[str] = []
        if not self.register_ready:
            reasons.append("rl_register_unavailable")
        if (self._prewarm_t1 > 0 or "tier1" in self._startup_errors) and self.tier1_ready == 0:
            reasons.append("rl_tier1_unavailable")
        if (self._prewarm_t2 > 0 or "tier2" in self._startup_errors) and self.tier2_ready == 0:
            reasons.append("rl_tier2_unavailable")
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
        if w.role in ("register", "tier2") and w.olean_paths:
            cand_env_id, cand_closure = await asyncio.to_thread(
                _compute_rl_env_id,
                lean_version=w.lean_version or self.lean_version,
                lean_githash=w.lean_githash,
                tier2_sha256=self._tier2_sha256,
                register_sha256=self._register_sha256,
                base_imports=self.base_imports,
                olean_paths=w.olean_paths,
                hash_cache=self._olean_hash_cache,
            )
            if not self._env_id_verified:
                self.env_id = cand_env_id
                self._olean_closure_digest = cand_closure
                self._lean_githash = w.lean_githash
                self._imported_modules_closure = frozenset(m for m, _ in w.olean_paths if m)
                self._env_id_verified = True
            elif cand_env_id != self.env_id:
                raise RLWorkerError(f"{w.role} env_id mismatch: expected={self.env_id} got={cand_env_id}")
        elif w.role == "tier1" and self._lean_githash and w.lean_githash and w.lean_githash != self._lean_githash:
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
                role="tier1", bin_path=self.tier1_bin, base_imports=self.base_imports, env=self.tier1_env, cwd=cwd,
                use_leak_env=True, use_result_fd=True, use_cancel_fd=True,
                use_bwrap=self.use_bwrap, bwrap_required=self.bwrap_required, project_dir=str(self.project_dir),
                is_burst=is_burst, worker_id=wid, slot_id=slot, load_dynlibs=self.tier1_dynlibs,
                prefix_cache_docs=self.tier1_prefix_cache_docs, cpu_affinity=self._pick_cpu(cpu_slot),
            )
        if role == "tier2":
            assert self.tier2_bin is not None
            tid = self._t2_next_id
            self._t2_next_id += 1
            slot = self._alloc_slot("tier2")
            cpu_slot = slot if slot is not None else (tid % max(1, self.tier2_max))
            return RLSubprocessWorker(
                role="tier2", bin_path=self.tier2_bin, base_imports=self.base_imports, env=self.stock_env, cwd=cwd,
                worker_id=tid, slot_id=slot, cpu_affinity=self._pick_cpu(self.tier1_max + cpu_slot),
            )
        assert self.register_bin is not None
        return RLSubprocessWorker(
            role="register", bin_path=self.register_bin, base_imports=self.base_imports, env=self.stock_env, cwd=cwd,
            use_leak_env=True, cpu_affinity=self._worker_cpus or None,
        )

    async def _push_tier1_idle(self, w: RLSubprocessWorker) -> None:
        async with self._t1_cond:
            self._t1_idle.append(w)
            self._t1_cond.notify(1)

    def _pop_best_tier1_idle_locked(self, scope_key: str) -> tuple[RLSubprocessWorker | None, list[RLSubprocessWorker]]:
        dead, alive = [], []
        for w in self._t1_idle:
            if w.is_alive:
                alive.append(w)
            else:
                dead.append(w)
        if not alive:
            self._t1_idle = []
            return None, dead
        best_idx = max(range(len(alive)), key=lambda i: (1 if alive[i].last_scope_key == scope_key else 0, _hrw_score(scope_key, alive[i].worker_id))) if scope_key else 0
        chosen = alive.pop(best_idx)
        self._t1_idle = alive
        return chosen, dead

    async def _try_spawn_pool_worker(
        self, role: str, pool: set[RLSubprocessWorker], cap: int, lock: asyncio.Lock, start_timeout: float, *, is_burst: bool = False
    ) -> RLSubprocessWorker | None:
        async with lock:
            if self._closing or len(pool) >= cap:
                return None
            w = self._new_worker(role, is_burst=is_burst)
            pool.add(w)
        try:
            await w.start(startup_timeout=start_timeout, include_olean_paths=(role == "tier2"))
            await self._verify_worker_env(w)
            self._startup_errors.pop(role, None)
            return w
        except BaseException:
            pool.discard(w)
            self._release_slot(w)
            await w.close()
            raise

    async def start(self) -> None:
        if self._started or not self.enabled:
            return
        self._started, self._starting, self._closing = True, True, False
        self._startup_errors.clear()
        self._prewarm_t1 = min(self.tier1_max, int(os.environ.get("LEAN_RL_PREWARM_TIER1", "2")))
        self._prewarm_t2 = min(self.tier2_max, int(os.environ.get("LEAN_RL_PREWARM_TIER2", "2")))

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
            tasks = [
                _boot_reg(),
                *(_boot_pool("tier1", self._t1_all, self.tier1_max, self._t1_spawn_lock, self._push_tier1_idle) for _ in range(self._prewarm_t1)),
                *(_boot_pool("tier2", self._t2_all, self.tier2_max, self._t2_spawn_lock, self._t2_idle.put) for _ in range(self._prewarm_t2)),
            ]
            await asyncio.gather(*tasks, return_exceptions=True)
        finally:
            self._starting = False

    async def close(self) -> None:
        self._closing = True
        bg = list(self._bg_tasks)
        for t in bg:
            t.cancel()
        if bg:
            await asyncio.gather(*bg, return_exceptions=True)
        self._bg_tasks.clear()
        workers = [*self._t1_all, *self._t1_burst_all, *self._t2_all, *([self._reg_worker] if self._reg_worker is not None else [])]
        self._reg_worker = None
        self._t1_all.clear()
        self._t1_burst_all.clear()
        self._t2_all.clear()
        async with self._t1_cond:
            self._t1_idle.clear()
            self._t1_cond.notify_all()
        await asyncio.gather(*(w.close() for w in workers), return_exceptions=True)
        cleanups = list(self._cleanup_tasks)
        if cleanups:
            await asyncio.gather(*cleanups, return_exceptions=True)
        self._cleanup_tasks.clear()

    async def _ensure_register_worker(self) -> RLSubprocessWorker:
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
                w, dead = self._pop_best_tier1_idle_locked(scope_key)
                if w is not None:
                    break
                if not dead:
                    if (rem := deadline - time.monotonic()) <= 0:
                        return None
                    try:
                        await asyncio.wait_for(self._t1_cond.wait(), timeout=rem)
                    except asyncio.TimeoutError:
                        return None
                    continue
            for dw in dead:
                await self._retire_tier1(dw, count_kill=False)
            if (deadline - time.monotonic()) <= 0:
                return None
        for dw in dead:
            await self._retire_tier1(dw, count_kill=False)
        return w

    async def _acquire_tier1(self, timeout: float, *, scope_key: str = "", allow_burst: bool = False) -> RLSubprocessWorker:
        async with self._t1_cond:
            w, dead = self._pop_best_tier1_idle_locked(scope_key)
        for dw in dead:
            await self._retire_tier1(dw, count_kill=False)
        if w is not None:
            return w
        start_to = min(self.startup_timeout, max(timeout, 15.0))
        if (spawn_w := await self._try_spawn_pool_worker("tier1", self._t1_all, self.tier1_max, self._t1_spawn_lock, start_to)) is not None:
            return spawn_w

        deadline = time.monotonic() + max(0.05, timeout)
        if allow_burst:
            if (w_brief := await self._wait_tier1_idle(scope_key, min(deadline, time.monotonic() + 0.25))) is not None:
                return w_brief
            if (burst_w := await self._try_spawn_pool_worker("tier1", self._t1_burst_all, self._t1_burst_max, self._t1_spawn_lock, start_to, is_burst=True)) is not None:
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
                if not w.is_burst and not self._closing:
                    self._schedule_replenish("tier1", self._t1_all, self.tier1_max, self._t1_spawn_lock, self._push_tier1_idle)

        return self._spawn_cleanup(_do_retire())

    async def _retire_tier1(self, w: RLSubprocessWorker, *, count_kill: bool = True) -> None:
        await asyncio.shield(self._retire_tier1_task(w, count_kill=count_kill))

    async def _release_tier1(self, w: RLSubprocessWorker, *, tainted: bool = False) -> None:
        if w.is_burst:
            await self._retire_tier1(w, count_kill=False)
        elif tainted or self.tier1_one_shot or not w.is_alive or w.protocol_violation or self._closing:
            await self._retire_tier1(w)
        else:
            await self._push_tier1_idle(w)

    async def _acquire_tier2(self, timeout: float) -> RLSubprocessWorker:
        while not self._t2_idle.empty():
            w = self._t2_idle.get_nowait()
            if w.is_alive:
                return w
            await self._retire_tier2(w, count_kill=False)
        start_to = min(self.startup_timeout, max(timeout, 15.0))
        if (spawn_w := await self._try_spawn_pool_worker("tier2", self._t2_all, self.tier2_max, self._t2_spawn_lock, start_to)) is not None:
            return spawn_w

        deadline = time.monotonic() + max(0.05, timeout)
        while (rem := deadline - time.monotonic()) > 0:
            try:
                w = await asyncio.wait_for(self._t2_idle.get(), timeout=rem)
            except asyncio.TimeoutError as exc:
                raise RLQueueTimeoutError("tier2_queue_timeout") from exc
            if w.is_alive:
                return w
            await self._retire_tier2(w, count_kill=False)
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
                if not self._closing:
                    self._schedule_replenish("tier2", self._t2_all, self.tier2_max, self._t2_spawn_lock, _on_t2_ready)

        return self._spawn_cleanup(_do_retire())

    async def _retire_tier2(self, w: RLSubprocessWorker, *, count_kill: bool = True) -> None:
        await asyncio.shield(self._retire_tier2_task(w, count_kill=count_kill))

    async def _flush_worker_unregisters(self, w: RLSubprocessWorker, timeout: float) -> None:
        for pid in list(w.pending_unregisters):
            resp = await w.request({"op": "unregister_target", "problem_id": pid}, timeout=min(timeout, 5.0), expected_op="unregister_target")
            if not resp.get("ok"):
                raise RLWorkerError(f"Tier-2 unregister_target failed: {resp}")
            w.pending_unregisters.discard(pid)
            w.synced_targets.pop(pid, None)

    async def _sync_target_on_tier2(
        self, w: RLSubprocessWorker, problem_id: str, spec_digest: str, spec_json: dict[str, Any], timeout: float, *, replace: bool = True, force: bool = False
    ) -> dict[str, Any] | None:
        await self._flush_worker_unregisters(w, timeout)
        if not force and w.synced_targets.get(problem_id) == spec_digest:
            return None
        resp = await w.request({"op": "register_target", "spec": spec_json, "replace": replace}, timeout=timeout, expected_op="register_target")
        if not resp.get("ok"):
            reasons = [str(r) for r in (resp.get("reasons") or [resp.get("error") or "register_target_failed"])]
            if any(r.startswith("target_already_registered:") for r in reasons):
                raise RLConflictError("; ".join(reasons))
            raise RLTargetRejectedError(f"Tier-2 register_target rejected: {reasons}")
        w.synced_targets[problem_id] = spec_digest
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

    async def register_problem(self, req: RLRegisterRequest) -> RegisteredProblem:
        if not self.enabled:
            raise RuntimeError("RL checker binaries are not built/available")
        async with self._reg_lock:
            return await self._register_problem_locked(req)

    async def _register_problem_locked(self, req: RLRegisterRequest) -> RegisteredProblem:
        if req.base_imports is not None and tuple(req.base_imports) != self.base_imports:
            raise ValueError(f"base_imports_mismatch:expected={list(self.base_imports)}:got={list(req.base_imports)}")
        allowed_axioms = list(req.allowed_axioms if req.allowed_axioms is not None else DEFAULT_ALLOWED_AXIOMS)
        for ax in allowed_axioms:
            ax_name = ax if isinstance(ax, str) else (".".join(str(p) for p in ax) if isinstance(ax, list) else "")
            if ax_name in _NEVER_ALLOWED_AXIOMS:
                raise ValueError(f"forbidden_allowed_axiom:{ax}")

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
            req_opts = normalize_effective_options(req.options if req.options is not None else raw_spec_opts)
            spec_json["options"] = req_opts

            raw_spec_axioms = spec_json.get("allowed_axioms")
            if raw_spec_axioms is not None and not isinstance(raw_spec_axioms, list):
                raise ValueError("invalid_allowed_axioms")
            if req.allowed_axioms is not None:
                req_axioms = list(req.allowed_axioms)
                if raw_spec_axioms is not None and raw_spec_axioms != req_axioms:
                    raise ValueError("spec_allowed_axioms_mismatch")
                resolved_axioms = req_axioms
            elif raw_spec_axioms is not None:
                resolved_axioms = list(raw_spec_axioms)
            else:
                resolved_axioms = list(DEFAULT_ALLOWED_AXIOMS)
            for ax in resolved_axioms:
                ax_name = ax if isinstance(ax, str) else (".".join(str(p) for p in ax) if isinstance(ax, list) else "")
                if ax_name in _NEVER_ALLOWED_AXIOMS:
                    raise ValueError(f"forbidden_allowed_axiom:{ax}")
            spec_json["allowed_axioms"] = resolved_axioms
            expected_axioms = resolved_axioms

            spec_digest = compute_spec_digest(
                base_imports=self.base_imports, spec_json=spec_json, problem_id=req.problem_id,
                options=req_opts, env_id=self.env_id,
            )
            if spec_json.get("allow_opaque") is True and not req.allow_opaque:
                raise ValueError("spec_allow_opaque_disallowed")
            spec_holes, spec_targets = spec_json.get("open_holes") or [], spec_json.get("targets") or []
            if not req.allow_def_holes and spec_holes:
                raise ValueError("def_holes_not_allowed")
            has_defn_target = any(isinstance(t, dict) and t.get("kind") in ("def", "defn", "definition") for t in spec_targets)
            if (spec_holes or has_defn_target) and any(isinstance(t, dict) and t.get("allow_negation") is True for t in spec_targets):
                raise ValueError("allow_negation_forbidden_with_holes_or_def_target")
            spec_json["spec_digest"] = spec_digest
        else:
            assert req.challenge_code is not None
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
                "op": "compile_target", "problem_id": req.problem_id, "code": parsed.line_aligned_body,
                "targets": targets_payload, "allowed_axioms": allowed_axioms, "allow_opaque": req.allow_opaque,
                "allow_def_holes": req.allow_def_holes, "options": dict(req.options or {}),
                **({"locked_defs": list(req.locked_defs)} if req.locked_defs is not None else {}),
            }
            try:
                resp = await reg_w.request(compile_req, timeout=60.0, expected_op="compile_target")
            except BaseException:
                await reg_w.close()
                self._reg_worker = None
                raise
            if not resp.get("ok"):
                raise ValueError(str(resp.get("error") or "compile_target_failed"))
            spec_json = dict(resp["spec"])
            raw_eff = resp.get("effective_options")
            req_opts = normalize_effective_options(raw_eff if isinstance(raw_eff, dict) else (req.options or {}))
            spec_json["options"] = req_opts
            spec_json["env_id"] = self.env_id
            resolved_src_axioms = list(spec_json["allowed_axioms"]) if isinstance(spec_json.get("allowed_axioms"), list) else list(allowed_axioms)
            spec_json["allowed_axioms"] = resolved_src_axioms
            expected_axioms = resolved_src_axioms
            spec_digest = compute_spec_digest(
                base_imports=self.base_imports, spec_json=spec_json, problem_id=req.problem_id,
                options=req_opts, env_id=self.env_id,
            )
            spec_json["spec_digest"] = spec_digest

        existing = self.registry.get(req.problem_id)
        if existing is not None and not req.overwrite and (existing.spec_digest != spec_digest or existing.options != req_opts):
            raise RLConflictError(f"Problem already registered with different spec: {req.problem_id}")

        t2_w = await self._acquire_tier2(timeout=30.0)
        try:
            t2_resp = await self._sync_target_on_tier2(t2_w, req.problem_id, spec_digest, spec_json, timeout=30.0, replace=True, force=True)
        except (RLTargetRejectedError, RLConflictError):
            await (self._t2_idle.put(t2_w) if (t2_w.is_alive and not t2_w.protocol_violation) else self._retire_tier2(t2_w))
            raise
        except BaseException:
            self._retire_tier2_task(t2_w)
            raise
        else:
            await self._t2_idle.put(t2_w)

        assert t2_resp is not None
        raw_t2_axioms = t2_resp["allowed_axioms"] if "allowed_axioms" in t2_resp else expected_axioms
        t2_axioms_tuple = tuple(str(x) for x in raw_t2_axioms)
        if len(t2_axioms_tuple) != len(expected_axioms):
            raise RLProtocolError(f"Tier-2 allowed_axioms count mismatch: expected={expected_axioms} got={list(t2_axioms_tuple)}")
        prob = RegisteredProblem(
            problem_id=req.problem_id, spec_digest=spec_digest, base_imports=self.base_imports,
            targets=tuple(t2_resp.get("targets") or ()),
            locked_defs=tuple(str(x) for x in (t2_resp.get("locked_defs") or ())),
            open_holes=tuple(str(x) for x in (t2_resp.get("open_holes") or ())),
            has_def_holes=bool(t2_resp.get("has_def_holes", False)),
            allowed_axioms=t2_axioms_tuple,
            allow_opaque=bool(t2_resp.get("allow_opaque", req.allow_opaque)),
            spec_json=spec_json, options=req_opts, env_id=self.env_id,
        )
        try:
            self.registry.put(prob, overwrite=req.overwrite)
        except KeyError as exc:
            raise RLConflictError(str(exc)) from exc
        self.metrics.register_total += 1
        return prob

    async def _run_tier2_with_retry(
        self, *, prob: RegisteredProblem, export_obj: dict[str, Any] | None = None,
        raw_export_str: str | None = None, timeout: float, max_heartbeats: int, max_rec_depth: int,
    ) -> tuple[RLOutcome, list[str], list[str], float]:
        self.metrics.tier2_checks_total += 1
        attempts = 0
        while True:
            attempts += 1
            try:
                w = await self._acquire_tier2(timeout=self.queue_timeout)
            except RLQueueTimeoutError as exc:
                return "infra_error", [str(exc)], [], 0.0
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                if attempts < 2 and not self._closing:
                    self.metrics.tier2_retries_total += 1
                    continue
                return "infra_error", [f"tier2_unavailable:{exc}"], [], 0.0

            t2_start = time.perf_counter()
            w_owned: RLSubprocessWorker | None = w
            try:
                await self._sync_target_on_tier2(w_owned, prob.problem_id, prob.spec_digest, prob.spec_json, timeout=min(timeout, 15.0), replace=True)
                payload: dict[str, Any] = {
                    "op": "check_delta", "problem_id": prob.problem_id, "spec_digest": prob.spec_digest,
                    "max_heartbeats": max_heartbeats, "max_rec_depth": max_rec_depth,
                    **({"raw_export_str": raw_export_str} if raw_export_str is not None else {"export": export_obj}),
                }
                resp = await w_owned.request(payload, timeout=timeout, expected_op="check_delta")
                t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                w_rel, w_owned = w_owned, None
                self._t2_idle.put_nowait(w_rel)

                raw_status = str(resp.get("status", ""))
                reasons = [str(r) for r in (resp.get("reasons") or [])]
                axioms = [str(a) for a in (resp.get("axioms") or [])]
                if resp.get("ok") is True and raw_status == "accepted" and resp.get("problem_id") == prob.problem_id and resp.get("spec_digest") == prob.spec_digest:
                    return "accepted", [], axioms, t2_ms
                if raw_status in ("rejected", "invalid_export", "resource_limit"):
                    return raw_status, reasons or [raw_status], axioms, t2_ms  # type: ignore[return-value]
                return "invalid_export", reasons or ["unexpected_tier2_status"], [], t2_ms
            except BaseException as exc:
                t2_ms = round((time.perf_counter() - t2_start) * 1000.0, 3)
                if w_owned is not None:
                    w_ret, w_owned = w_owned, None
                    if isinstance(exc, asyncio.CancelledError):
                        self._retire_tier2_task(w_ret)
                    else:
                        await self._retire_tier2(w_ret)
                if isinstance(exc, asyncio.CancelledError):
                    raise
                if isinstance(exc, asyncio.TimeoutError):
                    return "resource_limit", ["tier2_timeout"], [], t2_ms
                if isinstance(exc, RLProtocolError):
                    self.metrics.protocol_violations_total += 1
                    return "invalid_export", [str(exc)], [], t2_ms
                if isinstance(exc, Exception) and attempts < 2 and not self._closing:
                    self.metrics.tier2_retries_total += 1
                    continue
                if isinstance(exc, Exception):
                    return "infra_error", [f"tier2_unavailable:{exc}"], [], t2_ms
                raise
            finally:
                if w_owned is not None:
                    self._retire_tier2_task(w_owned)
                    w_owned = None

    def _finish_item(
        self, cand_id: str, status: RLOutcome, stage: str, reasons: list[str], *,
        t0: float | None = None, total_ms: float = 0.0, tier1_ms: float = 0.0, tier2_ms: float = 0.0,
        axioms: list[str] | None = None, heartbeats: int | None = None, messages: list[dict[str, Any]] | None = None,
    ) -> RLCheckItemResult:
        self.metrics.record_outcome(status)
        verified = status == "accepted"
        eff_total = (time.perf_counter() - t0) * 1000.0 if t0 is not None else total_ms
        return RLCheckItemResult(
            id=cand_id, status=status, verified=verified, reward=1.0 if verified else 0.0,
            stage=stage, reasons=reasons, axioms=(axioms or []) if verified else [],  # type: ignore[arg-type]
            tier1_ms=round(tier1_ms, 3), tier2_ms=round(tier2_ms, 3), total_ms=round(eff_total, 3),
            heartbeats=heartbeats, messages=messages,
        )

    def _note_tier2_reject_alarm(self, prob_id: str, cand_id: str, status: str, reasons: list[str]) -> None:
        self.metrics.tier1_accepted_tier2_rejected_total += 1
        logger.warning("[RL-ALARM] tier1_accepted_tier2_rejected problem_id={} id={} status={} reasons={}", prob_id, cand_id, status, reasons)

    async def check_candidate(self, prob: RegisteredProblem, cand: RLCandidateIn, req: RLCheckRequest) -> RLCheckItemResult:
        t0 = time.perf_counter()
        if cand.raw_export is not None:
            if not self.allow_raw_export:
                return self._finish_item(cand.id, "rejected", "broker", ["raw_export_disabled"], t0=t0)

            def _reject_raw(reason: str) -> RLCheckItemResult:
                if cand.simulate_tier1_pass:
                    self.metrics.tier1_accepted_tier2_rejected_total += 1
                return self._finish_item(cand.id, "invalid_export", "tier2", [reason], t0=t0)

            use_export_obj: dict[str, Any] | None = None
            use_raw_str: str | None = None
            if isinstance(cand.raw_export, str):
                if len(cand.raw_export.encode("utf-8")) > MAX_EXPORT_BYTES or len(dumps_bytes(cand.raw_export)) > MAX_FRAME_BYTES - 4096:
                    return _reject_raw("export_too_large")
                use_raw_str = cand.raw_export
            else:
                raw_bytes = dumps_bytes(cand.raw_export)
                if len(raw_bytes) > MAX_EXPORT_BYTES:
                    return _reject_raw("export_too_large")
                raw_str = raw_bytes.decode("utf-8")
                if len(dumps_bytes(raw_str)) <= MAX_FRAME_BYTES - 4096:
                    use_raw_str = raw_str
                elif _json_depth_exceeds(cand.raw_export, 64):
                    return _reject_raw("json_nesting_too_deep")
                else:
                    use_export_obj = cand.raw_export

            status, reasons, axioms, t2_ms = await self._run_tier2_with_retry(
                prob=prob, export_obj=use_export_obj, raw_export_str=use_raw_str,
                timeout=req.tier2_timeout, max_heartbeats=req.tier2_max_heartbeats, max_rec_depth=req.tier2_max_rec_depth,
            )
            if status in ("rejected", "invalid_export") and cand.simulate_tier1_pass:
                self._note_tier2_reject_alarm(prob.problem_id, cand.id, status, reasons)
            return self._finish_item(cand.id, status, "tier2", reasons, t0=t0, tier2_ms=t2_ms, axioms=axioms)

        assert cand.code is not None
        parsed = parse_lean_snippet(cand.code)
        if (imp_err := self._validate_candidate_imports(parsed, prob)) is not None:
            self.metrics.tier1_fast_rejects_total += 1
            return self._finish_item(cand.id, "rejected", "broker", [imp_err], t0=t0)
        merged_opts, opt_err = _sanitize_candidate_options(prob.options, cand.options, req.max_heartbeats)
        if opt_err is not None:
            self.metrics.tier1_fast_rejects_total += 1
            return self._finish_item(cand.id, "rejected", "broker", [opt_err], t0=t0)

        scope_key = f"{prob.problem_id}:{prob.spec_digest}"
        tainted = _is_tainted(cand.code)
        heavy = _is_heavy(cand.code, cand.options, tainted=tainted)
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
                return self._finish_item(cand.id, "infra_error", "broker", [str(exc)], t0=t0)
            if isinstance(exc, Exception):
                return self._finish_item(cand.id, "infra_error", "broker", [f"tier1_spawn_failed:{exc}"], t0=t0)
            raise

        t1_start = time.perf_counter()
        w_owned: RLSubprocessWorker | None = w1
        try:
            try:
                t1_resp = await w_owned.request(
                    {
                        "op": "elab_export", "code": parsed.line_aligned_body, "target_names": prob.target_names,
                        "options": merged_opts, "max_heartbeats": req.max_heartbeats,
                        "scope_key": scope_key, "prefix_cache": not req.bypass_cache,
                    },
                    timeout=req.timeout, max_rss_kb=self.tier1_max_rss_kb, expected_op="elab_export",
                )
            except BaseException as exc:
                t1_ms = (time.perf_counter() - t1_start) * 1000.0
                if isinstance(exc, asyncio.TimeoutError) and not tainted and not self.tier1_one_shot and not w_owned.is_burst:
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
                    return self._finish_item(cand.id, "resource_limit", "tier1", ["tier1_timeout"], t0=t0, tier1_ms=t1_ms)
                if isinstance(exc, RLMemoryLimitError):
                    return self._finish_item(cand.id, "resource_limit", "tier1", [f"tier1_memory_limit:{exc}"], t0=t0, tier1_ms=t1_ms)
                if isinstance(exc, RLProtocolError):
                    self.metrics.protocol_violations_total += 1
                    return self._finish_item(cand.id, "invalid_export", "tier1", [f"tier1_protocol_violation:{exc}"], t0=t0, tier1_ms=t1_ms)
                if isinstance(exc, Exception):
                    err_s = str(exc)
                    if "rc=-9" in err_s or "rc=137" in err_s:
                        return self._finish_item(cand.id, "resource_limit", "tier1", [f"tier1_oom_or_killed:{err_s}"], t0=t0, tier1_ms=t1_ms)
                    return self._finish_item(cand.id, "rejected", "tier1", [f"tier1_worker_crash:{err_s}"], t0=t0, tier1_ms=t1_ms)
                raise
            else:
                t1_ms = (time.perf_counter() - t1_start) * 1000.0
                eff_tainted = tainted or bool(t1_resp.get("tainted"))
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
        hb = t1_resp.get("heartbeats") if isinstance(t1_resp.get("heartbeats"), int) else None
        if t1_resp.get("resource_limit") is True:
            self.metrics.tier1_fast_rejects_total += 1
            return self._finish_item(cand.id, "resource_limit", "tier1", [str(t1_resp.get("fast_reject_reason") or "tier1_resource_limit")], t0=t0, tier1_ms=t1_ms, heartbeats=hb, messages=msgs)
        if exp_err := t1_resp.get("export_error"):
            return self._finish_item(cand.id, "invalid_export", "tier1", [str(exp_err)], t0=t0, tier1_ms=t1_ms, heartbeats=hb, messages=msgs)
        if not t1_resp.get("tier1_passed"):
            self.metrics.tier1_fast_rejects_total += 1
            return self._finish_item(cand.id, "rejected", "tier1", [str(t1_resp.get("fast_reject_reason") or "tier1_rejected")], t0=t0, tier1_ms=t1_ms, heartbeats=hb, messages=msgs)
        if not isinstance(export_obj := t1_resp.get("export"), dict):
            self.metrics.tier1_accepted_tier2_rejected_total += 1
            return self._finish_item(cand.id, "invalid_export", "tier2", ["missing_tier1_export"], t0=t0, tier1_ms=t1_ms, heartbeats=hb, messages=msgs)

        status, reasons, axioms, t2_ms = await self._run_tier2_with_retry(
            prob=prob, export_obj=export_obj, timeout=req.tier2_timeout,
            max_heartbeats=req.tier2_max_heartbeats, max_rec_depth=req.tier2_max_rec_depth,
        )
        if status in ("rejected", "invalid_export"):
            self._note_tier2_reject_alarm(prob.problem_id, cand.id, status, reasons)
        return self._finish_item(cand.id, status, "tier2", reasons, t0=t0, tier1_ms=t1_ms, tier2_ms=t2_ms, axioms=axioms, heartbeats=hb, messages=msgs)

    async def check_batch(self, req: RLCheckRequest) -> tuple[RegisteredProblem, list[RLCheckItemResult]]:
        if not self.enabled:
            raise RuntimeError("RL checker binaries are not built/available")
        if (prob := self.registry.get(req.problem_id)) is None:
            raise KeyError(f"Unknown problem_id: {req.problem_id}")
        if os.environ.get("LEAN_RL_REQUIRE_SPEC_DIGEST", "0") == "1" and not req.expected_spec_digest:
            raise RLConflictError("missing_expected_spec_digest")
        if req.expected_spec_digest and req.expected_spec_digest != prob.spec_digest:
            raise RLConflictError(f"spec_digest_mismatch:expected={req.expected_spec_digest}:actual={prob.spec_digest}")

        n = len(req.candidates)
        batch_sem = asyncio.Semaphore(max(2, self.tier1_max * 2))

        async def _run_item(c: RLCandidateIn) -> RLCheckItemResult:
            async with batch_sem:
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
                out.append(self._finish_item(req.candidates[idx].id, "infra_error", "broker", [f"internal_error:{res}"]))
            else:
                out.append(res)
        return prob, out

    async def delete_problem(self, problem_id: str) -> bool:
        if not self.registry.delete(problem_id):
            return False
        for w in list(self._t2_all):
            w.synced_targets.pop(problem_id, None)
            w.pending_unregisters.add(problem_id)
        for _ in range(self._t2_idle.qsize()):
            try:
                w = self._t2_idle.get_nowait()
            except asyncio.QueueEmpty:
                break
            if not w.is_alive:
                await self._retire_tier2(w, count_kill=False)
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
        return {
            "enabled": self.enabled, "ready": rl_ready, "state": rl_state, "degraded_reasons": rl_reasons,
            "env_id": self.env_id, "env_id_verified": self._env_id_verified,
            "base_imports": list(self.base_imports), "registered_targets": len(self.registry),
            "register_ready": self.register_ready,
            "tier1_ready": t1_live, "tier1_max": self.tier1_max,
            "tier2_ready": t2_live, "tier2_max": self.tier2_max,
            "roles": {
                "register": {"live": int(self.register_ready), "error": self._startup_errors.get("register")},
                "tier1": {"live": t1_live, "idle": t1_idle, "checked_out": max(0, t1_live - t1_idle), "max": self.tier1_max, "error": self._startup_errors.get("tier1")},
                "tier2": {"live": t2_live, "idle": t2_idle, "checked_out": max(0, t2_live - t2_idle), "max": self.tier2_max, "error": self._startup_errors.get("tier2")},
            },
            "worker_cpus": list(self._worker_cpus),
            "checks_total": m.checks_total, "register_total": m.register_total,
            "tier1_fast_rejects_total": m.tier1_fast_rejects_total, "tier2_checks_total": m.tier2_checks_total,
            "tier1_accepted_tier2_rejected_total": m.tier1_accepted_tier2_rejected_total,
            "tier1_kills_total": m.tier1_kills_total, "tier2_kills_total": m.tier2_kills_total,
            "tier2_respawns_total": m.tier2_respawns_total, "tier2_retries_total": m.tier2_retries_total,
            "protocol_violations_total": m.protocol_violations_total, "outcomes": dict(m.outcomes),
        }
