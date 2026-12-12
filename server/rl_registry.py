"""Version-fenced `TargetRegistry` with optional content-addressed disk persistence and HMAC receipts."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from enum import Enum
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import time
from typing import Any, Mapping

from .rl_models import DEFAULT_ALLOWED_AXIOMS

_OPT_SEG_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
_ALLOWED_REG_OPT_EXACT = frozenset({
    "autoImplicit",
    "relaxedAutoImplicit",
    "maxHeartbeats",
    "maxRecDepth",
    "Elab.async",
    "debug.skipKernelTC",
    "warn.sorry",
})
_ALLOWED_REG_OPT_PREFIXES = ("linter.", "pp.", "synthInstance.", "tactic.")
_BOOL_OPT_EXACT = frozenset({
    "autoImplicit",
    "relaxedAutoImplicit",
    "Elab.async",
    "debug.skipKernelTC",
    "warn.sorry",
})
_NAT_OPT_EXACT = frozenset({
    "maxHeartbeats",
    "maxRecDepth",
    "synthInstance.maxHeartbeats",
    "synthInstance.maxSize",
    "pp.maxSteps",
    "pp.maxDepth",
    "pp.deepTerms.threshold",
    "pp.Raw.maxDepth",
})
_SAFE_PROBLEM_FILE_RE = re.compile(r"^[A-Za-z0-9_.-]{1,128}$")
_SAFE_DIGEST_FILE_RE = re.compile(r"^b2b128_[0-9a-f]{32}$")


class ProblemState(str, Enum):
    ACTIVE = "active"
    SUPERSEDED = "superseded"
    DELETED = "deleted"


def _is_digits_nat(s: str) -> bool:
    return bool(s) and len(s) <= 20 and all("0" <= c <= "9" for c in s)


def _seg_needs_guillemets(s: str) -> bool:
    return (
        not s
        or s == "[anonymous]"
        or _is_digits_nat(s)
        or any(c in ".«»#" or c.isspace() for c in s)
    )


def _parse_name_parts_strict(raw: Any) -> list[tuple[str, str | int]]:
    if isinstance(raw, str):
        if not raw or raw == "[anonymous]":
            return []
        parts: list[tuple[str, str | int]] = []
        i, n = 0, len(raw)
        expect_seg = True
        while i < n:
            expect_seg = False
            if raw[i] == "«":
                i += 1
                start = i
                closed = False
                while i < n:
                    if raw[i] == "»":
                        closed = True
                        seg = raw[start:i]
                        i += 1
                        break
                    i += 1
                if not closed:
                    raise ValueError(f"unterminated_guillemet_name:{raw}")
                parts.append(("s", seg))
                if i < n:
                    if raw[i] != ".":
                        raise ValueError(f"invalid_name_separator:{raw}")
                    i += 1
                    expect_seg = True
            else:
                start = i
                while i < n and raw[i] != ".":
                    if raw[i] in ("«", "»"):
                        raise ValueError(f"unexpected_guillemet_in_name:{raw}")
                    i += 1
                seg = raw[start:i]
                if not seg:
                    raise ValueError(f"empty_name_segment:{raw}")
                if _is_digits_nat(seg):
                    parts.append(("n", int(seg)))
                else:
                    parts.append(("s", seg))
                if i < n:
                    i += 1
                    expect_seg = True
        if expect_seg:
            raise ValueError(f"trailing_dot_in_name:{raw}")
        return parts
    if isinstance(raw, list):
        out: list[tuple[str, str | int]] = []
        for el in raw:
            if isinstance(el, str):
                out.append(("s", el))
            elif isinstance(el, int) and not isinstance(el, bool) and el >= 0:
                out.append(("n", el))
            elif isinstance(el, dict) and isinstance(ds := el.get("num"), str) and ds.isdigit():
                out.append(("n", int(ds)))
            else:
                raise ValueError(f"invalid_name_component:{el!r}")
        return out
    raise ValueError(f"invalid_name_json:{raw!r}")


def canonicalize_lean_name(raw: Any) -> str:
    parts = _parse_name_parts_strict(raw)
    if not parts:
        return "[anonymous]"
    formatted: list[str] = []
    for kind, val in parts:
        if kind == "n":
            formatted.append(str(val))
        else:
            s = str(val)
            formatted.append(f"«{s}»" if _seg_needs_guillemets(s) else s)
    return ".".join(formatted)


def canonicalize_allowed_axioms(raw_axioms: Any) -> list[str]:
    if raw_axioms is None:
        items = list(DEFAULT_ALLOWED_AXIOMS)
    elif isinstance(raw_axioms, (list, tuple)):
        items = list(raw_axioms)
    else:
        raise ValueError("invalid_allowed_axioms")
    canon_set: set[str] = set()
    for item in items:
        nm = canonicalize_lean_name(item)
        if not nm or nm == "[anonymous]":
            raise ValueError("anonymous_allowed_axiom")
        canon_set.add(nm)
    return sorted(canon_set)


def validate_option_entry(k: Any, v: Any) -> tuple[str, bool | int | str]:
    if not isinstance(k, str) or not k or k.strip() != k or k.startswith(".") or k.endswith("."):
        raise ValueError(f"invalid_option_key:{k}")
    if any(not _OPT_SEG_RE.match(seg) for seg in k.split(".")):
        raise ValueError(f"invalid_option_key:{k}")
    if k not in _ALLOWED_REG_OPT_EXACT and not k.startswith(_ALLOWED_REG_OPT_PREFIXES):
        raise ValueError(f"forbidden_option:{k}")
    if k in _BOOL_OPT_EXACT or k.startswith("linter."):
        if not isinstance(v, bool):
            raise ValueError(f"invalid_option_type:{k}:expected_bool")
        return k, v
    if k in _NAT_OPT_EXACT:
        if isinstance(v, bool) or not isinstance(v, int) or v < 0:
            raise ValueError(f"invalid_option_type:{k}:expected_nat")
        if k == "maxRecDepth" and v < 1:
            raise ValueError(f"invalid_option_value:{k}")
        return k, v
    if isinstance(v, bool):
        return k, v
    if isinstance(v, int):
        if v < 0:
            raise ValueError(f"invalid_option_value:{k}")
        return k, v
    if isinstance(v, str):
        return k, v
    raise ValueError(f"invalid_option_value:{k}")


@dataclass(frozen=True, slots=True)
class RegisteredProblem:
    problem_id: str
    spec_digest: str
    base_imports: tuple[str, ...]
    targets: tuple[dict[str, Any], ...]
    locked_defs: tuple[str, ...]
    open_holes: tuple[str, ...]
    has_def_holes: bool
    allowed_axioms: tuple[str, ...]
    allow_opaque: bool
    spec_json: dict[str, Any]
    options: dict[str, Any] = field(default_factory=dict)
    env_id: str = ""
    revision: int = 1
    registered_at: float = field(default_factory=time.time)

    @property
    def target_names(self) -> list[Any]:
        return [t.get("name_parts") or str(t["name"]) for t in self.targets]

    def to_summary(self) -> dict[str, Any]:
        return {
            "problem_id": self.problem_id,
            "spec_digest": self.spec_digest,
            "revision": self.revision,
            "env_id": self.env_id,
            "base_imports": list(self.base_imports),
            "targets": list(self.targets),
            "locked_defs": list(self.locked_defs),
            "open_holes": list(self.open_holes),
            "has_def_holes": self.has_def_holes,
            "allowed_axioms": list(self.allowed_axioms),
            "allow_opaque": self.allow_opaque,
            "options": dict(self.options),
        }

    def to_persisted_dict(self) -> dict[str, Any]:
        return {
            "schema": "lean_rl_registered_problem/1",
            **self.to_summary(),
            "spec_json": self.spec_json,
            "registered_at": self.registered_at,
        }

    @classmethod
    def from_persisted_dict(
        cls,
        raw: Mapping[str, Any],
        *,
        expected_env_id: str,
        expected_base_imports: tuple[str, ...],
    ) -> "RegisteredProblem":
        if not isinstance(raw, Mapping):
            raise ValueError("invalid_persisted_record")
        pid = str(raw.get("problem_id") or "")
        digest = str(raw.get("spec_digest") or "")
        env_id = str(raw.get("env_id") or "")
        if not pid or not digest:
            raise ValueError("missing_persisted_problem_id_or_digest")
        if expected_env_id and env_id != expected_env_id:
            raise ValueError(f"persisted_env_id_mismatch:expected={expected_env_id}:got={env_id}")
        raw_imports = tuple(str(x) for x in (raw.get("base_imports") or ()))
        if expected_base_imports and raw_imports != expected_base_imports:
            raise ValueError("persisted_base_imports_mismatch")
        spec_json = raw.get("spec_json")
        if not isinstance(spec_json, dict):
            raise ValueError("missing_persisted_spec_json")
        norm_opts = normalize_effective_options(raw.get("options") if isinstance(raw.get("options"), Mapping) else spec_json.get("options"))
        recomputed = compute_spec_digest(
            base_imports=raw_imports,
            spec_json=spec_json,
            problem_id=pid,
            options=norm_opts,
            env_id=env_id,
        )
        if recomputed != digest:
            raise ValueError(f"persisted_spec_digest_tampered:expected={digest}:recomputed={recomputed}")
        canon_axioms = tuple(canonicalize_allowed_axioms(raw.get("allowed_axioms", spec_json.get("allowed_axioms"))))
        return cls(
            problem_id=pid,
            spec_digest=digest,
            base_imports=raw_imports,
            targets=tuple(dict(t) for t in (raw.get("targets") or ()) if isinstance(t, Mapping)),
            locked_defs=tuple(str(x) for x in (raw.get("locked_defs") or ())),
            open_holes=tuple(str(x) for x in (raw.get("open_holes") or ())),
            has_def_holes=bool(raw.get("has_def_holes", False)),
            allowed_axioms=canon_axioms,
            allow_opaque=bool(raw.get("allow_opaque", False)),
            spec_json=dict(spec_json),
            options=norm_opts,
            env_id=env_id,
            revision=max(1, int(raw.get("revision") or 1)),
            registered_at=float(raw.get("registered_at") or time.time()),
        )


@dataclass(slots=True)
class ProblemVersionEntry:
    problem_id: str
    revision: int
    state: ProblemState
    problem: RegisteredProblem | None


def normalize_effective_options(raw_opts: Mapping[str, Any] | None) -> dict[str, Any]:
    opts: dict[str, Any] = {"autoImplicit": False}
    if raw_opts is not None:
        if not isinstance(raw_opts, Mapping):
            raise ValueError("invalid_options_object")
        for raw_k, raw_v in raw_opts.items():
            k, v = validate_option_entry(raw_k, raw_v)
            opts[k] = v
    opts["Elab.async"] = False
    opts["debug.skipKernelTC"] = False
    if "warn.sorry" in opts:
        opts["warn.sorry"] = True
    return {k: opts[k] for k in sorted(opts)}


def compute_spec_digest(
    *,
    base_imports: list[str] | tuple[str, ...],
    spec_json: dict[str, Any],
    problem_id: str | None = None,
    options: Mapping[str, Any] | None = None,
    env_id: str | None = None,
) -> str:
    raw_ao, raw_hh = spec_json.get("allow_opaque"), spec_json.get("has_def_holes")
    if raw_ao is not None and not isinstance(raw_ao, bool):
        raise ValueError("invalid_allow_opaque")
    if raw_hh is not None and not isinstance(raw_hh, bool):
        raise ValueError("invalid_has_def_holes")
    open_holes = spec_json.get("open_holes") or []
    if raw_hh is True and not open_holes:
        raise ValueError("inconsistent_has_def_holes")
    norm_axioms = canonicalize_allowed_axioms(spec_json.get("allowed_axioms"))
    raw_opts = options if options is not None else spec_json.get("options")
    norm_opts = normalize_effective_options(raw_opts)
    eff_env_id = str((env_id if env_id is not None else spec_json.get("env_id", "")) or "")
    canonical = {
        "protocol": str(spec_json.get("protocol", "")),
        "env_id": eff_env_id,
        "problem_id": str((problem_id if problem_id is not None else spec_json.get("problem_id", "")) or ""),
        "base_imports": list(base_imports),
        "options": norm_opts,
        "names": spec_json.get("names", []),
        "levels": spec_json.get("levels", []),
        "exprs": spec_json.get("exprs", []),
        "targets": spec_json.get("targets", []),
        "locked_defs": spec_json.get("locked_defs", []),
        "open_holes": open_holes,
        "has_def_holes": bool(open_holes),
        "allowed_axioms": norm_axioms,
        "allow_opaque": bool(raw_ao) if raw_ao is not None else False,
    }
    raw = json.dumps(canonical, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return "b2b128:" + hashlib.blake2b(raw, digest_size=16).hexdigest()


def build_rl_receipt(
    *,
    secret_key: str,
    env_id: str,
    problem_id: str,
    spec_digest: str,
    candidate_id: str,
    status: str,
    verified: bool,
    reward: float | None,
    reward_eligible: bool,
    source_sha256: str | None,
    delta_sha256: str | None,
    axioms: list[str],
    matched_polarities: dict[str, str],
    tier2_binary_sha256: str,
    tier2_heartbeats: int | None,
) -> dict[str, Any]:
    body: dict[str, Any] = {
        "schema": "lean_rl_receipt/1",
        "env_id": env_id,
        "problem_id": problem_id,
        "spec_digest": spec_digest,
        "candidate_id": candidate_id,
        "status": status,
        "verified": verified,
        "reward": reward,
        "reward_eligible": reward_eligible,
        "source_sha256": source_sha256,
        "delta_sha256": delta_sha256,
        "axioms": list(axioms),
        "matched_polarities": dict(matched_polarities),
        "tier2_binary_sha256": tier2_binary_sha256,
        "tier2_heartbeats": tier2_heartbeats,
    }
    canonical = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    mac = hmac.new(secret_key.encode("utf-8"), canonical, hashlib.sha256).hexdigest()
    return {**body, "hmac_sha256": mac}


def verify_rl_receipt(receipt: Mapping[str, Any], secret_key: str) -> bool:
    if not secret_key or not isinstance(receipt, Mapping):
        return False
    provided_mac = receipt.get("hmac_sha256")
    if not isinstance(provided_mac, str) or len(provided_mac) != 64:
        return False
    body = {k: v for k, v in receipt.items() if k != "hmac_sha256"}
    canonical = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    expected_mac = hmac.new(secret_key.encode("utf-8"), canonical, hashlib.sha256).hexdigest()
    return hmac.compare_digest(provided_mac, expected_mac)


def _problem_filename(problem_id: str) -> str:
    if (
        _SAFE_PROBLEM_FILE_RE.match(problem_id)
        and problem_id not in (".", "..")
        and not problem_id.startswith(("b2b128_", "pid_"))
    ):
        return f"{problem_id}.json"
    dig = hashlib.sha256(problem_id.encode("utf-8")).hexdigest()[:32]
    return f"pid_{dig}.json"


def _digest_filename(spec_digest: str) -> str | None:
    norm = spec_digest.replace(":", "_")
    if _SAFE_DIGEST_FILE_RE.match(norm):
        return f"{norm}.json"
    return None


def _atomic_write_json(target: Path, payload: Mapping[str, Any]) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    tmp = target.with_name(f".{target.name}.{os.getpid()}.{time.time_ns()}.tmp")
    try:
        tmp.write_bytes(raw)
        os.replace(tmp, target)
    finally:
        if tmp.exists():
            try:
                tmp.unlink()
            except OSError:
                pass


class TargetRegistry:
    def __init__(self, persist_dir: str | Path | None = None) -> None:
        self._entries: dict[str, ProblemVersionEntry] = {}
        self._global_rev: int = 0
        self.persist_dir: Path | None = Path(persist_dir).resolve() if persist_dir else None

    def _next_revision(self, floor: int = 0) -> int:
        self._global_rev = max(self._global_rev + 1, floor)
        return self._global_rev

    def persist_problem(self, problem: RegisteredProblem) -> None:
        if self.persist_dir is None:
            return
        data = problem.to_persisted_dict()
        if df := _digest_filename(problem.spec_digest):
            _atomic_write_json(self.persist_dir / df, data)
        _atomic_write_json(self.persist_dir / _problem_filename(problem.problem_id), data)

    def unpersist_problem(self, problem_id: str) -> None:
        if self.persist_dir is None:
            return
        pfile = self.persist_dir / _problem_filename(problem_id)
        try:
            pfile.unlink(missing_ok=True)
        except OSError:
            pass

    def put(self, problem: RegisteredProblem, *, overwrite: bool = False, persist: bool = True) -> RegisteredProblem:
        entry = self._entries.get(problem.problem_id)
        if entry is not None and entry.state == ProblemState.ACTIVE and entry.problem is not None:
            existing = entry.problem
            same_spec = existing.spec_digest == problem.spec_digest and existing.options == problem.options
            if not overwrite and not same_spec:
                raise KeyError(f"Problem already registered with different spec: {problem.problem_id}")
            if same_spec and not overwrite:
                if persist:
                    self.persist_problem(existing)
                return existing
        rev = self._next_revision(problem.revision)
        versioned = replace(problem, revision=rev)
        if persist:
            self.persist_problem(versioned)
        self._entries[problem.problem_id] = ProblemVersionEntry(
            problem_id=problem.problem_id,
            revision=rev,
            state=ProblemState.ACTIVE,
            problem=versioned,
        )
        return versioned

    def get(self, problem_id: str) -> RegisteredProblem | None:
        entry = self._entries.get(problem_id)
        if entry is not None and entry.state == ProblemState.ACTIVE:
            return entry.problem
        return None

    def get_state(self, problem_id: str) -> ProblemState | None:
        entry = self._entries.get(problem_id)
        return entry.state if entry is not None else None

    def get_version_entry(self, problem_id: str) -> ProblemVersionEntry | None:
        return self._entries.get(problem_id)

    def is_current(self, problem_id: str, revision: int) -> bool:
        entry = self._entries.get(problem_id)
        return bool(entry is not None and entry.state == ProblemState.ACTIVE and entry.revision == revision)

    def delete(self, problem_id: str) -> bool:
        deleted, _ = self.delete_versioned(problem_id)
        return deleted

    def delete_versioned(self, problem_id: str) -> tuple[bool, int]:
        entry = self._entries.get(problem_id)
        had_disk = False
        if self.persist_dir is not None:
            pfile = self.persist_dir / _problem_filename(problem_id)
            if pfile.is_file():
                had_disk = True
                self.unpersist_problem(problem_id)
        if (entry is None or entry.state != ProblemState.ACTIVE) and not had_disk:
            return False, (entry.revision if entry is not None else 0)
        rev = self._next_revision()
        self.unpersist_problem(problem_id)
        self._entries[problem_id] = ProblemVersionEntry(
            problem_id=problem_id,
            revision=rev,
            state=ProblemState.DELETED,
            problem=None,
        )
        return True, rev

    def load_persisted_problems(
        self,
        *,
        expected_env_id: str,
        expected_base_imports: tuple[str, ...],
    ) -> list[RegisteredProblem]:
        if self.persist_dir is None or not self.persist_dir.is_dir():
            return []
        loaded: list[RegisteredProblem] = []
        for path in sorted(self.persist_dir.glob("*.json")):
            stem = path.stem
            if stem.startswith(".") or _SAFE_DIGEST_FILE_RE.match(stem):
                continue
            try:
                raw = json.loads(path.read_text(encoding="utf-8"))
                prob = RegisteredProblem.from_persisted_dict(
                    raw,
                    expected_env_id=expected_env_id,
                    expected_base_imports=expected_base_imports,
                )
                loaded.append(prob)
            except (OSError, ValueError, json.JSONDecodeError):
                continue
        return loaded

    def load_persisted_single(
        self,
        problem_id: str,
        *,
        expected_spec_digest: str | None = None,
        expected_env_id: str,
        expected_base_imports: tuple[str, ...],
    ) -> RegisteredProblem | None:
        if self.persist_dir is None or not self.persist_dir.is_dir():
            return None
        pfile = self.persist_dir / _problem_filename(problem_id)
        cands: list[Path] = []
        if pfile.is_file():
            cands.append(pfile)
        elif self.get_state(problem_id) != ProblemState.DELETED and expected_spec_digest:
            if (df := _digest_filename(expected_spec_digest)) and (dpath := self.persist_dir / df).is_file():
                cands.append(dpath)
        for cand in cands:
            try:
                raw = json.loads(cand.read_text(encoding="utf-8"))
                prob = RegisteredProblem.from_persisted_dict(
                    raw,
                    expected_env_id=expected_env_id,
                    expected_base_imports=expected_base_imports,
                )
                if prob.problem_id == problem_id:
                    return prob
            except (OSError, ValueError, json.JSONDecodeError):
                continue
        return None

    def list_summaries(self) -> list[dict[str, Any]]:
        return [
            e.problem.to_summary()
            for e in self._entries.values()
            if e.state == ProblemState.ACTIVE and e.problem is not None
        ]

    def __len__(self) -> int:
        return sum(1 for e in self._entries.values() if e.state == ProblemState.ACTIVE and e.problem is not None)
