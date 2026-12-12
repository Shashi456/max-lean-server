"""Version-fenced `TargetRegistry` with optional content-addressed disk persistence and HMAC receipts."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from enum import Enum
import hashlib
import hmac
import json
from pathlib import Path
import re
import time
from typing import Any, Mapping

from .lean_env import atomic_write_bytes
from .rl_models import DEFAULT_ALLOWED_AXIOMS

NEVER_ALLOWED_AXIOMS = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"})
_OPT_SEG_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
_CAND_OPT_EXACT = frozenset({"autoImplicit", "relaxedAutoImplicit", "maxHeartbeats", "maxRecDepth"})
_REG_ONLY_BOOL_OPTS = frozenset({"Elab.async", "debug.skipKernelTC", "warn.sorry"})
_ALLOWED_OPT_PREFIXES = ("linter.", "pp.", "synthInstance.", "tactic.")
_BOOL_OPT_EXACT = frozenset({"autoImplicit", "relaxedAutoImplicit"}) | _REG_ONLY_BOOL_OPTS
_NAT_OPT_EXACT = frozenset({
    "maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize",
    "pp.maxSteps", "pp.maxDepth", "pp.deepTerms.threshold", "pp.Raw.maxDepth",
})
_SAFE_PROBLEM_FILE_RE = re.compile(r"^[A-Za-z0-9_.-]{1,128}$")
_SAFE_DIGEST_FILE_RE = re.compile(r"^b2b128_[0-9a-f]{32}$")


class ProblemState(str, Enum):
    ACTIVE, SUPERSEDED, DELETED = "active", "superseded", "deleted"


_is_digits_nat = lambda s: bool(s) and len(s) <= 20 and all("0" <= c <= "9" for c in s)
_seg_needs_guillemets = lambda s: not s or s == "[anonymous]" or _is_digits_nat(s) or any(c in ".«»#" or c.isspace() for c in s)


def _parse_name_parts_strict(raw: Any) -> list[tuple[str, str | int]]:
    if isinstance(raw, str):
        if not raw or raw == "[anonymous]":
            return []
        parts: list[tuple[str, str | int]] = []
        i, n, expect_seg = 0, len(raw), True
        while i < n:
            expect_seg = False
            if raw[i] == "«":
                close = raw.find("»", i + 1)
                if close == -1:
                    raise ValueError(f"unterminated_guillemet_name:{raw}")
                parts.append(("s", raw[i + 1 : close]))
                i = close + 1
                if i < n:
                    if raw[i] != ".":
                        raise ValueError(f"invalid_name_separator:{raw}")
                    i += 1
                    expect_seg = True
            else:
                dot = raw.find(".", i)
                end = n if dot == -1 else dot
                seg = raw[i:end]
                if "«" in seg or "»" in seg:
                    raise ValueError(f"unexpected_guillemet_in_name:{raw}")
                if not seg:
                    raise ValueError(f"empty_name_segment:{raw}")
                parts.append(("n", int(seg)) if _is_digits_nat(seg) else ("s", seg))
                i = end + (1 if dot != -1 else 0)
                expect_seg = dot != -1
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
    if not (parts := _parse_name_parts_strict(raw)):
        return "[anonymous]"
    return ".".join(
        str(val) if kind == "n" else (f"«{val}»" if _seg_needs_guillemets(str(val)) else str(val))
        for kind, val in parts
    )


def canonicalize_allowed_axioms(raw_axioms: Any, *, reject_forbidden: bool = False) -> list[str]:
    if raw_axioms is not None and not isinstance(raw_axioms, (list, tuple)):
        raise ValueError("invalid_allowed_axioms")
    canon_set: set[str] = set()
    for item in (DEFAULT_ALLOWED_AXIOMS if raw_axioms is None else raw_axioms):
        if not (nm := canonicalize_lean_name(item)) or nm == "[anonymous]":
            raise ValueError("anonymous_allowed_axiom")
        if reject_forbidden and nm in NEVER_ALLOWED_AXIOMS:
            raise ValueError(f"forbidden_allowed_axiom:{item}")
        canon_set.add(nm)
    return sorted(canon_set)


def validate_option_entry(k: Any, v: Any, *, candidate: bool = False, max_heartbeats: int | None = None) -> tuple[str, bool | int | str]:
    if not isinstance(k, str) or not k or k.strip() != k or k.startswith(".") or k.endswith(".") or any(not _OPT_SEG_RE.match(s) for s in k.split(".")):
        raise ValueError(f"invalid_option_key:{k}")
    if k not in (_CAND_OPT_EXACT if candidate else (_CAND_OPT_EXACT | _REG_ONLY_BOOL_OPTS)) and not k.startswith(_ALLOWED_OPT_PREFIXES):
        raise ValueError(f"forbidden_option:{k}")
    is_nat = isinstance(v, int) and not isinstance(v, bool) and v >= 0
    if candidate and k == "maxHeartbeats":
        if not is_nat:
            raise ValueError(f"invalid_option_value:{k}")
        assert max_heartbeats is not None
        return k, (max_heartbeats if v == 0 else min(v, max_heartbeats))
    if candidate and k == "maxRecDepth":
        if not is_nat or v < 1:
            raise ValueError(f"invalid_option_value:{k}")
        return k, max(64, min(v, 4096))
    if k in _BOOL_OPT_EXACT or k.startswith("linter."):
        if not isinstance(v, bool):
            raise ValueError(f"invalid_option_type:{k}:expected_bool")
        return k, v
    if k in _NAT_OPT_EXACT:
        if not is_nat:
            raise ValueError(f"invalid_option_type:{k}:expected_nat")
        if k == "maxRecDepth" and v < 1:
            raise ValueError(f"invalid_option_value:{k}")
        return k, v
    if isinstance(v, (bool, str)) or is_nat:
        return k, v
    raise ValueError(f"invalid_option_value:{k}")


def sanitize_candidate_options(
    prob_opts: Mapping[str, Any], cand_opts: Mapping[str, Any] | None, max_heartbeats: int
) -> tuple[dict[str, Any], str | None]:
    merged = dict(prob_opts)
    for k, v in (cand_opts or {}).items():
        try:
            ck, cv = validate_option_entry(k, v, candidate=True, max_heartbeats=max_heartbeats)
        except ValueError as exc:
            return {}, str(exc)
        merged[ck] = cv
    return merged, None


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
            "problem_id": self.problem_id, "spec_digest": self.spec_digest, "revision": self.revision,
            "env_id": self.env_id, "base_imports": list(self.base_imports), "targets": list(self.targets),
            "locked_defs": list(self.locked_defs), "open_holes": list(self.open_holes),
            "has_def_holes": self.has_def_holes, "allowed_axioms": list(self.allowed_axioms),
            "allow_opaque": self.allow_opaque, "options": dict(self.options),
        }

    def to_persisted_dict(self) -> dict[str, Any]:
        return {"schema": "lean_rl_registered_problem/1", **self.to_summary(), "spec_json": self.spec_json, "registered_at": self.registered_at}

    @classmethod
    def from_persisted_dict(
        cls, raw: Mapping[str, Any], *, expected_env_id: str, expected_base_imports: tuple[str, ...]
    ) -> "RegisteredProblem":
        if not isinstance(raw, Mapping):
            raise ValueError("invalid_persisted_record")
        pid, digest, env_id = str(raw.get("problem_id") or ""), str(raw.get("spec_digest") or ""), str(raw.get("env_id") or "")
        if not pid or not digest:
            raise ValueError("missing_persisted_problem_id_or_digest")
        if expected_env_id and env_id != expected_env_id:
            raise ValueError(f"persisted_env_id_mismatch:expected={expected_env_id}:got={env_id}")
        raw_imports = tuple(str(x) for x in (raw.get("base_imports") or ()))
        if expected_base_imports and raw_imports != expected_base_imports:
            raise ValueError("persisted_base_imports_mismatch")
        if not isinstance(spec_json := raw.get("spec_json"), dict):
            raise ValueError("missing_persisted_spec_json")
        norm_opts = normalize_effective_options(raw.get("options") if isinstance(raw.get("options"), Mapping) else spec_json.get("options"))
        recomputed = compute_spec_digest(base_imports=raw_imports, spec_json=spec_json, problem_id=pid, options=norm_opts, env_id=env_id)
        if recomputed != digest:
            raise ValueError(f"persisted_spec_digest_tampered:expected={digest}:recomputed={recomputed}")
        return cls(
            problem_id=pid, spec_digest=digest, base_imports=raw_imports,
            targets=tuple(dict(t) for t in (raw.get("targets") or ()) if isinstance(t, Mapping)),
            locked_defs=tuple(str(x) for x in (raw.get("locked_defs") or ())),
            open_holes=tuple(str(x) for x in (raw.get("open_holes") or ())),
            has_def_holes=bool(raw.get("has_def_holes", False)),
            allowed_axioms=tuple(canonicalize_allowed_axioms(raw.get("allowed_axioms", spec_json.get("allowed_axioms")))),
            allow_opaque=bool(raw.get("allow_opaque", False)),
            spec_json=dict(spec_json), options=norm_opts, env_id=env_id,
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
    *, base_imports: list[str] | tuple[str, ...], spec_json: dict[str, Any],
    problem_id: str | None = None, options: Mapping[str, Any] | None = None, env_id: str | None = None,
) -> str:
    raw_ao, raw_hh = spec_json.get("allow_opaque"), spec_json.get("has_def_holes")
    if raw_ao is not None and not isinstance(raw_ao, bool):
        raise ValueError("invalid_allow_opaque")
    if raw_hh is not None and not isinstance(raw_hh, bool):
        raise ValueError("invalid_has_def_holes")
    open_holes = spec_json.get("open_holes") or []
    if raw_hh is True and not open_holes:
        raise ValueError("inconsistent_has_def_holes")
    canonical = {
        "protocol": str(spec_json.get("protocol", "")),
        "env_id": str((env_id if env_id is not None else spec_json.get("env_id", "")) or ""),
        "problem_id": str((problem_id if problem_id is not None else spec_json.get("problem_id", "")) or ""),
        "base_imports": list(base_imports),
        "options": normalize_effective_options(options if options is not None else spec_json.get("options")),
        "names": spec_json.get("names", []), "levels": spec_json.get("levels", []),
        "exprs": spec_json.get("exprs", []), "targets": spec_json.get("targets", []),
        "locked_defs": spec_json.get("locked_defs", []), "open_holes": open_holes,
        "has_def_holes": bool(open_holes),
        "allowed_axioms": canonicalize_allowed_axioms(spec_json.get("allowed_axioms")),
        "allow_opaque": bool(raw_ao) if raw_ao is not None else False,
    }
    raw = json.dumps(canonical, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return "b2b128:" + hashlib.blake2b(raw, digest_size=16).hexdigest()


def _sign_receipt_body(body: Mapping[str, Any], secret_key: str) -> str:
    canonical = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hmac.new(secret_key.encode("utf-8"), canonical, hashlib.sha256).hexdigest()


def build_rl_receipt(
    *, secret_key: str, env_id: str, problem_id: str, spec_digest: str, candidate_id: str,
    status: str, verified: bool, reward: float | None, reward_eligible: bool,
    source_sha256: str | None, delta_sha256: str | None, axioms: list[str],
    matched_polarities: dict[str, str], tier2_binary_sha256: str, tier2_heartbeats: int | None,
) -> dict[str, Any]:
    body: dict[str, Any] = {
        "schema": "lean_rl_receipt/1", "env_id": env_id, "problem_id": problem_id,
        "spec_digest": spec_digest, "candidate_id": candidate_id, "status": status,
        "verified": verified, "reward": reward, "reward_eligible": reward_eligible,
        "source_sha256": source_sha256, "delta_sha256": delta_sha256,
        "axioms": list(axioms), "matched_polarities": dict(matched_polarities),
        "tier2_binary_sha256": tier2_binary_sha256, "tier2_heartbeats": tier2_heartbeats,
    }
    return {**body, "hmac_sha256": _sign_receipt_body(body, secret_key)}


def verify_rl_receipt(receipt: Mapping[str, Any], secret_key: str) -> bool:
    if not secret_key or not isinstance(receipt, Mapping):
        return False
    provided_mac = receipt.get("hmac_sha256")
    if not isinstance(provided_mac, str) or len(provided_mac) != 64:
        return False
    expected_mac = _sign_receipt_body({k: v for k, v in receipt.items() if k != "hmac_sha256"}, secret_key)
    return hmac.compare_digest(provided_mac, expected_mac)


def _problem_filename(problem_id: str) -> str:
    if _SAFE_PROBLEM_FILE_RE.match(problem_id) and problem_id not in (".", "..") and not problem_id.startswith(("b2b128_", "pid_")):
        return f"{problem_id}.json"
    return f"pid_{hashlib.sha256(problem_id.encode('utf-8')).hexdigest()[:32]}.json"


def _digest_filename(spec_digest: str) -> str | None:
    norm = spec_digest.replace(":", "_")
    return f"{norm}.json" if _SAFE_DIGEST_FILE_RE.match(norm) else None


def _read_persisted_file(
    path: Path, *, expected_env_id: str, expected_base_imports: tuple[str, ...]
) -> RegisteredProblem | None:
    try:
        raw = json.loads(path.read_text(encoding="utf-8"))
        return RegisteredProblem.from_persisted_dict(raw, expected_env_id=expected_env_id, expected_base_imports=expected_base_imports)
    except (OSError, ValueError, json.JSONDecodeError):
        return None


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
        raw = json.dumps(problem.to_persisted_dict(), sort_keys=True, separators=(",", ":")).encode("utf-8")
        if df := _digest_filename(problem.spec_digest):
            atomic_write_bytes(self.persist_dir / df, raw)
        atomic_write_bytes(self.persist_dir / _problem_filename(problem.problem_id), raw)

    def _unlink_digest_file(self, spec_digest: str | None) -> None:
        if self.persist_dir is None or not spec_digest:
            return
        if df := _digest_filename(spec_digest):
            try:
                (self.persist_dir / df).unlink(missing_ok=True)
            except OSError:
                pass

    def _read_disk_digest(self, pfile: Path) -> str | None:
        if not pfile.is_file():
            return None
        try:
            raw = json.loads(pfile.read_text(encoding="utf-8"))
        except (OSError, ValueError, json.JSONDecodeError):
            return None
        return raw.get("spec_digest") if isinstance(raw, dict) and isinstance(raw.get("spec_digest"), str) else None

    def unpersist_problem(self, problem_id: str, *, spec_digest: str | None = None) -> None:
        if self.persist_dir is None:
            return
        pfile = self.persist_dir / _problem_filename(problem_id)
        digests: set[str] = set()
        if spec_digest:
            digests.add(spec_digest)
        if disk_d := self._read_disk_digest(pfile):
            digests.add(disk_d)
        if (entry := self._entries.get(problem_id)) is not None and entry.problem is not None:
            digests.add(entry.problem.spec_digest)
        try:
            pfile.unlink(missing_ok=True)
        except OSError:
            pass
        for d in digests:
            self._unlink_digest_file(d)

    def put(self, problem: RegisteredProblem, *, overwrite: bool = False, persist: bool = True) -> RegisteredProblem:
        entry = self._entries.get(problem.problem_id)
        old_digests: set[str] = set()
        if entry is not None and entry.state == ProblemState.ACTIVE and entry.problem is not None:
            existing = entry.problem
            same_spec = existing.spec_digest == problem.spec_digest and existing.options == problem.options
            if not overwrite and not same_spec:
                raise KeyError(f"Problem already registered with different spec: {problem.problem_id}")
            if same_spec and not overwrite:
                if persist:
                    self.persist_problem(existing)
                return existing
            if existing.spec_digest != problem.spec_digest:
                old_digests.add(existing.spec_digest)
        if persist and self.persist_dir is not None:
            if (disk_d := self._read_disk_digest(self.persist_dir / _problem_filename(problem.problem_id))) and disk_d != problem.spec_digest:
                old_digests.add(disk_d)
        rev = self._next_revision(problem.revision)
        versioned = replace(problem, revision=rev)
        if persist:
            self.persist_problem(versioned)
            for old_d in old_digests:
                self._unlink_digest_file(old_d)
        self._entries[problem.problem_id] = ProblemVersionEntry(problem.problem_id, rev, ProblemState.ACTIVE, versioned)
        return versioned

    def get(self, problem_id: str) -> RegisteredProblem | None:
        return e.problem if ((e := self._entries.get(problem_id)) is not None and e.state == ProblemState.ACTIVE) else None

    def get_state(self, problem_id: str) -> ProblemState | None:
        return e.state if (e := self._entries.get(problem_id)) is not None else None

    def is_current(self, problem_id: str, revision: int) -> bool:
        return (e := self._entries.get(problem_id)) is not None and e.state == ProblemState.ACTIVE and e.revision == revision

    def delete(self, problem_id: str) -> bool:
        return self.delete_versioned(problem_id)[0]

    def delete_versioned(self, problem_id: str) -> tuple[bool, int]:
        entry = self._entries.get(problem_id)
        had_disk = self.persist_dir is not None and (self.persist_dir / _problem_filename(problem_id)).is_file()
        if (entry is None or entry.state != ProblemState.ACTIVE) and not had_disk:
            return False, (entry.revision if entry is not None else 0)
        rev = self._next_revision()
        old_digest = entry.problem.spec_digest if (entry is not None and entry.problem is not None) else None
        self.unpersist_problem(problem_id, spec_digest=old_digest)
        self._entries[problem_id] = ProblemVersionEntry(problem_id, rev, ProblemState.DELETED, None)
        return True, rev

    def load_persisted_problems(self, *, expected_env_id: str, expected_base_imports: tuple[str, ...]) -> list[RegisteredProblem]:
        if self.persist_dir is None or not self.persist_dir.is_dir():
            return []
        return [
            prob for path in sorted(self.persist_dir.glob("*.json"))
            if not path.stem.startswith(".") and not _SAFE_DIGEST_FILE_RE.match(path.stem)
            and (prob := _read_persisted_file(path, expected_env_id=expected_env_id, expected_base_imports=expected_base_imports)) is not None
        ]

    def load_persisted_single(
        self, problem_id: str, *, expected_spec_digest: str | None = None,
        expected_env_id: str, expected_base_imports: tuple[str, ...],
    ) -> RegisteredProblem | None:
        if self.persist_dir is None or not self.persist_dir.is_dir():
            return None
        pfile = self.persist_dir / _problem_filename(problem_id)
        cand = pfile if pfile.is_file() else None
        if cand is not None and (prob := _read_persisted_file(cand, expected_env_id=expected_env_id, expected_base_imports=expected_base_imports)) is not None and prob.problem_id == problem_id:
            return prob
        return None

    def list_summaries(self) -> list[dict[str, Any]]:
        return [e.problem.to_summary() for e in self._entries.values() if e.state == ProblemState.ACTIVE and e.problem is not None]

    def __len__(self) -> int:
        return sum(1 for e in self._entries.values() if e.state == ProblemState.ACTIVE and e.problem is not None)
