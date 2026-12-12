"""In-memory `TargetRegistry` keeping problem specs strictly outside Tier-2's base environment."""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import time
from typing import Any, Mapping

from .rl_models import DEFAULT_ALLOWED_AXIOMS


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
    registered_at: float = field(default_factory=time.time)

    @property
    def target_names(self) -> list[Any]:
        return [t.get("name_parts") or str(t["name"]) for t in self.targets]

    def to_summary(self) -> dict[str, Any]:
        return {
            "problem_id": self.problem_id, "spec_digest": self.spec_digest,
            "env_id": self.env_id,
            "base_imports": list(self.base_imports), "targets": list(self.targets),
            "locked_defs": list(self.locked_defs), "open_holes": list(self.open_holes),
            "has_def_holes": self.has_def_holes, "allowed_axioms": list(self.allowed_axioms),
            "allow_opaque": self.allow_opaque, "options": dict(self.options),
        }


def normalize_effective_options(raw_opts: Mapping[str, Any] | None) -> dict[str, Any]:
    opts: dict[str, Any] = {"autoImplicit": False}
    if raw_opts is not None:
        if not isinstance(raw_opts, Mapping):
            raise ValueError("invalid_options_object")
        for k, v in raw_opts.items():
            if not isinstance(k, str) or not k:
                raise ValueError(f"invalid_option_key:{k}")
            opts[k] = v
    opts["Elab.async"] = False
    opts["debug.skipKernelTC"] = False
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
    raw_axioms = spec_json.get("allowed_axioms")
    if raw_axioms is None:
        norm_axioms = list(DEFAULT_ALLOWED_AXIOMS)
    elif isinstance(raw_axioms, list):
        norm_axioms = list(raw_axioms)
    else:
        raise ValueError("invalid_allowed_axioms")
    raw_opts = options if options is not None else spec_json.get("options")
    norm_opts = normalize_effective_options(raw_opts)
    eff_env_id = str((env_id if env_id is not None else spec_json.get("env_id", "")) or "")
    canonical = {
        "protocol": str(spec_json.get("protocol", "")),
        "env_id": eff_env_id,
        "problem_id": str((problem_id if problem_id is not None else spec_json.get("problem_id", "")) or ""),
        "base_imports": list(base_imports),
        "options": norm_opts,
        "names": spec_json.get("names", []), "levels": spec_json.get("levels", []), "exprs": spec_json.get("exprs", []),
        "targets": spec_json.get("targets", []), "locked_defs": spec_json.get("locked_defs", []),
        "open_holes": open_holes, "has_def_holes": bool(open_holes),
        "allowed_axioms": norm_axioms,
        "allow_opaque": bool(raw_ao) if raw_ao is not None else False,
    }
    raw = json.dumps(canonical, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return "b2b128:" + hashlib.blake2b(raw, digest_size=16).hexdigest()


class TargetRegistry:
    def __init__(self) -> None:
        self._items: dict[str, RegisteredProblem] = {}

    def put(self, problem: RegisteredProblem, *, overwrite: bool = False) -> RegisteredProblem:
        existing = self._items.get(problem.problem_id)
        if existing is not None and not overwrite and (existing.spec_digest != problem.spec_digest or existing.options != problem.options):
            raise KeyError(f"Problem already registered with different spec: {problem.problem_id}")
        self._items[problem.problem_id] = problem
        return problem

    def get(self, problem_id: str) -> RegisteredProblem | None:
        return self._items.get(problem_id)

    def delete(self, problem_id: str) -> bool:
        return self._items.pop(problem_id, None) is not None

    def list_summaries(self) -> list[dict[str, Any]]:
        return [p.to_summary() for p in self._items.values()]

    def __len__(self) -> int:
        return len(self._items)
