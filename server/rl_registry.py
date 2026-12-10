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
    registered_at: float = field(default_factory=time.time)

    @property
    def target_names(self) -> list[Any]:
        return [t.get("name_parts") or str(t["name"]) for t in self.targets]

    def to_summary(self) -> dict[str, Any]:
        return {
            "problem_id": self.problem_id,
            "spec_digest": self.spec_digest,
            "base_imports": list(self.base_imports),
            "targets": list(self.targets),
            "locked_defs": list(self.locked_defs),
            "open_holes": list(self.open_holes),
            "has_def_holes": self.has_def_holes,
            "allowed_axioms": list(self.allowed_axioms),
            "allow_opaque": self.allow_opaque,
            "options": dict(self.options),
        }


def compute_spec_digest(
    *,
    base_imports: list[str] | tuple[str, ...],
    spec_json: dict[str, Any],
    problem_id: str | None = None,
    options: Mapping[str, Any] | None = None,
) -> str:
    raw_allow_opaque = spec_json.get("allow_opaque")
    if raw_allow_opaque is not None and not isinstance(raw_allow_opaque, bool):
        raise ValueError("invalid_allow_opaque")
    raw_has_holes = spec_json.get("has_def_holes")
    if raw_has_holes is not None and not isinstance(raw_has_holes, bool):
        raise ValueError("invalid_has_def_holes")
    open_holes = spec_json.get("open_holes") or []
    if raw_has_holes is True and not open_holes:
        raise ValueError("inconsistent_has_def_holes")
    eff_problem_id = problem_id if problem_id is not None else spec_json.get("problem_id", "")
    raw_opts = options if options is not None else spec_json.get("options")
    eff_options = dict(raw_opts) if isinstance(raw_opts, Mapping) else {}
    canonical = {
        "protocol": str(spec_json.get("protocol", "")),
        "problem_id": str(eff_problem_id or ""),
        "base_imports": list(base_imports),
        "options": eff_options,
        "names": spec_json.get("names", []),
        "levels": spec_json.get("levels", []),
        "exprs": spec_json.get("exprs", []),
        "targets": spec_json.get("targets", []),
        "locked_defs": spec_json.get("locked_defs", []),
        "open_holes": open_holes,
        "has_def_holes": bool(open_holes),
        "allowed_axioms": spec_json.get("allowed_axioms", list(DEFAULT_ALLOWED_AXIOMS)),
        "allow_opaque": bool(raw_allow_opaque) if raw_allow_opaque is not None else False,
    }
    raw = json.dumps(canonical, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return "b2b128:" + hashlib.blake2b(raw, digest_size=16).hexdigest()


class TargetRegistry:
    def __init__(self) -> None:
        self._items: dict[str, RegisteredProblem] = {}

    def put(self, problem: RegisteredProblem, *, overwrite: bool = False) -> RegisteredProblem:
        existing = self._items.get(problem.problem_id)
        if (
            existing is not None
            and not overwrite
            and (existing.spec_digest != problem.spec_digest or existing.options != problem.options)
        ):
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
