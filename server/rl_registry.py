"""In-memory `TargetRegistry` keeping problem specs strictly outside Tier-2's base environment."""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import time
from typing import Any

from .rl_models import DEFAULT_ALLOWED_AXIOMS


@dataclass(frozen=True, slots=True)
class RegisteredProblem:
    problem_id: str
    spec_digest: str
    base_imports: tuple[str, ...]
    targets: tuple[dict[str, Any], ...]
    locked_defs: tuple[str, ...]
    allowed_axioms: tuple[str, ...]
    allow_opaque: bool
    spec_json: dict[str, Any]
    options: dict[str, Any] = field(default_factory=dict)
    registered_at: float = field(default_factory=time.time)

    @property
    def target_names(self) -> list[str]:
        return [str(t["name"]) for t in self.targets]

    def to_summary(self) -> dict[str, Any]:
        return {
            "problem_id": self.problem_id,
            "spec_digest": self.spec_digest,
            "base_imports": list(self.base_imports),
            "targets": list(self.targets),
            "locked_defs": list(self.locked_defs),
            "allowed_axioms": list(self.allowed_axioms),
            "allow_opaque": self.allow_opaque,
        }


def compute_spec_digest(
    *,
    base_imports: list[str] | tuple[str, ...],
    spec_json: dict[str, Any],
) -> str:
    canonical = {
        "base_imports": list(base_imports),
        "names": spec_json.get("names", []),
        "levels": spec_json.get("levels", []),
        "exprs": spec_json.get("exprs", []),
        "targets": spec_json.get("targets", []),
        "locked_defs": spec_json.get("locked_defs", []),
        "allowed_axioms": spec_json.get("allowed_axioms", list(DEFAULT_ALLOWED_AXIOMS)),
        "allow_opaque": bool(spec_json.get("allow_opaque", False)),
    }
    raw = json.dumps(canonical, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return "b2b128:" + hashlib.blake2b(raw, digest_size=16).hexdigest()


class TargetRegistry:
    def __init__(self) -> None:
        self._items: dict[str, RegisteredProblem] = {}

    def put(self, problem: RegisteredProblem, *, overwrite: bool = True) -> RegisteredProblem:
        if not overwrite and problem.problem_id in self._items:
            raise KeyError(f"Problem already registered: {problem.problem_id}")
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
