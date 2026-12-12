"""Pydantic models for `/rl/register`, `/rl/check`, and `TargetRegistry`."""

from __future__ import annotations

from typing import Any, Literal

from pydantic import BaseModel, Field, model_validator

RLOutcome = Literal[
    "accepted",
    "rejected",
    "invalid_export",
    "resource_limit",
    "cancelled",
    "infra_error",
    "stale_spec",
]
RLLimitKind = Literal["heartbeats", "rec_depth", "wall_clock", "memory"]
DEFAULT_ALLOWED_AXIOMS: tuple[str, ...] = ("propext", "Quot.sound", "Classical.choice")
NameInput = str | list[str | int | dict[str, str]]


class RLTargetSpecIn(BaseModel):
    name: NameInput
    kind: str = "theorem"
    allow_negation: bool = False


class RLRegisterRequest(BaseModel):
    problem_id: str = Field(..., min_length=1, max_length=256)
    challenge_code: str | None = None
    code: str | None = None
    targets: list[RLTargetSpecIn] | None = None
    target_name: NameInput | None = None
    target_kind: str = "theorem"
    allow_negation: bool = False
    locked_defs: list[NameInput] | None = None
    allowed_axioms: list[NameInput] | None = None
    base_imports: list[str] | None = None
    options: dict[str, bool | int | str] | None = None
    allow_opaque: bool = False
    allow_def_holes: bool = False
    overwrite: bool = False
    spec: dict[str, Any] | None = None

    @model_validator(mode="after")
    def _validate_source(self) -> "RLRegisterRequest":
        if self.challenge_code is None and self.code is not None:
            self.challenge_code = self.code
        if self.challenge_code is None and self.spec is None:
            raise ValueError("Either challenge_code (or code) or spec must be provided")
        return self


class RLTargetSummary(BaseModel):
    name: str
    name_parts: list[Any] | None = None
    kind: str
    level_params: list[str] = Field(default_factory=list)
    allow_negation: bool = False


class RLRegisterResponse(BaseModel):
    problem_id: str
    spec_digest: str
    revision: int = 1
    env_id: str = ""
    base_imports: list[str]
    targets: list[RLTargetSummary]
    locked_defs: list[str]
    open_holes: list[str] = Field(default_factory=list)
    has_def_holes: bool = False
    allowed_axioms: list[str]
    allow_opaque: bool = False
    options: dict[str, Any] = Field(default_factory=dict)


class RLCandidateIn(BaseModel):
    id: str = Field(..., min_length=1, max_length=256)
    code: str | None = None
    raw_export: str | dict[str, Any] | None = None
    simulate_tier1_pass: bool = False
    synthetic_tier1_pass: bool = False
    options: dict[str, bool | int | str] | None = None

    @model_validator(mode="after")
    def _validate_payload(self) -> "RLCandidateIn":
        if self.synthetic_tier1_pass:
            self.simulate_tier1_pass = True
        if (self.code is None) == (self.raw_export is None):
            raise ValueError("Candidate must include exactly one of code or raw_export")
        return self


class RLCheckRequest(BaseModel):
    problem_id: str = Field(..., min_length=1, max_length=256)
    expected_spec_digest: str | None = None
    candidates: list[RLCandidateIn] = Field(..., min_length=1, max_length=2048)
    timeout: float = Field(default=30.0, gt=0.0, le=300.0)
    tier2_timeout: float = Field(default=10.0, gt=0.0, le=120.0)
    max_heartbeats: int = Field(default=400000, ge=1, le=10000000)
    tier2_max_heartbeats: int = Field(default=400000, ge=1, le=10000000)
    tier2_max_rec_depth: int = Field(default=2048, ge=64, le=4096)
    include_messages: bool = True
    bypass_cache: bool = False

    @model_validator(mode="after")
    def _validate_unique_ids(self) -> "RLCheckRequest":
        seen: set[str] = set()
        for c in self.candidates:
            if c.id in seen:
                raise ValueError(f"Duplicate candidate id in batch: {c.id}")
            seen.add(c.id)
        return self


class RLCheckItemResult(BaseModel):
    id: str
    status: RLOutcome
    verified: bool
    reward: float | None
    reward_eligible: bool
    retryable: bool
    limit_kind: RLLimitKind | None = None
    stage: Literal["broker", "tier1", "tier2"]
    reasons: list[str] = Field(default_factory=list)
    axioms: list[str] = Field(default_factory=list)
    matched_polarities: dict[str, str] = Field(default_factory=dict)
    source_sha256: str | None = None
    delta_sha256: str | None = None
    tier1_ms: float = 0.0
    tier2_ms: float = 0.0
    total_ms: float = 0.0
    heartbeats: int | None = None
    tier1_actual_heartbeats: int | None = None
    tier1_reused_heartbeats: int | None = None
    tier2_heartbeats: int | None = None
    messages: list[dict[str, Any]] | None = None
    receipt: dict[str, Any] | None = None


class RLCheckResponse(BaseModel):
    problem_id: str
    spec_digest: str
    env_id: str = ""
    results: list[RLCheckItemResult]
