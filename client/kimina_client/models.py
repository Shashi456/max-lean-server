"""Pydantic request/response models and Lean REPL payload types."""

from __future__ import annotations

from collections import Counter
from enum import Enum
from itertools import chain
import logging
import sys
from typing import Any, Literal, Type, TypeVar
from uuid import uuid4

if sys.version_info < (3, 12):
    from typing_extensions import NotRequired, TypedDict
else:
    from typing import NotRequired, TypedDict

from pydantic import BaseModel, Field, model_validator

logger = logging.getLogger("kimina-client")


class SnippetStatus(str, Enum):
    valid = "valid"
    sorry = "sorry"
    lean_error = "lean_error"
    repl_error = "repl_error"
    timeout_error = "timeout_error"
    server_error = "server_error"


class SnippetAnalysis(BaseModel):
    status: SnippetStatus
    time: float | None = None


class Infotree(str, Enum):
    full = "full"
    tactics = "tactics"
    original = "original"
    substantive = "substantive"
    failure_goals = "failure_goals"


class Code(BaseModel):
    custom_id: str | int
    proof: str | None = None
    code: str | None = None

    def get_proof_content(self) -> str:
        content = self.proof if self.proof is not None else self.code
        if content is None:
            raise ValueError(f"Snippet {self.custom_id!r} has no proof/code content")
        return content


class VerifyRequestBody(BaseModel):
    codes: list[Code]
    timeout: int = 300
    infotree_type: Infotree | None = None
    disable_cache: bool = False


class Snippet(BaseModel):
    id: str = Field(...)
    code: str = Field(...)

    @classmethod
    def from_code(cls, code: str) -> "Snippet":
        return cls(id=uuid4().hex, code=code)

    @classmethod
    def from_snip(cls, snip: "str | Snippet") -> "Snippet":
        return cls.from_code(snip) if isinstance(snip, str) else snip


class Command(TypedDict):
    cmd: str
    env: NotRequired[int | None]
    infotree: NotRequired[Infotree]
    gc: NotRequired[bool]


class Pos(TypedDict):
    line: int
    column: int


class Sorry(TypedDict):
    pos: Pos
    endPos: Pos
    goal: str
    proofState: NotRequired[int | None]


class Error(TypedDict):
    message: str


class ExtendedError(Error):
    time: float | None


class Message(TypedDict):
    severity: Literal["trace", "info", "warning", "error"]
    pos: Pos
    endPos: NotRequired[Pos | None]
    data: str


class ProofStep(TypedDict):
    proofState: int
    tactic: str


class Tactic(TypedDict):
    pos: int
    endPos: int
    goals: str
    tactic: str
    proofState: NotRequired[int | None]
    usedConstants: NotRequired[list[str]]


class Diagnostics(TypedDict, total=False):
    repl_uuid: str
    cpu_max: float
    cpu_ms: float
    memory_max: float
    heartbeats: int


class CommandResponse(TypedDict):
    env: NotRequired[int | None]
    messages: NotRequired[list[Message] | None]
    sorries: NotRequired[list[Sorry] | None]
    tactics: NotRequired[list[Tactic] | None]
    infotree: NotRequired[Any]


def is_error(response: CommandResponse) -> bool:
    messages = response.get("messages")
    return bool(messages and any(m["severity"] == "error" for m in messages))


_SORRY_WARN_TEXTS = ("declaration uses 'sorry'", "declaration uses `sorry`", "using '#exit' to interrupt Lean")


def has_sorry(response: CommandResponse) -> bool:
    if response.get("sorries"):
        return True
    return any(any(w in str(m.get("data") or "") for w in _SORRY_WARN_TEXTS) for m in (response.get("messages") or []) if isinstance(m, dict))


def is_valid(response: CommandResponse) -> bool:
    return not is_error(response) and not has_sorry(response)


def is_sorry(response: CommandResponse) -> bool:
    return not is_error(response) and has_sorry(response)


class ExtendedCommandResponse(CommandResponse):
    time: float | None


U = TypeVar("U", bound="ReplResponse")


class BaseRequest(BaseModel):
    timeout: int = Field(30, ge=0)
    debug: bool = False
    reuse: bool = True
    infotree: Infotree | None = None


class ReplRequest(BaseRequest):
    snippet: Snippet


class ReplResponse(BaseModel):
    id: str = Field(...)
    time: float = 0.0
    error: str | None = None
    response: CommandResponse | Error | None = None
    diagnostics: Diagnostics | None = None

    @model_validator(mode="before")
    @classmethod
    def require_error_or_response(cls: Type[U], values: dict[str, Any]) -> dict[str, Any]:
        if not values.get("error") and values.get("response") is None:
            raise ValueError("Either `error` or `response` must be set")
        if values.get("error") is not None and values.get("response") is not None:
            raise ValueError("Only one of `error` or `response` can be set")
        return values

    def analyze(self) -> SnippetAnalysis:
        if self.error is not None:
            st = SnippetStatus.timeout_error if "timed out" in self.error else SnippetStatus.server_error
            return SnippetAnalysis(status=st)
        if self.response is None:
            raise ValueError(f"`ReplResponse` for ID {self.id!r} has no response or error")
        if "message" in self.response:
            return SnippetAnalysis(status=SnippetStatus.repl_error, time=self.time)
        if is_error(self.response):
            return SnippetAnalysis(status=SnippetStatus.lean_error, time=self.time)
        if is_valid(self.response):
            return SnippetAnalysis(status=SnippetStatus.valid, time=self.time)
        if is_sorry(self.response):
            return SnippetAnalysis(status=SnippetStatus.sorry, time=self.time)
        raise ValueError(f"Unclassified `CommandResponse` for ID {self.id!r}")


class CheckRequest(BaseRequest):
    snippets: list[Snippet]

    @model_validator(mode="after")
    def check_snippets(self) -> "CheckRequest":
        if not self.snippets:
            raise ValueError("`snippets` must be non empty")
        if len({s.id for s in self.snippets}) != len(self.snippets):
            raise ValueError("`snippets` must have unique ids")
        return self


class CheckResponse(BaseModel):
    results: list[ReplResponse]

    @classmethod
    def merge(cls, responses: list["CheckResponse"]) -> "CheckResponse":
        return cls(results=list(chain.from_iterable(r.results for r in responses)))

    def analyze(self, elapsed: float) -> None:
        analyses = [r.analyze() for r in self.results]
        counts = Counter(a.status for a in analyses)
        cpu_times = [a.time for a in analyses if a.time is not None]
        tot_cpu = sum(cpu_times)
        avg_cpu = (tot_cpu / len(cpu_times)) if cpu_times else 0.0
        n = len(self.results)
        logger.info(
            "Total=%d | Valid=%d | Sorry=%d | LeanErr=%d | Timeout=%d | ReplErr=%d | ServerErr=%d | CPU=%.2fs (%.2fs/snip) | Wall=%.2fs",
            n,
            counts[SnippetStatus.valid],
            counts[SnippetStatus.sorry],
            counts[SnippetStatus.lean_error],
            counts[SnippetStatus.timeout_error],
            counts[SnippetStatus.repl_error],
            counts[SnippetStatus.server_error],
            tot_cpu,
            avg_cpu,
            elapsed,
        )


class BackwardResponse(TypedDict):
    custom_id: str
    error: NotRequired[str | None]
    response: NotRequired[ExtendedCommandResponse | ExtendedError | None]


def extend(
    response: CommandResponse | Error | None, time: float | None = None
) -> ExtendedCommandResponse | ExtendedError | None:
    if response is None:
        return None
    if "message" in response:
        return ExtendedError(**response, time=time)  # type: ignore[typeddict-item]
    return ExtendedCommandResponse(**response, time=time)


def backward_response_from_repl(repl_response: ReplResponse) -> BackwardResponse:
    data = BackwardResponse(custom_id=repl_response.id)
    if repl_response.error is not None:
        data["error"] = repl_response.error
    if repl_response.response is not None:
        data["response"] = extend(repl_response.response, time=repl_response.time)
    return data


class VerifyResponse(BaseModel):
    results: list[BackwardResponse]
