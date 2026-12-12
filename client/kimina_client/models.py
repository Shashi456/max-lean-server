"""Pydantic request/response models and Lean REPL payload types."""

from __future__ import annotations

from collections import Counter
from enum import Enum
from itertools import chain
import logging
import sys
from typing import Annotated, Any, Literal, Type, TypeVar
from uuid import uuid4

if sys.version_info < (3, 12):
    from typing_extensions import NotRequired, TypedDict
else:
    from typing import NotRequired, TypedDict

from pydantic import BaseModel, Field, StrictInt, StrictStr, model_validator

logger = logging.getLogger("kimina-client")
_SORRY_WARN_TEXTS = ("declaration uses 'sorry'", "declaration uses `sorry`", "using '#exit' to interrupt Lean", "using 'exit' to interrupt Lean")
_KNOWN_NON_ERROR_SEVERITIES = frozenset({"info", "information", "warning", "trace"})


def _is_valid_env(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool) and val >= 0


def _classify_raw_response(raw: Any, *, extended: bool = False) -> Any:
    if not isinstance(raw, dict):
        return raw
    if "message" in raw:
        msg = raw["message"]
        err: dict[str, Any] = {"message": msg if isinstance(msg, str) else ("" if msg is None else str(msg))}
        if isinstance(msgs := raw.get("messages"), list):
            err["messages"] = msgs
        if extended and "time" in raw:
            err["time"] = raw["time"]
        return err
    if "env" in raw and raw["env"] is not None and not _is_valid_env(raw["env"]):
        err = {"message": f"Invalid REPL env: {raw['env']!r}"}
        if extended and "time" in raw:
            err["time"] = raw["time"]
        return err
    return raw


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
    header_promoted: bool = False
    positions_shifted: bool = False
    cancelled: bool = False


class Infotree(str, Enum):
    full = "full"
    tactics = "tactics"
    original = "original"
    substantive = "substantive"
    failure_goals = "failure_goals"


class Code(BaseModel):
    custom_id: StrictStr | StrictInt
    proof: StrictStr | None = None
    code: StrictStr | None = None

    def get_proof_content(self) -> str:
        if (content := self.proof if self.proof is not None else self.code) is None:
            raise ValueError(f"Snippet {self.custom_id!r} has no proof/code content")
        return content


class VerifyRequestBody(BaseModel):
    codes: list[Code]
    timeout: int = 300
    infotree_type: Infotree | None = None
    disable_cache: bool = False

    @model_validator(mode="after")
    def check_codes(self) -> "VerifyRequestBody":
        if not self.codes:
            raise ValueError("`codes` must be non empty")
        for c in self.codes:
            c.get_proof_content()
        return self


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


class Message(TypedDict):
    severity: Literal["trace", "info", "warning", "error"]
    pos: NotRequired[Pos | None]
    endPos: NotRequired[Pos | None]
    data: str


class Error(TypedDict):
    message: str
    messages: NotRequired[list[Message] | None]


class ExtendedError(Error):
    time: NotRequired[float | None]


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
    dirty: NotRequired[bool]
    cancelled: NotRequired[bool]
    heartbeats: NotRequired[int]


class ExtendedCommandResponse(CommandResponse):
    time: NotRequired[float | None]


def is_error(response: CommandResponse | Error) -> bool:
    return bool(
        (messages := response.get("messages"))
        and any(not isinstance(m, dict) or str(m.get("severity") or "").strip().lower() not in _KNOWN_NON_ERROR_SEVERITIES for m in messages)
    )


def has_sorry(response: CommandResponse | Error) -> bool:
    return bool(response.get("sorries")) or any(
        any(w in str(m.get("data") or "") for w in _SORRY_WARN_TEXTS)
        for m in (response.get("messages") or []) if isinstance(m, dict)
    )


def is_valid(response: CommandResponse | Error) -> bool:
    if not isinstance(response, dict) or "message" in response:
        return False
    if response.get("dirty") is True or response.get("cancelled") is True:
        return False
    if not _is_valid_env(response.get("env")):
        return False
    return not is_error(response) and not has_sorry(response)


def is_sorry(response: CommandResponse | Error) -> bool:
    if not isinstance(response, dict) or "message" in response:
        return False
    if response.get("dirty") is True or response.get("cancelled") is True:
        return False
    if not _is_valid_env(response.get("env")):
        return False
    return not is_error(response) and has_sorry(response)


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
    response: Annotated[Error | CommandResponse, Field(union_mode="left_to_right")] | None = None
    diagnostics: Diagnostics | None = None
    header_promoted: bool | None = None
    positions_shifted: bool | None = None
    cancelled: bool | None = None
    cancelled_by: str | None = None
    verdict: str | None = None

    @model_validator(mode="before")
    @classmethod
    def require_error_or_response(cls: Type[U], values: Any) -> Any:
        if not isinstance(values, dict):
            return values
        if not values.get("error") and values.get("response") is None and values.get("cancelled") is not True:
            raise ValueError("Either `error` or `response` must be set")
        if values.get("error") is not None and values.get("response") is not None:
            raise ValueError("Only one of `error` or `response` can be set")
        if isinstance(values.get("response"), dict):
            return {**values, "response": _classify_raw_response(values["response"], extended=False)}
        return values

    def analyze(self) -> SnippetAnalysis:
        prov = {
            "header_promoted": bool(self.header_promoted),
            "positions_shifted": bool(self.positions_shifted),
            "cancelled": bool(self.cancelled),
        }
        if self.error is not None:
            return SnippetAnalysis(status=SnippetStatus.timeout_error if "timed out" in self.error else SnippetStatus.server_error, **prov)
        if self.cancelled is True:
            return SnippetAnalysis(status=SnippetStatus.server_error, time=self.time, **prov)
        if self.response is None:
            raise ValueError(f"`ReplResponse` for ID {self.id!r} has no response or error")
        if "message" in self.response or self.response.get("dirty") is True or self.response.get("cancelled") is True:
            return SnippetAnalysis(status=SnippetStatus.repl_error, time=self.time, **prov)
        if is_error(self.response):
            return SnippetAnalysis(status=SnippetStatus.lean_error, time=self.time, **prov)
        if not _is_valid_env(self.response.get("env")):
            return SnippetAnalysis(status=SnippetStatus.repl_error, time=self.time, **prov)
        return SnippetAnalysis(status=SnippetStatus.valid if is_valid(self.response) else SnippetStatus.sorry, time=self.time, **prov)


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
        logger.info(
            "Total=%d | Valid=%d | Sorry=%d | LeanErr=%d | Timeout=%d | ReplErr=%d | ServerErr=%d | CPU=%.2fs (%.2fs/snip) | Wall=%.2fs",
            len(self.results), counts[SnippetStatus.valid], counts[SnippetStatus.sorry], counts[SnippetStatus.lean_error],
            counts[SnippetStatus.timeout_error], counts[SnippetStatus.repl_error], counts[SnippetStatus.server_error],
            tot_cpu, (tot_cpu / len(cpu_times)) if cpu_times else 0.0, elapsed,
        )


class BackwardResponse(TypedDict):
    custom_id: str
    error: NotRequired[str | None]
    response: NotRequired[Annotated[ExtendedError | ExtendedCommandResponse, Field(union_mode="left_to_right")] | None]
    diagnostics: NotRequired[Diagnostics | None]
    verdict: NotRequired[str | None]
    cancelled: NotRequired[bool | None]
    cancelled_by: NotRequired[str | None]
    header_promoted: NotRequired[bool | None]
    positions_shifted: NotRequired[bool | None]


class VerifyResponse(BaseModel):
    results: list[BackwardResponse]

    @model_validator(mode="before")
    @classmethod
    def classify_responses(cls, values: Any) -> Any:
        if isinstance(values, dict) and isinstance(raw_results := values.get("results"), list):
            norm = []
            for item in raw_results:
                if isinstance(item, dict) and isinstance(item.get("response"), dict):
                    norm.append({**item, "response": _classify_raw_response(item["response"], extended=True)})
                else:
                    norm.append(item)
            return {**values, "results": norm}
        return values
