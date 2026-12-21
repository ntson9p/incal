"""Request and response models of the API (docs/09 §1).

Pydantic v2 models: they validate requests and generate the OpenAPI
schema. Solutions are the engine's own ``SolutionDoc`` TypedDict
(``incal.present.schema``), used as-is so the two never drift apart.

Task and locale lists come from the engine at validation time, so a task
added to ``incal.router.TASKS`` is accepted without a service change.
"""

from __future__ import annotations

from typing import Annotated, Literal

from pydantic import BaseModel, ConfigDict, Field, JsonValue, StringConstraints, field_validator

from incal.present.schema import SolutionDoc
from incal_service.engine import MAX_LATEX_LENGTH, locales, tasks

OverrideId = Annotated[str, StringConstraints(pattern=r"^[a-z][a-z0-9._-]{0,63}$")]
OverrideChoice = Annotated[str, StringConstraints(pattern=r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")]

MAX_OVERRIDES = 32
MAX_COMMENT = 2000

ParseStatus = Literal["ok", "invalid_input", "unsupported"]
JobState = Literal["pending", "done", "timeout", "error"]


class _Strict(BaseModel):
    model_config = ConfigDict(extra="forbid")


# -- requests --------------------------------------------------------------------


class ReadingSettings(_Strict):
    """Reading preferences (docs/09 §1.1). Reserved: accepted and validated,
    but the engine does not use them yet."""

    log_base_default: Literal[10, "e"] | None = None
    angle_unit: Literal["rad", "deg"] | None = None


class SolveOptions(_Strict):
    """Options of a parse or solve request."""

    detail: Literal["brief", "normal", "full"] = Field(
        default="normal", description="Reserved: no effect with this engine version."
    )
    alternatives: bool = Field(
        default=False, description="Reserved: no effect with this engine version."
    )
    overrides: dict[OverrideId, OverrideChoice] = Field(
        default_factory=dict,
        max_length=MAX_OVERRIDES,
        description=(
            "Assumption id → chosen reading (ids and choices from /v1/parse). "
            "Rejected with 422 while the engine cannot honour them (see /v1/tasks)."
        ),
    )
    settings: ReadingSettings = Field(default_factory=ReadingSettings)
    timings: bool = Field(
        default=False,
        description="Include `timings_ms` (not deterministic) and the engine's `work_units` "
        "in the answer.",
    )


class SolveRequest(_Strict):
    """Body of ``POST /v1/solve`` and ``POST /v1/parse`` (docs/09 §1.1)."""

    latex: str = Field(max_length=MAX_LATEX_LENGTH, description="The problem, in LaTeX.")
    task: str | None = Field(default=None, description="A task from /v1/tasks; null means auto.")
    locale: str = Field(default="en", description="A locale from /v1/tasks.")
    options: SolveOptions = Field(default_factory=SolveOptions)

    @field_validator("task")
    @classmethod
    def _known_task(cls, value: str | None) -> str | None:
        if value is not None and value not in tasks():
            raise ValueError(f"unknown task {value!r}; expected one of: {', '.join(tasks())}")
        return value

    @field_validator("locale")
    @classmethod
    def _known_locale(cls, value: str) -> str:
        if value not in locales():
            raise ValueError(f"unknown locale {value!r}; expected one of: {', '.join(locales())}")
        return value

    @property
    def task_name(self) -> str:
        """The task to pass to the engine (``auto`` when none was given)."""
        return self.task or "auto"


FeedbackKind = Literal["wrong", "unclear", "too_long", "other"]


class FeedbackRequest(_Strict):
    """Body of ``POST /v1/feedback``: a report about one solution or step.
    Stores no personal data (no address, no client id)."""

    problem_hash: str = Field(
        pattern=r"^[0-9a-f]{16,64}$", description="`problem.hash` of the solution."
    )
    step_id: str | None = Field(
        default=None,
        max_length=64,
        pattern=r"^s[0-9]+(\.[0-9]+)*$",
        description="A step `id` (`s1`, `s1.2`); null for the solution as a whole.",
    )
    kind: FeedbackKind
    comment: str = Field(default="", max_length=MAX_COMMENT)


# -- responses ---------------------------------------------------------------------


class ErrorBody(BaseModel):
    """What went wrong: a stable ``key``, a readable ``message``; ``span``
    (offsets into the input) for parse errors, ``details`` for 422."""

    key: str
    message: str
    span: tuple[int, int] | None = None
    details: list[dict[str, JsonValue]] | None = None


class ErrorResponse(BaseModel):
    """Every non-2xx answer."""

    error: ErrorBody


class MathOut(BaseModel):
    latex: str
    text: str


class AssumptionOut(BaseModel):
    """A reading the parser chose; ``id`` is what ``options.overrides``
    takes. ``span`` and ``alternatives`` appear once the engine has them."""

    id: str
    message_key: str
    message: str
    chosen: str
    span: tuple[int, int] | None = None
    alternatives: list[JsonValue] = Field(default_factory=list)


class ProblemOut(BaseModel):
    latex: str
    text: str
    task: str
    hash: str


class ParseResponse(BaseModel):
    """``POST /v1/parse``: how the input was read, before solving."""

    status: ParseStatus
    engine_version: str
    input: str
    interpretation: MathOut | None = None
    assumptions: list[AssumptionOut] = Field(default_factory=list)
    problem: ProblemOut | None = None
    error: ErrorBody | None = None


class JobAccepted(BaseModel):
    """``202`` from ``POST /v1/solve``: poll ``poll``."""

    job_id: str
    state: Literal["pending"] = "pending"
    poll: str


class JobResponse(BaseModel):
    """``GET /v1/jobs/{id}``."""

    job_id: str
    state: JobState
    solution: SolutionDoc | None = None
    error: ErrorBody | None = None


class TaskInfo(BaseModel):
    name: str


class OptionInfo(BaseModel):
    name: str
    supported: bool
    values: list[str] | None = None
    default: JsonValue = None


class Limits(BaseModel):
    max_latex_length: int
    sync_budget_s: float
    time_limit_s: float


class TasksResponse(BaseModel):
    """``GET /v1/tasks``."""

    tasks: list[TaskInfo]
    default_task: str
    locales: list[str]
    options: list[OptionInfo]
    limits: Limits


class FeedbackResponse(BaseModel):
    status: Literal["stored"] = "stored"


class WorkersHealth(BaseModel):
    configured: int
    ready: int
    idle: int
    timeouts: int
    crashes: int
    recycled: int
    replaced: int


class JobsHealth(BaseModel):
    in_flight: int
    capacity: int
    retained: int


class HealthResponse(BaseModel):
    """``GET /v1/health``: ``ok``, ``degraded`` (fewer workers than
    configured, e.g. while one is replaced) or ``unavailable`` (503)."""

    status: Literal["ok", "degraded", "unavailable"]
    database: Literal["ok", "error"]
    workers: WorkersHealth
    jobs: JobsHealth


class OracleInfo(BaseModel):
    name: str
    version: str


class VersionResponse(BaseModel):
    """``GET /v1/version``."""

    service_version: str
    engine_version: str
    engine_package_version: str
    rules_version: str
    oracles: list[OracleInfo]


class SourceResponse(BaseModel):
    """``GET /v1/source`` (AGPL-3.0 §13)."""

    license: str
    repository: str
    commit: str | None
    version: str
    url: str
