"""The Solution document: the JSON contract of the API, the CLI and the HTML
report (docs/09 §1.2). Version ``incal.solution/1``.

All LaTeX strings may contain ``\\htmlClass{hl-N}{…}`` highlight markup
(render with KaTeX, ``trust`` limited to ``\\htmlClass``). Text fields are
localized; inline math inside them is delimited by ``\\(`` and ``\\)``.
"""

from __future__ import annotations

from typing import Final, Literal, NotRequired, TypedDict

SCHEMA_ID: Final = "incal.solution/1"

SolutionStatus = Literal[
    "full_steps", "partial_steps", "answer_only", "unsolved", "invalid_input", "timeout"
]
VerificationStatus = Literal["passed", "numeric", "unknown", "failed"]
StepKindName = Literal["rewrite", "goal", "subproblem", "group", "gap", "info", "check"]
LevelName = Literal["major", "minor", "trivial"]


class MathDoc(TypedDict):
    """A rendered expression."""

    latex: str
    text: str


class AssumptionDoc(TypedDict):
    """One interpretation choice made by the parser (docs/04 §3)."""

    id: str
    message_key: str
    message: str
    chosen: str


class VerificationDoc(TypedDict):
    """How a step or the answer was checked."""

    status: VerificationStatus
    method: str


class StepDoc(TypedDict):
    """One step; ``children`` nest (sub-steps, sub-solutions, groups).

    ``before``/``after``, the values of ``bindings`` and the entries of
    ``conditions`` are LaTeX; ``title``/``explanation`` are localized text
    with inline math in ``\\(`` ``\\)``, and ``title_text``/
    ``explanation_text`` the same with the math as plain text;
    ``method_note`` is a message key.
    """

    id: str
    rule_id: str
    kind: StepKindName
    level: LevelName
    title: str
    title_text: str
    title_key: str
    explanation: str
    explanation_text: str
    explanation_key: str
    method_note: str | None
    before: str
    after: str
    before_text: str
    after_text: str
    bindings: dict[str, str]
    conditions: list[str]
    verification: VerificationDoc
    children: list[StepDoc]


class ProblemDoc(TypedDict):
    """The problem as received and as understood."""

    input: str
    latex: str
    text: str
    task: str
    hash: str


class AnswerDoc(TypedDict):
    """The final answer."""

    latex: str
    text: str
    alt_forms: list[MathDoc]
    values: NotRequired[list[MathDoc]]
    """Decimal values of the solution of a differential equation with starting values
    (``y(1) \\approx 1.5341``), when the answer is no formula from which they can be read:
    a series, or an integral without a closed form (ADR-0020 §4)."""
    complete: NotRequired[bool]
    """``false`` when the answer may miss solutions outside ``searched``
    (numerical roots, ADR-0017 §7); absent when the answer is complete."""
    searched: NotRequired[MathDoc]
    """Where the solutions were searched, when ``complete`` is ``false``
    (``-20 \\le x \\le 20``)."""
    note: NotRequired[str]
    """A sentence for the reader about the answer (why it may be
    incomplete)."""
    note_key: NotRequired[str]
    """The message id of ``note``, stable for clients (``answer-incomplete``)."""


class SolutionDoc(TypedDict):
    """The full solution document."""

    schema: Literal["incal.solution/1"]
    """:data:`SCHEMA_ID`: the major version of this contract (docs/09 §1.3)."""
    status: SolutionStatus
    engine_version: str
    problem: ProblemDoc
    assumptions: list[AssumptionDoc]
    answer: AnswerDoc | None
    conditions: list[MathDoc]
    verification: VerificationDoc
    steps: list[StepDoc]
    error: NotRequired[str]
    """Why there is no solution (``invalid_input``, ``unsolved``): a sentence
    for the reader."""
    error_key: NotRequired[str]
    """The message id of ``error``, stable for clients: a parse error
    (``parse-too-long``), a routing error (``route-order-too-high``) or a
    limit of the solver (``solve-too-deep``, ``solve-out-of-memory``)."""
    timings_ms: NotRequired[dict[str, float]]
    work_units: NotRequired[int]
    """Algebra work units spent (:mod:`incal.core.work`), with the timings."""
