"""Reading input in the API process: ``/v1/parse`` and timeout documents.

Parsing is cheap and bounded (the parser caps length and nesting), so it
runs in the API process, in a thread (docs/02 §2.2 allows either side); it
never imports SymPy.

Engine features still being built are detected, not assumed:
``Assumption.span``, ``Assumption.alternatives``, ``RouteError.params`` and
``parse_latex(overrides=…)``.
"""

from __future__ import annotations

import dataclasses
from collections.abc import Mapping
from typing import Any

from incal import router
from incal.parse import ParseError, ParseResult, parse_latex
from incal.pipeline import problem_hash
from incal.present.latex import to_latex
from incal.present.messages import load_bundle
from incal.present.schema import (
    SCHEMA_ID,
    AssumptionDoc,
    ProblemDoc,
    SolutionDoc,
    VerificationDoc,
)
from incal.present.text import to_text
from incal_service.engine import engine_version, localized, service_message
from incal_service.models import (
    AssumptionOut,
    ErrorBody,
    MathOut,
    ParseResponse,
    ProblemOut,
)


def _parse(latex: str, overrides: Mapping[str, str], task: str) -> ParseResult:
    if overrides:
        # TODO(engine): call parse_latex(latex, overrides=...) directly once the
        # parser has the argument (the API rejects overrides until then).
        kwargs: dict[str, Any] = {"overrides": dict(overrides)}
        return parse_latex(latex, task=task, **kwargs)
    return parse_latex(latex, task=task)


def _span(value: object) -> tuple[int, int] | None:
    if isinstance(value, tuple) and len(value) == 2 and all(isinstance(v, int) for v in value):
        return (value[0], value[1])
    return None


def _json_like(value: object) -> Any:
    """Assumption alternatives as JSON: strings stay, dataclasses become
    objects, anything else its ``str``."""
    if isinstance(value, str | int | float | bool) or value is None:
        return value
    if dataclasses.is_dataclass(value) and not isinstance(value, type):
        return {k: _json_like(v) for k, v in dataclasses.asdict(value).items()}
    if isinstance(value, tuple | list):
        return [_json_like(v) for v in value]
    return str(value)


def interpret(
    latex: str, task: str, locale: str, overrides: Mapping[str, str] | None = None
) -> ParseResponse:
    """How the engine reads ``latex``: the expression, the assumptions made
    (localized), and the problem ``route`` makes of it for ``task``.

    Never raises for bad input: parse errors come back with their key,
    message and span; routing errors with their key and message.
    """
    bundle = load_bundle(locale)
    version = engine_version()
    try:
        parsed = _parse(latex, overrides or {}, task)
    except ParseError as err:
        return ParseResponse(
            status="invalid_input",
            engine_version=version,
            input=latex,
            error=ErrorBody(
                key=err.key,
                message=localized(bundle, err.key, err.message),
                span=_span(err.span),
            ),
        )
    except (ValueError, KeyError) as err:
        if not overrides:
            raise
        # TODO(engine): expect a ParseError with its own key for a bad override.
        return ParseResponse(
            status="invalid_input",
            engine_version=version,
            input=latex,
            error=ErrorBody(key="parse-bad-override", message=str(err)),
        )
    assumptions = [
        AssumptionOut(
            id=a.id,
            message_key=a.message_key,
            message=localized(bundle, a.message_key, a.message_key, dict(a.params)),
            chosen=a.chosen,
            span=_span(getattr(a, "span", None)),
            alternatives=[_json_like(x) for x in getattr(a, "alternatives", ()) or ()],
        )
        for a in parsed.assumptions
    ]
    expression = MathOut(latex=to_latex(parsed.expr), text=to_text(parsed.expr))
    try:
        problem = router.route(parsed.expr, task)
    except router.RouteError as err:
        params = getattr(err, "params", None) or {}
        return ParseResponse(
            status="unsupported",
            engine_version=version,
            input=latex,
            interpretation=expression,
            assumptions=assumptions,
            error=ErrorBody(key=err.key, message=localized(bundle, err.key, str(err), params)),
        )
    return ParseResponse(
        status="ok",
        engine_version=version,
        input=latex,
        interpretation=expression,
        assumptions=assumptions,
        problem=ProblemOut(
            latex=to_latex(problem.goal),
            text=to_text(problem.goal),
            task=problem.task,
            hash=problem_hash(problem.task, problem.goal, latex),
        ),
    )


# -- documents the service writes itself ----------------------------------------


def timeout_doc(
    latex: str, task: str, locale: str, overrides: Mapping[str, str], limit_s: float
) -> SolutionDoc:
    """A Solution document with ``status: "timeout"``.

    Mirrors the engine's own failure documents; the problem part comes from
    :func:`interpret` (cheap), so a timed-out problem has the same hash as
    when it is solved.
    """
    try:
        reading = interpret(latex, task, locale, overrides)
    except Exception:  # the parse is a nicety here; never fail a timeout on it
        reading = None
    if reading is not None and reading.problem is not None:
        problem = ProblemDoc(
            input=latex,
            latex=reading.problem.latex,
            text=reading.problem.text,
            task=reading.problem.task,
            hash=reading.problem.hash,
        )
    else:
        problem = ProblemDoc(
            input=latex, latex="", text="", task=task, hash=problem_hash(task, None, latex)
        )
    assumptions = [
        AssumptionDoc(id=a.id, message_key=a.message_key, message=a.message, chosen=a.chosen)
        for a in (reading.assumptions if reading is not None else [])
    ]
    return SolutionDoc(
        schema=SCHEMA_ID,
        status="timeout",
        engine_version=engine_version(),
        problem=problem,
        assumptions=assumptions,
        answer=None,
        conditions=[],
        verification=VerificationDoc(status="unknown", method="not solved"),
        steps=[],
        error=service_message(locale, "service-timeout", {"seconds": f"{limit_s:g}"}),
    )
