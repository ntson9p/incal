r"""Problems that have no answer because a part has no real value.

``\int \frac{1}{0} dx``, ``\frac{d}{dx} \ln(-1)`` and ``x = \sqrt{-4}`` are
refused before a solver sees them, with the part and the reason (docs/07
§1.4). The solvers work with every part that does not depend on the variable
as with any other constant, so they would answer ``\frac{1}{0} x + C``.

In every problem: numbers without a real value, and anything over 0. In a
problem about a function also one that is real nowhere (``\ln(-1-x^2)``): its
domain is empty and an equation with it has no solution, which are answers,
but it has no derivative, integral or limit. These need a function that is
real on an interval: ``\sqrt{-x^2}`` has an intercept, and no derivative.
In a limit also a function without values near the point, in a definite
integral one without values on a part of the interval, and in a derivative at
a point a function without a value there.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from typing import Final

from incal.core.steps import Step
from incal.ir.nodes import At, Derivative, Expr, Int, Integral, Limit, Sym
from incal.present.latex import to_latex
from incal.present.messages import MathValue, Value
from incal.present.text import to_text
from incal.router import Problem
from incal.solvers.limit.domain import undefined_near
from incal.verify.real_values import (
    Undefined,
    is_complex,
    never_real,
    never_together,
    undefined_at,
    undefined_between,
    undefined_part,
)

_CALCULUS: Final = ("derivative", "point", "line", "integral", "definite", "limit")
"""The problems about a function that has to be real on an interval."""
_FUNCTIONS: Final = ("analysis", "optimization", "application", "identity")
"""The problems about a function that has to be real somewhere."""

Refusal = tuple[str, Mapping[str, Value]]
"""A message key and its parameters."""


def refusal(source: Expr, problem: Problem) -> Refusal | None:
    """Why the problem ``source`` (as it was read) has no answer."""
    found = undefined_part(source)
    if found is None and problem.kind in _CALCULUS:
        found = undefined_part(source, functions=True)
    elif found is None and problem.kind in _FUNCTIONS and problem.task != "domain":
        found = undefined_part(source, functions=True, points=True)
    if found is not None:
        return _reason(found)
    parts = never_together(source) if problem.kind in _CALCULUS else None
    if parts is not None:
        return "undefined-together", {"parts": _listed(parts), "letters": _letters(source)}
    goal = problem.goal
    if problem.kind == "limit" and isinstance(goal, Limit):
        near = undefined_near(goal)
        if near is not None:
            place: dict[str, Value] = {"t": _math(goal.var), "p": _math(goal.point)}
            if near.below is not None:
                place["below"] = _math(near.below.part)
                return "undefined-near-sides", {"part": _math(near.what.part), **place}
            return _where(near.what, near.key, place)
    for _, n in source.walk():
        if isinstance(n, Integral) and n.lower is not None and n.upper is not None:
            found = undefined_between(n.expr, n.var, n.lower, n.upper)
            if found is not None:
                bounds = {"a": _math(n.lower), "b": _math(n.upper)}
                return _where(found, "undefined-between", {"t": _math(n.var), **bounds})
    point = _point(problem)
    if point is not None:
        f, x, a = point
        found = undefined_at(f, {x: a})
        if found is not None and found.reason == "power":
            return _reason(found)
        if found is not None:
            return "undefined-at-point", _at(found.part, x, a)
    return None


def answer_refusal(problem: Problem, steps: Iterable[Step], answer: Expr) -> Refusal | None:
    """Why the answer found is none: a part of it has no real value, or the
    value of a limit or a definite integral is not real, ``i|a|``. For a
    derivative at a point, or a tangent line, that is the formula, such as
    ``\\frac{1}{2\\sqrt{x}}`` at ``x = 0``. The steps are looked at too then,
    because ``\\frac{0}{|0|}``, from ``\\frac{d}{dx} |x|``, is tidied up to 0
    later."""
    in_complex = is_complex(problem.goal)
    point = _point(problem)
    if point is None:
        value = problem.kind in ("limit", "definite")
        found = undefined_part(answer, functions=value, in_complex=in_complex)
        if found is not None:
            return "undefined-answer", {"part": _math(found.part)}
        if value and not in_complex and never_real(answer):
            return "undefined-complex-answer", {}
        return None
    _, x, a = point
    for e in (*(s.after for s in steps), answer):
        found = undefined_part(e, in_complex=in_complex)
        if found is not None:
            return "undefined-derivative-at-point", _at(found.part, x, a)
    return None


def _where(found: Undefined, key: str, place: dict[str, Value]) -> Refusal:
    """``key`` says where there is no value. A fractional power says how to
    write the real root instead."""
    if found.reason == "power":
        key = "undefined-power-negative"
    return key, {"part": _math(found.part), "inside": _math(found.inside), **place}


def _point(problem: Problem) -> tuple[Expr, Sym, Expr] | None:
    """The function, its variable and the point of a derivative there."""
    if problem.kind == "line" and problem.line is not None:
        return problem.line.f, problem.line.x, problem.line.a
    goal = problem.goal
    if problem.kind != "point" or not isinstance(goal, At):
        return None
    f = goal.expr
    while isinstance(f, Derivative):
        f = f.expr
    return f, goal.var, goal.point


def _reason(found: Undefined) -> Refusal:
    params: dict[str, Value] = {"part": _math(found.part), "inside": _math(found.inside)}
    if found.inside.free_symbols():
        params["letters"] = _letters(found.inside)
        return f"undefined-{found.reason}-everywhere", params
    if found.reason == "division" and found.inside != Int(0):
        return "undefined-division-zero", params
    return f"undefined-{found.reason}", params


def _letters(e: Expr) -> MathValue:
    return _listed([Sym(name) for name in sorted({s.name for s in e.free_symbols()})])


def _listed(items: Iterable[Expr]) -> MathValue:
    shown = [_math(e) for e in items]
    return MathValue(",\\ ".join(s.latex for s in shown), ", ".join(s.text for s in shown))


def _at(part: Expr, x: Sym, a: Expr) -> dict[str, Value]:
    return {"part": _math(part), "t": _math(x), "p": _math(a)}


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["Refusal", "answer_refusal", "refusal"]
