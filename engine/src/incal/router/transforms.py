r"""Reading transforms (ADR-0021 §2, ADR-0022).

* ``\mathcal{L}\{f(t)\}`` and ``\mathcal{L}^{-1}\{F(s)\}``, with the variables written
  or not; with a name for the answer, ``F(s) = \mathcal{L}\{…\}``.
* An expression, or ``f(t) = …``, with the task ``laplace`` or ``inverse_laplace``.
* A list: after the transform the definitions of its functions
  (``\mathcal{L}\{f(t)\},\ f(t) = \begin{cases}…\end{cases}``), a period
  (``f(t+2) = f(t)``) and conditions on letters (``a > 0``). The pieces of a function can
  also follow one after the other: ``f(t) = t,\ 0 \le t < 1,\ f(t) = 1,\ t \ge 1``.
  A function without a formula can have values at 0: ``\mathcal{L}\{y'' + y\},\ y(0) = 1``.
* ``\mathcal{L}\{y\} = \frac{1}{s^2+1}``: the function ``y``.

The same forms are read for the Fourier transform (three definitions, one task for each),
the Z transform and the Mellin transform. A period and values at 0 belong to the Laplace
transform. ``|z| > 2`` after an inverse Z transform and ``0 < s < 1`` after an inverse
Mellin transform say where the transform exists.

The unit step function, the unit impulse and functions in pieces belong to
transforms and to differential equations. Every other problem with one of them is
answered with "not supported yet" (:func:`check_switches`).
"""

from __future__ import annotations

from dataclasses import replace
from typing import Final

from incal.ir.nodes import (
    SWITCHES,
    TRANSFORMS,
    And,
    Apply,
    At,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Domain,
    Eq,
    Expr,
    Ge,
    Gt,
    Int,
    Piecewise,
    Sym,
    Transform,
    Tuple,
)
from incal.ir.subst import free_letters, substitute
from incal.ir.transforms import (
    default_target,
    default_variable,
    family,
    is_inverse,
    opposite,
    usual_letter_taken,
)
from incal.router import conditions
from incal.router.odes import place_of
from incal.router.pieces import is_everywhere, joined_pieces, period_of
from incal.router.problem import Problem, RouteError, is_inequality
from incal.verify.odes import Given

TASKS: Final = (
    "laplace",
    "inverse_laplace",
    "fourier",
    "inverse_fourier",
    "fourier_unitary",
    "inverse_fourier_unitary",
    "fourier_frequency",
    "inverse_fourier_frequency",
    "z_transform",
    "inverse_z_transform",
    "mellin",
    "inverse_mellin",
)
NAMES: Final = ("f", "g", "h", "y", "F", "G", "H", "X", "Y")
"""Letters that name a function without its variable, as in ``F = \\frac{1}{s}``."""


def has_transforms(expr: Expr) -> bool:
    """``expr`` has a transform in it."""
    return any(isinstance(n, Transform) for _, n in expr.walk())


def has_switches(expr: Expr) -> bool:
    """``expr`` has a unit step function, a unit impulse or a function in pieces in it."""
    return any(
        isinstance(n, Piecewise) or (isinstance(n, Apply) and n.fn in SWITCHES)
        for _, n in expr.walk()
    )


def check_switches(expr: Expr) -> None:
    """Refuse these functions in the problems that cannot use them yet."""
    if has_switches(expr):
        raise RouteError(
            "route-pieces-later",
            "functions in pieces, the unit step function and the unit impulse are supported in "
            "transforms, Fourier series and differential equations only",
        )


def transform_problem(expr: Expr, task: str) -> Problem:
    """The transform that ``expr`` asks for."""
    if task not in ("auto", *TASKS):
        raise RouteError("route-transform-task", "choose the task of the transform, or auto")
    items = expr.items if isinstance(expr, Tuple) and "bare" in expr.hints() else (expr,)
    asked, *rest = items
    goal, lhs = _asked(asked, task)
    region, rest = _region(goal, rest)
    values, rest = _values(goal, rest)
    definitions, period, given = _facts(goal, rest)
    if goal.kind != "laplace" and (values or period is not None):
        raise RouteError(
            "route-transform-laplace-only",
            "values at 0 and a period are read for Laplace transforms only",
        )
    if any(g.name in definitions for g in values):
        raise _form(goal.kind)
    periodic = None if period is None else goal.expr
    goal = _with_definitions(goal, definitions, period)
    _check(goal)
    problem = Problem(
        task,
        goal,
        goal.var,
        kind="transform",
        shown=None if expr == goal else expr,
        answer_lhs=lhs,
        period=period,
        periodic=periodic,
        values=values,
        exists=region,
        notes=(
            *(("assume-transform-letter",) if usual_letter_taken(goal) else ()),
            *_DEFINITIONS.get(goal.kind, ()),
            *_signals(goal),
        ),
    )
    if given:
        found = conditions.with_conditions(problem, given, expr)
        if not isinstance(found.goal, Transform):  # pragma: no cover - keeps the node
            raise AssertionError("a transform stays a transform")
        problem = replace(found, variable=found.goal.var)
    return problem


_DEFINITIONS: Final[dict[str, tuple[str, ...]]] = {
    "fourier": ("assume-fourier-definition",),
    "inverse_fourier": ("assume-fourier-definition",),
    "fourier_unitary": ("assume-fourier-unitary",),
    "inverse_fourier_unitary": ("assume-fourier-unitary",),
    "fourier_frequency": ("assume-fourier-frequency",),
    "inverse_fourier_frequency": ("assume-fourier-frequency",),
    "z_transform": ("assume-z-one-sided",),
    "inverse_z_transform": ("assume-z-one-sided",),
}
"""The definition that the solution uses, said with every answer."""


def _signals(goal: Transform) -> tuple[str, ...]:
    r"""What ``\operatorname{rect}``, ``tri`` and ``sinc`` stand for: books differ"""
    names = {n.fn for _, n in goal.walk() if isinstance(n, Apply)}
    if "sinc" in names:
        names.add("rect")  # it is in the transform
    return tuple(f"assume-fourier-{n}" for n in ("rect", "tri", "sinc") if n in names)


# -- what is asked -------------------------------------------------------------------
def _asked(e: Expr, task: str) -> tuple[Transform, Expr | None]:
    """The transform and the name of its value."""
    if isinstance(e, Transform):
        if task in TRANSFORMS and task != e.kind:
            raise RouteError(
                "route-transform-twice",
                "the input is a transform already: choose the task auto, or write only "
                "the function",
            )
        return e, None
    if isinstance(e, Eq):
        if isinstance(e.rhs, Transform) and _is_name(e.lhs):
            return _asked(e.rhs, task)[0], e.lhs
        if isinstance(e.lhs, Transform) and _is_name(e.rhs):
            return _asked(e.lhs, task)[0], None
        if isinstance(e.lhs, Transform) and not has_transforms(e.rhs):
            return _inverse_of(e.lhs, e.rhs)
        if task in TRANSFORMS and _is_name(e.lhs) and not has_transforms(e.rhs):
            assert isinstance(e.lhs, (Apply, Sym))
            var = e.lhs.args[0] if isinstance(e.lhs, Apply) else None
            return _of_task(e.rhs, task, var if isinstance(var, Sym) else None), None
    if has_transforms(e) or isinstance(e, (Eq, Claim, Tuple)) or is_inequality(e):
        kinds = [n.kind for _, n in e.walk() if isinstance(n, Transform)]
        raise _form(kinds[0] if kinds else task)
    if task not in TRANSFORMS:
        raise _form(task)
    return _of_task(e, task, None), None


def _of_task(f: Expr, task: str, var: Sym | None) -> Transform:
    """The transform of the expression ``f``."""
    letters = free_letters(f)
    names = [s.name for s in letters] + _functions(f)
    counts = family(task) == "z_transform"
    if var is None:
        name = default_variable(task, names)
        var = next((s for s in letters if s.name == name), None)
        if var is None and family(task) == "fourier" and len(letters) == 1:
            (var,) = letters  # \frac{1}{1+t^2} for an inverse transform
        if var is None:
            var = Sym(name, Domain.INTEGER if counts and not is_inverse(task) else Domain.REAL)
    target = default_target(task, [*names, var.name])
    whole = Domain.INTEGER if counts and is_inverse(task) else Domain.REAL
    return Transform(task, f, var, Sym(target, whole))


def _functions(f: Expr) -> list[str]:
    return [n.fn for _, n in f.walk() if isinstance(n, Apply) and not n.is_known]


def _is_name(e: Expr) -> bool:
    """``F(s)``, ``F``: a name, not an expression."""
    if isinstance(e, Apply):
        return not e.is_known and len(e.args) == 1 and isinstance(e.args[0], Sym)
    return isinstance(e, Sym) and e.name in NAMES


def _inverse_of(left: Transform, value: Expr) -> tuple[Transform, Expr | None]:
    """``\\mathcal{L}\\{y\\} = F(s)`` asks for ``y(t)``, ``\\mathcal{L}^{-1}\\{Y\\} = f(t)`` for
    ``Y(s)``."""
    if not (_is_name(left.expr) and isinstance(left.target, Sym)):
        raise _form(left.kind)
    var = left.var
    if var == left.expr:  # \mathcal{F}\{y\} = …: the name is no variable
        taken = [s.name for s in free_letters(value)] + [var.name]
        var = Sym(default_target(opposite(left.kind), taken))
    return Transform(opposite(left.kind), value, left.target, var), left.expr


# -- what is known ---------------------------------------------------------------------
def _facts(
    goal: Transform, items: list[Expr]
) -> tuple[dict[str, tuple[Sym, Expr]], Expr | None, tuple[Expr, ...]]:
    """The functions that are defined after the transform, the period of the
    function and the conditions."""
    definitions: dict[str, tuple[Sym, Expr]] = {}
    period: Expr | None = None
    others: list[Expr] = []
    called = _functions(goal.expr)
    for item in joined_pieces(items, called):
        if _is_region(item, goal):
            continue
        if isinstance(item, Eq) and isinstance(item.lhs, Apply) and item.lhs.fn in called:
            found = period_of(item, goal.var)
            if found is not None and period is None:
                period = found
                continue
            arg = item.lhs.args[0]
            if not isinstance(arg, Sym) or item.lhs.fn in definitions:
                raise _form(goal.kind)
            definitions[item.lhs.fn] = (arg, item.rhs)
            continue
        others.append(item)
    given = conditions.read(others)
    if given is None:
        raise _form(goal.kind)
    return definitions, period, given


def _values(goal: Transform, items: list[Expr]) -> tuple[tuple[Given, ...], list[Expr]]:
    """``y(0) = 1`` and ``y'(0) = 2`` for functions without a formula, and the other items."""
    called = _functions(goal.expr)
    values: dict[tuple[str, int], Given] = {}
    rest: list[Expr] = []
    for item in items:
        found = _value(item, goal.var) if isinstance(item, Eq) else None
        if found is None or found.name not in called:
            rest.append(item)
            continue
        letters = {goal.var, goal.target}
        if (
            found.at != Int(0)
            or letters & set(free_letters(found.value))
            or _functions(found.value)
        ):
            raise _form(goal.kind)
        if (found.name, found.order) in values:
            raise _form(goal.kind)
        values[(found.name, found.order)] = found
    return tuple(values.values()), rest


def _value(item: Eq, t: Sym) -> Given | None:
    """``y'(0) = 2``; the place is a number, so this is no definition."""
    for side, value in ((item.lhs, item.rhs), (item.rhs, item.lhs)):
        found = place_of(side, t)
        if found is not None and not free_letters(found[2]):
            return Given(*found, value)
    return None


def _region(goal: Transform, items: list[Expr]) -> tuple[tuple[Expr, ...], list[Expr]]:
    """Where the transform exists, said after an inverse Z or Mellin transform:
    ``|z| > \\frac12``, ``0 < s < 1``."""
    if goal.kind not in ("inverse_z_transform", "inverse_mellin"):
        return (), items
    inside = [
        i for i in items if (is_inequality(i) or isinstance(i, And)) and not i.free_of(goal.var)
    ]
    return tuple(inside), [i for i in items if i not in inside]


def _is_region(item: Expr, goal: Transform) -> bool:
    """``t > 0`` after a transform, ``s > 2`` after an inverse transform: known anyway"""
    if goal.kind in ("laplace", "z_transform", "mellin"):
        return is_everywhere(item, goal.var)
    if goal.kind != "inverse_laplace":
        return False
    return isinstance(item, (Gt, Ge)) and item.lhs == goal.var and not free_letters(item.rhs)


def _with_definitions(
    goal: Transform, definitions: dict[str, tuple[Sym, Expr]], period: Expr | None
) -> Transform:
    """The transform with ``f(t-2)`` replaced by its value."""
    if period is not None and not (
        isinstance(goal.expr, Apply) and goal.expr.args == (goal.var,) and definitions
    ):
        raise RouteError(
            "route-transform-period",
            "write the transform of the periodic function alone and define it on one period",
        )

    def replaced(e: Expr) -> Expr:
        if isinstance(e, Apply) and e.fn in definitions and len(e.args) == 1:
            var, body = definitions[e.fn]
            return substitute(body, {var: replaced(e.args[0])})
        if isinstance(e, (Derivative, At)) and any(
            isinstance(n, Apply) and n.fn in definitions for _, n in e.walk()
        ):
            raise _form(goal.kind)
        return e.rebuild(tuple(replaced(c) for c in e.children())) if e.children() else e

    if not definitions:
        return goal
    return Transform(goal.kind, replaced(goal.expr), goal.var, goal.target, goal.meta)


def _check(goal: Transform) -> None:
    complex_ones = family(goal.kind) in ("fourier", "z_transform")
    if not complex_ones and any(
        isinstance(n, Const) and n.kind is ConstKind.I for _, n in goal.walk()
    ):
        raise RouteError(
            "route-transform-real", "transforms with complex numbers are not supported yet"
        )
    if has_transforms(goal.expr):
        raise RouteError("route-transform-inside", "write one transform at a time")
    if goal.var in free_letters(goal.target) or not isinstance(goal.target, Sym):
        raise _form(goal.kind)
    names = {x.name for x in free_letters(goal.expr)}
    if goal.kind == "inverse_laplace" and "t" in names and goal.var.name not in names:
        raise RouteError(
            "route-transform-letter",
            "write the transform with the letter s; the letter t belongs to the function",
        )


def _form(kind: str) -> RouteError:
    """``kind``: the transform or the task"""
    group = family(kind) if kind in TRANSFORMS else "laplace"
    example = {
        "fourier": r"\mathcal{F}\{e^{-|t|}\}",
        "mellin": r"\mathcal{M}\{e^{-x}\}",
        "z_transform": r"\mathcal{Z}\{n 2^n\}",
    }.get(group)
    if example is None:
        return RouteError(
            "route-transform-form",
            "write one transform such as \\mathcal{L}\\{t e^{2t}\\}, and after it only definitions "
            "such as f(t)=..., values such as y(0)=1 and conditions such as a > 0",
        )
    return RouteError(
        f"route-transform-form-{group.replace('_', '-')}",
        f"write one transform such as {example}, and after it only definitions such as "
        "f(t)=... and conditions such as a > 0",
    )


__all__ = [
    "TASKS",
    "check_switches",
    "has_switches",
    "has_transforms",
    "transform_problem",
]
