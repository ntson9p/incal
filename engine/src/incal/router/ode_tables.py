r"""Routing of the numerical methods for differential equations (ADR-0020 §2, P5.13).

``euler``, ``improved_euler`` and ``runge_kutta`` take one equation of the first order, its
starting value, the length of a step and the place where the value is wanted::

    y'=x+y,\ y(0)=1,\ h=0.1,\ y(0.5)

in any order after the equation. The place can also be written ``x=0.5`` or ``0 \le x \le
0.5``, the starting value ``x_0=0,\ y_0=1``, and ``n=5`` is the number of steps. What is
missing is chosen: 10 steps, of the length 0.1 when no place is given either."""

from __future__ import annotations

from dataclasses import replace
from typing import Final

from incal.algebra.simplify import simplified
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Dec,
    Eq,
    Expr,
    Frac,
    Le,
    Lt,
    Meta,
    Mul,
    Neg,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.router.integral_equations import areas
from incal.router.odes import is_ode, ode_problem
from incal.router.problem import OdeSteps, Problem, RouteError
from incal.verify.odes import Given, Ode, real_value

TASKS: Final = ("euler", "improved_euler", "runge_kutta")
MAX_STEPS: Final = 1000
USUAL_COUNT: Final = 10
USUAL_STEP: Final = Dec("0.1")
"""What is taken when nothing is given."""
_PAIR: Final = 2


def _form() -> RouteError:
    return RouteError(
        "route-ode-table-form",
        "write an equation of the first order, its starting value, the step size and the place: "
        "y'=x+y, y(0)=1, h=0.1, y(0.5)",
    )


def ode_table_problem(expr: Expr, task: str) -> Problem:
    """The equation, its starting value and the steps in ``expr``."""
    listed = isinstance(expr, Tuple) and "bare" in expr.hints()
    items = expr.children() if listed else (expr,)
    about = [i for i in items if not _is_input(i)]
    if not is_ode(expr) or not about:
        raise _form()
    whole = about[0] if len(about) == 1 else Tuple(tuple(about), Meta(hints=("bare",)))
    if areas(whole):
        raise RouteError(
            "route-ode-calculus",
            "differential equations with integrals, limits or sums in them are not supported yet",
        )
    found = ode_problem(whole, "solve")
    ode = found.ode
    assert ode is not None
    if len(ode.names) != 1 or ode.order != 1:
        raise RouteError(
            "route-ode-table-order",
            "this method is for one equation of the first order; systems and equations of a "
            "higher order come later",
        )
    if ode.letters:
        raise RouteError(
            "route-ode-table-letters", "a numerical method needs numbers for all letters"
        )
    if "_" in ode.names[0] or "_" in ode.x.name or ode.conditions:
        raise _form()
    ode, steps = _way(ode, tuple(i for i in items if _is_input(i)))
    return replace(found, task=task, kind="ode_table", shown=expr, ode=ode, ode_steps=steps)


def _is_input(item: Expr) -> bool:
    """``h = 0.1``, ``x_0 = 0``, ``y(0.5)`` or ``0 \\le x \\le 1``"""
    if isinstance(item, Eq):
        return isinstance(item.lhs, Sym) and _is_constant(item.rhs)
    return _asked(item) is not None or _range(item) is not None


def _is_constant(e: Expr) -> bool:
    return not e.free_symbols() and not any(
        isinstance(n, Apply) and not n.is_known for _, n in e.walk()
    )


def _asked(item: Expr) -> tuple[str, Expr] | None:
    """``y(0.5)``, which the parser reads as ``y \\cdot 0.5``"""
    if isinstance(item, Apply) and not item.is_known and len(item.args) == 1:
        return (item.fn, item.args[0]) if _is_constant(item.args[0]) else None
    if not isinstance(item, Mul) or len(item.factors) != _PAIR:
        return None
    y, at = item.factors
    if not _is_constant(at):
        return None
    if isinstance(y, Sym):
        return y.name, at
    return (y.fn, at) if isinstance(y, Apply) and not y.is_known else None


def _range(item: Expr) -> tuple[Expr, Sym, Expr] | None:
    """``0 \\le x \\le 1``"""
    if not (isinstance(item, And) and len(item.items) == _PAIR):
        return None
    low, high = item.items
    if not (isinstance(low, (Le, Lt)) and isinstance(high, (Le, Lt))):
        return None
    if not isinstance(low.rhs, Sym) or low.rhs != high.lhs:
        return None
    if not (_is_constant(low.lhs) and _is_constant(high.rhs)):
        return None
    return low.lhs, low.rhs, high.rhs


def _way(ode: Ode, inputs: tuple[Expr, ...]) -> tuple[Ode, OdeSteps]:
    x, name = ode.x.name, ode.names[0]
    said: dict[str, Expr] = {}

    def note(what: str, value: Expr) -> None:
        if what in said:
            raise RouteError("route-ode-table-twice", "a value is given twice")
        said[what] = value

    names = {"h": "step", "n": "count", x: "end", f"{x}_0": "start", f"{name}_0": "value"}
    ranges = []
    for item in inputs:
        asked, between = _asked(item), _range(item)
        if isinstance(item, Eq) and isinstance(item.lhs, Sym) and item.lhs.name in names:
            note(names[item.lhs.name], item.rhs)
        elif asked is not None and asked[0] == name:
            note("end", asked[1])
        elif between is not None and between[1].name == x:
            ranges.append((between[0], between[2]))
        else:
            raise _form()
    for g in ode.given:
        note("start", g.at)
        note("value", g.value)
    if "start" not in said or "value" not in said:
        raise RouteError("route-ode-table-start", "a starting value is needed: y(0)=1")
    for a, b in ranges:
        if _same_number(a, said["start"]):
            note("end", b)
        elif _same_number(b, said["start"]):
            note("end", a)
        else:
            raise _form()
    start = said["start"]
    if any(real_value(said[k], {}) is None for k in ("start", "value")):
        raise _form()
    return (
        replace(ode, given=(Given(name, 0, start, said["value"]),)),
        _steps(start, said["value"], said.get("step"), said.get("count"), said.get("end")),
    )


def _steps(
    start: Expr, value: Expr, step: Expr | None, count: Expr | None, end: Expr | None
) -> OdeSteps:
    given = "-".join(
        name for name, v in (("step", step), ("count", count), ("end", end)) if v is not None
    )
    if step is not None and not _is_nonzero(step):
        raise _uneven()
    n = USUAL_COUNT if count is None else _whole(count)
    if end is None:
        h = USUAL_STEP if step is None else step
        end = simplified(Add((start, Mul((num(n), h)))))
        return OdeSteps(start, value, h, n, end, given)
    way = simplified(Add((end, Neg(start))))
    if not _is_nonzero(way):
        raise _uneven()
    if step is None:
        return OdeSteps(start, value, simplified(Frac(way, num(n))), n, end, given)
    ratio = rational_value(simplified(Frac(way, step)))
    if ratio is not None and ratio < 0:
        step, ratio = simplified(Neg(step)), -ratio
    if ratio is None or ratio.denominator != 1 or (count is not None and ratio != n):
        raise _uneven()
    return OdeSteps(start, value, step, _whole(num(ratio)), end, given)


def _uneven() -> RouteError:
    return RouteError(
        "route-ode-table-steps",
        f"a whole number of steps, from 1 to {MAX_STEPS}, must lead from the starting place to "
        "the place asked for",
    )


def _whole(e: Expr) -> int:
    q = rational_value(e)
    if q is None or q.denominator != 1 or not 1 <= q <= MAX_STEPS:
        raise _uneven()
    return int(q)


def _is_nonzero(e: Expr) -> bool:
    v = real_value(e, {})
    return v is not None and abs(v) > 1e-12


def _same_number(a: Expr, b: Expr) -> bool:
    return rational_value(simplified(Add((a, Neg(b))))) == 0


__all__ = ["MAX_STEPS", "TASKS", "ode_table_problem"]
