"""The steps of the applications of integrals (ADR-0018 §6): where the
curves meet, which one is on top, the set-up integral and its value.

Each step is checked by :func:`incal.verify.applications.verify_application`:
the meeting points and the set-up by their certificates, the values at the
test points and the integrals' values as values.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from incal.core.steps import Level, Msg, Param, Step, StepKind
from incal.ir.nodes import (
    EMPTY_SET,
    And,
    Approx,
    Derivative,
    Eq,
    Expr,
    In,
    Int,
    Integral,
    Le,
    Or,
    Sym,
)
from incal.solvers.analysis.common import fact
from incal.solvers.derivative.variants import dependent

if TYPE_CHECKING:
    from incal.verify.applications import Region

X, Y = Sym("x"), Sym("y")


def other(t: Sym) -> Sym:
    """The letter of the curves' values: ``y`` for curves ``y = f(x)``."""
    return Y if t == X else X


def curve(region: Region, e: Expr) -> Eq:
    """``y = f(x)`` (``x = g(y)``) for the right side ``e``."""
    return Eq(other(region.variable), e)


def axis_line(region: Region) -> Eq:
    """The line the one-curve region lies on: ``y = 0`` (``x = 0``)."""
    return Eq(other(region.variable), Int(0))


def listed(values: list[Expr], t: Sym) -> Expr:
    """``t = a or t = b`` (``t \\in ∅`` for none)."""
    if not values:
        return In(t, EMPTY_SET)
    if len(values) == 1:
        return Eq(t, values[0])
    return Or(tuple(Eq(t, v) for v in values))


def meeting_step(region: Region, equation: Eq, solutions: Expr, children: tuple[Step, ...]) -> Step:
    """``f = g`` to its solutions: where the curves meet (one curve: where
    it meets the axis)."""
    one = len(region.curves) == 1
    none = solutions == In(region.variable, EMPTY_SET)
    key = "app-meet-axis" if one else "app-meet"
    if none:
        key += "-none"
    params: dict[str, Param] = {"equation": equation, "solutions": solutions}
    f, g = region.pair
    params["first"] = curve(region, f)
    params["second"] = axis_line(region) if one else curve(region, g)
    return fact("app.intersections", key, equation, solutions, params, children=children)


def axis_meeting_step(
    region: Region, equation: Eq, solutions: Expr, children: tuple[Step, ...]
) -> Step:
    """``f = c`` to its solutions: where a curve meets the axis of
    revolution ``y = c``."""
    none = solutions == In(region.variable, EMPTY_SET)
    key = "app-axis-meet-none" if none else "app-axis-meet"
    assert region.axis is not None
    params: dict[str, Param] = {
        "equation": equation,
        "solutions": solutions,
        "first": curve(region, equation.lhs),
        "axis": region.axis,
    }
    return fact("app.axis-meeting", key, equation, solutions, params, children=children)


def no_meeting_step(
    region: Region, equation: Eq, claim: Expr, a: Expr, b: Expr, *, axis: bool
) -> Step:
    """``f = g`` has no solution on ``[a, b]``: the difference keeps one sign
    there (``claim``: ``f - g > 0`` or ``< 0``), by interval arithmetic,
    when the equation cannot be solved exactly (``axis``: the curve and the
    axis of revolution)."""
    t = region.variable
    params: dict[str, Param] = {
        "equation": equation,
        "claim": claim,
        "lo": Eq(t, a),
        "hi": Eq(t, b),
        "first": curve(region, equation.lhs),
    }
    if axis:
        key = "app-no-meet-revolution"
        assert region.axis is not None
        params["axis"] = region.axis
    elif len(region.curves) == 1:
        key = "app-no-meet-axis"
        params["second"] = axis_line(region)
    else:
        key = "app-no-meet"
        params["second"] = curve(region, equation.rhs)
    return fact("app.no-meeting", key, equation, claim, params)


def side_step(
    region: Region,
    *,
    above: bool,
    written: Expr,
    value: Expr,
    difference: Expr,
    near: Expr,
    point: Expr,
    cell: tuple[Expr, Expr],
    radii: tuple[Expr, Expr],
    children: tuple[Step, ...],
    approx: Expr | None = None,
) -> Step:
    """Which side of the axis the region lies on between two cut points:
    the distance from the axis to the nearer curve at a test point."""
    t = region.variable
    assert region.axis is not None
    key = "app-side-above" if above else "app-side-below"
    if t == Y:
        key += "-right"  # curves x = g(y): right and left, not above and below
    if approx is not None:
        key += "-approx"
    params: dict[str, Param] = {
        "lo": Eq(t, cell[0]),
        "hi": Eq(t, cell[1]),
        "point": Eq(t, point),
        "difference": difference,
        "written": written,
        "value": value,
        "near": curve(region, near),
        "axis": region.axis,
        "outer": Eq(Sym("R"), radii[0]),
        "inner": Eq(Sym("r"), radii[1]),
    }
    if approx is not None:
        params["approx"] = approx
    return fact("app.side", key, written, value, params, children=children, level=Level.MINOR)


def ends_step(region: Region, solutions: Expr, a: Expr, b: Expr, *, through: bool) -> Step:
    """From where the curves meet to the ends of a region closed by one
    line: the line and the nearest meeting point (``through``: the curves
    also meet on the line itself)."""
    t = region.variable
    assert region.line is not None
    c = region.line
    end = a if b == c else b
    span = And((Le(a, t), Le(t, b)))
    params: dict[str, Param] = {"line": Eq(t, c), "end": Eq(t, end), "range": span}
    key = "app-ends-line-through" if through else "app-ends-line"
    return fact("app.ends", key, solutions, span, params, level=Level.MINOR)


def inside_step(
    region: Region, before: Expr, after: Expr, a: Expr, b: Expr, *, axis: bool = False
) -> Step:
    """The solutions strictly between the ends of the region (``axis``:
    where a curve meets the axis of revolution)."""
    t = region.variable
    none = after == In(t, EMPTY_SET)
    params: dict[str, Param] = {"lo": Eq(t, a), "hi": Eq(t, b), "solutions": after}
    key = "app-inside-none" if none else "app-inside"
    if none and axis:
        key += "-revolution"
        assert region.axis is not None
        params["axis"] = region.axis
    elif none and len(region.curves) == 1:
        key += "-axis"
    return fact("app.inside", key, before, after, params, level=Level.MINOR)


def test_step(
    region: Region,
    *,
    written: Expr,
    value: Expr,
    difference: Expr,
    upper: Expr | None,
    point: Expr,
    cell: tuple[Expr, Expr],
    children: tuple[Step, ...],
    approx: Expr | None = None,
) -> Step:
    """The value of the difference at a test point between two cut points:
    which curve is on top there (``upper`` ``None``: the one curve lies below
    the axis)."""
    t = region.variable
    if len(region.curves) == 1:
        key = "app-above-axis" if upper is not None else "app-below-axis"
    else:
        key = "app-upper"
    if t == Y:
        key += "-right"  # curves x = g(y): right and left, not above and below
    if approx is not None:
        key += "-approx"
    params: dict[str, Param] = {
        "lo": Eq(t, cell[0]),
        "hi": Eq(t, cell[1]),
        "point": Eq(t, point),
        "difference": difference,
        "written": written,
        "value": value,
        "curve": curve(region, region.curves[0]),
    }
    if upper is not None:
        params["upper"] = curve(region, upper)
    if approx is not None:
        params["approx"] = approx
    return fact("app.upper", key, written, value, params, children=children, level=Level.MINOR)


def slope_symbol(region: Region) -> Derivative:
    """``dy/dx`` (``dx/dy`` for a curve ``x = g(y)``)."""
    t = region.variable
    return Derivative(dependent(other(t).name, t), t)


def slope_step(region: Region, slope: Expr, children: tuple[Step, ...]) -> Step:
    """The curve's slope ``dy/dx`` by the derivative solver's steps."""
    t = region.variable
    f = region.curves[0]
    params: dict[str, Param] = {
        "curve": curve(region, f),
        "slope": Eq(slope_symbol(region), slope),
    }
    return fact("app.slope", "app-slope", Derivative(f, t), slope, params, children=children)


def rewrite_step(
    rule: str,
    key: str,
    before: Expr,
    after: Expr,
    params: dict[str, Param],
    *,
    children: tuple[Step, ...] = (),
) -> Step:
    """A rewriting of the integrand of the set-up (``before`` and ``after``
    are the whole set-up)."""
    return fact(rule, key, before, after, params, children=children)


def numeric_step(before: Expr, after: Expr, integral: Integral) -> Step:
    """The set-up worked out numerically: ``integral`` has no closed form."""
    params: dict[str, Param] = {"integral": integral, "approx": Approx(before, after)}
    return fact("app.numeric", "app-integral-numeric", before, after, params)


def setup_step(
    region: Region,
    setup: Expr,
    rule: str,
    key: str,
    ends: tuple[Expr, Expr] | None,
    *,
    extra: dict[str, Param] | None = None,
) -> Step:
    """``A`` to the integrals of the set-up."""
    t = region.variable
    params: dict[str, Param] = {"setup": Eq(region.name, setup), "var": t, **(extra or {})}
    if ends is not None:
        params["lo"] = Eq(t, ends[0])
        params["hi"] = Eq(t, ends[1])
        key += "-ends"
    return fact(rule, key, region.name, setup, params)


def integral_step(
    before: Expr, after: Expr, integral: Integral, value: Expr, children: tuple[Step, ...]
) -> Step:
    """One integral of the set-up worked out (its steps below)."""
    params: dict[str, Param] = {"integral": integral, "value": value}
    return fact("app.integral", "app-integral", before, after, params, children=children)


def engine_step(before: Expr, after: Expr, integral: Integral, value: Expr, engine: str) -> Step:
    """An integral of the set-up an engine works out without steps."""
    params: dict[str, Param] = {"integral": integral, "value": value, "engine": engine}
    return Step(
        rule_id="core.gap",
        kind=StepKind.GAP,
        level=Level.MAJOR,
        title=Msg.of("app-integral-engine.title", params),
        explanation=Msg.of("app-integral-engine", params),
        before=before,
        after=after,
    )


__all__ = [
    "axis_line",
    "axis_meeting_step",
    "curve",
    "engine_step",
    "inside_step",
    "integral_step",
    "listed",
    "meeting_step",
    "other",
    "rewrite_step",
    "setup_step",
    "side_step",
    "slope_step",
    "slope_symbol",
    "test_step",
]
