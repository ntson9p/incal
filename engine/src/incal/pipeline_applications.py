r"""The pipeline of the applications of integrals (ADR-0018 §6): an area, a
volume of revolution and an arc length, from the region the router gives
to a Solution document.

* **The region.** Where the curves meet (the equation pipeline, with its
  steps); without bounds the region runs from the first to the last
  intersection, or from one line to the nearest intersection. With bounds,
  an equation no rule solves is not needed when interval arithmetic shows
  that its difference keeps one sign there. The meeting points inside cut
  the interval; on each piece the sign of the difference at a test point
  tells which curve is on top.
* **Area.** One integral of the upper curve minus the lower one per piece.
* **Volume, disks and washers** (the axis parallel to the variable of the
  curves): where each curve meets the axis cuts the pieces too; on each
  piece a test point tells which side of the axis the region lies on, and
  so the outer and inner radius; ``V = \sum \pi \int (R^2 - r^2)``.
* **Volume, shells** (the axis across it): the radius is the distance
  from the axis, ``V = \sum 2\pi \int \rho h``.
* **Arc length.** ``dy/dx`` by the derivative solver (it may be infinite
  at an end: an improper integral), then ``\int \sqrt{1 + (dy/dx)^2}`` with
  the expression under the root simplified (a perfect square when the
  slope's two terms multiply to ``-1/4``; one fraction, whose root is split)
  and the root of a square taken where its sign is known.
* Each integral is worked out by the definite-integral pipeline
  (:func:`incal.pipeline.definite_outcome`: its rules, the oracle where they
  stop, its checks), and the values are added up; when nothing works one
  out, the value is worked out numerically and the answer is a decimal.

The steps are checked by :func:`incal.verify.applications.verify_application`
(the meeting points, the set-up and the rewritings under the integral by
their certificates, from the region itself), and the answer ``A = v`` by
quadrature of the region. An answer is given only when every check passes.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from typing import TYPE_CHECKING, Final

import mpmath

from incal import engine_version
from incal.algebra.simplify import simplify
from incal.algebra.terms import Term, expand, read_sum, write_sum
from incal.algebra.values import evaluate
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import Derivation, Param, Step, Verification, VStatus
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import (
    Apply,
    Approx,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Integral,
    Le,
    Lt,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.present.document import steps_doc
from incal.present.latex import to_latex
from incal.present.schema import SCHEMA_ID, AnswerDoc, SolutionDoc
from incal.present.text import to_text
from incal.solvers.analysis import AnalysisError
from incal.solvers.analysis.applications import (
    axis_meeting_step,
    ends_step,
    engine_step,
    inside_step,
    integral_step,
    listed,
    meeting_step,
    no_meeting_step,
    numeric_step,
    rewrite_step,
    setup_step,
    side_step,
    slope_step,
    slope_symbol,
    test_step,
)
from incal.solvers.analysis.chart import one_fraction
from incal.solvers.derivative import solve_derivative
from incal.verify import equivalent
from incal.verify.analysis import Fact
from incal.verify.applications import (
    BOTH_SIDES,
    Region,
    answer_check,
    cells_of,
    cut_points,
    decimal_of,
    defined_inside,
    defined_on,
    ends_of,
    integral_value,
    rounds_to,
    sign_at,
    sign_on,
    verify_application,
)
from incal.verify.chart import (
    Numbers,
    family_index,
    members,
    ordered_points,
    statement_values,
    value_of,
)
from incal.verify.check import verify_derivation, worst_status
from incal.verify.intervals import decimal_text, decimals_for, rounded

if TYPE_CHECKING:
    from incal.present.messages import Bundle
    from incal.router import Problem
    from incal.verify.check import SymbolicCheck

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]

_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
PI: Final = Const(ConstKind.PI)
Y: Final = Sym("y")
_A: Final = Sym("a")
_B: Final = Sym("b")
_U: Final = Sym("u")
MORE_PLACES: Final = 4
"""Decimal places added at most when a value is too close to a rounding
boundary to round to the usual number of places."""


@dataclass(frozen=True)
class _Found:
    """What a task's solver found."""

    status: str
    steps: tuple[Step, ...]
    answer: Expr | None
    verification: Verification


@dataclass
class _Work:
    """What the steps so far established: the steps, the facts (solutions
    of equations, filed under the equation) and whether a part has no
    steps."""

    region: Region
    ctx: Context
    symbolic: SymbolicCheck | None
    compare: Compare
    oracle: bool
    steps: list[Step]
    facts: dict[Expr, Fact]
    partial: bool = False

    @property
    def n(self) -> Numbers:
        return Numbers(self.compare)


def solve_application_problem(
    source: str, problem: Problem, bundle: Bundle, use_oracle: bool = True
) -> SolutionDoc:
    """The Solution document of an application of integrals."""
    from incal.pipeline import _symbolic_check  # noqa: PLC0415 - imports this module
    from incal.pipeline_analysis import _unsolved  # noqa: PLC0415 - imports this module

    found_region = problem.region
    if found_region is None:
        return _unsolved(source, problem, bundle, "analysis-not-yet")
    region = Region(
        problem.task,
        found_region.variable,
        found_region.curves,
        found_region.bounds,
        found_region.axis,
        found_region.line,
    )
    solver = SOLVERS.get(region.method)
    if solver is None:
        return _unsolved(source, problem, bundle, "analysis-not-yet")
    symbolic = _symbolic_check() if use_oracle else None

    def compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
        return equivalent(a, b, symbolic, where)

    work = _Work(
        region,
        Context(variable=region.variable, locale=bundle.locale),
        symbolic,
        compare,
        use_oracle,
        [],
        {},
    )
    try:
        found = solver(work)
    except AnalysisError as err:
        return _unsolved(source, problem, bundle, err.key)
    if found.answer is None or found.status == "unsolved":
        return _unsolved(source, problem, bundle, "analysis-unverified")
    return _document(source, problem, bundle, found)


# -- where the curves meet ----------------------------------------------------------------
def _solve(
    work: _Work,
    equation: Eq,
    *,
    axis: bool = False,
    within: tuple[Expr, Expr] | None = None,
) -> Expr | None:
    """The solutions of ``equation`` (the equation pipeline), filed as a
    fact; its steps are the children of the meeting step (``axis``: where a
    curve meets the axis of revolution). When they cannot be found and the
    interval is known (``within``), a step that the equation has no
    solution there, if the difference keeps one sign on it (``None``)."""
    from incal.pipeline_analysis import _equation_outcome  # noqa: PLC0415 - imports this module

    t = work.region.variable
    solved = _equation_outcome(equation, t, work.ctx, work.symbolic, work.compare, work.oracle)
    reason = ""
    if solved is None:
        reason = f"{equation} is not solved"
    elif solved[2].status not in (VStatus.PASSED, VStatus.NUMERIC):
        reason = f"the solutions of {equation} are not verified"
    if solved is None or reason:
        if within is not None and _no_meeting(work, equation, within, axis=axis):
            return None
        raise AnalysisError("app-meet-unsolved", reason)
    statement, steps, verification, alone = solved
    work.facts[equation] = Fact(statement, verification)
    work.partial = work.partial or alone
    if axis:
        work.steps.append(axis_meeting_step(work.region, equation, statement, steps))
    else:
        work.steps.append(meeting_step(work.region, equation, statement, steps))
    return statement


def _no_meeting(work: _Work, equation: Eq, within: tuple[Expr, Expr], *, axis: bool) -> bool:
    """A step that ``equation`` has no solution on the interval, when
    interval arithmetic shows that the difference of its sides keeps one
    sign there."""
    t = work.region.variable
    a, b = within
    difference = _difference(equation.lhs, equation.rhs, work.ctx)
    s = sign_on(sub(equation.lhs, equation.rhs), t, a, b)
    if s is None:
        return False
    claim = Gt(difference, Int(0)) if s > 0 else Lt(difference, Int(0))
    work.steps.append(no_meeting_step(work.region, equation, claim, a, b, axis=axis))
    return True


def _ends(work: _Work) -> tuple[Expr, Expr]:
    """The ends of the region: the bounds in order, or the first and last
    meeting points."""
    found = ends_of(work.region, work.facts, work.n)
    if isinstance(found, str):
        if work.region.bounds is not None:
            raise AnalysisError("app-bounds-order", found)
        if found == BOTH_SIDES:
            raise AnalysisError("app-region-ambiguous", found)
        statement = work.facts[work.region.meeting].statement
        values = statement_values(statement, work.region.variable)
        if values is not None and any(family_index(v) is not None for v in values):
            raise AnalysisError("app-region-many", found)
        raise AnalysisError("app-region-open", found)
    return found


def _line_ends(work: _Work, statement: Expr, a: Expr, b: Expr) -> None:
    """A step from where the curves meet to the ends of a region closed by
    one line."""
    region, n = work.region, work.n
    assert region.line is not None
    values = statement_values(statement, region.variable) or ()
    through = any(n.sign(v, region.line) == 0 for v in values)
    work.steps.append(ends_step(region, statement, a, b, through=through))


def _inside(work: _Work, statement: Expr, a: Expr, b: Expr, *, axis: bool = False) -> None:
    """The solutions strictly between the ends, as a step when some lie
    outside (``axis``: where a curve meets the axis of revolution)."""
    region, n = work.region, work.n
    t = region.variable
    values = statement_values(statement, t)
    if values is None:
        raise AnalysisError("app-meet-unsolved", "the solutions are not a list of points")
    kept: list[Expr] = []
    for v in values:
        inside = members(n, v, a, b)
        if inside is None:
            raise AnalysisError("app-meet-unsolved", "solutions that cannot be listed")
        kept.extend(inside)
    ordered = ordered_points(kept, n)
    if ordered is None:
        raise AnalysisError("app-meet-unsolved", "solutions that cannot be put in order")
    if len(ordered) == len(values) and all(family_index(v) is None for v in values):
        return
    shown = [_tidy(v, work.ctx) for v in ordered]
    work.steps.append(inside_step(region, statement, listed(shown, t), a, b, axis=axis))


def _cuts(work: _Work, a: Expr, b: Expr) -> list[Expr]:
    """The cut points inside ``(a, b)``, tidied (``\\pi \\cdot 1`` is ``\\pi``)."""
    cuts = cut_points(work.region, work.facts, work.n, a, b)
    if isinstance(cuts, str):
        raise AnalysisError("app-meet-unsolved", cuts)
    return [_tidy(c, work.ctx) for c in cuts]


def _tidy(e: Expr, ctx: Context) -> Expr:
    found = best(simplify, e, ctx)
    return e if found is None or not found.steps else found.result


def _defined(work: _Work, exprs: tuple[Expr, ...], a: Expr, b: Expr) -> None:
    if defined_on(exprs, work.region.variable, a, b) is not True:
        raise AnalysisError("app-not-continuous", "the curves are not defined on the interval")


# -- which curve is on top --------------------------------------------------------------
def _difference(top: Expr, bottom: Expr, ctx: Context) -> Expr:
    """``top - bottom``, without a ``- 0``; ``0 - u`` tidied (``1 - x^2``
    for ``-(x^2 - 1)``)."""
    if rational_value(bottom) == 0:
        return top
    if rational_value(top) == 0:
        return _tidy(neg(bottom), ctx)
    return sub(top, bottom)


@dataclass(frozen=True)
class _Strip:
    """A cell between two consecutive cut points: its test point and its
    upper and lower curve."""

    lo: Expr
    hi: Expr
    test: Fraction
    upper: Expr
    lower: Expr
    height: Expr
    """The upper curve minus the lower one."""


def _region(work: _Work) -> tuple[Expr, Expr, list[_Strip]]:
    """Where the curves meet (and, for washers, where they meet the axis),
    the ends, and the strips between the cut points with their upper
    curves."""
    region = work.region
    if region.bounds is not None:
        a, b = _ends(work)
        _defined(work, region.pair, a, b)
        found = _solve(work, region.meeting, within=(a, b))
        if found is not None:
            _inside(work, found, a, b)
    else:
        statement = _solve(work, region.meeting)
        assert statement is not None
        a, b = _ends(work)
        _defined(work, region.pair, a, b)
        if region.line is not None:
            _line_ends(work, statement, a, b)
    for eq in region.equations():
        if eq != region.meeting:
            found = _solve(work, eq, axis=True, within=(a, b))
            if found is not None:
                _inside(work, found, a, b, axis=True)
    return a, b, _tops(work, [a, *_cuts(work, a, b), b])


def _tops(work: _Work, points: list[Expr]) -> list[_Strip]:
    """For each cell between consecutive points, its upper and lower curve,
    with a step at a test point."""
    region, n = work.region, work.n
    t = region.variable
    cells = cells_of(n, points)
    if cells is None:
        raise AnalysisError("app-sign-undecided", "a test point between two meeting points")
    f, g = region.pair
    out: list[_Strip] = []
    for cell in cells:
        s = sign_at(sub(f, g), t, cell.test, n)
        if s is None or s == 0:
            raise AnalysisError("app-sign-undecided", "the sign of the difference")
        upper, lower = (f, g) if s > 0 else (g, f)
        difference = _difference(upper, lower, work.ctx)
        written = substitute(difference, {t: num(cell.test)})
        value, children = _value(written, work.ctx)
        approx = None if rational_value(value) is not None else _decimal(value)
        one = len(region.curves) == 1
        shown_upper = None if one and s < 0 else (upper if not one else f)
        work.steps.append(
            test_step(
                region,
                written=written,
                value=value,
                difference=difference,
                upper=shown_upper,
                point=num(cell.test),
                cell=(cell.lo, cell.hi),
                children=children,
                approx=approx,
            )
        )
        out.append(_Strip(cell.lo, cell.hi, cell.test, upper, lower, difference))
    return out


def _value(written: Expr, ctx: Context) -> tuple[Expr, tuple[Step, ...]]:
    """``written`` worked out, with its steps."""
    found = next(iter(evaluate.run(written, ctx)), None)
    if found is None or not found.steps:
        return written, ()
    return found.result, tuple(found.steps)


def _decimal(e: Expr) -> Expr:
    v = value_of(e)
    if v is None:
        raise AnalysisError("app-sign-undecided", "a value that is not a number")
    return Dec(mpmath.nstr(v, 4, strip_zeros=False))


def _merged(pieces: list[tuple[Expr, Expr, Expr]]) -> list[tuple[Expr, Expr, Expr]]:
    """Consecutive pieces with the same integrand as one."""
    out: list[tuple[Expr, Expr, Expr]] = []
    for lo, hi, h in pieces:
        if out and out[-1][2] == h:
            out[-1] = (out[-1][0], hi, h)
        else:
            out.append((lo, hi, h))
    return out


# -- working out the integrals ---------------------------------------------------------------
def _evaluate(work: _Work, setup: Expr) -> Expr:
    """Each definite integral of ``setup`` by the definite-integral
    pipeline (its steps under one step), then the sum tidied up."""
    from incal.pipeline import definite_outcome  # noqa: PLC0415 - imports this module

    current = setup
    while True:
        found = next(
            ((p, e) for p, e in current.walk() if isinstance(e, Integral) and e.lower is not None),
            None,
        )
        if found is None:
            break
        path, integral = found
        outcome = definite_outcome(integral, work.ctx.locale, work.oracle)
        if outcome.answer is None or outcome.status == "unsolved":
            return _numerically(work, current, integral)
        value = outcome.answer
        after = current.replace_at(path, value)
        if outcome.status == "answer_only" or not outcome.steps:
            status = VStatus(outcome.verification["status"])
            if status not in (VStatus.PASSED, VStatus.NUMERIC):
                raise AnalysisError("app-integral-unsolved", "an integral that is not verified")
            step = engine_step(current, after, integral, value, outcome.engine or "an engine")
            step = step.with_verification(Verification(status, outcome.verification["method"]))
            work.partial = True
        else:
            children = tuple(s.lifted(current, path) for s in outcome.steps)
            step = integral_step(current, after, integral, value, children)
            work.partial = work.partial or outcome.status == "partial_steps"
        work.steps.append(step)
        current = after
    tidy = best(simplify, current, work.ctx)
    if tidy is not None and tidy.steps:
        work.steps.extend(tidy.steps)
        current = tidy.result
    return current


def _numerically(work: _Work, current: Expr, integral: Integral) -> Expr:
    """``current`` worked out numerically (``integral`` has no closed form):
    4 decimal places, or more for 4 significant digits."""
    found = integral_value(current)
    if found is None:
        raise AnalysisError("app-integral-unsolved", "an integral without a numerical value")
    v, error = found
    with mpmath.workdps(40):
        q = Fraction(mpmath.nstr(v, 35, min_fixed=-mpmath.inf, max_fixed=mpmath.inf))
    first = decimals_for(q, q)
    for places in range(first, first + MORE_PLACES + 1):
        d = rounded(q, places)
        if rounds_to(v, error, d, places):
            break
    else:  # the value is too close to a rounding boundary to round
        raise AnalysisError("app-integral-unsolved", "a value that cannot be rounded")
    text = Dec(decimal_text(d, places))
    value: Expr = Neg(text) if d < 0 else text
    work.steps.append(numeric_step(current, value, integral))
    return value


# -- the area ----------------------------------------------------------------------------
def _area(work: _Work) -> _Found:
    region = work.region
    t = region.variable
    a, b, strips = _region(work)
    pieces = _merged([(s.lo, s.hi, s.height) for s in strips])
    setup = add(*(Integral(h, t, lo, hi) for lo, hi, h in pieces))
    one = len(region.curves) == 1
    key = "app-area-axis" if one else ("app-area" if len(pieces) == 1 else "app-area-split")
    if t == Y:
        key += "-right"  # curves x = g(y): right and left, not upper and lower
    ends = (a, b) if region.bounds is None and region.line is None else None
    work.steps.append(setup_step(region, setup, "app.area", key, ends))
    value = _evaluate(work, setup)
    return _decided(work, value)


def _decided(work: _Work, value: Expr) -> _Found:
    """The steps verified, then the answer ``A = v`` checked."""
    region = work.region
    derivation = Derivation(region.name, value, tuple(work.steps), float(len(work.steps)))
    verified = verify_application(derivation, region, work.compare, work.facts)
    step_status = worst_status(verified.steps) if verified.steps else VStatus.UNKNOWN
    answer: Expr = (
        Approx(region.name, value) if decimal_of(value) is not None else Eq(region.name, value)
    )
    check = answer_check(answer, verified.steps, region, work.compare, work.facts)
    if step_status in (VStatus.FAILED, VStatus.UNKNOWN) or check.status in (
        VStatus.FAILED,
        VStatus.UNKNOWN,
    ):
        return _Found("unsolved", verified.steps, None, check)
    status = min(step_status, check.status, key=_ORDER.index)
    return _Found(
        "partial_steps" if work.partial else "full_steps",
        verified.steps,
        answer,
        Verification(status, f"steps; {check.method}"),
    )


# -- the volume: disks and washers -------------------------------------------------------
def _washers(work: _Work) -> _Found:
    """The axis is parallel to the strips' variable: each cross-section is
    a disk or a washer, of radii the distances from the axis to the farther
    and the nearer curve."""
    region = work.region
    t, c = region.variable, region.level
    a, b, strips = _region(work)
    pieces: list[tuple[Expr, Expr, Expr]] = []
    radii: list[tuple[Expr, Expr | None]] = []
    for strip in strips:
        outer, inner = _radii(work, strip)
        radii.append((outer, inner))
        square = Pow(outer, Int(2))
        pieces.append(
            (strip.lo, strip.hi, square if inner is None else sub(square, Pow(inner, Int(2))))
        )
    merged = _merged(pieces)
    setup = add(*(mul(PI, Integral(h, t, lo, hi)) for lo, hi, h in merged))
    disks = all(inner is None for _, inner in radii)
    key = "app-disks" if disks else "app-washers"
    extra: dict[str, Param] = {"axis": region.axis or Eq(t, c)}
    if len(merged) == 1:
        outer, inner = radii[0]
        extra["outer"] = Eq(Sym("R"), outer)
        if inner is not None:
            extra["inner"] = Eq(Sym("r"), inner)
    else:
        key += "-split"
    ends = (a, b) if region.bounds is None and region.line is None else None
    work.steps.append(setup_step(region, setup, "app.washers", key, ends, extra=extra))
    return _decided(work, _evaluate(work, setup))


def _radii(work: _Work, strip: _Strip) -> tuple[Expr, Expr | None]:
    """The outer and inner radius on a strip (inner ``None``: the region
    reaches the axis there, a disk), with a step at the test point that
    shows which side of the axis the region lies on."""
    region, n = work.region, work.n
    t, c = region.variable, region.level
    lower_side = sign_at(sub(strip.lower, c), t, strip.test, n)
    upper_side = sign_at(sub(strip.upper, c), t, strip.test, n)
    if lower_side is None or upper_side is None:
        raise AnalysisError("app-sign-undecided", "the side of the axis")
    if lower_side < 0 < upper_side:
        raise AnalysisError("app-axis-crosses", "the axis crosses the region")
    above = lower_side >= 0
    ctx = work.ctx
    if above:
        outer, near = _difference(strip.upper, c, ctx), strip.lower
        gap = _difference(strip.lower, c, ctx)
    else:
        outer, near = _difference(c, strip.lower, ctx), strip.upper
        gap = _difference(c, strip.upper, ctx)
    outer = _tidy(outer, work.ctx)
    if (lower_side if above else upper_side) == 0:
        return outer, None  # the near edge is the axis itself
    gap = inner = _tidy(gap, work.ctx)
    written = substitute(gap, {t: num(strip.test)})
    value, children = _value(written, work.ctx)
    approx = None if rational_value(value) is not None else _decimal(value)
    work.steps.append(
        side_step(
            region,
            above=above,
            written=written,
            value=value,
            difference=gap,
            near=near,
            point=num(strip.test),
            cell=(strip.lo, strip.hi),
            radii=(outer, inner),
            children=children,
            approx=approx,
        )
    )
    return outer, inner


# -- the volume: cylindrical shells ---------------------------------------------------------
def _shells(work: _Work) -> _Found:
    """The axis is perpendicular to the strips' variable: each strip sweeps
    out a cylindrical shell of radius its distance from the axis."""
    region, n = work.region, work.n
    t, c = region.variable, region.level
    a, b, strips = _region(work)
    left, right = n.sign(c, a), n.sign(c, b)
    if left is None or right is None:
        raise AnalysisError("app-sign-undecided", "the side of the axis")
    if left > 0 and right < 0:
        raise AnalysisError("app-axis-crosses", "the axis crosses the region")
    radius = _tidy(
        _difference(t, c, work.ctx) if left <= 0 else _difference(c, t, work.ctx), work.ctx
    )
    merged = _merged([(s.lo, s.hi, s.height) for s in strips])
    setup = add(*(mul(Int(2), PI, Integral(mul(radius, h), t, lo, hi)) for lo, hi, h in merged))
    extra: dict[str, Param] = {
        "axis": region.axis or Eq(t, c),
        "radius": Eq(Sym("rho"), radius),
        "side": Le(c, a) if left <= 0 else Ge(c, b),
    }
    key = "app-shells"
    if len(merged) == 1:
        extra["height"] = Eq(Sym("h"), merged[0][2])
    else:
        key += "-split"
    if t == Y:
        key += "-right"  # curves x = g(y): right and left, not upper and lower
    ends = (a, b) if region.bounds is None and region.line is None else None
    work.steps.append(setup_step(region, setup, "app.shells", key, ends, extra=extra))
    return _decided(work, _evaluate(work, setup))


# -- the arc length -----------------------------------------------------------------------
def _length(work: _Work) -> _Found:
    r"""``L = \int_a^b \sqrt{1 + (dy/dx)^2}\,dx``: the slope by the derivative
    solver, the expression under the root simplified (a perfect square when
    the slope's two terms multiply to ``-1/4``), then the integral."""
    region = work.region
    t = region.variable
    f = region.curves[0]
    a, b = _ends(work)
    _defined(work, (f,), a, b)
    slope = _slope(work)
    if defined_inside((slope,), t, a, b) is not True:
        raise AnalysisError("app-not-smooth", "the slope is not defined inside the interval")
    setup = Integral(Root(add(Int(1), Pow(slope, Int(2))), Int(2)), t, a, b)
    extra: dict[str, Param] = {
        "slope": slope_symbol(region),
        "element": Root(add(Int(1), Pow(slope_symbol(region), Int(2))), Int(2)),
        "lo": Eq(t, a),
        "hi": Eq(t, b),
    }
    work.steps.append(setup_step(region, setup, "app.length", "app-length", None, extra=extra))
    return _decided(work, _evaluate(work, _under_root(work, setup, slope)))


def _slope(work: _Work) -> Expr:
    """``dy/dx`` by the derivative solver, its steps verified."""
    region = work.region
    t = region.variable
    found = solve_derivative(Derivative(region.curves[0], t), work.ctx)
    if found is None:
        raise AnalysisError("app-slope-unsolved", "no derivative")
    derived = verify_derivation(found, work.symbolic)
    status = worst_status(derived.steps) if derived.steps else VStatus.PASSED
    if status not in (VStatus.PASSED, VStatus.NUMERIC):
        raise AnalysisError("app-slope-unsolved", "the derivative is not verified")
    work.steps.append(slope_step(region, derived.result, derived.steps))
    return derived.result


def _under_root(work: _Work, setup: Integral, slope: Expr) -> Integral:
    """The set-up with the expression under the root simplified, and the
    root of a square taken when its sign on the interval is known."""
    t = setup.var
    assert setup.lower is not None
    assert setup.upper is not None
    a, b = setup.lower, setup.upper
    assert isinstance(setup.expr, Root)
    radicand = setup.expr.radicand
    square = _perfect_square(slope)
    if square is not None:
        p, q, base = square
        new: Expr = Pow(base, Int(2))
        after = Integral(Root(new, Int(2)), t, a, b)
        params: dict[str, Param] = {
            "a": Eq(_A, p),
            "b": Eq(_B, q),
            "product": Eq(mul(_A, _B), num(Fraction(-1, 4))),
            "expanded": Eq(
                add(Int(1), Pow(add(_A, _B), Int(2))),
                add(Pow(_A, Int(2)), mul(Int(2), _A, _B), Pow(_B, Int(2)), Int(1)),
            ),
            "half": Eq(add(mul(Int(2), _A, _B), Int(1)), neg(mul(Int(2), _A, _B))),
            "square": Eq(
                add(Pow(_A, Int(2)), neg(mul(Int(2), _A, _B)), Pow(_B, Int(2))),
                Pow(sub(_A, _B), Int(2)),
            ),
            "identity": Eq(radicand, new),
        }
        work.steps.append(rewrite_step("app.square", "app-square", setup, after, params))
    else:
        found = best(simplify, radicand, work.ctx)
        children = list(found.steps) if found is not None else []
        new = found.result if found is not None and children else radicand
        joined = one_fraction(new, t)
        if joined is not None and joined != new:
            children.append(rewrite_step("app.one-fraction", "app-one-fraction", new, joined, {}))
            new = joined
        if not children:
            return setup
        after = Integral(Root(new, Int(2)), t, a, b)
        params = {"identity": Eq(radicand, new)}
        work.steps.append(
            rewrite_step(
                "app.radicand", "app-radicand", setup, after, params, children=tuple(children)
            )
        )
    setup = after
    if isinstance(new, Frac) and not isinstance(new.num, Pow):
        return _root_of_fraction(work, setup, new)
    if not (isinstance(new, Pow) and new.exp == Int(2)):
        return setup
    u = new.base
    sign = sign_on(u, t, a, b)
    if sign is None:
        return setup
    value = u if sign > 0 else _tidy(neg(u), work.ctx)
    after = Integral(value, t, a, b)
    key = "app-root-square" if sign > 0 else "app-root-square-negative"
    params = {
        "rule": Eq(Root(Pow(_U, Int(2)), Int(2)), Apply("abs", (_U,))),
        "u": Eq(_U, u),
        "lo": Eq(t, a),
        "hi": Eq(t, b),
        "identity": Eq(Root(new, Int(2)), value),
    }
    work.steps.append(rewrite_step("app.root-square", key, setup, after, params))
    return after


def _root_of_fraction(work: _Work, setup: Integral, fraction: Frac) -> Integral:
    """``\\sqrt{\\frac{p}{q}} = \\frac{\\sqrt{p}}{\\sqrt{q}}`` where ``q > 0``
    (a number ``p`` with its root worked out: ``\\sqrt{1} = 1``)."""
    t = setup.var
    assert setup.lower is not None
    assert setup.upper is not None
    top: Expr = Root(fraction.num, Int(2))
    if fraction.num.free_of(t):
        top = _tidy(top, work.ctx)
    value = Frac(top, Root(fraction.den, Int(2)))
    after = Integral(value, t, setup.lower, setup.upper)
    params: dict[str, Param] = {"identity": Eq(Root(fraction, Int(2)), value)}
    work.steps.append(rewrite_step("app.root-fraction", "app-root-fraction", setup, after, params))
    return after


def _perfect_square(slope: Expr) -> tuple[Expr, Expr, Expr] | None:
    """``(a, b, a - b)`` when the slope is ``a + b`` with ``ab = -1/4``:
    then ``1 + (a + b)^2 = (a - b)^2``."""
    terms = read_sum(expand(slope))
    if len(terms) != 2:
        return None
    p, q = (write_sum([term]) for term in terms)
    product = read_sum(expand(mul(p, q)))
    if len(product) != 1 or product[0].factors or product[0].coef != Fraction(-1, 4):
        return None
    flipped = Term(-terms[1].coef, terms[1].factors)
    return p, q, write_sum([terms[0], flipped])


SOLVERS: Final[dict[str, Callable[[_Work], _Found]]] = {
    "area": _area,
    "washers": _washers,
    "shells": _shells,
    "length": _length,
}
"""The methods that have a solver."""


# -- the document ----------------------------------------------------------------------
def _document(source: str, problem: Problem, bundle: Bundle, found: _Found) -> SolutionDoc:
    from incal.pipeline import _problem_doc, _vdoc  # noqa: PLC0415 - imports this module

    assert found.answer is not None
    return SolutionDoc(
        schema=SCHEMA_ID,
        status=found.status,  # type: ignore[typeddict-item]
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[],
        answer=AnswerDoc(latex=to_latex(found.answer), text=to_text(found.answer), alt_forms=[]),
        conditions=[],
        verification=_vdoc(found.verification.status, found.verification.method),
        steps=steps_doc(found.steps, bundle) if found.steps else [],
    )


__all__ = ["SOLVERS", "solve_application_problem"]
