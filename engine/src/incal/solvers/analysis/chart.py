r"""Critical points, monotonicity and local extrema; concavity and
inflection points (ADR-0018, P4.9c): the steps a teacher writes.

1. the domain (the steps of :mod:`.domain`);
2. the derivative (the derivative solver), written as one fraction when it
   is a sum with denominators (:func:`one_fraction`), so that its zeros and
   the points where it is not defined can be read off;
3. ``f'(x) = 0`` solved (the equation solver), and the equations where
   ``f'`` is not defined (:func:`incal.verify.chart.cut_equations`);
4. the critical points: those solutions inside the domain;
5. a sign chart: these points cut the domain into intervals where ``f'``
   keeps its sign, with one test point in each;
6. the claims: ``f`` increases (decreases) on the runs of intervals where
   ``f' > 0`` (``< 0``); a local maximum (minimum) where the sign changes
   from ``+`` to ``-`` (``-`` to ``+``), the first-derivative test.

For concavity the same steps go one derivative further: ``f''`` (the
derivative solver on ``f'``), the points where it is 0 or not defined, its
sign chart; ``f`` is concave up (down) on the runs where ``f'' > 0``
(``< 0``), joined across a point only where the slope ``f'`` does not jump
against the concavity (:func:`incal.verify.chart.slope_joins`), and has an
inflection point where ``f''`` changes sign.

The pipeline (:mod:`incal.pipeline_analysis`) solves and verifies the
sub-problems; this module builds the steps from what they found. The
claims are checked by the certificates of :mod:`incal.verify.chart`, from
facts, never from these steps.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise

import mpmath

from incal.algebra.simplify import simplified
from incal.algebra.values import evaluate, tidy_surds
from incal.core.rules import Context
from incal.core.steps import Level, Param, Step
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
    Add,
    Apply,
    Approx,
    At,
    Claim,
    Const,
    ConstKind,
    Dec,
    Eq,
    Expr,
    Frac,
    Gt,
    Interval,
    Lt,
    Meta,
    Neg,
    Or,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.analysis.common import fact
from incal.verify.analysis import Definition
from incal.verify.chart import (
    End,
    Numbers,
    Piece,
    derivative_key,
    listed,
    value_of,
)

INF = Const(ConstKind.INF)
NEG_INF = Neg(Const(ConstKind.INF))


# -- the derivative ------------------------------------------------------------------
def one_fraction(e: Expr, x: Sym) -> Expr | None:
    """A sum with denominators that depend on ``x`` over the product of
    its different denominators, the numerator simplified
    (``\\frac{5x^{2/3}}{3} - \\frac{10}{3x^{1/3}} = \\frac{5x - 10}{3x^{1/3}}``);
    ``None`` for another form."""
    if not isinstance(e, Add):
        return None
    signed = [(-1, t.arg) if isinstance(t, Neg) else (1, t) for t in e.terms]
    denominators: list[Expr] = []
    for _, t in signed:
        if isinstance(t, Frac) and not t.den.free_of(x) and t.den not in denominators:
            denominators.append(t.den)
    if not denominators:
        return None
    tops: list[Expr] = []
    for sign, t in signed:
        if isinstance(t, Frac) and t.den in denominators:
            top = mul(t.num, *(q for q in denominators if q != t.den))
        else:
            top = mul(t, *denominators)
        tops.append(top if sign > 0 else neg(top))
    return Frac(simplified(add(*tops)), mul(*denominators))


def derivative_steps(
    d: Definition, raw: Expr, steps: tuple[Step, ...], tidy: Expr | None, order: int = 1
) -> list[Step]:
    """``f'(x)`` (``f''(x)``, from ``f'(x)``) by the derivative solver's
    steps, then as one fraction."""
    call = derivative_key(d, order)
    if order == 1:
        first = fact("fn.derivative", "fn-derivative", call, raw, {"f": d.call}, children=steps)
    else:
        first = fact(
            "fn.derivative",
            "fn-second-derivative",
            call,
            raw,
            {"call": derivative_key(d, order - 1)},
            children=steps,
        )
    out = [first]
    if tidy is not None and tidy != raw:
        out.append(fact("fn.one-fraction", "fn-one-fraction", raw, tidy, {"call": call}))
    return out


def zeros_step(
    d: Definition, written: Expr, steps: tuple[Step, ...], answer: Expr, order: int = 1
) -> Step:
    """``f'(x) = 0`` (``f''(x) = 0``) solved: the derivative written out,
    then the equation's steps."""
    call = derivative_key(d, order)
    goal = Eq(call, num(0))
    first = fact(
        "fn.substitute-derivative",
        "fn-substitute-derivative",
        goal,
        Eq(written, num(0)),
        {"call": call},
        level=Level.MINOR,
    )
    rule, key = (
        ("fn.critical-zeros", "fn-critical-zeros")
        if order == 1
        else ("fn.second-zeros", "fn-second-zeros")
    )
    return fact(rule, key, goal, answer, {"call": call}, children=(first, *steps))


def undefined_step(
    eq: Eq, steps: tuple[Step, ...], answer: Expr, d: Definition, order: int = 1
) -> Step:
    """Where ``f'`` (``f''``) is not defined: the solutions of a cut
    equation."""
    return fact(
        "fn.derivative-undefined",
        "fn-derivative-undefined",
        eq,
        answer,
        {"equation": eq, "call": derivative_key(d, order)},
        children=steps,
    )


def critical_step(before: Expr, points: list[Expr], x: Sym, left_out: list[Expr]) -> Step:
    """The critical points: the solutions inside the domain."""
    after = listed(points, x)
    params: dict[str, Param] = {"points": after}
    key = "fn-critical-points" if points else "fn-critical-points-none"
    if left_out:
        params["left_out"] = listed(left_out, x)
        key += "-left-out"
    return fact("fn.critical-points", key, before, after, params)


def candidates_step(d: Definition, before: Expr, points: list[Expr], left_out: list[Expr]) -> Step:
    """The points where ``f''`` is 0 or not defined, inside the domain:
    only there can the concavity change."""
    x = d.x
    after = listed(points, x)
    params: dict[str, Param] = {"points": after, "call": derivative_key(d, 2)}
    key = "fn-inflection-candidates" if points else "fn-inflection-candidates-none"
    if left_out:
        params["left_out"] = listed(left_out, x)
        key += "-left-out"
    return fact("fn.inflection-candidates", key, before, after, params)


# -- the sign chart ------------------------------------------------------------------
@dataclass(frozen=True)
class Cell:
    """An interval between cut points, a test point and the value of
    ``f'`` there."""

    lo: End
    hi: End
    test: Fraction
    value: Expr
    sign: int

    def interval(self) -> Interval:
        """The open interval."""
        return Interval(
            NEG_INF if self.lo is None else self.lo,
            INF if self.hi is None else self.hi,
            left_open=True,
            right_open=True,
        )


def cells_of(
    pieces: list[Piece],
    points: list[list[Expr]],
    written: Expr,
    x: Sym,
    *,
    ctx: Context,
    n: Numbers,
) -> list[list[Cell]] | None:
    """The cells of each piece, with the simplest test point in each and
    ``f'`` there (``None`` when a sign cannot be read)."""
    out: list[list[Cell]] = []
    for piece, cuts in zip(pieces, points, strict=True):
        ends: list[End] = [piece.lo, *cuts, piece.hi]
        cells: list[Cell] = []
        for lo, hi in pairwise(ends):
            t = n.between(lo, hi)
            if t is None:
                return None
            value = _value(written, x, t, ctx)
            v = value_of(value)
            if v is None or v == 0:
                return None
            cells.append(Cell(lo, hi, t, value, 1 if v > 0 else -1))
        out.append(cells)
    return out


def _value(e: Expr, x: Sym, t: Fraction, ctx: Context) -> Expr:
    """``e`` at ``x = t``, simplified."""
    written = substitute(e, {x: num(t)})
    found = next(iter(evaluate.run(written, ctx)), None)
    return found.result if found is not None else written


def chart_step(d: Definition, cells: list[list[Cell]], cuts: list[Expr], order: int = 1) -> Step:
    """The sign chart of ``f'`` (``f''``): a verified test in each cell."""
    call = derivative_key(d, order)
    tests: list[Step] = []
    for cell in (c for piece in cells for c in piece):
        point = num(cell.test)
        key = "fn-sign-test-positive" if cell.sign > 0 else "fn-sign-test-negative"
        params: dict[str, Param] = {
            "point": point,
            "interval": cell.interval(),
            "call": At(call, d.x, point),
            "sign": Gt(call, num(0)) if cell.sign > 0 else Lt(call, num(0)),
        }
        if rational_value(cell.value) is None:
            key += "-approx"
            params["approx"] = Approx(cell.value, _decimal(cell.value))
        tests.append(
            fact(
                "fn.sign-test",
                key,
                At(call, d.x, point),
                cell.value,
                params,
                level=Level.MINOR,
            )
        )
    intervals = bare([c.interval() for piece in cells for c in piece])
    key = (
        "fn-sign-chart-whole"
        if not cuts
        else "fn-sign-chart-one"
        if len(cuts) == 1
        else "fn-sign-chart"
    )
    chart: dict[str, Param] = {"call": call}
    if cuts:
        chart["points"] = bare(cuts)
    return fact("fn.sign-chart", key, call, intervals, chart, children=tuple(tests))


def _decimal(e: Expr) -> Expr:
    """``e`` to three significant digits (a number written for the eye; the
    sign was read at 50 digits)."""
    v = value_of(e)
    assert v is not None
    text = mpmath.nstr(v, 3, min_fixed=-6, max_fixed=6)
    return Neg(Dec(text[1:])) if text.startswith("-") else Dec(text)


def bare(items: list[Expr]) -> Expr:
    """Items listed with commas (one item alone)."""
    return items[0] if len(items) == 1 else Tuple(tuple(items), Meta(hints=("bare",)))


def runs(
    cells: list[list[Cell]], sign: int, apart: list[list[bool]] | None = None
) -> list[Interval]:
    """The open intervals where the derivative has the sign ``sign``
    (neighbouring cells joined across their cut point, unless ``apart``
    says they stay apart there)."""
    out: list[Interval] = []
    for p, piece in enumerate(cells):
        i = 0
        while i < len(piece):
            if piece[i].sign != sign:
                i += 1
                continue
            j = i
            while (
                j + 1 < len(piece)
                and piece[j + 1].sign == sign
                and not (apart is not None and apart[p][j])
            ):
                j += 1
            out.append(Cell(piece[i].lo, piece[j].hi, Fraction(0), num(0), sign).interval())
            i = j + 1
    return out


def monotonicity(cells: list[list[Cell]], intervals: Expr) -> tuple[Expr, Step]:
    """Increasing and decreasing on the runs of signs."""
    up, down = (
        Claim("increasing", tuple(runs(cells, 1))),
        Claim("decreasing", tuple(runs(cells, -1))),
    )
    answer = Tuple((up, down), Meta(hints=("parts",)))
    joins = any(a.sign == b.sign for piece in cells for a, b in pairwise(piece))
    key = "fn-monotonicity-joined" if joins else "fn-monotonicity"
    return answer, fact("fn.monotonicity", key, intervals, answer)


def concavity(
    d: Definition, cells: list[list[Cell]], intervals: Expr, apart: list[list[bool]]
) -> tuple[Expr, Step]:
    """Concave up and concave down on the runs of signs of ``f''``."""
    up, down = (
        Claim("concave_up", tuple(runs(cells, 1, apart))),
        Claim("concave_down", tuple(runs(cells, -1, apart))),
    )
    answer = Tuple((up, down), Meta(hints=("parts",)))
    same = [
        (a.hi, apart[p][j])
        for p, piece in enumerate(cells)
        for j, (a, b) in enumerate(pairwise(piece))
        if a.sign == b.sign and a.hi is not None
    ]
    kept = [c for c, stays in same if stays]
    params: dict[str, Param] = {"call": derivative_key(d, 2), "slope": derivative_key(d)}
    if kept:
        key = "fn-concavity-apart"
        params["points"] = bare(kept)
    elif same:
        key = "fn-concavity-joined"
    else:
        key = "fn-concavity"
    return answer, fact("fn.concavity", key, intervals, answer, params)


def inflections(
    d: Definition, cells: list[list[Cell]], intervals: Expr, ctx: Context
) -> tuple[Expr, Step]:
    """The inflection points: where ``f''`` changes sign, with the value of
    ``f`` at each (computed in steps)."""
    points: list[Expr] = []
    values: list[Step] = []
    for piece in cells:
        for a, b in pairwise(piece):
            if a.sign == b.sign or a.hi is None:
                continue
            steps, value = value_steps(d, a.hi, ctx)
            values.extend(steps)
            points.append(Tuple((a.hi, value)))
    answer = Claim("inflection_points", tuple(points))
    params: dict[str, Param] = {"call": derivative_key(d, 2)}
    step = fact("fn.inflection", "fn-inflection", intervals, answer, params, children=tuple(values))
    return answer, step


def extrema(
    d: Definition, cells: list[list[Cell]], intervals: Expr, ctx: Context
) -> tuple[Expr, Step]:
    """The local extrema by the first-derivative test, with the value of
    ``f`` at each (computed in steps)."""
    found: dict[str, list[Expr]] = {"local_max": [], "local_min": []}
    values: list[Step] = []
    for piece in cells:
        for a, b in pairwise(piece):
            if a.sign == b.sign or a.hi is None:
                continue
            kind = "local_max" if a.sign > 0 else "local_min"
            steps, value = value_steps(d, a.hi, ctx)
            values.extend(steps)
            found[kind].append(Eq(Apply(d.name, (a.hi,)), value))
    answer = Tuple(
        (
            Claim("local_max", tuple(found["local_max"])),
            Claim("local_min", tuple(found["local_min"])),
        ),
        Meta(hints=("parts",)),
    )
    step = fact("fn.extrema", "fn-extrema", intervals, answer, children=tuple(values))
    return answer, step


def value_steps(d: Definition, point: Expr, ctx: Context) -> tuple[list[Step], Expr]:
    """``f(c)`` written out and simplified."""
    call = Apply(d.name, (point,))
    written = d.at(point)
    steps = [
        fact("fn.evaluate", "fn-value-substitute", call, written, {"call": call, "point": point})
    ]
    found = next(iter(evaluate.run(written, ctx)), None)
    value = written
    if found is not None and found.steps:
        steps.extend(found.steps)
        value = found.result
    tidy = next(iter(tidy_surds.run(value, ctx)), None)
    if tidy is not None and tidy.steps:
        steps.extend(tidy.steps)
        value = tidy.result
    return steps, value


def statement_of(values: list[Expr], x: Sym) -> Expr:
    """``x = a or …`` for values found (``x \\in ∅`` for none)."""
    return listed(values, x)


def joined(statements: list[Expr], x: Sym) -> Expr:
    """The solutions of several statements, as one ``or`` (each value
    once, in the order found)."""
    items: list[Expr] = []
    for s in statements:
        for item in s.items if isinstance(s, Or) else (s,):
            if isinstance(item, Eq) and item not in items:
                items.append(item)
    return listed([i.rhs for i in items if isinstance(i, Eq)], x)


__all__ = [
    "Cell",
    "bare",
    "candidates_step",
    "cells_of",
    "chart_step",
    "concavity",
    "critical_step",
    "derivative_steps",
    "extrema",
    "inflections",
    "joined",
    "monotonicity",
    "one_fraction",
    "runs",
    "statement_of",
    "undefined_step",
    "value_steps",
    "zeros_step",
]
