r"""Does a series of numbers converge? (ADR-0019 §8)

:func:`solve_convergence` writes the solution the way a calculus textbook
does (Stewart, *Calculus*, 11.2 to 11.7): the form of the term names the
series or picks the test, each hypothesis of the test is a step of its own,
and the last step is the conclusion. The choice of the test is guided by how
the term grows (:mod:`incal.verify.growth`); the limits and integrals in the
steps come from their own solvers, and
:mod:`incal.verify.series_tests` checks every hypothesis again.

The order of the tests: geometric series and ``p``-series, a sum of such
series, telescoping logarithms and differences, the term test, absolute
values (then the alternating test), bounds for sines and cosines, the
ratio and the root test for powers and factorials, comparison and limit
comparison, and the integral test.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import pairwise
from math import factorial, floor
from typing import Final

import mpmath

from incal.algebra.factorials import has_combinatorial
from incal.algebra.terms import normalize
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
    COMBINATORIAL,
    Add,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Domain,
    Expr,
    Frac,
    Int,
    Integral,
    Le,
    Limit,
    Mul,
    Neg,
    Pow,
    Product,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.derivative import solve_derivative
from incal.solvers.limit import solve_limit
from incal.solvers.series.terms import (
    INF,
    PowerForm,
    geometric,
    geometric_expr,
    has_power_of,
    neighbour_quotient,
    next_term,
    nth_root,
    number_expr,
    over_power,
    power_form,
    size_of,
    tidy_term,
    with_signs,
)
from incal.solvers.sums import solve_sums
from incal.solvers.sums.forms import COMBINED
from incal.solvers.sums.telescope import is_difference
from incal.verify.constants import ONE, ZERO, Num, UndecidedError, UnsupportedError, exponential
from incal.verify.convergence import Value, Verdict, constant_value, sequence_limit, verdict
from incal.verify.growth import LOGARITHMS, N, answered
from incal.verify.limits import NO_LIMIT, is_no_limit
from incal.verify.polynomial import read_polynomial
from incal.verify.series_tests import holds, power_of_growth, sign_pattern
from incal.verify.tendency import at_most, bound, falls_from, oscillates, sign_at, sign_from

Integrate = Callable[[Integral], Derivation | None]
"""The solver for definite integrals (the pipeline's)."""

MAX_PARTS: Final = 4
MAX_DEPTH: Final = 5
"""Series inside a solution of a series."""
NEAR: Final = 40
"""Terms looked at for the first ``n`` from which a statement holds."""
FAR: Final = 10**12
LATE: Final = 100
"""From this index on a statement is said to hold "for large ``n``"."""
_X: Final = Sym("x")
_UNDECIDED: Final = (UndecidedError, UnsupportedError)

Steps = list[Step]


Limits = dict[Expr, Derivation | None]
"""The limits that were worked out for a problem."""


def solve_convergence(
    goal: Sum,
    ctx: Context,
    integrate: Integrate,
    limits: Limits | None = None,
    *,
    brief: bool = False,
) -> Derivation | None:
    """The steps to ``converges absolutely``, ``converges conditionally`` or
    ``diverges``, or ``None``. ``limits`` keeps the limits for another series
    of the same problem, and with ``brief`` a long comparison is left out
    where Stirling's formula says enough."""
    solver = _Solver(ctx, integrate, limits)
    solver.brief = brief
    steps = solver.solve(goal, 0)
    if not steps:
        solver.plain = True
        steps = solver.solve(goal, 0)
    if not steps:
        return None
    return Derivation(goal, steps[-1].after, tuple(steps), sum(s.cost for s in steps))


def steps_to_limit(
    e: Expr, n: Sym, ctx: Context, integrate: Integrate
) -> tuple[Expr, list[Step]] | None:
    """``\\lim_{n\\to\\infty} e`` with its steps, for the factors of a product."""
    solver = _Solver(ctx, integrate)
    solver.plain = True
    return _Problem(solver, Sum(e, n, Int(1), INF), 0, Verdict.DIVERGENT).limit_steps(e)


@dataclass(frozen=True, slots=True)
class _Scale:
    """The leading term ``c\\, r^n n^{-p} (\\ln n)^{-q}``; ``pure`` when it
    has no other factor."""

    c: Num
    r: Num
    p: Num
    q: Num
    pure: bool


class _Solver:
    def __init__(self, ctx: Context, integrate: Integrate, limits: Limits | None = None) -> None:
        self.ctx = ctx
        self.limits: Limits = {} if limits is None else limits
        self.integrate = integrate
        self.open: set[Expr] = set()
        self.brief = False
        self.plain = False
        """Whether a limit without steps may be used: the second attempt."""

    def limit(self, goal: Limit) -> Derivation | None:
        """The steps of a limit, worked out once."""
        if goal not in self.limits:
            self.limits[goal] = solve_limit(goal, self.ctx)
        return self.limits[goal]

    def solve(self, goal: Sum, depth: int) -> Steps | None:
        if depth > MAX_DEPTH or goal.expr in self.open:
            return None
        self.open.add(goal.expr)
        try:
            return self._solve(goal, depth)
        except _UNDECIDED:
            return None
        finally:
            self.open.discard(goal.expr)

    def _solve(self, goal: Sum, depth: int) -> Steps | None:
        n = goal.var
        for rule, change in _REWRITES:
            written = change(goal.expr, n)
            if written != goal.expr:
                rest = self.solve(replace(goal, expr=written), depth + 1)
                message = rule.replace(".", "-").replace("_", "-")
                step = _rewrite(rule, message, goal.expr, written, {"n": n})
                return None if rest is None else [step, *rest]
        p = _Problem(self, goal, depth, verdict(goal.expr, n))
        for test in (_by_growth, *_ORDER) if self.brief and not self.plain else _ORDER:
            try:
                found = test(p)
            except _UNDECIDED:
                continue
            if found and all(holds(s) for s in found if s.before == goal):
                return found
        return None


class _Problem:
    """One series, with what is known about its term."""

    def __init__(self, solver: _Solver, goal: Sum, depth: int, own: Verdict) -> None:
        self.solver = solver
        self.goal = goal
        self.depth = depth
        self.own = own
        self.a = goal.expr
        self.n = goal.var
        lower = rational_value(goal.lower)
        self.first = int(lower) if lower is not None else 1

    # -- pieces of a solution -----------------------------------------------------------------
    def series(self, term: Expr, first: int | None = None) -> Sum:
        start = self.goal.lower if first is None else num(Fraction(first))
        return Sum(term, self.n, start, INF)

    def beside(self, term: Expr) -> Sum:
        """The series of ``term``, from an index where its terms exist."""
        start = self.first
        while start < self.first + 4 and sign_at(term, self.n, start) is None:
            start += 1
        return self.series(term, start)

    def inner(self, series: Sum) -> Steps | None:
        return self.solver.solve(series, self.depth + 1)

    def limit_steps(self, e: Expr, expected: Value | None = None) -> tuple[Expr, Steps] | None:
        """``\\lim e`` with its steps. ``None`` when the limit solver finds
        nothing, or something else than the growth of ``e`` says."""
        own = expected if expected is not None else sequence_limit(e, self.n)
        goal = Limit(e, self.n, INF)
        d = self.solver.limit(goal)
        if own is None:
            return None
        if d is None or is_no_limit(d.result):
            return self._limit_by_growth(goal, own) if self.solver.plain else None
        try:
            value = constant_value(d.result)
        except _UNDECIDED:
            return None
        if value is None or value[0] != own[0] or (value[1] - own[1]).sign():
            return None
        if len(d.steps) == 1:
            return d.result, list(d.steps)
        step = _rewrite("conv.limit", "conv-limit", goal, d.result, {"a": e, "n": self.n})
        return d.result, [replace(step, children=d.steps)]

    def _limit_by_growth(self, goal: Limit, own: Value) -> tuple[Expr, Steps] | None:
        """A limit that the limit solver has no steps for."""
        assert own is not None
        value = INF if own[0] else number_expr(own[1])
        if value is None or own[0] < 0:
            return None
        params = {"a": goal.expr, "n": self.n, "L": value}
        return value, [_rewrite("conv.limit", "conv-limit-growth", goal, value, params)]

    def conclude(
        self,
        rule: str,
        message: str,
        found: Verdict | str,
        named: Mapping[str, Expr] | None = None,
        *,
        params: Mapping[str, Param] | None = None,
        series: Sum | None = None,
    ) -> Step:
        kind = found.value if isinstance(found, Verdict) else found
        goal = series or self.goal
        named = dict(named or {})
        known: dict[str, Param] = {"a": goal.expr, "n": self.n, "series": goal, **named}
        return Step(
            rule_id=rule,
            kind=StepKind.REWRITE,
            level=Level.MAJOR,
            title=Msg.of(f"{message}.title", {**known, **(params or {})}),
            explanation=Msg.of(message, {**known, **(params or {})}),
            before=goal,
            after=Claim(kind, ()),
            focus_before=((),),
            focus_after=((),),
            bindings=tuple(named.items()),
            cost=1.0,
        )

    @property
    def scale(self) -> _Scale:
        return _scale(self.a, self.n)


def _rewrite(
    rule: str,
    message: str,
    before: Expr,
    after: Expr,
    params: Mapping[str, Param] | None = None,
    *,
    level: Level = Level.MAJOR,
    bindings: tuple[tuple[str, Expr], ...] = (),
) -> Step:
    known: dict[str, Param] = {"before": before, "after": after, **(params or {})}
    return Step(
        rule_id=rule,
        kind=StepKind.REWRITE,
        level=level,
        title=Msg.of(f"{message}.title", known),
        explanation=Msg.of(message, known),
        before=before,
        after=after,
        focus_before=((),),
        focus_after=((),),
        bindings=bindings,
        cost=1.0,
    )


# -- numbers as expressions ------------------------------------------------------------
def _scale(a: Expr, n: Sym) -> _Scale:
    c, m = answered(n, lambda x: x.of(a).leading)
    r = p = q = ZERO
    pure = True
    for mono, k in m.log:
        if mono == N:
            r = k
        elif mono == LOGARITHMS[0]:
            p = -k
        elif mono == LOGARITHMS[1]:
            q = -k
        else:
            pure = False
    return _Scale(c, exponential(r), p, q, pure)


def _exponentials(a: Expr, n: Sym) -> Expr:
    """``\\cosh n = \\frac{e^n + e^{-n}}{2}``, and so for the others except
    ``\\tanh n`` and ``\\coth n``, which have finite limits."""
    if isinstance(a, Apply) and a.fn in {"sinh", "cosh", "sech", "csch"} and not a.free_of(n):
        u = a.args[0]
        e = Const(ConstKind.E)
        up, down = Pow(e, u), Pow(e, neg(u))
        both = add(up, down if a.fn in {"cosh", "sech"} else neg(down))
        return Frac(both, Int(2)) if a.fn in {"sinh", "cosh"} else Frac(Int(2), both)
    if isinstance(a, Frac) and isinstance(a.den, Apply):
        below = _exponentials(a.den, n)
        if below != a.den and isinstance(below, Frac):
            top = _exponentials(a.num, n)
            return Frac(below.den if top == Int(1) else mul(below.den, top), below.num)
    kids = a.children()
    new = tuple(_exponentials(c, n) for c in kids)
    return a if new == kids else a.rebuild(new)


def _log_powers(a: Expr, n: Sym) -> Expr:
    """``3^{\\ln n} = n^{\\ln 3}``: both are ``e^{\\ln 3 \\ln n}``. (A power
    with ``n`` in its base as well, ``(\\ln n)^{\\ln n}``, stays.)"""
    kids = a.children()
    new = tuple(_log_powers(c, n) for c in kids)
    a = a if new == kids else a.rebuild(new)
    if not isinstance(a, Pow) or not a.base.free_of(n) or a.exp.free_of(n):
        return a
    factors = list(a.exp.factors) if isinstance(a.exp, Mul) else [a.exp]
    logs = [f for f in factors if isinstance(f, Apply) and f.fn == "ln" and not f.free_of(n)]
    rest = [f for f in factors if f not in logs]
    if len(logs) != 1 or not all(f.free_of(n) for f in rest):
        return a
    power = Apply("ln", (a.base,))
    whole = Pow(logs[0].args[0], mul(*rest, power) if rest else power)
    return tidy_term(whole)


def _natural_logs(a: Expr, n: Sym) -> Expr:
    """``\\log_{10} n = \\frac{\\ln n}{\\ln 10}``."""

    def written(e: Expr) -> Expr:
        if isinstance(e, Apply) and e.fn == "log" and not e.args[1].free_of(n):
            base, u = e.args
            return Frac(Apply("ln", (u,)), Apply("ln", (base,))) if base.free_of(n) else e
        kids = e.children()
        new = tuple(written(c) for c in kids)
        return e if new == kids else e.rebuild(new)

    found = written(a)
    return a if found == a else tidy_term(found)


def _without_bars(a: Expr, n: Sym) -> Expr:
    """``\\left|\\frac{(-1)^n}{n}\\right| = \\frac{1}{n}``, where what is left is
    positive for every ``n`` from 1 on, and has no value that is not at 0."""
    if isinstance(a, Apply) and a.fn == "abs" and not a.free_of(n):
        size = size_of(a.args[0], n)
        bars = any(isinstance(e, Apply) and e.fn == "abs" for _, e in size.walk())
        start = sign_at(size, n, 0)
        if bars or start == -1 or sign_from(size, n, 1, weak=True) not in (0, 1):
            return a
        return tidy_term(size)
    kids = a.children()
    new = tuple(_without_bars(c, n) for c in kids)
    return a if new == kids else a.rebuild(new)


def _half_turns(p: _Problem) -> Steps | None:
    """``\\sin(\\pi\\sqrt{n^2+1})``: the whole turns say what the signs are."""
    written = _without_half_turns(p.a, p.n)
    rest = None if written == p.a else p.inner(p.series(written))
    if rest is None:
        return None
    return [_rewrite("conv.half_turns", "conv-half-turns", p.a, written, {"n": p.n}), *rest]


def _without_half_turns(a: Expr, n: Sym) -> Expr:
    """``\\sin(\\pi\\sqrt{n^2+1}) = (-1)^n \\sin\\frac{\\pi}{\\sqrt{n^2+1}+n}``: the
    whole number of half turns that is closest below is taken out of the
    angle."""
    if isinstance(a, Apply) and a.fn in {"sin", "cos"} and not a.free_of(n):
        turns = tidy_term(Frac(a.args[0], Const(ConstKind.PI)))
        whole = _whole_part(turns, n) if isinstance(turns, Root) else None
        if whole is None:
            return a
        top = tidy_term(add(Pow(turns, Int(2)), neg(Pow(whole, Int(2)))))
        rest = Frac(tidy_term(mul(top, Const(ConstKind.PI))), add(turns, whole))
        return mul(Pow(Int(-1), whole), Apply(a.fn, (rest,)))
    kids = a.children()
    new = tuple(_without_half_turns(c, n) for c in kids)
    return a if new == kids else a.rebuild(new)


def _whole_part(e: Expr, n: Sym) -> Expr | None:
    """``kn + m`` with whole numbers and ``0 \\le \\lim (e - kn - m) < 1``."""
    try:
        slope = sequence_limit(Frac(e, n), n)
        k = None if slope is None or slope[0] else slope[1].rational
        if not k or k.denominator != 1:
            return None
        rest = sequence_limit(add(e, neg(mul(num(k), n))), n)
        m = None if rest is None or rest[0] else rest[1].rational
    except _UNDECIDED:
        return None
    return None if m is None else tidy_term(add(mul(num(k), n), num(Fraction(floor(m)))))


_REWRITES: Final = (
    ("conv.sizes", _without_bars),
    ("conv.natural_logs", _natural_logs),
    ("conv.signs", with_signs),
    ("conv.exponentials", _exponentials),
    ("conv.log_powers", _log_powers),
)


# -- the form names the series ---------------------------------------------------------
def _zero(p: _Problem) -> Steps | None:
    if tidy_term(p.a) != Int(0):
        return None
    return [p.conclude("conv.zero", "conv-zero", Verdict.ABSOLUTE)]


def _geometric(p: _Problem) -> Steps | None:
    g = geometric(p.a, p.n)
    if g is None:
        return None
    steps: Steps = []
    goal = p.goal
    if not g.visible:
        written = geometric_expr(g, p.n)
        steps.append(_rewrite("conv.as_geometric", "conv-as-geometric", p.a, written, {"n": p.n}))
        goal = p.series(written)
    size = size_of(g.r, p.n)
    away = sign_at(add(Int(1), neg(size)), p.n, 1)
    if away is None:
        return None
    message = "conv-geometric-converges" if away == 1 else "conv-geometric-diverges"
    found = Verdict.ABSOLUTE if away == 1 else Verdict.DIVERGENT
    steps.append(
        p.conclude("conv.geometric", message, found, {"r": g.r}, params={"size": size}, series=goal)
    )
    return steps


def _p_series(p: _Problem) -> Steps | None:
    form = power_form(p.a, p.n)
    if form is None:
        return None
    exponent = rational_value(form.p)
    if exponent is not None and exponent <= 0:
        return None  # the terms do not tend to 0
    above = sign_at(add(form.p, Int(-1)), p.n, 1)
    if above is None:
        return None
    steps: Steps = []
    goal = p.goal
    if not form.visible:
        written = over_power(form.c, p.n, form.p)
        steps.append(_rewrite("conv.as_power", "conv-as-power", p.a, written, {"n": p.n}))
        goal = p.series(written)
    harmonic = form.p == Int(1)
    if above == 1:
        message = "conv-p-converges"
    else:
        message = "conv-harmonic" if harmonic else "conv-p-diverges"
    found = Verdict.ABSOLUTE if above == 1 else Verdict.DIVERGENT
    named = {"p": form.p, "c": form.c}
    steps.append(p.conclude("conv.p_series", message, found, named, series=goal))
    return steps


def _positive_power(form: PowerForm | None) -> bool:
    if form is None:
        return False
    v = rational_value(form.p)
    return v is None or v > 0


def _parts_of(a: Expr, n: Sym, *, named: bool = True) -> list[Expr] | None:
    """The terms of a sum, or a quotient with a sum in the numerator (a
    product with a sum) as geometric series and ``p``-series; without
    ``named`` as any series."""
    if isinstance(a, Add):
        return list(a.terms) if len(a.terms) <= MAX_PARTS else None
    top, below = (a.num, a.den) if isinstance(a, Frac) else (a, Int(1))
    factors = list(top.factors) if isinstance(top, Mul) else [top]
    at = next((i for i, f in enumerate(factors) if isinstance(f, Add) and not f.free_of(n)), None)
    if at is None:
        return None
    whole = factors[at]
    assert isinstance(whole, Add)
    if len(whole.terms) > MAX_PARTS:
        return None
    parts: list[Expr] = []
    for t in whole.terms:
        piece = mul(*factors[:at], t.arg if isinstance(t, Neg) else t, *factors[at + 1 :])
        term = piece if below == Int(1) else Frac(piece, below)
        found = _named(term, n) or (None if named else tidy_term(term))
        if found is None:
            return None
        parts.append(neg(found) if isinstance(t, Neg) else found)
    return parts


def _named(a: Expr, n: Sym) -> Expr | None:
    """A term of a geometric series or a ``p``-series, written as one."""
    g = geometric(a, n)
    if g is not None:
        return geometric_expr(g, n)
    form = power_form(a, n)
    return over_power(form.c, n, form.p) if form is not None and _positive_power(form) else None


def _split(p: _Problem) -> Steps | None:
    """``\\frac{1+2^n}{3^n}`` as two series."""
    parts = _parts_of(p.a, p.n)
    return None if parts is None else _by_parts(p, parts)


def _split_signs(p: _Problem) -> Steps | None:
    """``\\frac{(-1)^n (3^n + (-2)^n)}{n 3^n}``: the sizes of the terms do not
    fall, but those of ``\\frac{(-1)^n}{n}`` do, and the rest converges
    absolutely."""
    if p.own is not Verdict.CONDITIONAL:
        return None
    parts = _parts_of(p.a, p.n, named=False)
    return None if parts is None or parts == _parts_of(p.a, p.n) else _by_parts(p, parts)


def _by_parts(p: _Problem, parts: list[Expr]) -> Steps | None:
    verdicts = [verdict(e, p.n) for e in parts]
    if verdicts.count(Verdict.DIVERGENT) > 1 or all(
        sequence_limit(e, p.n) not in ((0, ZERO),) for e in parts
    ):
        return None
    steps: Steps = []
    if not isinstance(p.a, Add):
        written = add(*parts)
        steps.append(_rewrite("conv.split_term", "conv-split-term", p.a, written, {"n": p.n}))
    for e in parts:
        found = p.inner(p.beside(e))
        if found is None:
            return None
        steps += found
    named = {f"part{i + 1}": e for i, e in enumerate(parts)}
    if Verdict.DIVERGENT in verdicts:
        return [*steps, p.conclude("conv.split", "conv-split-diverges", p.own, named)]
    message = "converges" if Verdict.CONDITIONAL not in verdicts else "conditional"
    return [*steps, p.conclude("conv.split", f"conv-split-{message}", p.own, named)]


# -- telescoping -----------------------------------------------------------------------
def _telescoping(p: _Problem) -> Steps | None:
    logs = [e for _, e in p.a.walk() if isinstance(e, Apply) and e.fn == "ln"]
    plain = logs and all(
        read is not None and not isinstance(read, Sym) for read in (e.args[0] for e in logs)
    )
    outer = p.a.arg if isinstance(p.a, Neg) else p.a
    parts = _plain(outer) if isinstance(outer, Add) else [outer]
    is_log = plain and all(e in logs for e in parts)
    if not is_log and not is_difference(p.a, p.n):
        return None
    last = Sym("N", Domain.INTEGER) if p.n.name != "N" else Sym("M", Domain.INTEGER)
    finite = Sum(p.a, p.n, p.goal.lower, last)
    d = solve_sums(finite, p.solver.ctx)
    if d is None or any(isinstance(e, Sum) for _, e in d.result.walk()):
        return None
    partial = d.result
    value = sequence_limit(partial, last)
    found = _Problem(p.solver, Sum(partial, last, Int(1), INF), p.depth, p.own).limit_steps(partial)
    if found is None or value is None:
        return None
    step = _rewrite("conv.partial_sums", "conv-partial-sums", finite, partial, {"N": last})
    named: dict[str, Expr] = {"S_N": partial, "N": last}
    message = "conv-telescoping-diverges" if value[0] else "conv-telescoping-converges"
    claim: Verdict | str = p.own
    if p.own is Verdict.CONDITIONAL:
        return None
    end = p.conclude("conv.telescoping", message, claim, named, params={"L": found[0]})
    return [replace(step, children=d.steps), *found[1], end]


def _plain(e: Add) -> list[Expr]:
    return [t.arg if isinstance(t, Neg) else t for t in e.terms]


# -- the terms do not tend to 0 --------------------------------------------------------
def _term_test(p: _Problem) -> Steps | None:
    if p.own is not Verdict.DIVERGENT:
        return None
    limit = sequence_limit(p.a, p.n)
    if limit == (0, ZERO):
        return None
    if limit is not None:
        return _with_term_limit(p, limit)
    size = size_of(p.a, p.n)
    if oscillates(size, p.n):
        goal = Limit(p.a, p.n, INF)
        d = p.solver.limit(goal)
        if d is not None and is_no_limit(d.result):
            return [*d.steps, p.conclude("conv.term_test", "conv-term-none", p.own)]
        if not any(isinstance(e, Apply) and e.fn in {"sin", "cos"} for _, e in p.a.walk()):
            return None
        step = _rewrite("conv.no_limit", "conv-no-limit", goal, NO_LIMIT, {"a": p.a, "n": p.n})
        return [step, p.conclude("conv.term_test", "conv-term-none", p.own)]
    found = p.limit_steps(size)
    if found is None:
        return None
    value, steps = found
    first = _size_step(p, size)
    params: dict[str, Param] = {"L": value, "b": size}
    end = p.conclude("conv.term_test", "conv-term-size", p.own, params=params)
    return [*first, *steps, end]


def _with_term_limit(p: _Problem, limit: Value) -> Steps | None:
    found = p.limit_steps(p.a, limit)
    if found is None:
        return None
    value, steps = found
    return [*steps, p.conclude("conv.term_test", "conv-term-test", p.own, {"L": value})]


def _term_growth(p: _Problem) -> Steps | None:
    """The term test with a limit that the limit solver has no steps for:
    except for the root test, no other test decides such a series."""
    if p.own is not Verdict.DIVERGENT:
        return None
    limit = sequence_limit(p.a, p.n)
    if limit is None or limit == (0, ZERO):
        return None
    root = _root(p)
    if root is not None:
        return root
    before, p.solver.plain = p.solver.plain, True
    try:
        return _with_term_limit(p, limit)
    finally:
        p.solver.plain = before


def _size_step(p: _Problem, size: Expr) -> Steps:
    """``|a_n| = b_n``, from the first ``n`` with ``b_n \\ge 0`` on."""
    signs = [sign_at(size, p.n, p.first + i) for i in range(NEAR)]
    late = [i for i, s in enumerate(signs) if s == -1]
    start = num(Fraction(p.first + (late[-1] + 1 if late else 0)))
    message = "conv-size-late" if late else "conv-size"
    step = _rewrite("conv.size", message, Apply("abs", (p.a,)), size, {"n": p.n, "N": start})
    return [replace(step, bindings=(("N", start),))]


# -- the first terms --------------------------------------------------------------------
def _tail(p: _Problem) -> Steps | None:
    """The first terms have other signs than the rest: they do not matter."""
    signs = [sign_at(p.a, p.n, p.first + i) for i in range(NEAR)]
    if None in signs or oscillates(p.a, p.n):
        return None
    late = [i for i in range(NEAR - 2) if signs[i] != signs[i + 2]]
    if not late or late[-1] > NEAR // 2:
        return None
    start = p.first + late[-1] + 1
    if late[-1] == 0 and signs[0] == 0:
        return None  # a first term that is 0 disturbs no test
    inner = p.inner(p.series(p.a, start))
    if inner is None:
        return None
    named: dict[str, Expr] = {"N": num(Fraction(start))}
    return [*inner, p.conclude("conv.tail", "conv-tail", p.own, named)]


# -- signs -----------------------------------------------------------------------------
def _signs(p: _Problem) -> Steps | None:
    """A term that changes its sign: first the absolute values."""
    if not _changes_sign(p.a, p.n):
        return _negative(p)
    size = size_of(p.a, p.n)
    if oscillates(size, p.n):
        return _bounded(p, size)
    first = _size_step(p, size)
    sizes = p.beside(size)
    if p.own is Verdict.ABSOLUTE:
        inner = p.inner(sizes)
        if inner is None:
            return None
        if inner[-1].rule_id in {"conv.ratio_test", "conv.root_test"}:
            return _ratio(p) or _root(p)  # these tests take the sizes themselves
        end = p.conclude("conv.absolute", "conv-absolute", p.own)
        return [*first, *inner, end]
    if p.own is not Verdict.CONDITIONAL:
        return None
    if not _alternating(p.a, p.n):
        converges = _sign_pattern(p, size)
        inner = None if converges is None else p.inner(sizes)
        end = p.conclude("conv.conditional", "conv-conditional", p.own)
        return None if inner is None or converges is None else [*first, *inner, *converges, end]
    inner = p.inner(sizes)
    start = _first_fall(size, p.n, p.first)
    limit = p.limit_steps(size)
    if inner is None or start is None or limit is None:
        return None
    named = {"b_n": size}
    falls = _falls(p, size, start)
    last = p.conclude("conv.alternating", "conv-alternating", "converges", named)
    end = p.conclude("conv.conditional", "conv-conditional", p.own)
    return [*first, *inner, falls, *limit[1], last, end]


def _sign_pattern(p: _Problem, size: Expr) -> Steps | None:
    """``\\frac{(-1)^{n(n+1)/2}}{n}`` with the signs ``- - + +``: Dirichlet's
    test."""
    n = p.n
    powers = [e for _, e in p.a.walk() if isinstance(e, Pow) and not e.exp.free_of(n)]
    found = [(w, s) for w in powers if (s := sign_pattern(w, n)) is not None]
    start = _first_fall(size, n, p.first)
    limit = p.limit_steps(size)
    if len(found) != 1 or start is None or limit is None:
        return None
    w, (signs, cap) = found[0]
    shown = [signs[(p.first + i) % len(signs)] for i in range(len(signs))]
    params: dict[str, Param] = {
        "w": w,
        "pattern": ", ".join("+" if s > 0 else "-" for s in shown),
        "cap": Int(cap),
    }
    last = Sym("N" if n.name != "N" else "M", Domain.INTEGER)
    sums = Apply("abs", (Sum(w, n, p.goal.lower, last),))
    small = _statement(p, "conv-sums-signs", Le(sums, Int(cap)), p.first, params)
    named: dict[str, Expr] = {"b_n": size, "w_n": w}
    return [
        small,
        _falls(p, size, start),
        *limit[1],
        p.conclude("conv.dirichlet", "conv-dirichlet", "converges", named),
    ]


def _changes_sign(a: Expr, n: Sym) -> bool:
    signs = {sign_at(a, n, k) for k in range(10, 34)}
    return 1 in signs and -1 in signs


def _alternating(a: Expr, n: Sym) -> bool:
    signs = [sign_at(a, n, k) for k in range(10, 22)]
    return all(s and t and s == -t for s, t in pairwise(signs))


def _negative(p: _Problem) -> Steps | None:
    """Negative terms: ``-1`` in front of the series of the sizes."""
    if {sign_at(p.a, p.n, k) for k in range(20, 26)} != {-1}:
        return None
    size = tidy_term(neg(p.a))
    inner = p.inner(p.series(size))
    if inner is None:
        return None
    named = {"c": Int(-1), "b_n": size}
    return [*inner, p.conclude("conv.multiple", "conv-multiple", p.own, named)]


def _bounded(p: _Problem, size: Expr) -> Steps | None:
    """``\\frac{\\sin n}{n^2}``: ``|\\sin n| \\le 1``."""
    n = p.n
    positive = not _changes_sign(p.a, n)
    body = p.a if positive else Apply("abs", (p.a,))
    if p.own is Verdict.ABSOLUTE:
        above = bound(size, n, max(p.first, 1), up=True)
        if above is None:
            return None
        above = tidy_term(above)
        if verdict(above, n) is not Verdict.ABSOLUTE:
            return None
        inner = p.inner(p.beside(above))
        if inner is None:
            return None
        chain = And((Le(Int(0), body), Le(body, above)))
        named = {"b_n": above}
        step = _statement(p, _bound_message(p.a), chain, p.first, {"b": above})
        if positive:
            return [step, *inner, p.conclude("conv.comparison", "conv-comparison", p.own, named)]
        sizes = p.series(body)
        middle = p.conclude("conv.comparison", "conv-comparison", p.own, named, series=sizes)
        return [step, *inner, middle, p.conclude("conv.absolute", "conv-absolute", p.own)]
    if p.own is Verdict.DIVERGENT and positive:
        below = bound(p.a, n, max(p.first, 1), up=False)
        if below is None or below == Int(0):
            return None
        below = tidy_term(below)
        if verdict(below, n) is not Verdict.DIVERGENT:
            return None
        inner = p.inner(p.beside(below))
        if inner is None:
            return None
        smaller = Le(below, p.a)
        step = _statement(p, _bound_message(p.a), smaller, p.first, {"b": below})
        named = {"b_n": below}
        return [step, *inner, p.conclude("conv.comparison", "conv-comparison-larger", p.own, named)]
    return None


def _bound_message(a: Expr) -> str:
    waves = any(isinstance(e, Apply) and e.fn in {"sin", "cos"} for _, e in a.walk())
    return "conv-bound-waves" if waves else "conv-bound-signs"


# -- Dirichlet's test ----------------------------------------------------------------------
def _wave_times(a: Expr, n: Sym) -> tuple[Apply, Expr] | None:
    """``a = w b`` with ``w`` a sine or cosine of ``\\theta n + \\psi`` and
    ``b`` without one."""
    if isinstance(a, Apply) and oscillates(a, n) and a.fn in {"sin", "cos"}:
        return a, Int(1)
    top, below = (a.num, a.den) if isinstance(a, Frac) else (a, Int(1))
    factors = list(top.factors) if isinstance(top, Mul) else [top]
    found = [f for f in factors if oscillates(f, n)]
    if len(found) != 1 or oscillates(below, n):
        return None
    (w,) = found
    if not isinstance(w, Apply) or w.fn not in {"sin", "cos"} or oscillates(w.args[0], n):
        return None
    rest = [f for f in factors if f is not w]
    b = mul(*rest) if rest else Int(1)
    return w, (b if below == Int(1) else Frac(b, below))


def _dirichlet(p: _Problem) -> Steps | None:
    """``\\frac{\\sin n}{n}`` converges by Dirichlet's test, and not absolutely
    because ``|\\sin n| \\ge \\sin^2 n``."""
    if p.own is not Verdict.CONDITIONAL:
        return None
    if isinstance(p.a, Neg):
        inner = p.inner(p.series(p.a.arg))
        named: dict[str, Expr] = {"c": Int(-1), "b_n": p.a.arg}
        end = p.conclude("conv.multiple", "conv-multiple", p.own, named)
        return None if inner is None else [*inner, end]
    first = _dirichlet_test(p)
    found = _wave_times(p.a, p.n)
    if first is None or found is None:
        return None
    larger = _above_square(p, *found, Apply("abs", (p.a,)))
    end = p.conclude("conv.conditional", "conv-conditional", p.own)
    return None if larger is None else [*first, *larger, end]


def _above_square(p: _Problem, w: Apply, b: Expr, size: Expr) -> Steps | None:
    """``\\sum |w| b`` diverges because ``\\sum w^2 b`` does."""
    below = tidy_term(mul(Pow(w, Int(2)), b))
    inner = p.inner(p.beside(below))
    if inner is None:
        return None
    step = _statement(p, "conv-bound-square", Le(below, size), max(p.first, 1), {"b": below})
    larger = p.conclude(
        "conv.comparison",
        "conv-comparison-larger",
        Verdict.DIVERGENT,
        {"b_n": below},
        series=p.series(size),
    )
    return [step, *inner, larger]


def _size_of_wave(p: _Problem) -> Steps | None:
    """``\\frac{|\\sin n|}{n}``."""
    if p.own is not Verdict.DIVERGENT:
        return None
    inside = [e for _, e in p.a.walk() if isinstance(e, Apply) and e.fn == "abs"]
    if len(inside) != 1:
        return None
    found = _wave_times(_replaced(p.a, inside[0], inside[0].args[0]), p.n)
    return None if found is None else _above_square(p, *found, p.a)


def _dirichlet_test(p: _Problem) -> Steps | None:
    """Bounded partial sums times a sequence that falls to 0."""
    found = _wave_times(p.a, p.n)
    if found is None:
        return None
    w, b = found
    start = _first_fall(b, p.n, p.first)
    slope = _step_of(w.args[0], p.n)
    limit = p.limit_steps(b)
    if start is None or slope is None or limit is None or limit[0] != Int(0):
        return None
    last = Sym("N" if p.n.name != "N" else "M", Domain.INTEGER)
    sums = Apply("abs", (Sum(w, p.n, p.goal.lower, last),))
    half = tidy_term(Frac(slope, Int(2)))
    cap = Frac(Int(1), Apply("abs", (Apply("sin", (half,)),)))
    params: dict[str, Param] = {"w": w, "theta": slope, "last": last, "cap": cap}
    small = _statement(p, "conv-sums-bounded", Le(sums, cap), p.first, params)
    named: dict[str, Expr] = {"b_n": b, "w_n": w}
    converges = p.conclude("conv.dirichlet", "conv-dirichlet", "converges", named)
    return [small, _falls(p, b, start), *limit[1], converges]


def _step_of(u: Expr, n: Sym) -> Expr | None:
    """``\\theta`` for ``u = \\theta n + \\psi``."""
    e = tidy_term(add(next_term(u, n), neg(u)))
    return e if e.free_of(n) else None


def _signed_wave(p: _Problem) -> Steps | None:
    """``(-1)^n \\cos 2n = \\cos((\\pi + 2) n)``: another half turn at each
    step."""
    if p.own is not Verdict.CONDITIONAL:
        return None
    written = _one_wave(p.a, p.n)
    inner = None if written is None else p.inner(p.series(written))
    if written is None or inner is None:
        return None
    return [_rewrite("conv.turned_wave", "conv-turned-wave", p.a, written, {"n": p.n}), *inner]


def _one_wave(a: Expr, n: Sym) -> Expr | None:
    """The sign ``(-1)^k`` beside a sine or a cosine, taken into the angle."""
    if isinstance(a, Neg):
        inside = _one_wave(a.arg, n)
        return None if inside is None else neg(inside)
    top, below = (a.num, a.den) if isinstance(a, Frac) else (a, Int(1))
    factors = list(top.factors) if isinstance(top, Mul) else [top]
    signs = [f for f in factors if isinstance(f, Pow) and _sign_parts(f)[0]]
    waves = [f for f in factors if _wave_times(f, n) is not None]
    if len(signs) != 1 or len(waves) != 1 or signs[0] in waves:
        return None
    (sign,), (w,) = signs, waves
    assert isinstance(sign, Pow)
    if not isinstance(w, Apply) or _step_of(sign.exp, n) is None:
        return None
    turned = Apply(w.fn, (tidy_term(add(w.args[0], mul(sign.exp, Const(ConstKind.PI)))),))
    rest = [turned if f is w else f for f in factors if f is not sign]
    return mul(*rest) if below == Int(1) else Frac(mul(*rest), below)


def _logarithm_of_signs(p: _Problem) -> Steps | None:
    """``\\ln(1 + v_n)`` with ``v_n = \\frac{(-1)^n}{\\sqrt n}``: ``v_n`` and
    ``v_n - \\ln(1 + v_n)``, which is positive and about ``\\frac{v_n^2}{2}``."""
    n = p.n
    if not isinstance(p.a, Apply) or p.a.fn != "ln":
        return None
    v = tidy_term(add(p.a.args[0], Int(-1)))
    if not _alternating(v, n) or sequence_limit(v, n) != (0, ZERO):
        return None
    square = tidy_term(Pow(size_of(v, n), Int(2)))
    rest = add(v, neg(p.a))
    inner = p.inner(p.series(v))
    larger = p.inner(p.beside(square))
    found = p.limit_steps(Frac(rest, square))
    if inner is None or larger is None or found is None:
        return None
    value, steps = found
    decided = verdict(square, n)
    named = {"b_n": square, "L": value}
    message = "conv-limit-comparison"
    message += "-converges" if decided is Verdict.ABSOLUTE else "-diverges"
    rule = "conv.limit_comparison"
    compared = p.conclude(rule, message, decided, named, series=p.series(rest))
    written = add(v, neg(rest))
    parts = {"part1": v, "part2": neg(rest)}
    ending = {
        Verdict.DIVERGENT: "diverges",
        Verdict.CONDITIONAL: "conditional",
        Verdict.ABSOLUTE: "converges",
    }[p.own]
    return [
        _rewrite("conv.log_of_signs", "conv-log-of-signs", p.a, written, {"v": v}),
        *inner,
        *steps,
        *larger,
        compared,
        p.conclude("conv.split", f"conv-split-{ending}", p.own, parts),
    ]


def _squares(p: _Problem) -> Steps | None:
    """``\\sin^2 n = \\frac{1 - \\cos 2n}{2}``, when bounds do not decide."""
    written = _without_squares(p.a, p.n)
    if written is None or p.own is Verdict.ABSOLUTE:
        return None
    b, moving = written.terms
    wave = moving.arg if isinstance(moving, Neg) else moving
    before: Steps = []
    if p.own is Verdict.CONDITIONAL:  # the sizes diverge, the two parts converge
        size = size_of(p.a, p.n)
        sizes = p.inner(p.beside(size))
        if sizes is None:
            return None
        before = [*_size_step(p, size), *sizes]
    turned = _one_wave(wave, p.n)
    first = p.inner(p.beside(b))
    small = _dirichlet_test(
        _Problem(p.solver, p.beside(turned or wave), p.depth, Verdict.CONDITIONAL)
    )
    if first is None or small is None:
        return None
    if turned is not None:
        params = {"n": p.n}
        small = [_rewrite("conv.turned_wave", "conv-turned-wave", wave, turned, params), *small]
    named = {"part1": b, "part2": moving}
    steps = [
        *before,
        _rewrite("conv.power_reduction", "conv-power-reduction", p.a, written),
        *first,
        *small,
    ]
    if p.own is Verdict.DIVERGENT:
        return [*steps, p.conclude("conv.split", "conv-split-diverges", p.own, named)]
    return [
        *steps,
        p.conclude("conv.split", "conv-split-both", "converges", named),
        p.conclude("conv.conditional", "conv-conditional", p.own),
    ]


def _without_squares(a: Expr, n: Sym) -> Add | None:
    top, below = (a.num, a.den) if isinstance(a, Frac) else (a, Int(1))
    factors = list(top.factors) if isinstance(top, Mul) else [top]
    for i, f in enumerate(factors):
        if not isinstance(f, Pow) or f.exp != Int(2) or not isinstance(f.base, Apply):
            continue
        w = f.base
        if w.fn not in {"sin", "cos"} or not oscillates(w, n):
            continue
        rest = [*factors[:i], *factors[i + 1 :]]
        b = tidy_term(Frac(mul(*rest) if rest else Int(1), mul(Int(2), below)))
        wave = Apply("cos", (tidy_term(mul(Int(2), w.args[0])),))
        moving = tidy_term(mul(wave, b))
        return Add((b, neg(moving) if w.fn == "sin" else moving))
    return None


# -- signs below the fraction bar ----------------------------------------------------------
def _sign_below(p: _Problem) -> Steps | None:
    """``\\frac{(-1)^n}{\\sqrt n + (-1)^n} = \\frac{(-1)^n\\sqrt n}{n - 1} -
    \\frac{1}{n - 1}``: multiplied by ``\\sqrt n - (-1)^n``."""
    if not isinstance(p.a, Frac) or not isinstance(p.a.den, Add):
        return None
    signs = [t for t in p.a.den.terms if _sign_times_number(t)]
    if len(signs) != 1:
        return None
    (s,) = signs
    u = add(*(t for t in p.a.den.terms if t is not s))
    c, power = _sign_parts(s)
    square = tidy_term(add(Pow(u, Int(2)), neg(num(c * c))))
    tops = list(p.a.num.factors) if isinstance(p.a.num, Mul) else [p.a.num]
    same = [f for f in tops if _sign_parts(f)[1] == power or tidy_term(f) == tidy_term(power)]
    if same:
        rest = [f for f in tops if f is not same[0]]
        m = mul(*rest) if rest else Int(1)
        moving, fixed = mul(m, u), mul(num(c), m)
    else:
        moving, fixed = mul(num(c), p.a.num), mul(p.a.num, u)
    moving = tidy_term(moving)
    first = Frac(power if moving == Int(1) else mul(power, moving), square)
    second = tidy_term(Frac(fixed, square))
    written = add(first, neg(second)) if same else add(second, neg(first))
    found = p.inner(p.series(written))
    if found is None:
        return None
    params = {"n": p.n, "c": add(u, neg(s))}
    return [_rewrite("conv.sign_conjugate", "conv-sign-conjugate", p.a, written, params), *found]


def _sign_times_number(e: Expr) -> bool:
    return _sign_parts(e)[1] != Int(1)


def _sign_parts(e: Expr) -> tuple[Fraction, Expr]:
    """``(c, (-1)^k)`` for ``c (-1)^k``; ``(0, 1)`` for anything else."""
    if isinstance(e, Neg):
        c, power = _sign_parts(e.arg)
        return -c, power
    if isinstance(e, Mul) and len(e.factors) == 2:
        front = rational_value(e.factors[0])
        c, power = _sign_parts(e.factors[1])
        return (front * c, power) if front is not None and c else (Fraction(0), Int(1))
    if isinstance(e, Pow) and rational_value(e.base) == -1 and rational_value(e.exp) is None:
        return Fraction(1), e
    return Fraction(0), Int(1)


def _waves(p: _Problem) -> Steps | None:
    return _bounded(p, size_of(p.a, p.n)) if oscillates(p.a, p.n) else None


def _waves_of_one_sign(p: _Problem) -> Steps | None:
    """``\\frac{2 + (-1)^n}{n}`` and ``\\frac{1}{n + (-1)^n}``: a bound is
    shorter than two series."""
    positive = all(sign_at(p.a, p.n, k) != -1 for k in range(10, 34))
    return _waves(p) if positive else None


# -- statements ------------------------------------------------------------------------
def _statement(
    p: _Problem,
    message: str,
    statement: Expr,
    first: int,
    params: Mapping[str, Param] | None = None,
) -> Step:
    """``conv-bound-…`` or ``conv-falls-…``: an inequality from ``n = first`` on."""
    start = num(Fraction(first))
    known: dict[str, Param] = {"a": p.a, "n": p.n, "N": start, **(params or {})}
    return Step(
        rule_id=".".join(message.split("-")[:2]),
        kind=StepKind.REWRITE,
        level=Level.MAJOR,
        title=Msg.of(f"{message}.title", known),
        explanation=Msg.of(message, known),
        before=p.goal,
        after=statement,
        focus_before=((),),
        focus_after=((),),
        bindings=(("N", start),),
        cost=1.0,
    )


def _first_fall(b: Expr, n: Sym, first: int) -> int | None:
    """The first index from which ``b_n`` falls."""
    drop = add(b, neg(next_term(b, n)))
    return _first_from(drop, n, first)


def _first_from(e: Expr, n: Sym, first: int) -> int | None:
    """The first index from which ``e`` stays positive or 0, judged by its
    values: near the start, then at larger and larger ``n``."""
    signs = [sign_at(e, n, first + i) for i in range(NEAR)]
    if None in signs[2:]:
        return None
    late = [i for i, s in enumerate(signs) if s is None or s < 0]
    if not late:
        return first
    if late[-1] < NEAR - 8:
        return first + late[-1] + 1
    low, high = first + late[-1], first + 2 * NEAR
    while sign_at(e, n, high) == -1:
        low, high = high, 2 * high
        if high > FAR:
            return None
    while high - low > 1:
        middle = (low + high) // 2
        s = sign_at(e, n, middle)
        if s is None:
            return None
        low, high = (middle, high) if s < 0 else (low, middle)
    return high


def _falls(p: _Problem, b: Expr, start: int) -> Step:
    """``b_{n+1} \\le b_n`` with the reason: a constant over something that
    grows, or the derivative."""
    statement = Le(next_term(b, p.n), b)
    params: dict[str, Param] = {"b": b}
    simple = isinstance(b, Frac) and b.num.free_of(p.n)
    if simple or has_combinatorial(b):
        message = "conv-falls" if simple else "conv-falls-plain"
        return _statement(p, message, statement, start, params)
    f = substitute(b, {p.n: _X})
    d = solve_derivative(Derivative(f, _X), replace(p.solver.ctx, variable=_X))
    if d is None:
        return _statement(p, "conv-falls-plain", statement, start, params)
    params["slope"] = d.result
    params["f"] = f
    step = _statement(p, "conv-falls-slope", statement, start, params)
    return replace(step, children=d.steps)


# -- ratio and root --------------------------------------------------------------------
def _ratio(p: _Problem) -> Steps | None:
    if not has_power_of(p.a, p.n) or _pure_powers(p.a, p.n):
        return None
    signed = _changes_sign(p.a, p.n)
    quotient = neighbour_quotient(size_of(p.a, p.n) if signed else p.a, p.n)
    limit = sequence_limit(quotient, p.n)
    if limit is None or not _decides(limit):
        return None
    found = p.limit_steps(quotient, limit)
    if found is None:
        return None
    before: Expr = Frac(next_term(p.a, p.n), p.a)
    if signed:
        before = Apply("abs", (before,))
    step = _rewrite("conv.ratio", "conv-ratio", before, quotient, {"a": p.a, "n": p.n})
    return _by_limit(p, [step], found, "ratio", limit)


def _pure_powers(a: Expr, n: Sym) -> bool:
    """``\\left(\\frac{n}{2n+1}\\right)^n``: the root test is simpler."""
    if has_combinatorial(a):
        return False
    powers = [e for _, e in a.walk() if isinstance(e, Pow) and not e.exp.free_of(n)]
    return any(not e.base.free_of(n) for e in powers) and nth_root(a, n) is not None


def _decides(limit: Value) -> bool:
    if limit is None:
        return False
    return limit[0] != 0 or (limit[1] - ONE).sign() != 0


def _by_limit(
    p: _Problem, first: Steps, found: tuple[Expr, Steps], test: str, limit: Value
) -> Steps:
    assert limit is not None
    below = limit[0] == 0 and (limit[1] - ONE).sign() < 0
    value, steps = found
    end = "converges" if below else "diverges"
    found_ = Verdict.ABSOLUTE if below else Verdict.DIVERGENT
    last = p.conclude(f"conv.{test}_test", f"conv-{test}-{end}", found_, {"L": value})
    return [*first, *steps, last]


def _root(p: _Problem) -> Steps | None:
    if not has_power_of(p.a, p.n):
        return None
    signed = _changes_sign(p.a, p.n)
    root = nth_root(size_of(p.a, p.n) if signed else p.a, p.n)
    if root is None:
        return None
    limit = sequence_limit(root, p.n)
    if limit is None or not _decides(limit):
        return None
    found = p.limit_steps(root, limit)
    if found is None:
        return None
    size = Apply("abs", (p.a,)) if signed else p.a
    step = _rewrite("conv.root", "conv-root", Root(size, p.n), root, {"a": p.a, "n": p.n})
    return _by_limit(p, [step], found, "root", limit)


def _mixed_exponentials(p: _Problem) -> Steps | None:
    """``\\frac{n^2}{5^n + n}`` with ``\\frac{n^2}{5^n}``: a sum with a power
    in it, or a factor such as ``e^{1/n}``, makes the ratio test long."""
    s = p.scale
    if not s.pure or s.r == ONE or (s.p == ZERO and s.q == ZERO):
        return None
    if not (_has_mixed_sum(p.a, p.n) or _has_soft_part(p.a, p.n)):
        return None
    base = number_expr(s.r)
    power, log = number_expr(-s.p), number_expr(-s.q)
    if base is None or power is None or log is None:
        return None
    parts = [Pow(p.n, power), Pow(Apply("ln", (p.n,)), log), Pow(base, p.n)]
    return _limit_comparison(p, tidy_term(mul(*parts)))


def _has_mixed_sum(a: Expr, n: Sym) -> bool:
    return any(
        isinstance(e, Add)
        and any(isinstance(t, Pow) and not t.exp.free_of(n) for x in e.terms for _, t in x.walk())
        for _, e in a.walk()
    )


def _has_soft_part(a: Expr, n: Sym) -> bool:
    """A function with a finite limit, ``\\arctan n`` or ``e^{1/n}``."""
    for _, x in a.walk():
        function = isinstance(x, Apply) and x.fn not in {"ln", "factorial", "binomial", "abs"}
        moving = isinstance(x, Pow) and not x.exp.free_of(n)
        if not (function or moving) or x.free_of(n):
            continue
        limit = sequence_limit(x, n)
        if limit is not None and limit[0] == 0 and (function or limit[1] != ZERO):
            return True
    return False


def _conjugate(p: _Problem) -> Steps | None:
    """``\\sqrt{n+1} - \\sqrt{n} = \\frac{1}{\\sqrt{n+1} + \\sqrt{n}}``."""
    found = _root_difference(p.a, p.n)
    if found is None:
        return None
    difference, other = found
    u, v = difference.terms
    top = tidy_term(add(_squared(u), neg(_squared(v))))
    whole = _replaced(p.a, difference, Frac(top, other))
    written = tidy_term(whole)
    if written == p.a or _root_difference(written, p.n) is not None:
        return None
    rest = p.inner(p.series(written))
    if rest is None:
        return None
    params = {"n": p.n, "u": difference, "c": other}
    return [_rewrite("conv.conjugate", "conv-conjugate", p.a, written, params), *rest]


def _root_difference(a: Expr, n: Sym) -> tuple[Add, Expr] | None:
    """A difference of square roots of about the same size, and the sum."""
    for _, e in a.walk():
        if not isinstance(e, Add) or len(e.terms) != 2 or e.free_of(n):
            continue
        u, v = e.terms
        signs = [sign_at(x, n, 100) for x in (u, v)]
        if sorted(s or 0 for s in signs) != [-1, 1] or not any(_is_root(x) for x in (u, v)):
            continue
        if all(_is_root(x) or read_polynomial(x, n) is not None for x in (u, v)):
            whole = add(*(x.arg if isinstance(x, Neg) else x for x in (u, v)))
            if sequence_limit(Frac(u, v), n) == (0, -ONE):
                return e, whole
    return None


def _is_root(e: Expr) -> bool:
    e = e.arg if isinstance(e, Neg) else e
    return isinstance(e, Root) and e.index == Int(2)


def _squared(e: Expr) -> Expr:
    e = e.arg if isinstance(e, Neg) else e
    return e.radicand if isinstance(e, Root) else Pow(e, Int(2))


def _replaced(a: Expr, old: Expr, new: Expr) -> Expr:
    if a is old:
        return new
    kids = tuple(_replaced(c, old, new) for c in a.children())
    return a if all(x is y for x, y in zip(kids, a.children(), strict=True)) else a.rebuild(kids)


def _binomials(p: _Problem) -> Steps | None:
    """``\\binom{2n}{n} = \\frac{(2n)!}{(n!)^2}``."""
    written = tidy_term(_by_factorials(p.a, p.n))
    if written == p.a or not any(_is_binomial(e) for _, e in p.a.walk()):
        return None
    rest = p.inner(p.series(written))
    step = _rewrite("conv.binomials", "conv-binomials", p.a, written, {"n": p.n})
    return None if rest is None else [step, *rest]


def _is_binomial(e: Expr) -> bool:
    return isinstance(e, Apply) and e.fn == "binomial"


def _by_factorials(a: Expr, n: Sym) -> Expr:
    if isinstance(a, Apply) and _is_binomial(a):
        above, below = a.args
        k = rational_value(below)
        if k is not None and k.denominator == 1 and 0 <= k <= MAX_PARTS:
            tops = [tidy_term(add(above, Int(-i))) for i in range(int(k))]
            return Frac(mul(*tops), Int(factorial(int(k)))) if tops else Int(1)
        rest = tidy_term(add(above, neg(below)))
        bottom = [Apply("factorial", (x,)) for x in (below, rest)]
        return Frac(Apply("factorial", (above,)), mul(*bottom))
    kids = a.children()
    new = tuple(_by_factorials(c, n) for c in kids)
    return a if new == kids else a.rebuild(new)


def _near_one(p: _Problem) -> Steps | None:
    """``\\sqrt[n]{n} - 1 = e^{\\frac{\\ln n}{n}} - 1`` and ``1 - \\tanh n =
    \\frac{2}{e^{2n} + 1}``: a difference from a limit, with exponentials."""
    n = p.n
    sums = [e for _, e in p.a.walk() if isinstance(e, Add) and not e.free_of(n)]
    if not any(sequence_limit(e, n) == (0, ZERO) for e in sums):
        return None
    for rule, change in (("conv.exp_log", _moving_powers), ("conv.exponentials", _tangents)):
        written = change(p.a, n)
        if written == p.a:
            continue
        rest = p.inner(p.series(written))
        if rest is None:
            return None
        message = rule.replace(".", "-").replace("_", "-")
        return [_rewrite(rule, message, p.a, written, {"n": n}), *rest]
    return None


def _moving_powers(a: Expr, n: Sym) -> Expr:
    """``n^{1/n}`` as ``e^{\\frac{\\ln n}{n}}``, when it tends to a number."""
    if isinstance(a, Root) and not a.index.free_of(n) and not a.radicand.free_of(n):
        a = Pow(a.radicand, Frac(Int(1), a.index))
    if isinstance(a, Pow) and not a.base.free_of(n) and not a.exp.free_of(n):
        exponent = tidy_term(mul(a.exp, Apply("ln", (a.base,))))
        limit = sequence_limit(exponent, n)
        return Pow(Const(ConstKind.E), exponent) if limit is not None and not limit[0] else a
    kids = a.children()
    new = tuple(_moving_powers(c, n) for c in kids)
    return a if new == kids else a.rebuild(new)


def _tangents(a: Expr, n: Sym) -> Expr:
    """``\\tanh n`` and ``\\coth n`` with exponentials, tidied."""
    e = Const(ConstKind.E)

    def written(x: Expr) -> Expr:
        if isinstance(x, Apply) and x.fn in {"tanh", "coth"} and not x.free_of(n):
            power = Pow(e, mul(Int(2), x.args[0]))
            small = Frac(Int(2), add(power, Int(1 if x.fn == "tanh" else -1)))
            return add(Int(1), neg(small) if x.fn == "tanh" else small)
        kids = x.children()
        new = tuple(written(c) for c in kids)
        return x if new == kids else x.rebuild(new)

    found = written(a)
    return a if found == a else tidy_term(normalize(found, COMBINED))


def _nth_power(p: _Problem) -> Steps | None:
    """``\\left(\\frac{2n+3}{3n+2}\\right)^n``: the form asks for the root test."""
    base = p.a.base if isinstance(p.a, Pow) and not p.a.exp.free_of(p.n) else None
    return None if base is None or base.free_of(p.n) else _root(p)


# -- comparison ------------------------------------------------------------------------
def _comparison(p: _Problem) -> Steps | None:
    """With the leading term, a power of ``n`` or of a number."""
    s = p.scale
    if not s.pure or s.q != ZERO:
        return None
    is_power = s.r == ONE
    b: Expr | None
    if is_power:
        exponent = number_expr(s.p)
        b = None if exponent is None else over_power(Int(1), p.n, exponent)
    elif s.p == ZERO:
        ratio = number_expr(s.r)
        b = None if ratio is None else _power_of(ratio, p.n)
    else:
        return None
    if b is None or b == p.a:
        return None
    c = number_expr(s.c)
    scaled = None if c is None else _times(c, b)
    if scaled is not None and scaled != p.a and _is_simple(p.a, p.n):
        found = _compare(p, scaled, near=3)
        if found is not None:
            return found
    found = _limit_comparison(p, b)
    if found is None and scaled is not None and scaled != p.a:
        found = _compare(p, scaled)
    return found


def _times(c: Expr, b: Expr) -> Expr:
    """``\\frac{5}{2n^2}`` for ``c = \\frac{5}{2}`` and ``b = \\frac{1}{n^2}``."""
    if c == Int(1):
        return b
    if isinstance(b, Frac) and b.num == Int(1):
        q = rational_value(c)
        if q is None:
            return Frac(c, b.den)
        top, below = num(Fraction(q.numerator)), num(Fraction(q.denominator))
        return Frac(top, b.den if below == Int(1) else mul(below, b.den))
    return mul(c, b)


def _power_of(r: Expr, n: Sym) -> Expr:
    q = rational_value(r)
    if q is not None and q.numerator == 1 and q.denominator > 1:
        return Frac(Int(1), Pow(num(Fraction(q.denominator)), n))
    if isinstance(r, Frac) and r.num == Int(1):
        return Frac(Int(1), Pow(r.den, n))
    return Pow(r, n)


def _is_simple(a: Expr, n: Sym) -> bool:
    """One of the numerator and the denominator is a sum, the other a
    product: which way the comparison goes can be seen."""
    if not isinstance(a, Frac):
        return False
    top, below = (
        any(isinstance(e, Add) and not e.free_of(n) for _, e in side.walk())
        for side in (a.num, a.den)
    )
    return not (top and below)


def _compare(p: _Problem, b: Expr, near: int | None = None) -> Steps | None:
    """The comparison test with ``b_n``, from the first index where it can be
    shown (at most ``near`` after the start)."""
    smaller = p.own is Verdict.ABSOLUTE
    if verdict(b, p.n) is not p.own:
        return None
    low, high = (p.a, b) if smaller else (b, p.a)
    start = _first_from(add(high, neg(low)), p.n, max(p.first, 1))
    if start is None or (near is not None and start > p.first + near):
        return None
    if not at_most(low, high, p.n, start):
        return None
    inner = p.inner(p.beside(b))
    if inner is None:
        return None
    statement: Expr = Le(low, high)
    if smaller:
        statement = And((Le(Int(0), low), Le(low, high)))
    message = "conv-bound-above" if smaller else "conv-bound-below"
    message += "-late" if start > p.first + LATE else ""
    step = _statement(p, message, statement, start, {"b": b})
    end = "conv-comparison" if smaller else "conv-comparison-larger"
    return [step, *inner, p.conclude("conv.comparison", end, p.own, {"b_n": b})]


def _limit_comparison(p: _Problem, b: Expr) -> Steps | None:
    quotient = tidy_term(Frac(p.a, b))
    found = p.limit_steps(quotient)
    if found is None:
        return None
    inner = p.inner(p.beside(b))
    if inner is None:
        return None
    value, steps = found
    named = {"b_n": b, "L": value}
    step = _rewrite(
        "conv.quotient", "conv-quotient", Frac(p.a, b), quotient, {"a": p.a, "b": b, "n": p.n}
    )
    message = "conv-limit-comparison"
    message += "-converges" if p.own is Verdict.ABSOLUTE else "-diverges"
    return [step, *steps, *inner, p.conclude("conv.limit_comparison", message, p.own, named)]


_LIKE_ITS_ARGUMENT: Final = frozenset(
    {"sin", "tan", "arcsin", "arctan", "sinh", "tanh", "arsinh", "artanh"}
)
"""Functions with ``f(u) / u \\to 1`` for ``u \\to 0``."""


def _small_argument(p: _Problem) -> Steps | None:
    """``\\sin\\frac{n}{2^n}`` is compared with ``\\frac{n}{2^n}``, and so is
    ``\\ln(1 + \\frac{n}{2^n})``: simpler than a quotient of two sines."""
    if not isinstance(p.a, Apply) or p.own is not Verdict.ABSOLUTE:
        return None
    u = p.a.args[0]
    if p.a.fn == "ln":
        u = tidy_term(add(u, Int(-1)))
    elif p.a.fn not in _LIKE_ITS_ARGUMENT:
        return None
    if sequence_limit(u, p.n) != (0, ZERO):
        return None
    scale = _scale(u, p.n)
    if scale.c.sign() < 0 or (scale.pure and scale.r == ONE):
        return None  # a power of n: compared with it below
    return _limit_comparison(p, u)


# -- logarithms and the rest -----------------------------------------------------------
def _with_logarithms(p: _Problem) -> Steps | None:
    s = p.scale
    exponent = s.p.rational if s.p.rational is not None else _between(s.p)
    if s.r != ONE:
        return None
    one = Fraction(1)
    lead = _leading(p, s)
    if exponent == one and s.pure and s.q.sign() > 0:
        by_integral = _integral(p)
        return by_integral if by_integral or lead is None else _limit_comparison(p, lead)
    found: Steps | None = None
    candidates: list[Fraction]
    if p.own is Verdict.ABSOLUTE:
        candidates = [exponent] if s.q.sign() > 0 or s.p.rational is None else []
        candidates += [(1 + exponent) / 2, (1 + 3 * exponent) / 4]
    else:
        candidates = [exponent, one]
    powers = [over_power(Int(1), p.n, num(q)) for q in dict.fromkeys(candidates) if q > 0]
    # \\frac{\\ln(n + 1)}{n^2} is compared with a power of n at once,
    # \\frac{\\ln n}{n^2 + 1} first with \\frac{\\ln n}{n^2}
    if lead is not None:
        if _is_bare(p.a, p.n) or p.own is Verdict.DIVERGENT:
            found = _first_found(_compare(p, b, NEAR) for b in powers)
        found = found or _by_leading(p, s, lead)
    return found or _first_found(_compare(p, b) for b in powers) or _integral(p)


def _between(p: Num) -> Fraction:
    """A simple number between 1 and an irrational exponent ``p``:
    ``\\frac{6}{5}`` for ``\\sqrt2``."""
    middle = (1 + p.value()) / 2
    low, high = sorted((mpmath.mpf(1), p.value()))
    for below in range(1, 60):
        q = Fraction(int(mpmath.nint(middle * below)), below)
        if low < mpmath.mpf(q.numerator) / q.denominator < high:
            return q
    return Fraction(1)


def _first_found(found: Iterable[Steps | None]) -> Steps | None:
    return next((steps for steps in found if steps), None)


def _leading(p: _Problem, s: _Scale) -> Expr | None:
    """``\\frac{\\ln n}{n^2}`` or ``\\frac{1}{n (\\ln n)^q}``: the leading term
    with its logarithm, when that is another term than ``a_n``."""
    q, power = number_expr(s.q), number_expr(s.p)
    if q is None or power is None or not s.pure or s.q == ZERO:
        return None
    log = Apply("ln", (p.n,))
    size = q if s.q.sign() > 0 else number_expr(-s.q)
    if size is None:
        return None
    logs = log if size == Int(1) else Pow(log, size)
    ns = _over(power, p.n)
    if s.q.sign() < 0:
        b: Expr = logs if ns is None else Frac(logs, ns)
    else:
        b = Frac(Int(1), logs if ns is None else mul(ns, logs))
    return None if tidy_term(b) == tidy_term(p.a) else b


def _over(power: Expr, n: Sym) -> Expr | None:
    """``n^p`` below the fraction bar, ``None`` for ``p = 0``."""
    if power == Int(0):
        return None
    b = over_power(Int(1), n, power)
    return b.den if isinstance(b, Frac) else None


def _is_bare(e: Expr, n: Sym) -> bool:
    """A product or quotient of powers of ``n``, logarithms and numbers."""
    if e.free_of(n) or e == n or (isinstance(e, Apply) and e.fn == "ln"):
        return True
    return isinstance(e, (Mul, Frac, Pow, Root, Neg)) and all(_is_bare(c, n) for c in e.children())


def _by_leading(p: _Problem, s: _Scale, lead: Expr) -> Steps | None:
    """``\\frac{\\ln n}{n^2 + 1}`` is at most ``\\frac{\\ln n}{n^2}``, or behaves
    like it."""
    c = number_expr(s.c)
    if c is not None and _is_simple(p.a, p.n):
        scaled = _scaled_quotient(c, lead)
        found = None if scaled == p.a else _compare(p, scaled, near=3)
        if found is not None:
            return found
    return _limit_comparison(p, lead)


def _scaled_quotient(c: Expr, b: Expr) -> Expr:
    """``\\frac{2 \\ln n}{n^2}`` for ``c = 2`` and ``b = \\frac{\\ln n}{n^2}``."""
    if c == Int(1) or not isinstance(b, Frac) or b.num == Int(1):
        return _times(c, b)
    q = rational_value(c)
    if q is None:
        return Frac(mul(c, b.num), b.den)
    top, below = num(Fraction(q.numerator)), num(Fraction(q.denominator))
    above = b.num if top == Int(1) else mul(top, b.num)
    return Frac(above, b.den if below == Int(1) else mul(below, b.den))


def _small(p: _Problem) -> Steps | None:
    """A term that is smaller than every power, or larger than
    ``\\frac{1}{n}``, but not in one of the forms before."""
    if p.own is Verdict.ABSOLUTE:
        return _compare(p, Frac(Int(1), Pow(p.n, Int(2))))
    if p.own is Verdict.DIVERGENT:
        return _compare(p, Frac(Int(1), p.n))
    return None


def _integral(p: _Problem) -> Steps | None:
    """The integral test, from the index where the term falls."""
    if has_combinatorial(p.a) or oscillates(p.a, p.n):
        return None
    start = _first_fall(p.a, p.n, p.first)
    if start is None or start > p.first + NEAR or not falls_from(p.a, p.n, start):
        return None
    f = substitute(p.a, {p.n: _X})
    goal = Integral(f, _X, num(Fraction(start)), INF)
    d = p.solver.integrate(goal)
    if d is None or d.result == goal:
        return None
    try:
        value = constant_value(d.result)
    except _UNDECIDED:
        return None
    if value is None or (value[0] != 0) != (p.own is Verdict.DIVERGENT):
        return None
    step = _rewrite("conv.integral", "conv-integral", goal, d.result, {"f": f})
    message = "conv-integral-diverges" if value[0] else "conv-integral-converges"
    end = p.conclude("conv.integral_test", message, p.own, {"I": d.result}, params={"f": f})
    return [_falls(p, p.a, start), replace(step, children=d.steps), end]


def _by_growth(p: _Problem) -> Steps | None:
    """``\\binom{-1/2}{n}``: factorials and products like a power of ``n``,
    when no other test has found anything."""
    combined = any(
        isinstance(e, Product) or (isinstance(e, Apply) and e.fn in COMBINATORIAL)
        for _, e in p.a.walk()
    )
    fast = any(
        isinstance(e, Pow) and not e.base.free_of(p.n) and not e.exp.free_of(p.n)
        for _, e in p.a.walk()
    )
    wanted = p.solver.plain or (p.solver.brief and fast)
    k = power_of_growth(p.a, p.n) if combined and wanted else None
    if k is None:
        return None
    named = {"power": num(k)}
    kind = {Verdict.ABSOLUTE: "converges", Verdict.CONDITIONAL: "conditional"}.get(p.own)
    message = kind or ("term" if k >= 0 else "diverges")
    params: dict[str, Param] = {"size": over_power(Int(1), p.n, num(-k))}
    return [p.conclude("conv.growth", f"conv-growth-{message}", p.own, named, params=params)]


_ORDER: Final[tuple[Callable[[_Problem], Steps | None], ...]] = (
    _zero,
    _geometric,
    _p_series,
    _split,
    _telescoping,
    _term_test,
    _tail,
    _half_turns,
    _waves_of_one_sign,
    _sign_below,
    _signs,
    _waves,
    _dirichlet,
    _size_of_wave,
    _signed_wave,
    _squares,
    _split_signs,
    _logarithm_of_signs,
    _nth_power,
    _term_growth,
    _conjugate,
    _small_argument,
    _comparison,
    _mixed_exponentials,
    _ratio,
    _root,
    _near_one,
    _with_logarithms,
    _binomials,
    _small,
    _integral,
    _by_growth,
)

__all__ = ["Integrate", "Limits", "solve_convergence", "steps_to_limit"]
