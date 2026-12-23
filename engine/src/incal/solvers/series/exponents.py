r"""For which exponents does a series converge? ``\sum \frac{1}{n^p}``,
``\sum \frac{\ln n}{n^p}`` (ADR-0019 §8, P5.4)

:func:`solve_exponents` writes the solution as in Stewart, *Calculus*, 11.3
to 11.5. The size of the term is, up to a factor with a positive limit,

.. math:: \frac{1}{n^{k} (\ln n)^{m} (\ln\ln n)^{l}}

with exponents that are linear in the letter ``p``
(:func:`incal.verify.exponents.read_size`), and then:

1. a term that is not of this form is compared with it (limit comparison);
2. the first exponent that is not 1 decides: the series converges where it is
   greater than 1. For ``k`` this is the ``p``-series, for the next ones the
   integral test, with ``u = \ln x``;
3. where the deciding exponent is 1 the next one matters, so the series for
   this number ``p`` is looked at on its own.

With signs ``(-1)^n`` the exponents are compared with 0 instead of 1: the
series converges exactly where its terms tend to 0.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, replace
from typing import Final

from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.build import INF, add, mul
from incal.ir.nodes import (
    Apply,
    Claim,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Le,
    Limit,
    Lt,
    Mul,
    Neg,
    Pow,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.inequality import solve_inequality
from incal.solvers.integral.common import rewrite_step
from incal.solvers.series.convergence import Integrate, solve_convergence
from incal.solvers.series.terms import tidy_term, with_signs
from incal.verify.constants import (
    ONE,
    ZERO,
    Num,
    UndecidedError,
    UnsupportedError,
    inverse,
    number_expr,
)
from incal.verify.exponents import Size, read_size
from incal.verify.growth import LOGARITHMS

_UNDECIDED: Final = (UndecidedError, UnsupportedError)
_FIRST: Final = (1, 2, 3, 16)
"""From here on ``n``, ``\\ln n``, ``\\ln\\ln n`` and ``\\ln\\ln\\ln n`` are
positive."""
_ONE: Final = Int(1)
_ZERO: Final = Int(0)


@dataclass(frozen=True)
class _Exponent:
    """``k = u + vp`` in ``\\frac{1}{n^k}``."""

    u: Num
    v: Num
    shown: Expr


@dataclass(frozen=True)
class _Form:
    """The size of the term, up to a factor with a positive limit."""

    levels: tuple[_Exponent, ...]
    """The exponents of ``n``, ``\\ln n`` and ``\\ln\\ln n``."""
    like: Expr
    """``\\frac{1}{n^k (\\ln n)^m}``."""


def solve_exponents(goal: Sum, p: Sym, ctx: Context, integrate: Integrate) -> Derivation | None:
    """The steps to the numbers ``p`` for which ``goal`` converges, or
    ``None``."""
    solver = _Solver(goal, p, ctx, integrate)
    try:
        answer = solver.solve()
    except _UNDECIDED:
        return None
    if answer is None:
        return None
    steps = tuple(solver.steps)
    return Derivation(goal, answer, steps, sum(s.cost for s in steps))


class _Solver:
    def __init__(self, goal: Sum, p: Sym, ctx: Context, integrate: Integrate) -> None:
        self.goal = goal
        self.p = p
        self.n = goal.var
        self.ctx = ctx
        self.integrate = integrate
        self.steps: list[Step] = []
        self.compared = False
        """Whether the term was compared with a simpler one."""

    def go(
        self,
        rule: str,
        before: Expr,
        after: Expr,
        params: Mapping[str, Param] | None = None,
        *,
        message: str | None = None,
        children: tuple[Step, ...] = (),
    ) -> None:
        known: dict[str, Param] = {"n": self.n, "p": self.p, **(params or {})}
        name = message or rule.replace(".", "-").replace("_", "-")
        step = rewrite_step(rule, name, before, after, known, level=Level.MAJOR)
        self.steps.append(replace(step, children=children))

    # -- the solution ---------------------------------------------------------------------------
    def solve(self) -> Expr | None:
        written = with_signs(self.goal.expr, self.n)
        if written != self.goal.expr:
            self.go("conv.signs", self.goal.expr, written)
            self.goal = replace(self.goal, expr=written)
        found = read_size(self.goal.expr, self.n, self.p)
        self.alternating = found.alternating
        form = self._form(found)
        if form is None:
            return self._fast(found)
        size = _without_signs(self.goal.expr)
        self.compared = not self._is_multiple(size, form.like)
        if form.like == _ONE:
            return self._no_zero(size, found.limit)
        if self.compared:
            limit = Limit(Frac(size, form.like), self.n, INF)
            params: dict[str, Param] = {"like": form.like, "C": found.limit}
            message = "exp-compare-size" if self.alternating else "exp-compare"
            self.go("exp.compare", limit, found.limit, params, message=message)
        self.form = form
        return self._decide()

    def _form(self, found: Size) -> _Form | None:
        """``None`` when a function other than ``n`` and its logarithms is
        in the size."""
        if any(m not in LOGARITHMS for m, _, _ in found.ordered()):
            return None
        levels = []
        for level in LOGARITHMS:
            u, v = found.log.get(level, (ZERO, ZERO))
            levels.append(_Exponent(-u, -v, self._linear(-u, -v)))
        bases: list[Expr] = [self.n]
        for _ in levels[1:]:
            bases.append(Apply("ln", (bases[-1],)))
        factors: list[tuple[Expr, bool]] = []
        for b, e in zip(bases, levels, strict=True):
            if (e.u, e.v) == (ZERO, ZERO):
                continue
            turned = e.v.sign() < 0 or (e.v == ZERO and e.u.sign() < 0)
            shown = self._linear(-e.u, -e.v) if turned else e.shown
            factors.append((b if shown == _ONE else Pow(b, shown), turned))
        self.bases = bases
        return _Form(tuple(levels), _product(factors))

    def _linear(self, u: Num, v: Num) -> Expr:
        first, second = number_expr(v), number_expr(u)
        if first is None or second is None:
            raise UndecidedError("a number in an exponent")
        return tidy_term(add(mul(first, self.p), second))

    def _is_multiple(self, size: Expr, like: Expr) -> bool:
        return tidy_term(Frac(size, like)).free_of(self.n)

    def _fast(self, found: Size) -> Expr | None:
        """``\\frac{n^p}{2^n}``: a function that is larger than every power of
        ``n`` decides, whatever ``p`` is."""
        _, u, v = found.ordered()[0]
        if v != ZERO:
            return None
        size = _without_signs(self.goal.expr)
        factors = [(e, up) for e, up in _factors(size) if e.free_of(self.p)]
        falls = u.sign() < 0
        answer = Claim("converges_everywhere", (self.p,)) if falls else Claim("diverges", ())
        params: dict[str, Param] = {"rest": _product(factors)}
        verb = "converges" if falls else "diverges"
        self.go("exp.fast", self.goal, answer, params, message=f"exp-fast-{verb}")
        return answer

    def _no_zero(self, size: Expr, limit: Expr) -> Expr:
        """``\\left(\\frac{n}{n+1}\\right)^p``: the terms tend to a number that
        is not 0."""
        params: dict[str, Param] = {"C": limit}
        if self.compared:
            self.go("exp.limit", Limit(size, self.n, INF), limit, params)
        answer = Claim("diverges", ())
        self.go("exp.no_zero", self.goal, answer, params)
        return answer

    # -- the exponent that decides ----------------------------------------------------------------
    def _decide(self) -> Expr | None:
        """The first exponent that is not 1 (or not 0, with signs)."""
        least = _ZERO if self.alternating else _ONE
        for i, e in enumerate(self.form.levels):
            if e.v == ZERO and e.shown == least:
                continue
            if e.v == ZERO:
                return self._fixed(i, e, least)
            return self._linear_exponent(i, e, least)
        return None

    def _fixed(self, i: int, e: _Exponent, least: Expr) -> Expr | None:
        """The same exponent for every ``p``."""
        larger = self._gap(e).sign() > 0
        kind = "converges" if larger else "diverges"
        answer = Claim("converges_everywhere", (self.p,)) if larger else Claim("diverges", ())
        signs = "-signs" if self.alternating else ""
        params: dict[str, Param] = {"base": self.bases[i], "k": e.shown, "least": least}
        self.go("exp.fixed", self.goal, answer, params, message=f"exp-fixed{signs}-{kind}")
        return answer

    def _linear_exponent(self, i: int, e: _Exponent, least: Expr) -> Expr | None:
        """``k > 1`` solved for ``p``, with the end looked at when a smaller
        function matters there."""
        need = Gt(e.shown, least)
        end = tidy_term(self._zero(e))
        rest = [f for f in self.form.levels[i + 1 :] if (f.u, f.v) != (ZERO, ZERO)]
        params: dict[str, Param] = {
            "base": self.bases[i],
            "k": e.shown,
            "need": need,
            "like": self.form.like,
        }
        closed = False
        if rest:
            here = self._end(end)
            if here is None:
                return None
            closed = here
        above = e.v.sign() > 0
        solved: Expr = (
            (Ge if closed else Gt)(self.p, end) if above else (Le if closed else Lt)(self.p, end)
        )
        plain: Expr = Gt(self.p, end) if above else Lt(self.p, end)
        kids: tuple[Step, ...] = ()
        if need != plain:
            d = solve_inequality(need, self.p, replace(self.ctx, variable=self.p))
            kids = () if d is None else tuple(s for s in d.steps if s.rule_id != "ineq.interval")
        answer = Claim("converges_for", (solved,))
        params["where"] = solved
        kind = "power" if rest else ("p-series" if i == 0 else "integral")
        if self.alternating:
            kind = f"signs-{'rest' if rest else 'power'}"
        if kind == "power" and i > 0:
            kind = "power-logarithm"
        if kind == "integral":
            real = Sym("t" if self.p.name == "x" else "x")
            params |= {"x": real, "u": substitute(self.bases[i], {self.n: real})}
        if kind == "p-series":
            params["series"] = self._simpler_series(Frac(_ONE, Pow(self.n, e.shown)))
        direct = "-direct" if need == plain and not rest else ""
        rule = f"exp.{kind.replace('-', '_')}"
        after = "-compared" if kind == "p-series" and self.compared else ""
        message = f"exp-{kind}{after}{direct}"
        self.go(rule, self.goal, answer, params, message=message, children=kids)
        return answer

    def _gap(self, e: _Exponent) -> Num:
        """How much the part without ``p`` is above 1 (or 0)."""
        return e.u if self.alternating else e.u - ONE

    def _zero(self, e: _Exponent) -> Expr:
        """The number ``p`` for which the exponent is 1 (or 0)."""
        found = number_expr(-(self._gap(e) * inverse(e.v)))
        if found is None:
            raise UndecidedError("the end of the interval")
        return found

    def _end(self, end: Expr) -> bool | None:
        """Whether the series converges for ``p = end``, with its steps. After
        a comparison the simpler series is looked at: both converge for the
        same ``p``. (Not with signs: there only the sizes were compared.)"""
        simpler = self.compared and not self.alternating
        looked = self._simpler_series(self.form.like) if simpler else self.goal
        here = replace(looked, expr=substitute(looked.expr, {self.p: end}))
        plain = replace(here, expr=tidy_term(here.expr))
        d = solve_convergence(plain, self.ctx, self.integrate, {}, brief=True)
        if d is None or not isinstance(d.result, Claim):
            return None
        kids = d.steps
        if plain != here:
            known: dict[str, Param] = {"n": self.n}
            tidied = rewrite_step(
                "conv.tidy", "conv-tidy", here.expr, plain.expr, known, level=Level.MINOR
            )
            kids = (tidied, *kids)
        good = d.result.kind != "diverges"
        params: dict[str, Param] = {"end": Eq(self.p, end), "series": plain}
        verb = "converges" if good else "diverges"
        later = "-later" if here.lower != self.goal.lower else ""
        params["first"] = here.lower
        message = f"exp-end{later}-{verb}"
        self.go("exp.end", here, d.result, params, message=message, children=kids)
        return good

    def _simpler_series(self, term: Expr) -> Sum:
        """The series of a product of powers of ``n``, ``\\ln n``, ..., from
        the first index on where each of them is positive."""
        used = [k for k, b in zip(_FIRST, self.bases, strict=False) if _has(term, b)]
        first = max(used, default=1)
        start = rational_value(self.goal.lower)
        lower = self.goal.lower if start is not None and start >= first else Int(first)
        return replace(self.goal, expr=term, lower=lower)


def _has(e: Expr, part: Expr) -> bool:
    return any(part == inside for _, inside in e.walk())


def _without_signs(e: Expr) -> Expr:
    """``|a_n|``; the powers with ``p`` have positive bases."""
    if isinstance(e, Neg):
        return _without_signs(e.arg)
    if isinstance(e, Pow) and rational_value(e.base) == -1:
        return _ONE
    if isinstance(e, Mul):
        kept = [f for f in map(_without_signs, e.factors) if f != _ONE]
        return mul(*kept) if kept else _ONE
    if isinstance(e, Frac):
        return Frac(_without_signs(e.num), _without_signs(e.den))
    return e


def _factors(e: Expr, up: bool = True) -> list[tuple[Expr, bool]]:
    """The factors, with ``False`` for those below the fraction bar."""
    if isinstance(e, Mul):
        return [f for x in e.factors for f in _factors(x, up)]
    if isinstance(e, Frac):
        return [*_factors(e.num, up), *_factors(e.den, not up)]
    return [(e, up)]


def _product(factors: list[tuple[Expr, bool]]) -> Expr:
    above = [e for e, up in factors if up and e != _ONE]
    below = [e for e, up in factors if not up and e != _ONE]
    top = mul(*above) if above else _ONE
    return Frac(top, mul(*below)) if below else top


__all__ = ["solve_exponents"]
