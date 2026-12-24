r"""Where a series with a letter converges (ADR-0019 §6, P5.4):
``\sum_{n=1}^{\infty} \frac{(x-2)^n}{n 3^n}`` for ``-1 \le x < 5``.

:func:`read_powers` reads the term as ``a_n(x) = h(x) \cdot c_n \cdot
g(x)^n`` with numbers ``c_n``. By Abel's lemma ``\sum c_n w^n`` converges
absolutely for ``|w| < \rho`` and diverges for ``|w| > \rho``, so the numbers
``w`` for which it converges are known (:func:`reach`) from

* ``\rho``, which comes from the growth of ``c_n``
  (:mod:`incal.verify.growth`): ``\frac{1}{\rho}`` is the largest limit of
  ``\sqrt[n]{|c_n|}``;
* the two series of numbers at ``w = \pm\rho``, decided by
  :func:`incal.verify.convergence.verdict`.

:func:`check_region` compares a claim about ``x`` with ``-\rho \le g(x) <
\rho``, by the exact certificate for inequalities
(:mod:`incal.verify.relations`), and looks at single numbers ``x`` as well:
at every end of the claimed set, between and beyond them, the verdict for the
series of numbers has to agree. This second check does not use the form of the
term.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import pairwise
from typing import Final

import mpmath

from incal.algebra import poly
from incal.algebra.simplify import CANCEL
from incal.algebra.terms import Options, expand, normalize, read_sum, write_sum
from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
    REALS,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Interval,
    Le,
    Limit,
    Lt,
    Mul,
    Ne,
    Neg,
    Or,
    Pow,
    Root,
    Sum,
    Sym,
    Tuple,
    Union,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.verify.check import conditions_hold, derivation_conditions, equivalent, verify_step
from incal.verify.constants import (
    ZERO,
    Num,
    UndecidedError,
    UnsupportedError,
    exponential,
    number_expr,
    of,
    power,
)
from incal.verify.convergence import Verdict, constant_value, sequence_limit, verdict
from incal.verify.evaluate import mp_value
from incal.verify.growth import (
    Mono,
    N,
    OscillationError,
    Series,
    answered,
    classes,
    compare,
    period,
)
from incal.verify.polynomial import read_polynomial
from incal.verify.relations import domain_conditions, same_solutions
from incal.verify.series_tests import check_claim, verified_step
from incal.verify.signs import number_sign
from incal.verify.sum_terms import undefined_term
from incal.verify.waves import bounds

_UNDECIDED: Final = (UndecidedError, UnsupportedError)
_EXPANDED: Final = Options(expand=True, combine=True)
_INF: Final = Const(ConstKind.INF)
_NEG_INF: Final = Const(ConstKind.NEG_INF)
_HIGHER: Final = (0, 2, 4)
"""Powers of ``n`` put in front of ``c_n``: they do not change ``\\rho``."""
_DPS: Final = 30
_BEYOND: Final = (Fraction(1, 7), Fraction(3, 2), Fraction(11))
"""How far from the last end other numbers are looked at."""
_ANYWHERE: Final = tuple(Fraction(p, 7) for p in (-90, -11, -4, -1, 0, 1, 4, 11, 90))
PLACES: Final = 5
"""Values of the other letters of a term at which a claim is looked at."""


# -- the form of the term ---------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Powers:
    """``a_n = front \\cdot c \\cdot (ratio \\cdot base)^n``: ``front`` and
    ``base`` have the letters, ``c`` has ``n``, and ``ratio`` is a number."""

    front: Expr
    c: Expr
    ratio: Expr
    base: Expr

    @property
    def main(self) -> Expr:
        """``w = ratio \\cdot base``."""
        return normalize(mul(self.ratio, self.base), CANCEL)


def read_powers(a: Expr, n: Sym) -> Powers | None:
    """``a`` in this form; ``None`` when it does not have it or has no letter
    besides ``n`` in the base."""
    front: list[Expr] = []
    numbers: list[Expr] = []
    ratio: list[Expr] = []
    base: list[Expr] = []
    for b, k in powers_of(a, n):
        plain = not any(s != n for e in (b, k) for s in free_letters(e))
        line = line_in(k, n) if b.free_of(n) else None
        if line is None:
            if not plain:
                return None
            numbers.append(_power(b, k))
            continue
        slope, rest = line
        if rational_value(slope) != 0:
            (ratio if plain else base).append(_power(b, slope))
        (numbers if plain else front).append(_power(b, rest))
    if not base:
        return None
    parts = (normalize(mul(*p), CANCEL) if p else Int(1) for p in (front, numbers, ratio, base))
    return Powers(*parts)


def powers_of(e: Expr, n: Sym) -> list[tuple[Expr, Expr]]:
    """``e`` as a product of powers. ``(uv)^k = u^k v^k`` is used for whole
    exponents only, so it holds for negative numbers too."""
    if isinstance(e, Neg):
        return [(Int(-1), Int(1)), *powers_of(e.arg, n)]
    if isinstance(e, Mul):
        return [f for x in e.factors for f in powers_of(x, n)]
    if isinstance(e, Frac):
        below = [(b, neg(k)) for b, k in powers_of(e.den, n)]
        return [*powers_of(e.num, n), *below]
    if isinstance(e, Pow) and _is_whole(e.exp, n):
        return [(b, mul(k, e.exp)) for b, k in powers_of(e.base, n)]
    if isinstance(e, Pow):
        return [(e.base, e.exp)]
    return [(e, Int(1))]


def _is_whole(k: Expr, n: Sym) -> bool:
    p = read_polynomial(k, n)
    return p is not None and all(c.denominator == 1 for c in p)


def _power(b: Expr, k: Expr) -> Expr:
    k = normalize(k, CANCEL)
    v = rational_value(k)
    if v == 1:
        return b
    if v == 0:
        return Int(1)
    if v is not None and v < 0:
        return Frac(Int(1), b if v == -1 else Pow(b, num(-v)))
    return Pow(b, k)


def line_in(k: Expr, n: Sym) -> tuple[Expr, Expr] | None:
    """``(s, t)`` with ``k = sn + t``, both without ``n``."""
    slope: list[Expr] = []
    rest: list[Expr] = []
    for t in read_sum(expand(k), _EXPANDED):
        moving = [f for f in t.factors if f[0] == n]
        whole = write_sum([replace(t, factors=tuple(f for f in t.factors if f[0] != n))])
        if not whole.free_of(n) or (moving and moving[0][1] != 1):
            return None
        (slope if moving else rest).append(whole)
    return add(*slope) if slope else Int(0), add(*rest) if rest else Int(0)


# -- the numbers w for which \\sum c_n w^n converges -------------------------------------------
@dataclass(frozen=True, slots=True)
class Reach:
    """All ``|w| < \\rho``, and ``-\\rho`` and ``\\rho`` when their verdicts are
    not "diverges". ``rho`` is ``None`` for every number ``w``, and 0 for
    ``w = 0`` alone (both without verdicts)."""

    rho: Expr | None
    low: Verdict | None = None
    high: Verdict | None = None

    def statement(self, w: Expr) -> Expr | None:
        """The condition on ``w``; ``None``: always."""
        if self.rho is None:
            return None
        if rational_value(self.rho) == 0:
            return Eq(w, Int(0))
        below = Lt if self.low is Verdict.DIVERGENT else Le
        above = Lt if self.high is Verdict.DIVERGENT else Le
        return And((below(neg(self.rho), w), above(w, self.rho)))


_Rate = tuple[int, Num]
"""``(0, r)`` when ``|c_n|`` grows like ``e^{rn}``, ``(±1, 0)`` when it grows or
falls faster than every such power."""


def reach(c: Expr, n: Sym) -> Reach:
    """Raises :class:`UndecidedError` or :class:`UnsupportedError` when
    the growth of ``c_n`` or a series at an end is not decided."""
    found = _rate(c, n)
    if found is None or found[0][0] < 0:
        return Reach(None)
    (level, r), exact = found
    if level:
        if not exact:
            raise UndecidedError("the size of the coefficients")
        return Reach(Int(0))
    rho = number_expr(exponential(-r))
    if rho is None:
        raise UndecidedError("the radius has no closed form")
    ends = [verdict(_at_end(c, n, rho, sign), n) for sign in (-1, 1)]
    if not exact and not _is_least(c, n, rho):
        raise UndecidedError("the radius is only known from below")
    return Reach(rho, ends[0], ends[1])


def _at_end(c: Expr, n: Sym, rho: Expr, sign: int) -> Expr:
    end = rho if sign > 0 else neg(rho)
    return c if rational_value(end) == 1 else mul(c, Pow(end, n))


def _is_least(c: Expr, n: Sym, rho: Expr) -> bool:
    """``\\sum c_n w^n`` does not converge absolutely beyond ``\\rho``: there
    ``\\sum n^k c_n \\rho^n`` would converge absolutely for every ``k``."""
    for k in _HIGHER:
        term = _at_end(mul(c, Pow(n, Int(k))) if k else c, n, rho, 1)
        try:
            if verdict(term, n) is not Verdict.ABSOLUTE:
                return True
        except _UNDECIDED:
            continue
    return False


def _rate(c: Expr, n: Sym) -> tuple[_Rate, bool] | None:
    """The largest rate over the classes ``n = Pm + j``, and whether it is
    exact (otherwise ``c_n`` grows at most like that); ``None`` when every
    ``c_n`` is 0 from some ``n`` on."""
    size = period(c, n)
    best: _Rate | None = None
    exact = True
    for part in classes(c, n):
        try:
            series = [answered(n, lambda x, p=part: _with_leading(x.of(p)))]  # type: ignore[misc]
        except OscillationError:
            series = list(answered(n, lambda x, p=part: bounds(x, p)))  # type: ignore[misc]
            exact = False
        for s in series:
            if s.is_zero:
                continue
            here = _rate_of(s.leading[1] if s.terms else s.rest, size)
            if best is None or _is_larger(here, best):
                best = here
    return None if best is None else (best, exact)


def _with_leading(s: Series) -> Series:
    """Asks for more terms when the leading one is not known."""
    if not s.is_zero:
        _ = s.leading
    return s


def _rate_of(m: Mono | None, size: int) -> _Rate:
    """On a class with the step ``P``, ``e^{km} = e^{(k/P) n}``."""
    if m is None or not m.log:
        return 0, ZERO
    top, k = m.log[0]
    way = compare(top, N)
    if way > 0:
        return k.sign(), ZERO
    return 0, (k.scaled(Fraction(1, size)) if way == 0 else ZERO)


def _is_larger(a: _Rate, b: _Rate) -> bool:
    return a[0] > b[0] or (a[0] == b[0] == 0 and (a[1] - b[1]).sign() > 0)


# -- the numbers x -----------------------------------------------------------------------------
def main_letter(e: Expr) -> Sym | None:
    """The variable of a series: the only letter of ``e``, or the only one
    of ``x``, ``y``, ``z``, ``w``, ``t`` in it."""
    letters = [s for s in free_letters(e) if s.domain is not Domain.INTEGER]
    letters.sort(key=lambda s: s.name)
    usual = [s for s in letters if s.name in _USUAL]
    found = letters if len(letters) == 1 else usual
    return found[0] if len(found) == 1 else None


_USUAL: Final = ("x", "y", "z", "w", "t")


def linear_in(u: Expr, x: Sym) -> Expr | None:
    """``\\alpha`` for ``u = \\alpha x + \\beta``."""
    slope = normalize(add(substitute(u, {x: add(x, Int(1))}), neg(u)), _EXPANDED)
    if not slope.free_of(x) or rational_value(slope) == 0:
        return None
    at_zero = substitute(u, {x: Int(0)})
    rest = normalize(add(u, neg(mul(slope, x)), neg(at_zero)), _EXPANDED)
    return slope if rational_value(rest) == 0 else None


def as_power(w: Expr) -> tuple[Expr, int]:
    """``(u, k)`` with ``w = u^k``."""
    k = rational_value(w.exp) if isinstance(w, Pow) else None
    if k is not None and k.denominator == 1 and k > 1:
        assert isinstance(w, Pow)
        return w.base, int(k)
    return w, 1


def region(series: Sum, x: Sym) -> Expr:
    """The numbers ``x`` for which the series converges, as a statement; ``x
    \\in \\mathbb{R}`` for all of them. Raises :class:`UndecidedError` or
    :class:`UnsupportedError`."""
    p = read_powers(series.expr, series.var)
    if p is None:
        raise UnsupportedError("not a power series")
    found = reach(p.c, series.var).statement(p.main)
    kept: list[Expr] = [] if found is None else [found]
    limits = domain_conditions(mul(p.front, p.base), x)
    if limits is None:
        raise UnsupportedError("the domain of the terms")
    singles: list[Expr] = []
    for c in limits:
        if not isinstance(c, Ne):
            kept.append(c)
            continue
        zeros = zeros_of(c.lhs, x)
        if zeros is None:
            kept.append(c)
        else:
            singles += zeros
    zeros = zeros_of(p.front, x)
    if zeros is None:
        raise UnsupportedError("the zeros of the factor in front")
    out: Expr = In(x, REALS) if not kept else kept[0] if len(kept) == 1 else And(tuple(kept))
    for v in dict.fromkeys((*singles, *zeros)):
        here = converges_at(series, x, v)
        if here is None:
            raise UndecidedError("a series of numbers")
        if is_true(out, x, v) is here:
            continue
        out = Or((out, Eq(x, v))) if here else And((out, Ne(x, v)))
    return out


def conditions_on_letters(series: Sum, x: Sym) -> tuple[Expr, ...]:
    """Where the terms have a value, for the letters other than ``x``: ``a >
    0`` for ``\\frac{(x \\ln a)^n}{n!}``."""
    p = read_powers(series.expr, series.var)
    if p is None:
        return ()
    e = mul(p.front, p.base)
    found: dict[Expr, None] = {}
    for s in sorted(free_letters(e) - {x}, key=lambda s: s.name):
        for c in domain_conditions(e, s) or ():
            if c.free_of(x):
                found |= dict.fromkeys(_plain_conditions(c))
    return tuple(found)


def _plain_conditions(c: Expr) -> list[Expr]:
    """``a \\ne 0`` and ``b \\ne 0`` for ``a^2 b \\ne 0``."""
    if not (isinstance(c, Ne) and rational_value(c.rhs) == 0):
        return [c]
    if isinstance(c.lhs, Mul):
        return [
            p for f in c.lhs.factors if f.free_symbols() for p in _plain_conditions(Ne(f, Int(0)))
        ]
    if isinstance(c.lhs, Pow) and rational_value(c.lhs.exp) is not None:
        return _plain_conditions(Ne(c.lhs.base, Int(0)))
    return [c]


def zeros_of(e: Expr, x: Sym) -> list[Expr] | None:
    """The numbers ``x`` with ``e = 0``; ``None`` when they are not found."""
    if e.free_of(x):
        return []
    if isinstance(e, Neg):
        return zeros_of(e.arg, x)
    if isinstance(e, Frac):
        return zeros_of(e.num, x)
    if isinstance(e, Mul):
        parts = [zeros_of(f, x) for f in e.factors]
        return None if None in parts else [v for p in parts if p is not None for v in p]
    if isinstance(e, Pow):
        return [] if e.base.free_of(x) else zeros_of(e.base, x)
    if isinstance(e, Root):
        return zeros_of(e.radicand, x)
    slope = linear_in(e, x)
    if slope is not None:
        return [normalize(neg(Frac(substitute(e, {x: Int(0)}), slope)), CANCEL)]
    q = read_polynomial(e, x)
    return None if q is None else real_roots(q)


def real_roots(q: poly.Poly) -> list[Expr] | None:
    """The real zeros, when they are rational numbers and at most two square
    roots: 1 and -1 for ``x^2 - 1``, ``1 \\pm \\sqrt{2}`` for ``x^2 - 2x - 1``."""
    q = poly.squarefree(q)
    count = poly.count_real_roots(q)
    if not count:
        return []
    found = poly.rational_roots(q)
    if found is None:
        return None
    out = [num(r) for r in found]
    for r in found:
        q, _ = poly.divide(q, (-r, Fraction(1)))
    if len(out) + 2 == count and poly.degree(q) == 2:
        c, b, a = q
        root = power(of((b * b - 4 * a * c) / (4 * a * a)), Fraction(1, 2))
        for s in (root, -root):
            end = number_expr(of(-b / (2 * a)) + s)
            assert end is not None
            out.append(end)
    return out if len(out) == count else None


def has_zero(e: Expr, x: Sym) -> bool:
    """``e = 0`` for some number ``x``, as far as that can be told."""
    zeros = zeros_of(e, x)
    return zeros is None or bool(zeros)


def converges_at(series: Sum, x: Sym, v: Expr) -> bool | None:
    """Whether every term has a value at ``x = v`` and the series of numbers
    converges; ``None``: undecided."""
    here = replace(series, expr=_without_zeros(substitute(series.expr, {x: v})))
    try:
        if undefined_term(here) is not None:
            return False
        if free_letters(here.expr) - {here.var} and _is_nothing(here):
            return True
        term = _without_letters(here.expr, here.var)
        return verdict(term, here.var) is not Verdict.DIVERGENT
    except _UNDECIDED:
        return None


def _is_nothing(series: Sum) -> bool:
    """Every term has a factor ``0^k`` with ``k \\ge 1``: ``s^n \\cdot
    0^{n+1}``."""
    first = rational_value(series.lower)
    if first is None:
        return False
    for base, k in powers_of(series.expr, series.var):
        line = read_polynomial(k, series.var) if rational_value(base) == 0 else None
        if line is None or len(line) > 2:
            continue
        a, b = (*line, Fraction(0), Fraction(0))[:2]
        if b >= 0 and a + b * first >= 1:
            return True
    return False


def _without_zeros(e: Expr) -> Expr:
    """``0^{2n+1}`` for ``(a \\cdot 0)^{2n+1}``."""
    kids = e.children()
    new = tuple(_without_zeros(c) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if isinstance(out, Mul) and any(rational_value(f) == 0 for f in out.factors):
        return Int(0) if all(isinstance(f, (Int, Sym)) for f in out.factors) else out
    return out


def _without_letters(a: Expr, n: Sym) -> Expr:
    """``c_n`` for ``a\\,c_n``: another letter as a constant factor does not
    change whether the series converges (when it is not 0)."""
    if not free_letters(a) - {n}:
        return a
    kept = [_power(b, k) for b, k in powers_of(a, n) if not (b.free_of(n) and k.free_of(n))]
    return mul(*kept) if kept else Int(1)


# -- claims --------------------------------------------------------------------------------------
KINDS: Final = ("converges_for", "converges_everywhere", "converges_only")


def claims_of(answer: Expr) -> dict[str, Claim]:
    """The parts of an answer about a series with a letter, by kind."""
    items = answer.items if isinstance(answer, Tuple) else (answer,)
    return {c.kind: c for c in items if isinstance(c, Claim)}


def _claimed(claim: Claim, x: Sym) -> Expr:
    if claim.kind == "converges_everywhere":
        return In(x, REALS)
    return claim.items[0] if len(claim.items) == 1 else Or(claim.items)


def check_region(
    series: Sum, answer: Expr, x: Sym, conditions: tuple[Expr, ...] = ()
) -> Verification:
    """A claim about where ``series`` converges, and its radius of
    convergence. The ``conditions`` are about the other letters."""
    parts = claims_of(answer)
    named = [c for k, c in parts.items() if k in KINDS]
    if len(named) != 1 or set(parts) - {named[0].kind, "radius"}:
        return Verification(VStatus.UNKNOWN, "not a claim about a power series")
    claimed = _claimed(named[0], x)
    others = tuple(s for s in _letters(series, claimed) if s != x)
    points = at_points(series, claimed, x, others, conditions)
    if points.status is VStatus.FAILED:
        return points
    try:
        own = region(series, x)
        exact = same_solutions(own, claimed, x, _compared, conditions)
        radius = _check_radius(series, parts.get("radius"), x, conditions)
    except _UNDECIDED as unknown:
        exact = Verification(VStatus.UNKNOWN, str(unknown))
        radius = _check_radius_plain(parts.get("radius"))
    for v in (exact, radius):
        if v.status is VStatus.FAILED:
            return v
    if radius.status is VStatus.UNKNOWN:
        return radius
    if VStatus.UNKNOWN in (exact.status, points.status):
        return points if exact.status is VStatus.UNKNOWN else exact
    worst = min((exact.status, radius.status), key=_RANK.index)
    return Verification(worst, f"the growth of the coefficients; {points.method}")


_RANK: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)


def _compared(a: Expr, b: Expr, at: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, None, at)


def _letters(series: Sum, claimed: Expr) -> tuple[Sym, ...]:
    found = {s for e in (series.expr, claimed) for s in free_letters(e)} - {series.var}
    return tuple(sorted(found, key=lambda s: s.name))


def _check_radius(
    series: Sum, claim: Claim | None, x: Sym, conditions: tuple[Expr, ...]
) -> Verification:
    """``R`` with ``|\\alpha R|^k \\cdot |ratio| = \\rho`` for ``g(x) = (\\alpha x
    + \\beta)^k``."""
    if claim is None:
        return Verification(VStatus.PASSED, "no radius is named")
    p = read_powers(series.expr, series.var)
    assert p is not None
    u, k = as_power(p.base)
    slope = linear_in(u, x)
    rho = reach(p.c, series.var).rho
    if slope is None or rho is None or len(claim.items) != 1:
        return Verification(VStatus.FAILED, "the series has no finite radius of convergence")
    (r,) = claim.items
    size = Apply("abs", (mul(p.ratio, Pow(mul(slope, r), Int(k))),))
    return equivalent(size, rho, None, conditions)


def _check_radius_plain(claim: Claim | None) -> Verification:
    if claim is None:
        return Verification(VStatus.PASSED, "no radius is named")
    return Verification(VStatus.UNKNOWN, "the radius is not confirmed")


# -- single numbers --------------------------------------------------------------------------------
def at_points(
    series: Sum, claimed: Expr, x: Sym, others: tuple[Sym, ...], conditions: tuple[Expr, ...]
) -> Verification:
    """The claim at its ends, between and beyond them."""
    looked = agreed = 0
    for place in values_of_letters(others, conditions):
        here = replace(series, expr=substitute(series.expr, place))
        said = substitute(claimed, place)
        for v in _numbers(said, x):
            truth = is_true(said, x, v)
            found = converges_at(here, x, v)
            looked += 1
            if truth is None or found is None:
                continue
            if truth is not found:
                verb = "converges" if found else "does not converge"
                at = f"{x.name} = {_shown(v)}"
                return Verification(VStatus.FAILED, f"at {at} the series {verb}")
            agreed += 1
    if agreed < ENOUGH or 2 * agreed < looked:
        return Verification(VStatus.UNKNOWN, "too few numbers could be decided")
    return Verification(VStatus.NUMERIC, f"the series of numbers at {agreed} places")


ENOUGH: Final = 5
"""So many numbers ``x`` have to be decided."""


def _shown(v: Expr) -> str:
    q = rational_value(v)
    if q is not None:
        return str(q)
    with mpmath.workdps(_DPS):
        return str(mpmath.nstr(mp_value(v, {}), 8))


def values_of_letters(
    others: tuple[Sym, ...], conditions: tuple[Expr, ...]
) -> Iterable[dict[Expr, Expr]]:
    """Values of the letters that are not the variable."""
    if not others:
        yield {}
        return
    found = 0
    for i in range(4 * PLACES):
        values = {
            s: Fraction(_VALUES[(i * (j + 2) + j) % len(_VALUES)]) for j, s in enumerate(others)
        }
        about = tuple(c for c in conditions if set(c.free_symbols()) <= set(others))
        if not conditions_hold(about, values):
            continue
        yield {s: num(v) for s, v in values.items()}
        found += 1
        if found == PLACES:
            return


_VALUES: Final = tuple(
    Fraction(*q) for q in ((3, 2), (-2, 1), (2, 5), (4, 1), (-3, 4), (5, 3), (1, 1), (-5, 2))
)


def _numbers(said: Expr, x: Sym) -> list[Expr]:
    """The ends of the claimed set, and numbers between and beyond them."""
    ends = ends_of(said, x)
    if not ends:
        return [num(q) for q in _ANYWHERE]
    with mpmath.workdps(_DPS):
        values = sorted({mpmath.re(mp_value(v, {})) for v in ends})
        near = [_fraction((a + b) / 2) for a, b in pairwise(values)]
        near += [_fraction(a + (b - a) / 9) for a, b in pairwise(values)]
        low, high = _fraction(values[0]), _fraction(values[-1])
    return [*ends, *(num(q) for q in near), *(num(low - d) for d in _BEYOND)] + [
        num(high + d) for d in _BEYOND
    ]


def _fraction(v: mpmath.mpf) -> Fraction:
    return Fraction(int(mpmath.nint(v * 840)), 840)


def ends_of(said: Expr, x: Sym) -> list[Expr]:
    """The numbers at which the statement can change."""
    out: dict[Expr, None] = {}
    for _, s in said.walk():
        found: list[Expr] = []
        if isinstance(s, (Lt, Le, Gt, Ge, Eq, Ne)):
            for a, b in ((s.lhs, s.rhs), (s.rhs, s.lhs)):
                if a == x and b.free_of(x):
                    found = [b]
            if not found:
                found = zeros_of(add(s.lhs, neg(s.rhs)), x) or []
        elif isinstance(s, Interval):
            found = [s.lo, s.hi]
        for v in found:
            value = mp_value(v, {}) if not v.free_symbols() else None
            if value is not None and mpmath.isfinite(value) and mpmath.im(value) == 0:
                out[v] = None
    return list(out)


def is_true(said: Expr, x: Sym, v: Expr) -> bool | None:
    """The statement at ``x = v``; ``None``: not decided."""
    if isinstance(said, (And, Or)):
        parts = [is_true(s, x, v) for s in said.items]
        decisive = isinstance(said, Or)
        if decisive in parts:
            return decisive
        return None if None in parts else not decisive
    if isinstance(said, In):
        return _is_in(said.set, v)
    if not isinstance(said, (Lt, Le, Gt, Ge, Eq, Ne)):
        return None
    sides = (substitute(e, {x: v}) for e in (said.lhs, said.rhs))
    sign = _order(*sides)
    if sign is None:
        return False if any(mp_value(e, {}) is None for e in (said.lhs, said.rhs)) else None
    return {
        Lt: sign < 0,
        Le: sign <= 0,
        Gt: sign > 0,
        Ge: sign >= 0,
        Eq: sign == 0,
        Ne: sign != 0,
    }[type(said)]


def _is_in(s: Expr, v: Expr) -> bool | None:
    if s == REALS:
        return True
    if isinstance(s, Union):
        found = [_is_in(i, v) for i in s.items]
        return True if True in found else None if None in found else False
    if isinstance(s, FiniteSet):
        signs = [_order(v, i) for i in s.items]
        return True if 0 in signs else None if None in signs else False
    if isinstance(s, Interval):
        low = 1 if s.lo == _NEG_INF else _order(v, s.lo)
        high = -1 if s.hi == _INF else _order(v, s.hi)
        if low is None or high is None:
            return None
        return (low > 0 or (low == 0 and not s.left_open)) and (
            high < 0 or (high == 0 and not s.right_open)
        )
    return None


def _order(a: Expr, b: Expr) -> int | None:
    """The sign of ``a - b`` for two numbers."""
    if a == b:
        return 0
    try:
        found = constant_value(add(a, neg(b)))
        return None if found is None or found[0] else found[1].sign()
    except _UNDECIDED:
        return None


# -- the steps ---------------------------------------------------------------------------------
def verify_power(d: Derivation, x: Sym) -> Derivation:
    """Every step of a solution about a series with the letter ``x``
    verified, where the conditions of the solution hold."""
    where = derivation_conditions(d.steps)
    if isinstance(d.start, Sum):
        own = conditions_on_letters(d.start, x)
        where = tuple(dict.fromkeys((*own, *where)))
        d = _with_real_terms(d, x, where)
    return replace(d, steps=tuple(_verified(s, x, where) for s in d.steps))


def _verified(step: Step, x: Sym, where: tuple[Expr, ...]) -> Step:
    if isinstance(step.before, Sum) and not step.before.expr.free_of(x):
        kinds = claims_of(step.after)
        if kinds and set(kinds) <= {*KINDS, "radius"}:
            children = tuple(_verified(c, x, where) for c in step.children)
            found = check_region(step.before, step.after, x, where)
            return replace(step, children=children, verification=found)
    numbers = step.rule_id in ("pow.end", "pow.single")
    if numbers and isinstance(step.before, Sum) and isinstance(step.after, Claim):
        children = tuple(verified_step(c) for c in step.children)
        found = check_claim(step.before, step.after)
        return replace(step, children=children, verification=found)
    if step.before.free_of(x) and step.after.free_of(x):
        return verified_step(step)
    if step.rule_id in _ABOUT_TERMS and step.verification is not None:
        return step
    children = tuple(_verified(c, x, where) for c in step.children)
    known = _limit_beside_letters(step.before, step.after, where)
    if known is not None:
        return replace(step, children=children, verification=known)
    checked = verify_step(replace(step, children=()), None, where, x)
    general = checked.verification
    if general is None or general.status is VStatus.UNKNOWN:
        general = _within(step.before, step.after, where) or general
    return replace(checked, children=children, verification=general)


def _with_real_terms(d: Derivation, x: Sym, where: tuple[Expr, ...]) -> Derivation:
    """The steps about ``|\\frac{a_{n+1}}{a_n}|`` for ``\\frac{\\sqrt{x}^n}{n}``
    are verified for ``x \\ge 0``, where the terms have a value. No claim about
    ``x`` may use this."""
    assert isinstance(d.start, Sum)
    p = read_powers(d.start.expr, d.start.var)
    limits = None if p is None else domain_conditions(mul(p.front, p.base), x)
    if not limits:
        return d
    steps = tuple(
        verify_step(s, None, (*limits, *where), x) if s.rule_id in _ABOUT_TERMS else s
        for s in d.steps
    )
    return replace(d, steps=steps)


_ABOUT_TERMS: Final = ("pow.ratio", "pow.root", "conv.as_geometric", "conv.signs")


def _limit_beside_letters(a: Expr, b: Expr, conditions: tuple[Expr, ...]) -> Verification | None:
    """``\\lim_{n \\to \\infty} q_n |x| = L |x|`` with ``q_n \\to L``; an
    infinite limit stands for every ``x`` with ``x \\ne 0``."""
    if not (isinstance(a, Limit) and a.point == _INF and isinstance(a.expr, Mul)):
        return None
    n = a.var
    beside = [f for f in a.expr.factors if f.free_of(n)]
    rest = mul(*(f for f in a.expr.factors if not f.free_of(n)))
    if not isinstance(n, Sym) or free_letters(rest) != {n}:
        return None
    try:
        own = sequence_limit(rest, n)
    except _UNDECIDED:
        return None
    if own is None or own[0]:
        same = own is not None and own[0] > 0 and b == _INF
        return Verification(VStatus.PASSED, "the growth of the factor") if same else None
    value = number_expr(own[1])
    if value is None:
        return None
    found = equivalent(mul(value, *beside), b, None, conditions)
    return Verification(found.status, f"the growth of the factor; {found.method}")


def _within(a: Expr, b: Expr, conditions: tuple[Expr, ...]) -> Verification | None:
    """``A < 1`` and ``l < u < h``: with the middle ``m`` and half the
    length ``r > 0`` of the interval, the second says ``|u - m| < r``. When
    ``A\\,r^k = |u - m|^k``, so does the first."""
    ends = _between(b)
    if ends is None or not (isinstance(a, Lt) and a.rhs == Int(1)):
        return None
    low, u, high = ends
    m = normalize(Frac(add(low, high), Int(2)), CANCEL)
    r = normalize(Frac(add(high, neg(low)), Int(2)), CANCEL)
    if not _is_positive(r, conditions):
        return None
    away = Apply("abs", (add(u, neg(m)),))
    for k in range(1, MAX_POWER + 1):
        found = equivalent(mul(a.lhs, Pow(r, Int(k))), Pow(away, Int(k)), None, conditions)
        if found.status in (VStatus.PASSED, VStatus.NUMERIC):
            return Verification(found.status, f"the distance from the middle; {found.method}")
    return None


MAX_POWER: Final = 6


def _between(s: Expr) -> tuple[Expr, Expr, Expr] | None:
    """``(l, u, h)`` for ``l < u < h``."""
    if not (isinstance(s, And) and len(s.items) == 2):
        return None
    first, second = s.items
    if not (isinstance(first, Lt) and isinstance(second, Lt) and first.rhs == second.lhs):
        return None
    return first.lhs, first.rhs, second.rhs


def _is_positive(r: Expr, conditions: tuple[Expr, ...]) -> bool:
    """A positive number, or a product and quotient of positive numbers and
    absolute values of what is not 0 under the conditions."""
    if not r.free_symbols():
        found = number_sign(r)
        return found is not None and found[0] > 0
    if isinstance(r, (Mul, Frac)):
        return all(_is_positive(c, conditions) for c in r.children())
    if isinstance(r, Pow):
        return _is_positive(r.base, conditions)
    return isinstance(r, Apply) and r.fn == "abs" and Ne(r.args[0], Int(0)) in conditions


__all__ = [
    "KINDS",
    "Powers",
    "Reach",
    "as_power",
    "at_points",
    "check_region",
    "claims_of",
    "conditions_on_letters",
    "converges_at",
    "ends_of",
    "has_zero",
    "is_true",
    "line_in",
    "linear_in",
    "main_letter",
    "powers_of",
    "reach",
    "read_powers",
    "region",
    "values_of_letters",
    "verify_power",
    "zeros_of",
]
