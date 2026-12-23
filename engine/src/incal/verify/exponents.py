r"""For which exponents does a series converge? ``\sum \frac{1}{n^p}``,
``\sum \frac{(\ln n)^p}{n}`` (ADR-0019 §6, P5.4).

A letter ``p`` in the exponents of a term makes it a product of powers
``b_i(n)^{k_i(p)}`` with ``k_i`` linear in ``p``. Each ``b_i`` is a constant times
``e^{L_i(n)}`` (:mod:`incal.verify.growth`), where ``L_i`` is a sum of multiples
of ``n``, ``\ln n``, ``\ln\ln n``, … So the size of the term is ``e^{L(n)}``, up to a
factor that tends to a positive number, and every coefficient of ``L`` is ``u +
vp``: linear in ``p``, with exact numbers ``u`` and ``v``.

The comparison with ``\sum \frac{1}{n (\ln n) \dots}`` that decides a series of
numbers (Bertrand's series) then looks at one coefficient after the other. The
first one with ``p`` in it is negative on one side of a number ``p_0``, for
which all numbers give a convergent series, and positive on the other side,
where all diverge. The series at ``p_0`` itself is a series of numbers.

With signs ``(-1)^n`` the series converges exactly when the terms tend to 0:
products of powers of such functions are monotone from some ``n`` on.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from functools import cmp_to_key
from typing import Final

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import mul, neg
from incal.ir.nodes import (
    REALS,
    Claim,
    Expr,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Le,
    Limit,
    Lt,
    Pow,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.verify.check import equivalent, verify_step
from incal.verify.constants import (
    ONE,
    ZERO,
    Num,
    UndecidedError,
    UnsupportedError,
    inverse,
    number_expr,
)
from incal.verify.convergence import Verdict, constant_value, sequence_check, verdict
from incal.verify.growth import LOGARITHMS, Mono, answered, compare
from incal.verify.power_series import at_points, claims_of, line_in, powers_of
from incal.verify.relations import same_solutions
from incal.verify.series_tests import check_claim, verified_step
from incal.verify.sum_terms import undefined_term

Coefficients = dict[Mono, tuple[Num, Num]]
"""``u + vp`` for each function in the exponent of the size."""


@dataclass(frozen=True)
class Size:
    """The size ``C(p) e^{L(n)}`` of a term with the letter ``p``."""

    log: Coefficients
    limit: Expr
    """``C(p)``."""
    alternating: bool

    def ordered(self) -> list[tuple[Mono, Num, Num]]:
        return _ordered(self.log)


def _ordered(log: Coefficients) -> list[tuple[Mono, Num, Num]]:
    """The coefficients that are not 0, from the largest function on."""
    kept = [m for m, (u, v) in log.items() if (u, v) != (ZERO, ZERO)]
    kept.sort(key=cmp_to_key(lambda a, b: compare(b, a)))
    return [(m, *log[m]) for m in kept]


def read_size(a: Expr, n: Sym, p: Sym) -> Size:
    """Raises :class:`UnsupportedError` or :class:`UndecidedError` for a term
    of another form."""
    reader = _Reader(n, p)
    for b, k in _powers(a, n, p):
        if not b.free_of(p) or free_letters(b) - {n}:
            raise UnsupportedError("a letter in a base")
        reader.power(b, k)
    return Size(reader.log, mul(*reader.limit) if reader.limit else Int(1), reader.turns)


def _powers(a: Expr, n: Sym, p: Sym) -> list[tuple[Expr, Expr]]:
    """The factors as powers, also ``\\sqrt{n^p}`` and ``(n^p)^{1/2}`` as
    ``n^{p/2}``; the reader
    takes a power with ``p`` for a positive base only."""
    out: list[tuple[Expr, Expr]] = []
    for b, k in powers_of(a, n):
        inner, outer = b, k
        if isinstance(b, Root):
            inner, outer = b.radicand, Frac(k, b.index)
        if inner.free_of(p) or inner == a:
            out.append((b, k))
        else:
            out += [(c, mul(e, outer)) for c, e in _powers(inner, n, p)]
    return out


class _Reader:
    """The factors ``b^k`` of a term, one after the other."""

    def __init__(self, n: Sym, p: Sym) -> None:
        self.n = n
        self.p = p
        self.log: Coefficients = {}
        self.limit: list[Expr] = []
        self.turns = False

    def power(self, b: Expr, k: Expr) -> None:
        if b.free_of(self.n) and rational_value(b) == -1:
            self._sign(k)
        elif b.free_of(self.n) and k.free_of(self.n):
            self._number(b, k)
        elif k.free_of(self.n):
            self._to_letter(b, k)
        else:
            self._to_index(b, k)

    def _sign(self, k: Expr) -> None:
        line = line_in(k, self.n)
        slope, start = (None, None) if line is None else (rational_value(v) for v in line)
        if slope is None or start is None or slope.denominator * start.denominator != 1:
            raise UnsupportedError("a power of -1")
        self.turns ^= slope % 2 == 1

    def _number(self, b: Expr, k: Expr) -> None:
        """``3^p``, or a number in front."""
        sign = _sign_of(b)
        if sign == 0 or (sign < 0 and not _is_whole(k)):
            raise UnsupportedError("a power of a negative number")
        self._in_front(b if sign > 0 else neg(b), k)

    def _to_letter(self, b: Expr, k: Expr) -> None:
        """``b(n)^k`` with ``k`` linear in ``p``."""
        line = line_in(k, self.p)
        if line is None:
            raise UnsupportedError("an exponent that is not linear")
        v, u = (_number(e) for e in line)
        c, m = answered(self.n, lambda x: x.of(b).leading)
        if c.sign() < 0 and not _is_whole(k):
            raise UnsupportedError("a power of a negative number")
        self._in_front(_expr(c if c.sign() > 0 else -c), k)
        self._add(m, u, v)

    def _to_index(self, b: Expr, k: Expr) -> None:
        """``b^k`` with ``n`` in ``k``, and no ``p``."""
        if not k.free_of(self.p):
            raise UnsupportedError("both letters in one exponent")
        c, m = answered(self.n, lambda x: x.of(Pow(b, k)).leading)
        if c.sign() < 0:
            raise UnsupportedError("a power that changes its sign")
        self._in_front(_expr(c), Int(1))
        self._add(m, ONE, ZERO)

    def _in_front(self, b: Expr, k: Expr) -> None:
        if rational_value(b) != 1:
            self.limit.append(b if rational_value(k) == 1 else Pow(b, k))

    def _add(self, m: Mono, u: Num, v: Num) -> None:
        """``m^{u + vp}``."""
        for g, c in m.log:
            a, d = self.log.get(g, (ZERO, ZERO))
            self.log[g] = (a + c * u, d + c * v)


def _is_whole(k: Expr) -> bool:
    q = rational_value(k)
    return q is not None and q.denominator == 1


def _expr(c: Num) -> Expr:
    found = number_expr(c)
    if found is None:
        raise UnsupportedError("a number in front")
    return found


def _sign_of(b: Expr) -> int:
    found = constant_value(b)
    if found is None or found[0]:
        raise UndecidedError("the sign of a number")
    return found[1].sign()


def _number(e: Expr) -> Num:
    if free_letters(e):
        raise UnsupportedError("another letter")
    found = constant_value(e)
    if found is None or found[0]:
        raise UndecidedError("a number in an exponent")
    return found[1]


# -- the numbers p ------------------------------------------------------------------------------
def exponent_region(series: Sum, p: Sym) -> Expr | None:
    """The numbers ``p`` for which the series converges, as a statement; ``p
    \\in \\mathbb{R}`` for all of them, ``None`` for no number."""
    n = series.var
    found = read_size(series.expr, n, p)
    if all(v == ZERO for _, _, v in found.ordered()) and p not in free_letters(series.expr):
        raise UnsupportedError("no letter in an exponent")
    if undefined_term(series) is not None:
        raise UnsupportedError("a term without a value")
    log = dict(found.log)
    if found.alternating:
        first = next(iter(_ordered(log)), None)
        return None if first is None else _side(series, p, first)
    for level in LOGARITHMS:
        u, v = log.get(level, (ZERO, ZERO))
        log[level] = (u + ONE, v)
        first = next(iter(_ordered(log)), None)
        if first is None:
            return None
        if compare(first[0], level) >= 0:
            return _side(series, p, first)
    raise UndecidedError("too many logarithms to decide")


def _side(series: Sum, p: Sym, first: tuple[Mono, Num, Num]) -> Expr | None:
    """``u + vp < 0``, with the end when the series converges there."""
    _, u, v = first
    if v == ZERO:
        return In(p, REALS) if u.sign() < 0 else None
    end = number_expr(-(u * inverse(v)))
    if end is None:
        raise UndecidedError("the end of the interval")
    here = Sum(substitute(series.expr, {p: end}), series.var, series.lower, series.upper)
    closed = verdict(here.expr, here.var) is not Verdict.DIVERGENT
    if v.sign() > 0:
        return (Le if closed else Lt)(p, end)
    return (Ge if closed else Gt)(p, end)


# -- the checks -----------------------------------------------------------------------------------
def check_exponents(series: Sum, answer: Expr, p: Sym) -> Verification:
    """The claim about the numbers ``p``."""
    claims = claims_of(answer)
    if len(claims) != 1:
        return Verification(VStatus.UNKNOWN, "not a claim about a series with a letter")
    ((kind, claim),) = claims.items()
    claimed: Expr | None
    if kind == "diverges":
        claimed = None
    elif kind == "converges_everywhere":
        claimed = In(p, REALS)
    elif kind == "converges_for" and len(claim.items) == 1:
        (claimed,) = claim.items
    else:
        return Verification(VStatus.UNKNOWN, "another kind of claim")
    try:
        own = exponent_region(series, p)
    except (UndecidedError, UnsupportedError) as reason:
        return Verification(VStatus.UNKNOWN, str(reason))
    if own is None or claimed is None:
        if own != claimed:
            return Verification(VStatus.FAILED, "the growth of the terms gives other numbers")
        return Verification(VStatus.PASSED, "the growth of the terms")
    same = same_solutions(own, claimed, p, lambda a, b, at: equivalent(a, b, None, at))
    if same.status is not VStatus.PASSED:
        return same
    points = at_points(series, claimed, p, (), ())
    if points.status is not VStatus.NUMERIC:
        return points
    return Verification(VStatus.PASSED, f"the growth of the terms; {points.method}")


def check_comparison(a: Limit, b: Expr, p: Sym) -> Verification:
    """``\\lim \\frac{|a_n|}{b_n} = C(p) > 0``: the exponents are the same, and
    the limit is right for single numbers ``p``."""
    assert isinstance(a.var, Sym)
    try:
        found = read_size(a.expr, a.var, p)
    except (UndecidedError, UnsupportedError) as reason:
        return Verification(VStatus.UNKNOWN, str(reason))
    if found.ordered() or found.alternating:
        return Verification(VStatus.FAILED, "the quotient does not tend to a positive number")
    same = equivalent(found.limit, b)
    if same.status not in (VStatus.PASSED, VStatus.NUMERIC):
        return same
    for q in _TRIED:
        here = Limit(substitute(a.expr, {p: q}), a.var, a.point)
        checked = sequence_check(here, substitute(b, {p: q}))
        if checked is not None and checked.status is VStatus.FAILED:
            return checked
    return Verification(same.status, "the growth of both terms")


_TRIED: Final = (Int(2), Int(-1), Int(0))


def verify_exponents(d: Derivation, p: Sym) -> Derivation:
    """Every step of a solution about a series with the letter ``p`` in an
    exponent verified."""
    return replace(d, steps=tuple(_verified(s, p) for s in d.steps))


def _verified(step: Step, p: Sym) -> Step:
    if isinstance(step.before, Sum) and isinstance(step.after, Claim):
        if step.before.free_of(p):
            children = tuple(verified_step(c) for c in step.children)
            found = check_claim(step.before, step.after)
        else:
            children = tuple(_verified(c, p) for c in step.children)
            found = check_exponents(step.before, step.after, p)
        return replace(step, children=children, verification=found)
    if isinstance(step.before, Limit):
        return replace(step, verification=check_comparison(step.before, step.after, p))
    return verify_step(step, None, (), p)


__all__ = [
    "Claim",
    "Size",
    "check_comparison",
    "check_exponents",
    "exponent_region",
    "read_size",
    "verify_exponents",
]
