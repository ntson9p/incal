r"""Quotients led by exponentials (docs/06 §3, Phase 3 work package P3.5c).

At ``±∞``, a quotient ``\frac{∞}{∞}`` whose denominator has one term that
grows faster than every other, and that term is an exponential (``3^x``
in ``3^x - 2^x``), is divided by that term, numerator and denominator, as
a student would: ``\frac{3^x + 2^x}{3^x - 2^x} = \frac{1 + (2/3)^x}{1 -
(2/3)^x}``. Each quotient of exponentials is written as one power, base by
base over the primes: ``\frac{2^x}{3^x} = \left(\frac{2}{3}\right)^x``,
``\frac{2^{2x+1}}{4^x} = 2``, ``\frac{5}{2^{2x+1}} = \frac{5}{2 \cdot 4^x}``;
any other factor stays as it is (``\frac{x}{e^x}``: the growth hierarchy
finishes it).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from incal.core.steps import Derivation, Param
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Int,
    Limit,
    Mul,
    Neg,
    Pow,
    Sym,
)
from incal.solvers.integral.common import as_poly, depends, rational
from incal.solvers.limit.analysis import (
    MAX_FACTORED,
    Order,
    analyze,
    approach_of,
    prime_powers,
)
from incal.solvers.limit.methods import (
    _derivation,
    _product,
    _same_limit,
    _step,
)
from incal.verify.limits import infinity_sign

E = Const(ConstKind.E)

_Key = tuple[int, int]
"""A base of exponentials: ``(0, p)`` for a prime ``p``, ``(1, 0)`` for ``e``
(primes first, in increasing order)."""

_E_KEY: _Key = (1, 0)


@dataclass(frozen=True)
class _Term:
    """``coef · Π base^{slope·t + const} · Π factor^k``."""

    coef: Fraction
    powers: tuple[tuple[_Key, Fraction, Fraction], ...]
    """``(base, slope, const)`` by base."""
    rest: tuple[tuple[Expr, int], ...]


def divide_dominant(goal: Limit) -> Derivation | None:
    """``\\frac{∞}{∞}`` at ``±∞`` with an exponential that grows fastest in
    the denominator: both divided by it, term by term."""
    f, t = goal.expr, goal.var
    at = approach_of(goal)
    if at is None or not infinity_sign(goal.point) or not isinstance(f, Frac):
        return None
    # The denominator tends to ±∞ with its dominant term (possibly ∞ - ∞ term
    # by term, which the analysis leaves open); a numerator with a finite
    # limit needs no division.
    top_fact = analyze(f.num, at)
    if top_fact is not None and top_fact.finite:
        return None
    dominant = _dominant(_terms(f.den), goal)
    if dominant is None:
        return None
    by = _read(dominant, t)
    if by is None or not by.powers or any(depends(b, t) for b, _ in by.rest):
        return None
    top = _divided(f.num, by, t)
    bottom = _divided(f.den, by, t)
    if top is None or bottom is None:
        return None
    a, b = Sym("a"), Sym("b")
    law = Eq(Frac(Pow(a, t), Pow(b, t)), Pow(Frac(a, b), t))
    params: dict[str, Param] = {"t": t, "term": dominant, "law": law}
    body = _same_limit(goal, top if bottom == Int(1) else Frac(top, bottom))
    if not isinstance(f.den, Add):
        # the denominator is the exponential itself: each term of the
        # numerator is divided by it
        return _derivation(goal, _step("lim.divide_terms_exp", goal, body, params))
    shown = _same_limit(goal, Frac(Frac(f.num, dominant), Frac(f.den, dominant)))
    first = _step("lim.divide_dominant", goal, shown, params)
    second = _step("lim.divide_terms_exp", shown, body, params)
    return _derivation(goal, first, second)


def _terms(e: Expr) -> list[Expr]:
    return list(e.terms) if isinstance(e, Add) else [e]


def _unsigned(e: Expr) -> Expr:
    return e.arg if isinstance(e, Neg) else e


def _dominant(terms: list[Expr], goal: Limit) -> Expr | None:
    """The term (without its sign) that grows faster than every other, when
    it is attained once and it is exponential. A term with a finite limit
    counts as order zero: it stays below every growing exponential."""
    at = approach_of(goal)
    assert at is not None
    orders = []
    for term in terms:
        fact = analyze(_unsigned(term), at)
        if fact is not None and fact.order is None and fact.finite:
            orders.append(Order())
            continue
        if fact is None or fact.order is None:
            return None
        orders.append(fact.order)
    top = max(orders)
    if orders.count(top) != 1 or not top.a or top.a.sign() <= 0:
        return None
    return _unsigned(terms[orders.index(top)])


def _divided(e: Expr, by: _Term, t: Sym) -> Expr | None:
    out: list[Expr] = []
    for term in _terms(e):
        read = _read(term, t)
        if read is None:
            return None
        out.append(_over(read, by, t))
    return out[0] if len(out) == 1 else Add(tuple(out))


def _read(term: Expr, t: Sym) -> _Term | None:
    """``term`` as a coefficient, exponentials ``a^{st + c}`` (``a`` a
    positive rational or ``e``, the exponent linear in ``t``) and other
    factors free of exponentials of ``t``."""
    p = _product(term)
    powers: dict[_Key, tuple[Fraction, Fraction]] = {}
    rest: list[tuple[Expr, int]] = []
    for base, k in p.factors:
        exp = _exponential(base, t)
        if exp is None:
            if _has_exponential(base, t):
                return None
            rest.append((base, k))
            continue
        bases, line = exp
        for key, m in bases:
            slope, const = powers.get(key, (Fraction(0), Fraction(0)))
            powers[key] = (slope + k * m * line[0], const + k * m * line[1])
    ordered = tuple((key, s, c) for key, (s, c) in sorted(powers.items()))
    return _Term(p.coef, ordered, tuple(rest))


def _exponential(
    e: Expr, t: Sym
) -> tuple[list[tuple[_Key, int]], tuple[Fraction, Fraction]] | None:
    """``a^u`` (or ``\\exp u``) with ``u = st + c``: the primes of ``a`` with
    their powers, and ``(s, c)``."""
    base: Expr
    if isinstance(e, Apply) and e.fn == "exp" and len(e.args) == 1:
        base, exponent = E, e.args[0]
    elif isinstance(e, Pow) and depends(e.exp, t) and not depends(e.base, t):
        base, exponent = e.base, e.exp
    else:
        return None
    line = as_poly(exponent, t)
    if line is None or len(line) > 2:
        return None
    s = line[1] if len(line) == 2 else Fraction(0)
    c = line[0] if line else Fraction(0)
    if base == E:
        return [(_E_KEY, 1)], (s, c)
    a = rational(base)
    if a is None or a <= 0 or a == 1 or max(a.numerator, a.denominator) > MAX_FACTORED:
        return None
    bases = [((0, q), k) for q, k in prime_powers(a.numerator)]
    bases += [((0, q), -k) for q, k in prime_powers(a.denominator)]
    return bases, (s, c)


def _has_exponential(e: Expr, t: Sym) -> bool:
    return any(_exponential(n, t) is not None for _, n in e.walk())


def _over(term: _Term, by: _Term, t: Sym) -> Expr:
    """``term / by``, with the exponentials written base by base."""
    coef = term.coef / by.coef
    powers: dict[_Key, tuple[Fraction, Fraction]] = {k: (s, c) for k, s, c in term.powers}
    for key, s, c in by.powers:
        s0, c0 = powers.get(key, (Fraction(0), Fraction(0)))
        powers[key] = (s0 - s, c0 - c)
    up: list[Expr] = []
    down: list[Expr] = []
    ratio = Fraction(1)  # the base of the variable part, (ratio)^t
    for key, (s, c) in sorted(powers.items()):
        if key == _E_KEY:
            if c:
                (up if c > 0 else down).append(E if abs(c) == 1 else Pow(E, num(abs(c))))
            if s:
                (up if s > 0 else down).append(Pow(E, _times(abs(s), t)))
            continue
        prime = key[1]
        if c.denominator == 1:
            coef *= Fraction(prime) ** int(c)
        elif c:
            (up if c > 0 else down).append(Pow(Int(prime), num(abs(c))))
        if s.denominator == 1:
            ratio *= Fraction(prime) ** int(s)
        elif s:
            (up if s > 0 else down).append(Pow(Int(prime), _times(abs(s), t)))
    if ratio != 1:
        if ratio.denominator == 1:
            up.append(Pow(Int(ratio.numerator), t))
        elif ratio.numerator == 1:
            down.append(Pow(Int(ratio.denominator), t))
        else:
            up.append(Pow(Frac(Int(ratio.numerator), Int(ratio.denominator)), t))
    rest_up = [b if k == 1 else Pow(b, Int(k)) for b, k in term.rest if k > 0]
    rest_down = [b if k == -1 else Pow(b, Int(-k)) for b, k in term.rest if k < 0]
    rest_down += [b if k == 1 else Pow(b, Int(k)) for b, k in by.rest if k > 0]
    rest_up += [b if k == -1 else Pow(b, Int(-k)) for b, k in by.rest if k < 0]
    top = [*_number(abs(coef.numerator)), *up, *rest_up]
    bottom = [*_number(coef.denominator), *down, *rest_down]
    value: Expr = _mul(top)
    if bottom:
        value = Frac(value, _mul(bottom))
    return Neg(value) if coef < 0 else value


def _number(n: int) -> list[Expr]:
    return [] if n == 1 else [Int(n)]


def _mul(factors: list[Expr]) -> Expr:
    if not factors:
        return Int(1)
    return factors[0] if len(factors) == 1 else Mul(tuple(factors))


def _times(k: Fraction, t: Sym) -> Expr:
    return t if k == 1 else Mul((num(k), t))


EXPONENTIALS = (divide_dominant,)
"""The rewrites of this module, in the order they are tried."""

__all__ = ["EXPONENTIALS", "divide_dominant"]
