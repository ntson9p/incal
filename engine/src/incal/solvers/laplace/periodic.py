r"""Laplace transforms of periodic functions.

For ``f(t + T) = f(t)``:

``\\mathcal{L}\\{f\\} = \\frac{1}{1 - e^{-Ts}}\\int_0^T e^{-st}f(t)\\,dt``,

and the integral is the transform of ``f`` on its first period, 0 after it.
"""

from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
from math import lcm
from typing import Final

from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Claim,
    Expr,
    Frac,
    Int,
    Le,
    Lt,
    Mul,
    Neg,
    Piecewise,
    Pow,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.laplace.common import (
    ONE,
    PI,
    ZERO,
    E,
    Work,
    exponential,
    factors_of,
    minus,
    neat,
    power,
    product,
    quotient,
    terms_of,
    tidy,
    total,
)
from incal.verify.constants import UnsupportedError
from incal.verify.signs import number_sign
from incal.verify.transform_terms import Reader

OTHERWISE: Final = Claim("otherwise", ())


class _NoCommonStepError(Exception):
    """The places where the rule changes are not known parts of the period."""


def one_period(w: Work, f: Expr, period: Expr) -> Expr:
    """``f`` for ``0 \\le t < T``, and 0 after it."""
    t = w.t
    if isinstance(f, Piecewise):
        *first, (value, last) = f.pieces
        if last != OTHERWISE and w.reader().intervals(last)[-1][1] is not None:
            return Piecewise((*f.pieces, (ZERO, OTHERWISE)))
        ends = [b for _, c in first for _, b in w.reader().intervals(c) if b is not None]
        if ends:
            low = _last(ends)
            return Piecewise((*first, (value, between(low, t, period)), (ZERO, OTHERWISE)))
    return Piecewise(((f, Lt(t, period)), (ZERO, OTHERWISE)))


def between(a: Expr, t: Expr, b: Expr) -> Expr:
    """``a \\le t < b``"""
    return And((Le(a, t), Lt(t, b)))


def _last(places: list[Expr]) -> Expr:
    """The largest of several places."""
    last = places[0]
    for a in places[1:]:
        found = number_sign(total(a, minus(last)))
        if found is None or found[0] > 0:
            last = a
    return last


def own_period(w: Work, f: Expr) -> tuple[Expr, Expr] | None:
    """The period of ``|\\sin kt|`` or ``|\\cos kt|``, and the function on one period."""
    if not (isinstance(f, Apply) and f.fn == "abs"):
        return None
    wave = f.args[0]
    if not (isinstance(wave, Apply) and wave.fn in ("sin", "cos")):
        return None
    try:
        k, b = w.reader().line(wave.args[0])
        if w.reader().sign(k) <= 0 or tidy(b) != ZERO:
            return None
    except UnsupportedError:
        return None
    period = tidy(quotient(PI, k))
    if wave.fn == "sin":
        return period, Piecewise(((wave, Lt(w.t, period)), (ZERO, OTHERWISE)))
    half = tidy(quotient(PI, product(Int(2), k)))
    second = (minus(wave), between(half, w.t, period))
    pieces = ((wave, Lt(w.t, half)), second, (ZERO, OTHERWISE))
    return period, Piecewise(pieces)


def factor_of(w: Work, period: Expr) -> Expr:
    """``1 - e^{-Ts}``"""
    return total(ONE, minus(exponential(minus(period), w.s)))


# -- short forms -----------------------------------------------------------------------
Q: Final = Sym("q")
"""Stands for ``e^{-hs}`` while a fraction is made shorter."""


def shortened(w: Work, value: Expr, period: Expr) -> Expr:
    """``\\frac{N}{1 - e^{-Ts}}`` as one fraction without common factors:
    ``\\frac{1-e^{-s}}{s(1+e^{-s})}``."""
    try:
        powers, n = _powers(w, value, period)
    except _NoCommonStepError:
        return _over_the_period(w, value, period)
    if any(k < 0 for k in powers) or not free_letters(value).isdisjoint({Q}):
        raise UnsupportedError("a power of another kind")
    top = total(*(product(c, power(Q, Int(k))) for k, c in powers.items()))
    short = neat(quotient(top, total(ONE, minus(power(Q, Int(n))))))
    hop = tidy(quotient(period, Int(n)))
    return _with_exponentials(w, _rising(short), hop)


def _over_the_period(w: Work, value: Expr, period: Expr) -> Expr:
    """``\\frac{1-e^{-as}}{s(1-e^{-Ts})}`` for places like ``a`` that are not a known part of
    ``T``"""
    terms: list[Expr] = []
    delays: list[Expr] = []
    for x in terms_of(_flat(value)):
        delay, rest = _delay(w, x)
        if delay != ZERO and delay not in delays:
            delays.append(delay)
        terms.append(rest if delay == ZERO else product(rest, _place(delays.index(delay))))
    if not free_letters(value).isdisjoint({_place(i) for i in range(len(delays))}):
        raise UnsupportedError("a letter that is in use")
    back = {_place(i): exponential(minus(d), w.s) for i, d in enumerate(delays)}
    whole = _rising(neat(total(*terms)), tuple(back))
    turned, whole = isinstance(whole, Neg), whole.arg if isinstance(whole, Neg) else whole
    top, below = (whole.num, whole.den) if isinstance(whole, Frac) else (whole, ONE)
    value = quotient(_with_places(top, back), product(below, factor_of(w, period)))
    return minus(value) if turned else value


def _place(i: int) -> Sym:
    return Sym(f"q_{i + 1}")


def _with_places(e: Expr, back: Mapping[Sym, Expr]) -> Expr:
    """The exponential functions for their letters, last in a product"""
    if isinstance(e, Mul):
        last = [x for x in e.factors if x in back]
        first = [x for x in e.factors if x not in last]
        return product(*(_with_places(x, back) for x in (*first, *last)))
    if isinstance(e, Sym):
        return back.get(e, e)
    children = e.children()
    return e.rebuild(tuple(_with_places(c, back) for c in children)) if children else e


def _with_exponentials(w: Work, e: Expr, hop: Expr) -> Expr:
    """``e^{-hs}`` for ``q``"""
    if e == Q:
        return exponential(minus(hop), w.s)
    if isinstance(e, Pow) and e.base == Q:
        return exponential(minus(tidy(product(e.exp, hop))), w.s)
    if isinstance(e, Mul):  # the exponential function stands last
        last = [x for x in e.factors if x == Q or (isinstance(x, Pow) and x.base == Q)]
        first = [x for x in e.factors if x not in last]
        return product(*(_with_exponentials(w, x, hop) for x in (*first, *last)))
    children = e.children()
    return e.rebuild(tuple(_with_exponentials(w, c, hop) for c in children)) if children else e


def _rising(e: Expr, letters: tuple[Sym, ...] = (Q,)) -> Expr:
    """``\\frac{1-q}{1+q}`` for ``-\\frac{q-1}{q+1}``"""
    sign = isinstance(e, Neg)
    e = e.arg if isinstance(e, Neg) else e
    if not isinstance(e, Frac):
        return minus(e) if sign else e
    parts: list[Expr] = []
    for side in (e.num, e.den):
        factors: list[Expr] = []
        for x in factors_of(side):
            y, turned = _rising_sum(x, letters)
            sign = sign != turned
            factors.append(y)
        parts.append(product(*factors))
    whole = quotient(*parts)
    return minus(whole) if sign else whole


def _rising_sum(x: Expr, letters: tuple[Sym, ...]) -> tuple[Expr, bool]:
    """The terms with rising powers of ``q``, and whether the sign was turned."""
    if not isinstance(x, Add) or all(x.free_of(q) for q in letters):
        return x, False
    terms = sorted(x.terms, key=lambda y: _power_of(y, letters))
    turned = isinstance(terms[0], Neg)
    return total(*(minus(y) for y in terms) if turned else terms), turned


def _power_of(e: Expr, letters: tuple[Sym, ...]) -> Fraction:
    found = Fraction(0)
    for x in factors_of(e.arg if isinstance(e, Neg) else e):
        if x in letters:
            found += 1
        elif isinstance(x, Pow) and x.base in letters:
            found += rational_value(x.exp) or 0
    return found


def _powers(w: Work, value: Expr, period: Expr) -> tuple[dict[int, Expr], int]:
    """The coefficients of the powers of ``q = e^{-Ts/n}`` in ``value``, and ``n``."""
    found: list[tuple[Fraction, Expr]] = []
    for x in terms_of(_flat(value)):
        delay, rest = _delay(w, x)
        ratio = rational_value(neat(quotient(delay, period)))
        if ratio is None:
            raise _NoCommonStepError
        found.append((ratio, rest))
    n = lcm(*(r.denominator for r, _ in found))
    out: dict[int, Expr] = {}
    for r, c in found:
        k = int(r * n)
        out[k] = total(out[k], c) if k in out else c
    return out, n


def _flat(e: Expr) -> Expr:
    """``e^{-s}(\\frac{1}{s} + \\frac{1}{s^2})`` multiplied out."""
    if isinstance(e, Add):
        return total(*(_flat(x) for x in e.terms))
    if isinstance(e, Neg):
        return total(*(minus(x) for x in terms_of(_flat(e.arg))))
    if isinstance(e, Mul):
        sums = [x for x in e.factors if isinstance(x, Add)]
        if sums:
            rest = [x for x in e.factors if x is not sums[0]]
            return total(*(_flat(product(*rest, x)) for x in sums[0].terms))
    return e


def _delay(w: Work, x: Expr) -> tuple[Expr, Expr]:
    """``a`` and ``G`` for ``e^{-as} G(s)``"""
    delay: Expr = ZERO
    for n in [n for _, n in x.walk() if isinstance(n, Pow) and n.base == E]:
        if n.exp.free_of(w.s):
            continue
        slope, rest = Reader(w.s, (*w.conditions, *w.needs)).line(n.exp)
        delay = total(delay, tidy(minus(slope)))
        x = tidy(substitute(x, {n: exponential(ONE, neat(rest))}))
    return delay, x


__all__ = ["factor_of", "one_period", "own_period", "shortened"]
