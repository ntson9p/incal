r"""The integral ``\int f(x)e^{-iWx}\,dx`` exactly, for functions in parts.

For a sum of terms ``c\,x^p e^{\lambda x}\cos(kx)`` on each part the integral is, with
``s = iW``,

.. math:: F_0(s) = \sum_a e^{-as}R_a(s)

where ``a`` runs through the ends of the parts and every ``R_a`` is a quotient of two
polynomials in ``s`` with real coefficients. The steps of a solution find the same value by
the usual rules; here it gets its short form: with sines and cosines for an even or odd
function, else with powers of ``e``.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm
from typing import Final

from incal.algebra import mpoly
from incal.algebra.mpoly import MPoly, TooLongError
from incal.algebra.terms import expand
from incal.ir.build import num
from incal.ir.nodes import Add, Expr, Frac, Int, Neg, Pow, Sym
from incal.ir.subst import substitute
from incal.solvers.fourier.cells import Shape, shape_of
from incal.solvers.fourier.common import (
    INF,
    MINUS_INF,
    ONE,
    ZERO,
    E,
    FourierError,
    I,
    Work,
    fold,
    minus,
    product,
    quotient,
    split_constant,
    tidy,
    total,
)
from incal.solvers.fourier.forms import nice, signs, with_front
from incal.solvers.fourier_series.common import formula
from incal.solvers.fourier_series.moments import _growth, _sum_over_powers, _turned
from incal.solvers.fourier_series.numbers import (
    CONSTANT,
    NoFormulaError,
    Numbers,
    Wave,
    add_to,
)
from incal.solvers.laplace.lowest_terms import NotRationalError, Quotient
from incal.solvers.odes.common import evaluated, factors_of, neat, over_one_line, terms_of
from incal.verify.transform_terms import Term

S: Final = Sym("~s")
"""``iW``"""


@dataclass
class Exact:
    """``\\sum_a e^{-as}R_a(s)``"""

    numbers: Numbers
    values: dict[Expr, Quotient]

    def turned(self) -> Exact:
        """``-s`` in the place of ``s``: for an inverse transform"""
        out = {
            neat(minus(a)): Quotient(_mirrored(q.top), _mirrored(q.below))
            for a, q in self.values.items()
        }
        return Exact(self.numbers, out)

    def scaled(self, c: Expr) -> Exact:
        q = self.numbers.read(c)
        return Exact(self.numbers, {a: self.numbers.times(q, v) for a, v in self.values.items()})


def _mirrored(p: MPoly) -> MPoly:
    return {m: -v if m[0] % 2 else v for m, v in p.items()}


def exact_value(w: Work, shape: Shape) -> Exact:
    """The integral over all parts, with ``A`` in front when this is a number with ``\\pi``"""
    parts: list[tuple[Expr, int, Term]] = []
    for c, terms in shape.kept:
        for t in terms:
            for end, side in ((c.low, -1), (c.high, 1)):
                if end not in (INF, MINUS_INF):
                    parts.append((end, side, t))
    constants: list[Expr] = [w.front] if _is_rational_front(w) else []
    for a, _, t in parts:
        constants += [a, t.c, t.rate, t.speed, _growth(t, a), *_turned(t, a)]
    try:
        numbers = Numbers(S, dict.fromkeys(constants))
        values: dict[Expr, Quotient] = {}
        for a, side, t in parts:
            e = product(Int(side), t.c, _growth(t, a), _antiderivative(t, a))
            q = numbers.read(e)
            key = neat(a)
            values[key] = numbers.plus(values[key], q) if key in values else q
    except (NoFormulaError, NotRationalError, TooLongError):
        raise FourierError("fourier-unknown") from None
    out = Exact(numbers, {a: q for a, q in values.items() if q.top})
    out = out.turned() if w.sign < 0 else out
    return out.scaled(w.front) if _is_rational_front(w) else out


def _is_rational_front(w: Work) -> bool:
    return not w.kind.endswith("unitary")


def _antiderivative(t: Term, a: Expr) -> Expr:
    """The value at ``a`` of the antiderivative of ``x^p e^{(\\lambda-s)x}\\cos kx``, without
    ``e^{(\\lambda-s)a}``"""
    assert isinstance(t.p, Int)
    real, other = _sum_over_powers(t.p.value, total(t.rate, minus(S)), t.speed, a)
    if not t.wave:
        return real
    c, s = _turned(t, a)
    if t.wave == "cos":
        return total(product(real, c), minus(product(other, s)))
    return total(product(real, s), product(other, c))


def area(w: Work, f: Expr) -> Expr | None:
    """``\\int_{-\\infty}^\\infty f(x)\\,dx`` for a function in parts that falls fast"""
    shape = shape_of(w, f)
    if shape is None:
        return None
    pieces: list[Expr] = []
    for c, terms in shape.kept:
        for t in terms:
            for end, side in ((c.low, -1), (c.high, 1)):
                if end not in (INF, MINUS_INF):
                    pieces.append(product(Int(side), t.c, _growth(t, end), _plain_area(t, end)))
    return neat(expand(evaluated(neat(total(*pieces)))))


def _plain_area(t: Term, a: Expr) -> Expr:
    """The antiderivative of ``x^p e^{\\lambda x}\\cos kx`` at ``a``, without ``e^{\\lambda a}``"""
    assert isinstance(t.p, Int)
    n = t.p.value
    if neat(t.rate) == ZERO and (not t.wave or neat(t.speed) == ZERO):
        return ZERO if t.wave == "sin" else quotient(Pow(a, Int(n + 1)), Int(n + 1))
    real, other = _sum_over_powers(n, t.rate, t.speed, a)
    if not t.wave:
        return real
    c, s = _turned(t, a)
    if t.wave == "cos":
        return total(product(real, c), minus(product(other, s)))
    return total(product(real, s), product(other, c))


# -- short forms -------------------------------------------------------------------------
def written(w: Work, value: Exact, symmetry: str) -> Expr:
    """The value of the transform"""
    if not value.values:
        return ZERO
    try:
        waves = _in_waves(value) if symmetry else None
        out = _in_powers(w, value) if waves is None else _put_speed(w, waves)
    except (NoFormulaError, NotRationalError, TooLongError):
        raise FourierError("fourier-unknown") from None
    out = nice(out, w.s)
    return out if _is_rational_front(w) else nice(with_front(w.front, out), w.s)


def _put_speed(w: Work, e: Expr) -> Expr:
    return fold(_inner_tidied(substitute(e, {S: w.speed})))


def _inner_tidied(e: Expr) -> Expr:
    """Products and exponents tidied, sums as they are"""
    children = e.children()
    if children:
        new = tuple(_inner_tidied(c) for c in children)
        e = e if new == children else e.rebuild(new)
    return e if isinstance(e, Add) else tidy(e)


def _in_waves(value: Exact) -> Expr | None:
    """With ``\\cos aW`` and ``\\sin aW``, for a transform that is real or ``i`` times real.
    ``S`` stands for ``W`` in the result."""
    numbers = value.numbers
    real: dict[Wave, Quotient] = {}
    other: dict[Wave, Quotient] = {}
    for a, q in value.values.items():
        re, im = _complex(numbers, q)
        sign, place = (-1, a.arg) if isinstance(a, Neg) else (1, a)
        for part, along, across in ((real, re, im), (other, im, numbers.negative(re))):
            if along.top:  # cos
                add_to(numbers, part, _wave("cos", place), along)
            if across.top and place != ZERO:  # sin
                turned = across if sign > 0 else numbers.negative(across)
                add_to(numbers, part, _wave("sin", place), turned)
    if real and other:
        return None
    if not real and not other:
        return ZERO
    out = _over_one_line(formula(numbers, real or other))
    return out if real else _with_i(out)


def _with_i(e: Expr) -> Expr:
    if isinstance(e, Neg):
        return Neg(_with_i(e.arg))
    if isinstance(e, Frac):
        return Frac(product(e.num, I) if e.num != ONE else I, e.den)
    return product(I, e)


def _wave(fn: str, place: Expr) -> Wave:
    return CONSTANT if place == ZERO else Wave(fn, place)


def _complex(numbers: Numbers, q: Quotient) -> tuple[Quotient, Quotient]:
    """Real and imaginary part of ``R(iW)``"""
    a, b = _split(q.top)
    c, d = _split(q.below)
    size = mpoly.plus(mpoly.product(c, c), mpoly.product(d, d))
    re = mpoly.plus(mpoly.product(a, c), mpoly.product(b, d))
    im = mpoly.plus(mpoly.product(b, c), mpoly.scaled(mpoly.product(a, d), -1))
    return numbers.field.normal(re, size), numbers.field.normal(im, size)


def _split(p: MPoly) -> tuple[MPoly, MPoly]:
    """``A`` and ``B`` with ``P(iW) = A(W) + iB(W)``"""
    signs = (1, 1, -1, -1)
    parts: tuple[MPoly, MPoly] = ({}, {})
    for m, v in p.items():
        parts[m[0] % 2][m] = v * signs[m[0] % 4]
    return parts


@dataclass(frozen=True)
class _Part:
    """``e^{u} e^{-iaW} R(iW)``"""

    at: Expr
    rise: Expr
    q: Quotient


def _in_powers(w: Work, value: Exact) -> Expr:
    """``\\frac{1 - e^{-2i\\omega}}{i\\omega}``"""
    numbers = value.numbers
    order = sorted(value.values, key=lambda a: (isinstance(a, Neg), len(repr(a)), repr(a)))
    parts = [_without_towers(numbers, a, value.values[a]) for a in order]
    turning = fold(tidy(product(I, w.speed)))  # the sign is in the values already
    each = total(*(_delayed(w, p, _fraction_in(numbers, p.q, turning)) for p in parts))
    if len(parts) == 1:
        return each
    one = _over_common(w, numbers, parts, turning)
    return each if _size(each) < _size(one) else one


def _without_towers(numbers: Numbers, a: Expr, q: Quotient) -> _Part:
    """A power of ``e`` that is in every term goes to the exponent."""
    size = numbers.size
    rise: list[Expr] = []
    top, below = q.top, q.below
    for i, (unit, v) in numbers.towers.items():
        up, low = (min(m[i] for m in p) for p in (top, below))
        if len({m[i] for m in top}) > 1:
            up = 0
        if len({m[i] for m in below}) > 1:
            low = 0
        if up or low:
            rise.append(product(num((up - low) * unit), v))
            top = {(*m[:i], m[i] - up, *m[i + 1 : size]): c for m, c in top.items()}
            below = {(*m[:i], m[i] - low, *m[i + 1 : size]): c for m, c in below.items()}
    return _Part(a, neat(total(*rise)) if rise else ZERO, Quotient(top, below))


def _size(e: Expr) -> int:
    return sum(1 for _ in e.walk())


def _delayed(w: Work, p: _Part, e: Expr) -> Expr:
    """``e^{u}e^{-iaW}`` times ``e``"""
    if p.at == ZERO and p.rise == ZERO:
        return e
    turn = [] if p.at == ZERO else [minus(fold(tidy(product(I, p.at, w.speed))))]
    power = Pow(E, total(*([] if p.rise == ZERO else [p.rise]), *turn))
    if isinstance(e, Neg):
        return Neg(_times_power(power, e.arg))
    return _times_power(power, e)


def _times_power(power: Expr, e: Expr) -> Expr:
    if isinstance(e, Frac):
        return quotient(power if e.num == ONE else product(e.num, power), e.den)
    return power if e == ONE else product(e, power)


def _fraction_in(numbers: Numbers, q: Quotient, turning: Expr) -> Expr:
    """``R(iW)``: the denominator keeps ``(2 + i\\omega)^2``"""
    found = numbers.apart(q)
    top = numbers.polynomial(found.top, turning, found.lift)
    return _assembled(numbers.written(found.front), top, numbers.polynomial(found.below, turning))


def _assembled(front: Expr, top: Sequence[Expr], below: Sequence[Expr]) -> Expr:
    sign = isinstance(front, Neg)
    front = front.arg if isinstance(front, Neg) else front
    above, low = (front.num, front.den) if isinstance(front, Frac) else (front, ONE)
    out = quotient(product(above, *map(_plain, top)), product(low, *map(_plain, below)))
    out = signs(fold(out))
    return minus(out) if sign else out


def _plain(e: Expr) -> Expr:
    """``4 - \\omega^2 + i\\omega`` for ``(i\\omega)^2 + i\\omega + 4``"""
    e = fold(e)
    base, n = (e.base, e.exp) if isinstance(e, Pow) and isinstance(e.base, Add) else (e, ONE)
    if not isinstance(base, Add):
        return e
    whole = Add(tuple(tidy(x) for x in base.terms))
    return whole if n == ONE else Pow(whole, n)


def _over_common(w: Work, numbers: Numbers, parts: Sequence[_Part], turning: Expr) -> Expr:
    """All over one denominator: ``\\frac{(1+i\\omega)e^{-i\\omega} - 1}{\\omega^2}``"""
    field = numbers.field
    below = field.one
    for p in parts:
        rest = mpoly.quotient(p.q.below, mpoly.gcd_of([below, p.q.below], [200_000]))
        assert rest is not None
        below = mpoly.product(below, rest)
    tops: list[MPoly] = []
    for p in parts:
        more = mpoly.quotient(below, p.q.below)
        assert more is not None
        tops.append(mpoly.product(p.q.top, more))
    content = _content(tops)
    shared = Quotient(content, field.one)
    lines = [
        _delayed(w, p, _fraction_in(numbers, field.over(Quotient(top, field.one), shared), turning))
        for p, top in zip(parts, tops, strict=True)
    ]
    front = _fraction_in(numbers, Quotient(content, below), turning)
    return _times_sum(front, total(*lines))


def _content(tops: Sequence[MPoly]) -> MPoly:
    """The common divisor, numbers too"""
    common = mpoly.primitive(mpoly.gcd_of(list(tops), [200_000]))[1]
    values = [abs(v) for p in tops for v in (mpoly.quotient(p, common) or {}).values()]
    c = Fraction(gcd(*(v.numerator for v in values)), lcm(*(v.denominator for v in values)))
    return mpoly.scaled(common, c)


def _times_sum(front: Expr, inner: Expr) -> Expr:
    if isinstance(front, Neg):
        return minus(_times_sum(front.arg, inner))
    if isinstance(front, Frac):
        return quotient(inner if front.num == ONE else product(front.num, inner), front.den)
    return inner if front == ONE else product(front, inner)


def _over_one_line(e: Expr) -> Expr:
    """``\\frac{2(1 - \\cos\\omega)}{\\omega^2}`` for two fractions with one denominator"""
    if not isinstance(e, Add):
        return e
    top, below = over_one_line(e)
    if below == ONE:
        return e
    one = _with_common_number(top, below)
    return one if _size(one) <= _size(e) else e


def _with_common_number(top: Expr, below: Expr) -> Expr:
    """``\\frac{2(\\sin\\omega - \\omega\\cos\\omega)}{\\omega^2}``"""
    terms = [split_constant(x, S) for x in terms_of(top)]
    g = gcd(*(_whole_front(c) for c, _ in terms))
    if g > 1 and len(terms) > 1:
        lines = [(tidy(quotient(c, num(g))), x) for c, x in terms]
        top = product(num(g), total(*(product(c, x) if x != ONE else c for c, x in lines)))
    return quotient(top, below)


def _whole_front(c: Expr) -> int:
    out = 1
    for f in factors_of(c.arg if isinstance(c, Neg) else c):
        if isinstance(f, Int):
            out *= abs(f.value)
    return out


__all__ = ["Exact", "area", "exact_value", "written"]
