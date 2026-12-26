r"""Parts of an expression that have no real value.

``\frac{1}{0}``, ``\ln(-1)``, ``\sqrt{-4}`` and ``0^0`` look like numbers and
are none, so a problem with such a part has no answer: ``\int \frac{1}{0} dx``
is not ``\frac{1}{0} x + C``. The rules cannot notice it, because they treat
every part without the variable as a constant.

Each function, quotient, root and power **needs** something of its parts
(:func:`needs`): a logarithm needs a positive number, a quotient a denominator
that is not 0. A part is reported (:func:`undefined_part`) only when its need
fails for every value of its letters, shown by

* the number itself, for a part without letters: exactly when it is rational,
  else its sign from two precisions that agree;
* the exact signs of a polynomial in one letter;
* interval arithmetic over all real values of the letters;
* for "is 0 everywhere", the values at many points, near and far.

Whatever these cannot decide is not reported: a missed part leaves the problem
as it was, a wrong report would refuse a good problem.

With ``i`` in the problem the numbers are complex, and only what has no value
there either is reported (``\frac{1}{0}``, ``\ln 0``).
"""

from __future__ import annotations

import random
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Any, Final, Literal

import mpmath

from incal.algebra import poly
from incal.ir.build import sub
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Int,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import substitute
from incal.verify.evaluate import exact_value, mp_value
from incal.verify.intervals import UnsupportedError, box, enclose, is_analytic, precision
from incal.verify.polynomial import read_polynomial
from incal.verify.signs import between_roots

DIGITS: Final = 30
SMALL: Final = mpmath.mpf(10) ** -15
SCALES: Final = (1, 1, 1000, 10**6)
"""Where "is 0 everywhere" is looked at, on both sides of 0:
``\\sqrt{(x-9)^2} - (9-x)`` is 0 only for ``x \\le 9``."""

Env = Mapping[Sym, Fraction]
Kind = Literal["positive", "not negative", "not zero", "whole"]
Reason = Literal[
    "division",
    "zero-power",
    "log",
    "log-base",
    "root",
    "power",
    "real-power",
    "arcsine",
    "function",
    "factorial",
]
_ANY: Final = frozenset({-1, 0, 1})


@dataclass(frozen=True, slots=True)
class Need:
    """What a node needs of ``expr`` to have a real value. ``complex`` is
    what it needs to have any value."""

    kind: Kind
    expr: Expr
    reason: Reason
    complex: Kind | None = None


@dataclass(frozen=True, slots=True)
class Undefined:
    """``part`` has no real value, because of what it needs of ``inside``."""

    part: Expr
    inside: Expr
    reason: Reason


# -- values of numbers ----------------------------------------------------------------------
def finite_value(e: Expr, env: Env, digits: int = DIGITS) -> Any | None:
    """The finite value of ``e``, which may be a complex number."""
    exact = exact_value(e, env)
    with mpmath.workdps(digits):
        if exact is not None:
            return mpmath.mpf(exact.numerator) / exact.denominator
        v = mp_value(e, {s: mpmath.mpf(x.numerator) / x.denominator for s, x in env.items()})
    return v if v is not None and mpmath.isfinite(v) else None


def is_zero(e: Expr, env: Env) -> bool:
    """``\\cos\\frac{\\pi}{2}`` is ``10^{-31}`` with 30 digits and much less
    with 60; a small number such as ``e^{-100}`` keeps its size. With 30
    digits ``\\sqrt{2}\\sqrt{3} - \\sqrt{6}`` is 0, and ``10^{-62}`` with 60:
    then 90 digits decide."""
    exact = exact_value(e, env)
    if exact is not None:
        return exact == 0
    v = finite_value(e, env)
    if v is None or abs(v) > SMALL:
        return False
    for digits in (2 * DIGITS, 3 * DIGITS):
        sharp = finite_value(e, env, digits)
        if sharp is None:
            return False
        if sharp == 0 or v != 0:
            return bool(sharp == 0 or abs(sharp) < SMALL * abs(v))
        v = sharp
    return False


def _number_signs(e: Expr) -> frozenset[int]:
    """The sign of a number, every sign when it cannot be told."""
    q = exact_value(e, {})
    if q is not None:
        return frozenset({(q > 0) - (q < 0)})
    if is_zero(e, {}):
        return frozenset({0})
    v, sharp = finite_value(e, {}), finite_value(e, {}, 2 * DIGITS)
    if v is None or sharp is None or mpmath.im(sharp) != 0 or sharp == 0:
        return _ANY
    if abs(v - sharp) > SMALL * abs(sharp):
        return _ANY
    return frozenset({1 if sharp > 0 else -1})


# -- signs for every value of the letters --------------------------------------------------------
def signs(e: Expr) -> frozenset[int]:
    """The signs ``e`` can have where it has a value: never one too few."""
    letters = e.free_symbols()
    if not letters:
        return _number_signs(e)
    if zero_everywhere(e):
        return frozenset({0})
    if len(letters) == 1:
        p = read_polynomial(e, next(iter(letters)))
        if p:
            return _polynomial_signs(p)
    return _enclosed_signs(e)


def _polynomial_signs(p: poly.Poly) -> frozenset[int]:
    roots = poly.count_real_roots(p)
    if roots == 0:
        return frozenset({1 if p[0] > 0 else -1})
    # a sign change is a root of odd order
    if _odd_order_roots(p):
        return _ANY
    return frozenset({0, 1 if p[-1] > 0 else -1})


def _odd_order_roots(p: poly.Poly) -> int:
    """How many real roots of ``p`` have an odd order: ``p`` has as many
    roots of order at least ``k`` as its ``k``-th repeated factor."""
    counts = []
    while len(p) > 1:
        counts.append(poly.count_real_roots(p))
        p = poly.gcd(p, poly.derivative(p))
    counts.append(0)
    return sum(counts[k] - counts[k + 1] for k in range(0, len(counts) - 1, 2))


def _enclosed_signs(e: Expr) -> frozenset[int]:
    """From the values of ``e`` when every letter runs through all real
    numbers, each time it occurs on its own."""
    t = Sym("t")
    with precision():
        try:
            v = enclose(_ranged(e, t), t, box(None, None))
        except (UnsupportedError, ArithmeticError, ValueError):
            return _ANY
        if v is None:
            return _ANY
        lo, hi = mpmath.mpf(v.a), mpmath.mpf(v.b)
    if lo > 0 or hi < 0:
        return frozenset({1 if lo > 0 else -1})
    return _ANY - {s for s, off in ((-1, lo >= 0), (1, hi <= 0)) if off}


_RANGES: Final = frozenset({"ln", "log", "tan", "cot", "arcosh", "artanh"})
"""Functions defined on a part of the real line whose values are taken as
any number."""


def _ranged(e: Expr, t: Sym) -> Expr:
    """``e`` with every letter as ``t``, and the parts that are not defined
    for every ``t`` as something with at least their values: ``t^2`` for
    ``\\sqrt{u}``, ``t`` for ``\\ln u``."""
    if isinstance(e, Sym):
        return t
    if not e.free_symbols():
        return e
    index = rational_value(e.index) if isinstance(e, Root) else None
    exponent = rational_value(e.exp) if isinstance(e, Pow) else None
    if (index is not None and index.denominator == 1 and index % 2 == 0) or (
        exponent is not None and exponent.denominator > 1
    ):
        return Pow(t, Int(2))
    if isinstance(e, Apply):
        if e.fn in _RANGES:
            return t
        if e.fn in ("arcsin", "arccos"):
            bound = Apply("arctan", (t,))
            return bound if e.fn == "arcsin" else sub(Apply("arccos", (Int(0),)), bound)
    return e.rebuild(tuple(_ranged(c, t) for c in e.children()))


def zero_everywhere(e: Expr) -> bool:
    """``x - x`` and ``\\sin^2 x + \\cos^2 x - 1``: 0 at every point looked
    at. (An absolute value can be 0 on one side only: never reported.)"""
    if not e.free_symbols():
        return is_zero(e, {})
    return is_analytic(e) and all(is_zero(e, env) for env in _places(e))


def never_real(e: Expr) -> bool:
    """An answer with ``i`` that is not a real number at any point looked at:
    ``i|a|``, but not ``\\frac{1+i}{i} + i``."""
    if not is_complex(e):
        return False
    places = list(_places(e)) if e.free_symbols() else [{}]
    values = [v for env in places if (v := finite_value(e, env)) is not None]
    return bool(values) and all(abs(mpmath.im(v)) > SMALL * abs(v) for v in values)


def _places(e: Expr) -> Iterator[dict[Sym, Fraction]]:
    """Values for the letters of ``e``, near and far, on both sides of 0."""
    letters = sorted(e.free_symbols(), key=lambda s: (s.name, s.domain.value))
    rng = random.Random(f"zero {canonical_key(e)}")
    for scale in SCALES:
        env = {s: _place(rng, s) * scale for s in letters}
        yield env
        yield {s: v if s.domain in _SIGNED else -v for s, v in env.items()}


_SIGNED: Final = (Domain.POSITIVE, Domain.NEGATIVE, Domain.INTEGER, Domain.NATURAL)
"""Letters whose values are not turned to the other side of 0."""


def _place(rng: random.Random, s: Sym) -> Fraction:
    if s.domain in (Domain.INTEGER, Domain.NATURAL):
        return Fraction(rng.randint(1, 12))
    v = Fraction(rng.randint(7, 40), rng.choice((7, 9, 11)))
    return -v if s.domain is Domain.NEGATIVE else v


# -- what each node needs ------------------------------------------------------------------------
_CIRCULAR: Final = {"tan": "cos", "sec": "cos", "cot": "sin", "csc": "sin"}


def needs(n: Expr) -> Iterator[Need]:
    """What ``n`` needs of its own parts to have a real value."""
    if isinstance(n, Frac):
        yield Need("not zero", n.den, "division", "not zero")
    elif isinstance(n, Pow):
        yield from _power_needs(n)
    elif isinstance(n, Root):
        index = rational_value(n.index)
        if index is not None and index.denominator == 1 and index % 2 == 0:
            yield Need("not negative", n.radicand, "root")
    elif isinstance(n, Apply):
        yield from _function_needs(n)


def _power_needs(n: Pow) -> Iterator[Need]:
    q = rational_value(n.exp)
    if q is None:
        if n.exp.free_symbols():
            return  # (-1)^n has values, and x^x for x > 0
        below = signs(n.exp) == {-1}
        if below or 1 in signs(n.exp):
            kind: Kind = "positive" if below else "not negative"
            yield Need(kind, n.base, "real-power", "not zero" if below else None)
    elif q == 0:
        yield Need("not zero", n.base, "zero-power", "not zero")
    elif q.denominator == 1:
        if q < 0:
            yield Need("not zero", n.base, "division", "not zero")
    else:
        if q < 0:
            yield Need("not zero", n.base, "division", "not zero")
        reason: Reason = "power" if q.denominator % 2 else "root"
        yield Need("not negative", n.base, reason)


def _function_needs(n: Apply) -> Iterator[Need]:
    fn, u = n.fn, n.args[-1]
    one = Int(1)
    if fn == "ln":
        yield Need("positive", u, "log", "not zero")
    elif fn == "log":
        base = n.args[0]
        yield Need("positive", base, "log-base", "not zero")
        yield Need("not zero", sub(base, one), "log-base", "not zero")
        yield Need("positive", u, "log", "not zero")
    elif fn in _CIRCULAR:
        yield Need("not zero", Apply(_CIRCULAR[fn], n.args), "function", "not zero")
    elif fn in ("coth", "csch", "Ei"):
        yield Need("not zero", u, "function", "not zero")
    elif fn in ("arcsin", "arccos"):
        yield Need("not negative", sub(one, u), "arcsine")
        yield Need("not negative", Add((one, u)), "arcsine")
    elif fn in ("arcsec", "arccsc"):
        yield Need("not negative", sub(Pow(u, Int(2)), one), "function", None)
    elif fn == "arcosh":
        yield Need("not negative", sub(u, one), "function")
    elif fn == "artanh":
        yield Need("positive", sub(one, u), "function", "not zero")
        yield Need("positive", Add((one, u)), "function", "not zero")
    elif fn in ("Ci", "Chi"):
        yield Need("positive", u, "function", "not zero")
    elif fn == "li":
        yield Need("not negative", u, "function")
        yield Need("not zero", sub(u, one), "function", "not zero")
    elif fn == "factorial":
        yield Need("whole", u, "factorial", "whole")


def _fails(need: Need, *, in_complex: bool, points: bool) -> bool:
    """The need is not met, whatever the letters are. ``\\sqrt{-x^2}`` is
    real at ``x = 0`` only: that is enough with ``points``."""
    kind = need.complex if in_complex else need.kind
    if kind is None:
        return False
    if kind == "whole":
        q = None if need.expr.free_symbols() else exact_value(need.expr, {})
        return q is not None and (q < 0 or q.denominator != 1)
    if kind == "not zero":
        return zero_everywhere(need.expr)
    possible = signs(need.expr)
    if kind == "positive":
        return 1 not in possible
    return possible == {-1} or (possible == {-1, 0} and not points and is_analytic(need.expr))


def is_complex(e: Expr) -> bool:
    """The problem is about complex numbers: it has ``i`` in it."""
    return any(
        (isinstance(n, Const) and n.kind is ConstKind.I)
        or (isinstance(n, Sym) and n.domain is Domain.COMPLEX)
        for _, n in e.walk()
    )


def undefined_part(
    e: Expr, *, functions: bool = False, points: bool = False, in_complex: bool | None = None
) -> Undefined | None:
    """The first part of ``e`` that has no real value: a number such as
    ``\\ln(-1)``, or anything over 0. With ``functions`` also a function
    that is real on no interval, such as ``\\ln(-1-x^2)`` and
    ``\\sqrt{-x^2}``; with ``points`` only one that is real nowhere.
    ``in_complex``: a value that is not real will do, by default when there
    is an ``i`` in ``e``."""
    anywhere = is_complex(e) if in_complex is None else in_complex

    def search(n: Expr) -> Undefined | None:
        for child in n.children():
            found = search(child)
            if found is not None:
                return found
        for need in needs(n):
            number = not need.expr.free_symbols()
            if not (number or functions or need.kind == "not zero"):
                continue
            if _fails(need, in_complex=anywhere, points=points):
                return Undefined(n, need.expr, need.reason)
        return None

    return search(e)


def never_together(e: Expr) -> tuple[Expr, ...] | None:
    """Parts of a function of one letter that are real on no common
    interval: ``\\sqrt{x-2}`` and ``\\sqrt{1-x}``. Exact, for conditions on
    polynomials (others are left out, which can only miss such parts)."""
    letters = e.free_symbols()
    if len(letters) != 1 or is_complex(e):
        return None
    found: dict[Expr, list[poly.Poly]] = {}
    for n in dict.fromkeys(n for _, n in e.walk()):
        for need in needs(n):
            if need.kind in ("positive", "not negative"):
                p = read_polynomial(need.expr, letters[0])
                if p and len(p) > 1:
                    found.setdefault(n, []).append(p)
    for few in (*combinations(found, 2), tuple(found)):
        if len(few) > 1 and not _somewhere_positive([p for n in few for p in found[n]]):
            return few
    return None


def _somewhere_positive(ps: list[poly.Poly]) -> bool:
    """All of ``ps`` are positive at once on some interval: looked at once
    between every two neighbours among all their roots."""
    product: poly.Poly = (Fraction(1),)
    for p in ps:
        product = poly.mul(product, p)
    return any(all(poly.value(p, t) > 0 for p in ps) for t in between_roots(product))


def undefined_at(e: Expr, place: Mapping[Sym, Expr]) -> Undefined | None:
    """The first part of ``e`` without a real value once numbers are put in
    for the letters: ``\\ln x`` at ``x = -1``."""
    numbers: dict[Expr, Expr] = dict(place.items())
    return undefined_part(substitute(e, numbers))


INSIDE: Final = 32
"""Places looked at between the bounds of an integral."""
OUTWARD: Final = tuple(Fraction(2) ** k for k in range(-6, 21))
"""How far from a finite bound, or from 0, when a bound is infinite."""


def undefined_between(f: Expr, x: Sym, a: Expr, b: Expr) -> Undefined | None:
    """The first part of ``f`` without a real value on an interval between
    ``a`` and ``b``, by interval arithmetic: ``\\ln x`` between -2 and -1.
    ``None`` as well when a short interval was missed."""
    parts = [
        (n, need)
        for _, n in f.walk()
        for need in needs(n)
        if need.kind in ("positive", "not negative") and need.expr.free_symbols() == (x,)
    ]
    if not parts or is_complex(f):
        return None
    places = _inside(a, b)
    with precision():
        for n, need in parts:
            if any(_negative_on(need.expr, x, lo, hi) for lo, hi in places):
                return Undefined(n, need.expr, need.reason)
    return None


def _negative_on(u: Expr, x: Sym, lo: Fraction, hi: Fraction) -> bool:
    try:
        v = enclose(u, x, box(lo, hi))
    except (UnsupportedError, ArithmeticError, ValueError):
        return False
    return v is not None and bool(mpmath.mpf(v.b) < 0)


def _inside(a: Expr, b: Expr) -> list[tuple[Fraction, Fraction]]:
    """Short intervals between the numbers ``a`` and ``b``."""
    ends = [_bound(a), _bound(b)]
    if None in ends:
        return []
    low, high = sorted(v for v in ends if v is not None)
    if low == high:
        return []
    if mpmath.isinf(low) or mpmath.isinf(high):
        start = Fraction(0)
        if not (mpmath.isinf(low) and mpmath.isinf(high)):
            start = _fraction(high if mpmath.isinf(low) else low)
        right = [(start + t, start + t + t / 64) for t in OUTWARD if mpmath.isinf(high)]
        left = [(start - t - t / 64, start - t) for t in OUTWARD if mpmath.isinf(low)]
        return [*right, *left]
    start, cell = _fraction(low), (_fraction(high) - _fraction(low)) / INSIDE
    middle = Fraction(3, 8), Fraction(5, 8)
    return [(start + cell * (i + middle[0]), start + cell * (i + middle[1])) for i in range(INSIDE)]


def _bound(e: Expr) -> Any | None:
    """The value of a bound, which can be infinite."""
    if e.free_symbols():
        return None
    with mpmath.workdps(DIGITS):
        v = mp_value(e, {})
    return None if v is None or mpmath.im(v) != 0 else mpmath.re(v)


def _fraction(v: Any) -> Fraction:
    sign, man, exp, _ = mpmath.mpf(v)._mpf_
    q = Fraction(int(man)) * Fraction(2) ** exp
    return Fraction(-q if sign else q)


__all__ = [
    "Need",
    "Undefined",
    "finite_value",
    "is_complex",
    "is_zero",
    "needs",
    "never_real",
    "never_together",
    "signs",
    "undefined_at",
    "undefined_between",
    "undefined_part",
    "zero_everywhere",
]
