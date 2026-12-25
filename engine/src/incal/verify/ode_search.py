r"""Numbers for :mod:`incal.verify.ode_solutions`: polynomials through values,
zeros of a function on an interval, and an expression solved for a letter."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from fractions import Fraction
from functools import cache
from itertools import pairwise
from operator import is_
from typing import Final

import mpmath

from incal.core.steps import VStatus
from incal.ir.build import add, frac, mul, neg, num, power, sub
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Integral,
    Mul,
    Neg,
    Pow,
    Rat,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.check import equivalent
from incal.verify.evaluate import Mpc
from incal.verify.intervals import UnsupportedError
from incal.verify.odes import affine_root

_FAR: Final = tuple(Fraction(3, 2) ** k * 10 for k in range(1, 30))
GRID: Final = (
    *(-q for q in reversed(_FAR)),
    *(Fraction(k, 4) for k in range(-40, 41)),
    *_FAR,
)
"""The places between which zeros are looked for: close together from -10 to 10, up to
about a million outside."""
ASIDE: Final = mpmath.mpf(10) ** -6
TINY: Final = mpmath.mpf(10) ** -30
LOWEST_STEPS: Final = 130
EDGE_STEPS: Final = 24
NARROW: Final = mpmath.mpf(10) ** -12
STEEP: Final = 10**6
"""A change of sign on an interval as short as ``NARROW`` is a pole when both values are
this many times the ones at the start: at a zero they get small."""
EARLY: Final = 14
"""The steps after which a double zero is much closer than at the start."""
FITS: Final = 24
"""Parabolas until a double zero is found, or not."""
_PI: Final = Const(ConstKind.PI)
Function = Callable[[Mpc], Mpc | None]


def to_mp(q: Fraction) -> Mpc:
    return mpmath.mpf(q.numerator) / q.denominator


# -- polynomials -----------------------------------------------------------------------------------
@cache
def _interpolation(n: int) -> tuple[tuple[Fraction, ...], ...]:
    """Row ``k``: the coefficients, highest first, of the polynomial that is 1 at
    ``k`` and 0 at the other places ``0, …, n``."""
    rows = []
    for k in range(n + 1):
        line = [Fraction(1)]
        for j in range(n + 1):
            if j != k:  # times (x - j)/(k - j)
                above, below = [*line, Fraction(0)], [Fraction(0), *line]
                line = [(a - j * b) / (k - j) for a, b in zip(above, below, strict=True)]
        rows.append(tuple(line))
    return tuple(rows)


def polynomial(values: Sequence[Mpc]) -> list[Mpc] | None:
    """The coefficients, highest first, of the polynomial of degree at most
    ``len(values) - 2`` with these values at ``0, 1, …``; None if there is none."""
    n = len(values)
    rows = _interpolation(n - 1)
    found = [
        mpmath.fsum(v * to_mp(row[i]) for v, row in zip(values, rows, strict=True))
        for i in range(n)
    ]
    tiny = mpmath.mpf(10) ** -15 * max(1, *(abs(v) for v in values))
    if abs(found[0]) > tiny:
        return None
    while found and abs(found[0]) <= tiny:
        found.pop(0)
    return found


def roots(coefficients: Sequence[Mpc]) -> tuple[Mpc, ...]:
    """All roots, the complex ones too."""
    if len(coefficients) < 2:
        return ()
    if not coefficients[-1] or abs(coefficients[-1]) < TINY * max(map(abs, coefficients)):
        return (*roots(coefficients[:-1]), mpmath.mpf(0))
    if len(coefficients) == 2:
        return (-coefficients[1] / coefficients[0],)
    if len(coefficients) == 3:
        a, b, c = coefficients
        root = mpmath.sqrt(b * b - 4 * a * c)
        return ((-b - root) / (2 * a), (-b + root) / (2 * a))
    for steps, more in ((200, 100), (1000, 600)):  # roots that are the same are found slowly
        try:
            return tuple(mpmath.polyroots(list(coefficients), maxsteps=steps, extraprec=more))
        except mpmath.libmp.NoConvergence:
            continue
    raise UnsupportedError("roots that were not found")


def discriminant(coefficients: Sequence[Mpc]) -> Mpc:
    """0 where two roots of degree 2 or 3 are the same; much faster than the roots."""
    if len(coefficients) == 3:
        a, b, c = coefficients
        return b * b - 4 * a * c
    a, b, c, d = coefficients
    return 18 * a * b * c * d - 4 * (b**3 * d + a * c**3) + (b * c) ** 2 - 27 * (a * d) ** 2


def real_roots(coefficients: Sequence[Mpc]) -> tuple[Mpc, ...]:
    tiny = mpmath.mpf(10) ** -12
    found = roots(coefficients)
    return tuple(mpmath.re(r) for r in found if abs(mpmath.im(r)) <= tiny * max(1, abs(r)))


# -- zeros -----------------------------------------------------------------------------------------
def zeros(g: Function) -> list[Mpc]:
    """Zeros of ``g`` at the places of the grid and between them: where the sign
    changes, or ``|g|`` falls at one place and rises at the next (a double zero, or two
    zeros between the places). Where ``g`` ends between two places, as
    ``\\sqrt{332 - y^2} - 2`` does close to 18.2, the last place with a value is one more."""
    places = [to_mp(q) for q in GRID]
    values = [g(y) for y in places]
    tiny = mpmath.mpf(10) ** -18
    found = [y for y, v in zip(places, values, strict=True) if v is not None and abs(v) < tiny]
    ends: list[tuple[Mpc, Mpc | None]] = []
    for y, v in zip(places, values, strict=True):
        if v is not None and abs(v) < tiny:  # look on both sides of a zero on the grid
            ends += [(y - ASIDE, g(y - ASIDE)), (y, None), (y + ASIDE, g(y + ASIDE))]
        else:
            ends.append((y, v))
    ends = _with_edges(g, ends)
    falls = [None if v is None else _falls(g, y, v) for y, v in ends]
    for (a, va), (b, vb), here, there in zip(ends, ends[1:], falls, falls[1:], strict=False):
        if va is None or vb is None:
            continue
        if va * vb < 0:
            place = _bisect(g, a, b, va)
            found += [] if place is None else [place]
        elif here and there is False:
            found += _lowest(g, a, b)
    return found


def _with_edges(g: Function, ends: list[tuple[Mpc, Mpc | None]]) -> list[tuple[Mpc, Mpc | None]]:
    """The places, and those at which ``g`` stops to have a value."""
    out = ends[:1]
    for (a, va), (b, vb) in pairwise(ends):
        if (va is None) != (vb is None) and b - a > 2 * ASIDE:
            inside, outside, v = (a, b, va) if vb is None else (b, a, vb)
            for _ in range(EDGE_STEPS):
                m = (inside + outside) / 2
                w = g(m)
                if w is None:
                    outside = m
                else:
                    inside, v = m, w
            out.append((inside, v))
        out.append((b, vb))
    return out


def _falls(g: Function, y: Mpc, v: Mpc) -> bool:
    """``|g|`` gets smaller to the right of ``y``."""
    after = g(y + ASIDE / 16)
    if after is not None:
        return bool(abs(after) < abs(v))
    before = g(y - ASIDE / 16)
    return before is not None and bool(abs(before) > abs(v))


def _bisect(g: Function, a: Mpc, b: Mpc, va: Mpc) -> Mpc | None:
    """The place of the change of sign, None at a pole: two steps with a secant
    (Illinois method), then one that halves the interval."""
    vb = g(b)
    if vb is None:
        return None
    first, tiny = max(abs(va), abs(vb)), mpmath.mpf(10) ** -40
    at_a, at_b = abs(va), abs(vb)
    m, size, moved = a, abs(va), 0
    for i in range(480):
        m = (a + b) / 2 if i % 3 == 2 else (a * vb - b * va) / (vb - va)
        v = g(m)
        if v is None:
            return None
        size = abs(v)
        if size <= first * tiny:
            return m
        if v * va > 0:
            a, va, vb = m, v, vb / 2 if moved == 1 else vb
            at_a, moved = size, 1
        else:
            b, vb, va = m, v, va / 2 if moved == 2 else va
            at_b, moved = size, 2
        if min(at_a, at_b) > STEEP * first and abs(b - a) <= NARROW * max(1, abs(m)):
            return None
        if abs(b - a) <= tiny * max(1, abs(m)):
            break
    return m if size < first * mpmath.mpf(10) ** -12 else None


def _lowest(g: Function, a: Mpc, b: Mpc) -> list[Mpc]:
    """A double zero between ``a`` and ``b``, or two zeros close to each other. A
    double zero shows half of the digits only, so twice as many are used."""
    with mpmath.workdps(2 * mpmath.mp.dps):
        return _golden_sections(g, a, b)


def _golden_sections(g: Function, a: Mpc, b: Mpc) -> list[Mpc]:
    r = (mpmath.sqrt(5) - 1) / 2
    left, right, at_left, at_right = a, b, g(a), g(b)
    u, v = b - r * (b - a), a + r * (b - a)
    gu, gv = g(u), g(v)
    first: Mpc | None = None
    for i in range(LOWEST_STEPS):
        if gu is None or gv is None or at_left is None or at_right is None:
            return []
        for m, gm in ((u, gu), (v, gv)):
            if gm * at_left < 0:  # the other sign here: a zero on either side
                ends = (_bisect(g, left, m, at_left), _bisect(g, right, m, at_right))
                return [z for z in ends if z is not None]
        first = abs(gu) + abs(gv) if first is None else first
        if i == EARLY:
            if abs(gu) + abs(gv) > first / 20:
                return []  # the lowest value is not 0
            place = _vertex(g, (left, right), (u, gu), (v, gv), first)
            if place is not None:
                return [place]
        if abs(gu) < abs(gv):
            b, v, gv = v, u, gu
            u = b - r * (b - a)
            gu = g(u)
        else:
            a, u, gu = u, v, gv
            v = a + r * (b - a)
            gv = g(v)
    known = [abs(w) for w in (gu, gv) if w is not None]
    small = first is not None and known and min(known) <= first * mpmath.mpf(10) ** -30
    return [u] if small else []


def _vertex(
    g: Function, ends: tuple[Mpc, Mpc], one: tuple[Mpc, Mpc], two: tuple[Mpc, Mpc], first: Mpc
) -> Mpc | None:
    """A double zero as the lowest place of parabolas through three points, which gets close to
    it much faster than sections. None when it does not get there."""
    middle = (one[0] + two[0]) / 2
    value = g(middle)
    if value is None:
        return None
    points = [one, (middle, value), two]
    enough = first * mpmath.mpf(10) ** -50
    for _ in range(FITS):
        points.sort(key=lambda p: abs(p[1]))
        (a, va), (b, vb), (c, vc) = points
        p, q = (b - a) * (va - vc), (c - a) * (va - vb)
        if p == q:
            return None
        m = a + ((b - a) * p - (c - a) * q) / (2 * (p - q))
        value = g(m) if ends[0] < m < ends[1] else None
        if value is None or value * va < 0:
            return None
        if abs(value) <= enough:
            return m
        points[2] = (m, value)
    return None


def nearest(g: Function, y0: Mpc, h: Mpc) -> Mpc | None:
    """The zero of ``g`` next to ``y0``, at most ``1024 h`` away."""
    v = g(y0)
    if v is not None and abs(v) < mpmath.mpf(10) ** -25:
        return y0
    for reach in (4, 64, 1024):
        a, b = y0 - reach * h, y0 + reach * h
        va, vb = g(a), g(b)
        if va is None or vb is None:
            continue
        if va * vb < 0:
            return _bisect(g, a, b, va)
        found = _lowest(g, a, b)
        if len(found) == 1:
            return found[0]
    return None


# -- shorter expressions ---------------------------------------------------------------------------
def shorter(e: Expr) -> Expr:
    """``e`` without the ``1 \\cdot u``, ``u + 0``, ``u^1`` and ``0 \\cdot u`` of derivatives by the
    rules. It has a value for the same numbers as ``e``, and the same one: ``0 \\cdot u`` stays
    when ``u`` can be without a value."""
    parts = e.children()
    if not parts or isinstance(e, Integral):
        return e
    new = [shorter(p) for p in parts]
    match e:
        case Neg():
            v = rational_value(new[0])
            return new[0].arg if isinstance(new[0], Neg) else neg(new[0]) if v is None else num(-v)
        case Add():
            return _with_one_number(new, Fraction(0))
        case Mul():
            return _with_one_number(new, Fraction(1))
        case Frac() if new[1] == Int(1):
            return new[0]
        case Pow() if new[1] == Int(1):
            return new[0]
        case _:
            return e if all(map(is_, parts, new)) else e.rebuild(tuple(new))


def _with_one_number(parts: Sequence[Expr], nothing: Fraction) -> Expr:
    """The sum (for 0) or product (for 1) of the parts, with their numbers as one"""
    number, others = nothing, []
    for p in parts:
        v = rational_value(p)
        if v is None:
            others.append(p)
        else:
            number = number * v if nothing else number + v
    if nothing and number == 0 and all(map(_always_has_a_value, others)):
        return Int(0)
    if number != nothing or not others:
        others.append(num(number))
    if len(others) == 1:
        return others[0]
    return Mul(tuple(others)) if nothing else Add(tuple(others))


def _always_has_a_value(e: Expr) -> bool:
    """Sums and products of letters and numbers have one."""
    return all(
        isinstance(n, (Sym, Int, Rat, Add, Mul, Neg))
        or (isinstance(n, Pow) and isinstance(n.exp, Int) and n.exp.value > 0)
        for _, n in e.walk()
    )


# -- solving for a letter --------------------------------------------------------------------------
def isolate(e: Expr, c: Sym, target: Expr) -> tuple[Expr, ...]:
    """The values of ``c`` for which ``e = target``."""
    if e == c:
        return (target,)
    kids = [k for k in e.children() if not k.free_of(c)]
    if len(kids) == 1:
        step = _undo(e, kids[0], target)
        if step is not None:
            return tuple(v for t in step for v in isolate(kids[0], c, t))
    gap = sub(mul(target, e.den), e.num) if isinstance(e, Frac) else sub(e, target)
    line = affine_root(gap, c)
    if line is not None:
        return (line,)
    return _quadratic(cleared(gap, c), c)


def only_value(e: Expr, c: Sym, target: Expr) -> Expr | None:
    """The only ``c`` with ``e = target``, when ``e`` takes every value once: ``e^{x - y}`` for
    ``\\ln c = x - y``. The value may have to be tested, as for ``\\sqrt c = -1``."""
    if e == c:
        return target
    kids = [k for k in e.children() if not k.free_of(c)]
    if len(kids) != 1:
        return None
    if isinstance(e, Apply):
        once = e.fn in {"ln", "exp"}
    elif isinstance(e, Pow):
        once = e.exp is kids[0] and (e.base == Const(ConstKind.E) or isinstance(e.base, Int))
    else:
        once = isinstance(e, (Neg, Add, Mul, Frac, Root))
    step = _undo(e, kids[0], target) if once else None
    return None if step is None or len(step) != 1 else only_value(kids[0], c, step[0])


def cleared(e: Expr, c: Sym) -> Expr:
    """``e`` without denominators, and without a square root around ``c``. It is 0
    wherever ``e`` is; for the other sign of the root it can be 0 in more places."""
    return _without_root(_over_one_line(e)[0], c)


def _over_one_line(e: Expr) -> tuple[Expr, Expr]:
    """Numerator and denominator: ``C^2 x + 1 - Cy`` and ``C`` for ``Cx + \\frac{1}{C} - y``."""
    if isinstance(e, Neg):
        a, b = _over_one_line(e.arg)
        return neg(a), b
    if isinstance(e, Frac):
        (a, b), (c, d) = _over_one_line(e.num), _over_one_line(e.den)
        return _times(a, d), _times(b, c)
    if isinstance(e, (Add, Mul)):
        parts = [_over_one_line(k) for k in e.children()]
        below = [b for _, b in parts]
        if isinstance(e, Mul):
            return _times(*(a for a, _ in parts)), _times(*below)
        above = [_times(a, *below[:i], *below[i + 1 :]) for i, (a, _) in enumerate(parts)]
        return add(*above), _times(*below)
    return e, Int(1)


def _times(*factors: Expr) -> Expr:
    return mul(*[f for f in factors if f != Int(1)] or [Int(1)])


def _without_root(e: Expr, c: Sym) -> Expr:
    """``(Cx - y)^2 - (1 + C^2)`` for ``Cx - y + \\sqrt{1 + C^2}``: 0 where this is 0, and also
    for the other sign of the root."""
    found = [n for _, n in e.walk() if isinstance(n, Root) and not n.free_of(c)]
    roots_ = tuple(dict.fromkeys(found))
    if len(roots_) != 1 or rational_value(roots_[0].index) != 2:
        return e
    r = Sym("r#root")
    flat = substitute(e, {roots_[0]: r})
    at = [substitute(flat, {r: Int(k)}) for k in (0, 1)]
    slope = sub(at[1], at[0])
    if equivalent(flat, add(at[0], mul(slope, r))).status not in (VStatus.PASSED, VStatus.NUMERIC):
        return e
    return sub(power(at[0], 2), mul(power(slope, 2), roots_[0].radicand))


def _quadratic(e: Expr, c: Sym) -> tuple[Expr, ...]:
    """The roots of a polynomial of degree 2 in ``c``."""
    at = [substitute(e, {c: Int(k)}) for k in (0, 1, -1)]
    a = frac(sub(add(at[1], at[2]), mul(Int(2), at[0])), Int(2))
    b = frac(sub(at[1], at[2]), Int(2))
    whole = add(mul(a, power(c, 2)), mul(b, c), at[0])
    if equivalent(e, whole).status not in (VStatus.PASSED, VStatus.NUMERIC):
        raise UnsupportedError("a constant that is not solved for")
    root = Root(sub(power(b, 2), mul(Int(4), a, at[0])))
    return tuple(frac(add(neg(b), s), mul(Int(2), a)) for s in (root, neg(root)))


def _undo(e: Expr, inner: Expr, t: Expr) -> tuple[Expr, ...] | None:
    """The values of ``inner`` for which ``e = t``."""
    if isinstance(e, Neg):
        return (neg(t),)
    if isinstance(e, Add):
        return (sub(t, add(*[k for k in e.terms if k is not inner])),)
    if isinstance(e, Mul):
        return (frac(t, mul(*[k for k in e.factors if k is not inner])),)
    if isinstance(e, Frac):
        return (mul(t, e.den),) if e.num is inner else (frac(e.num, t),)
    if isinstance(e, Root):
        return (Pow(t, e.index),)
    if isinstance(e, Pow):
        return _undo_power(e, inner, t)
    if isinstance(e, Apply) and len(e.args) == 1:
        return _undo_function(e.fn, t)
    return None


def _undo_power(e: Pow, inner: Expr, t: Expr) -> tuple[Expr, ...] | None:
    if e.exp is inner:
        return (frac(Apply("ln", (t,)), Apply("ln", (e.base,))),)
    q = rational_value(e.exp)
    if q is None or q == 0:
        return None
    if q < 0:
        t, q = frac(Int(1), t), -q
    back = Root(t, Int(q.numerator)) if q.numerator > 1 else t
    if q.denominator > 1:
        back = power(back, q.denominator)
    return (back, neg(back)) if q.numerator % 2 == 0 else (back,)


def _undo_function(fn: str, t: Expr) -> tuple[Expr, ...] | None:
    def of(name: str, u: Expr) -> Expr:
        return Apply(name, (u,))

    one = Int(1)
    values: dict[str, tuple[Expr, ...]] = {
        "exp": (of("ln", t),),
        "ln": (of("exp", t),),
        "tan": (of("arctan", t),),
        "arctan": (of("tan", t),),
        "cot": (of("arctan", frac(one, t)),),
        "sin": (of("arcsin", t), sub(_PI, of("arcsin", t))),
        "cos": (of("arccos", t), neg(of("arccos", t))),
        "arcsin": (of("sin", t),),
        "arccos": (of("cos", t),),
        "abs": (t, neg(t)),
        "sinh": (of("ln", add(t, Root(add(power(t, 2), one)))),),
        "cosh": tuple(
            of("ln", add(t, r))
            for r in (Root(sub(power(t, 2), one)), neg(Root(sub(power(t, 2), one))))
        ),
        "tanh": (frac(of("ln", frac(add(one, t), sub(one, t))), Int(2)),),
    }
    return values.get(fn)


def critical(e: Expr, *, soft: bool = True) -> tuple[Expr, ...]:
    """What must not be 0 in ``e``: denominators and arguments of logarithms; with
    ``soft`` also the radicands, where ``e`` has a value but no derivative."""
    out: list[Expr] = []
    for _, n in e.walk():
        if isinstance(n, Frac):
            out.append(n.den)
        elif isinstance(n, Root):
            out += [n.radicand] if soft else []
        elif isinstance(n, Pow):
            q = rational_value(n.exp)
            if q is None or q < 0 or (soft and q.denominator > 1):
                out.append(n.base)
        elif isinstance(n, Apply) and n.fn in ("ln", "log"):
            out.append(n.args[-1])
        elif isinstance(n, Apply) and n.fn in ("arcsin", "arccos") and soft:
            out.append(sub(Int(1), power(n.args[0], 2)))
    return tuple(dict.fromkeys(d for d in out if rational_value(d) is None))


__all__ = [
    "cleared",
    "critical",
    "discriminant",
    "isolate",
    "nearest",
    "polynomial",
    "real_roots",
    "roots",
    "to_mp",
    "zeros",
]
