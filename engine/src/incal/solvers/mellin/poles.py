r"""Poles of a transform and what they add to the function.

.. math:: f(x) = \frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty} F(s)x^{-s}\,ds

depends on the strip in which ``c`` lies. When ``c`` goes to the left over a pole ``s_0``,
the function loses ``\operatorname{Res}_{s=s_0}F(s)x^{-s}``: from ``e^{-x}`` for ``s > 0`` it
goes to ``e^{-x} - 1`` for ``-1 < s < 0``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import factorial
from typing import Final

from incal.ir.build import num
from incal.ir.nodes import Apply, Expr, Int, Pow
from incal.ir.normal import rational_value
from incal.solvers.mellin.common import (
    ONE,
    PI,
    ZERO,
    E,
    MellinError,
    Strip,
    Work,
    gamma,
    less,
    ln,
    minus,
    neat,
    product,
    quotient,
    tidy,
    total,
)
from incal.solvers.mellin.forms import Form, Gap, Name, Wave
from incal.solvers.mellin.settled import without_gammas
from incal.solvers.odes.common import evaluated

REACH: Final = 12
"""How far from the ends of a strip poles are looked for"""


@dataclass(frozen=True)
class Pole:
    at: Expr
    order: int


def poles(w: Work, form: Form, low: Fraction, high: Fraction) -> list[Pole]:
    """The poles with ``low <= s <= high``, for places that are numbers"""
    places: list[Fraction] = []

    def put(at: Fraction) -> None:
        if low <= at <= high and at not in places:
            places.append(at)

    for (k, m), n in form.gammas.items():
        q = rational_value(m)
        if n <= 0 or q is None:
            continue
        ends = sorted((k * low + q, k * high + q))
        for j in range(max(0, -int(ends[1]) - 1), max(0, -int(ends[0]) + 2)):
            put((-j - q) / k)
    for r, n in form.lines.items():
        q = rational_value(r)
        if n < 0 and q is not None:
            put(q)
    for key, n in form.others.items():
        if isinstance(key, tuple) and n > 0:
            q = rational_value(key[2])
            if q is not None:
                put((1 - q) / key[1])
    found = [Pole(num(at), -_order(w, form, num(at))) for at in sorted(places)]
    return [p for p in found if p.order > 0]


def _order(w: Work, form: Form, at: Expr) -> int:
    """The order of the zero at this place, negative for a pole"""
    out = 0
    for (k, m), n in form.gammas.items():
        v = rational_value(neat(total(product(num(k), at), m)))
        if v is not None and v.denominator == 1 and v <= 0:
            out -= n
    for r, n in form.lines.items():
        out += n if w.same(r, at) else 0
    for key, n in form.others.items():
        out += n * _own_order(w, key, at)
    return out


def _own_order(w: Work, key: object, at: Expr) -> int:
    if isinstance(key, tuple):
        v = rational_value(neat(total(product(num(key[1]), at), key[2])))
        if v == 1:
            return -1
        return int(v is not None and v.denominator == 1 and v < 0 and v.numerator % 2 == 0)
    if isinstance(key, Gap):
        return int(w.same(neat(total(product(key.k, at), key.m)), ZERO))
    if isinstance(key, Wave):
        turns = rational_value(neat(quotient(total(product(key.theta, at), key.phi), PI)))
        return int(turns is not None and turns.denominator == 1)
    if isinstance(key, Name):  # F(s) has values in the strip
        return 0
    raise MellinError("mellin-unknown-inverse")


def residue(w: Work, form: Form, p: Pole) -> Expr:
    """``\\operatorname{Res}_{s=s_0}F(s)x^{-s}`` for a simple pole"""
    if p.order != 1:
        raise MellinError("mellin-unknown-inverse")
    c: list[Expr] = [form.constant()]
    at = p.at
    for b, k in form.scale.items():
        c.append(Pow(b, neat(product(k, at))))
    if form.square != ZERO:
        c.append(Pow(E, neat(product(form.square, Pow(at, Int(2))))))
    for (slope, m), n in form.gammas.items():
        place = neat(total(product(num(slope), at), m))
        v = rational_value(place)
        if v is not None and v.denominator == 1 and v <= 0:
            j = int(-v)
            value: Expr = num(Fraction((-1) ** j, factorial(j)) / slope)
        else:
            value = gamma(place)
        c.append(Pow(value, Int(n)))
    for r, n in form.lines.items():
        if not w.same(r, at):
            c.append(Pow(neat(less(at, r)), Int(n)))
    for key, n in form.others.items():
        c.append(Pow(_leading(w, key, at), Int(n)))
    front = neat(evaluated(without_gammas(product(*c))))
    n_ = neat(minus(at))
    return tidy(product(front, ONE if n_ == ZERO else Pow(w.x, n_)))


def _leading(w: Work, key: object, at: Expr) -> Expr:
    """The first coefficient at ``at``"""
    zero = _own_order(w, key, at)
    if isinstance(key, tuple):
        if zero > 0:
            raise MellinError("mellin-unknown-inverse")
        place = neat(total(product(num(key[1]), at), key[2]))
        return num(1 / key[1]) if zero < 0 else _zeta(place)
    if isinstance(key, Gap):
        if zero:
            return neat(minus(product(key.k, ln(key.b))))
        return neat(less(ONE, Pow(key.b, neat(total(product(key.k, at), key.m)))))
    assert isinstance(key, Wave)
    angle = neat(total(product(key.theta, at), key.phi))
    if zero:
        return product(key.theta, Apply("cos", (angle,)))
    return Apply("sin", (angle,))


BERNOULLI: Final = {
    0: Fraction(-1, 2),
    -1: Fraction(-1, 12),
    -3: Fraction(1, 120),
    -5: Fraction(-1, 252),
    -7: Fraction(1, 240),
}
"""``\\zeta(-n) = -\\frac{B_{n+1}}{n+1}``"""
EVEN: Final = {2: 6, 4: 90, 6: 945, 8: 9450}
"""``\\zeta(2) = \\frac{\\pi^2}{6}``, …"""


def _zeta(place: Expr) -> Expr:
    v = rational_value(place)
    if v is not None and v.denominator == 1:
        n = int(v)
        if n in BERNOULLI:
            return num(BERNOULLI[n])
        if n in EVEN:
            return quotient(Pow(PI, Int(n)), Int(EVEN[n]))
    return Apply("zeta", (place,))


def number_ends(w: Work, strip: Strip) -> tuple[Fraction | None, Fraction | None] | None:
    """The ends of a strip as numbers; ``None`` for one with letters"""
    from incal.solvers.mellin.common import shortened  # noqa: PLC0415 - only here

    strip = shortened(w, strip)
    out: list[Fraction | None] = []
    for ends in (strip.low, strip.high):
        values = [rational_value(e) for e in ends]
        if len(values) > 1 or None in values:
            return None
        out.append(values[0] if values else None)
    return out[0], out[1]


__all__ = ["REACH", "Pole", "number_ends", "poles", "residue"]
