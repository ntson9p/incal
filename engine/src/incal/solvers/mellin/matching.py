r"""Which row of the table fits: ``F(s) = c\,B^s\,H(ks+m)``.

Then ``f(x) = \frac{c}{|k|}\left(\frac xB\right)^{m/k}
h\left(\left(\frac xB\right)^{1/k}\right)`` where ``H`` is the transform of ``h``.
"""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from math import isqrt
from typing import Any, Final

import mpmath

from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Expr, Frac, Int, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.mellin.common import (
    ONE,
    PI,
    TWO,
    ZERO,
    E,
    Strip,
    Work,
    factors,
    gamma,
    is_empty,
    less,
    minus,
    neat,
    product,
    quotient,
    root,
    shortened,
    tidy,
    total,
)
from incal.solvers.mellin.forms import Form, Gap, Name, Wave, read_form
from incal.solvers.mellin.settled import line, without_gammas
from incal.solvers.mellin.table import (
    ROWS,
    Row,
    bessel_row,
    beta_row,
    cosine,
    gauss_row,
    part_after_row,
    part_row,
    sine,
)
from incal.verify.constants import UnsupportedError
from incal.verify.evaluate import mp_value
from incal.verify.mellin import drawn

SHIFTS: Final = 4
SPOTS: Final = tuple(mpmath.mpf(v) / 1000 for v in (377, 918, 1459))
TIMES: Final = (Fraction(1), Fraction(2), Fraction(1, 2))

type Slope = Fraction


@dataclass(frozen=True)
class Match:
    row: Row
    k: Slope
    m: Expr
    c: Expr
    b: Expr
    strip: Strip
    """For ``s``"""

    def cost(self) -> tuple[int, ...]:
        q = rational_value(self.m)
        shift = 3 if q is None else min(9, abs(q.numerator) + 2 * (q.denominator - 1))
        c = rational_value(self.c)
        return (
            1 if self.row.key == "pole" else 0,
            2 * shift + 3 * (self.k < 0) + (abs(self.k) != 1),
            0 if c is None or c > 0 else 1,
        )


def damped_rows(theta: Expr) -> tuple[Row, Row]:
    """``e^{-x\\cos\\theta}\\sin(x\\sin\\theta)`` and the same with a cosine"""
    down, side = neat_wave(cosine(theta)), neat_wave(sine(theta))

    def body(x: Expr, fn: str) -> Expr:
        return product(Pow(E, minus(tidy(product(down, x)))), Apply(fn, (tidy(product(side, x)),)))

    return (
        Row(
            "damped-sine",
            lambda x: body(x, "sin"),
            lambda s: product(gamma(s), sine(tidy(product(theta, s)))),
            Strip((minus(ONE),), ()),
        ),
        Row(
            "damped-cosine",
            lambda x: body(x, "cos"),
            lambda s: product(gamma(s), cosine(tidy(product(theta, s)))),
            Strip((ZERO,), ()),
        ),
    )


def quadratic_row(theta: Expr) -> Row:
    """``\\frac{1}{x^2+2x\\cos\\theta+1}``"""
    down, side = neat_wave(cosine(theta)), neat_wave(sine(theta))
    return Row(
        "quadratic",
        lambda x: Frac(ONE, total(Pow(x, TWO), tidy(product(TWO, down, x)), ONE)),
        lambda s: quotient(
            product(PI, sine(tidy(product(theta, less(ONE, s))))),
            product(side, sine(tidy(product(PI, s)))),
        ),
        Strip((ZERO,), (TWO,)),
    )


def neat_wave(e: Expr) -> Expr:
    from incal.solvers.odes.common import evaluated  # noqa: PLC0415 - only here

    return neat(evaluated(e))


# -- candidates ----------------------------------------------------------------------------------
@dataclass(frozen=True)
class Gammas:
    """``\\Gamma(ks+m)`` as it is written in the problem"""

    k: Slope
    m: Expr
    above: bool


def written_parts(w: Work, f: Expr) -> tuple[list[Gammas], list[tuple[Expr, Expr]]]:
    """The gammas, and ``(\\theta, \\varphi)`` for the waves ``\\sin(\\theta s+\\varphi)``"""
    gammas: list[Gammas] = []
    waves: list[tuple[Expr, Expr]] = []

    def go(e: Expr, above: bool) -> None:
        if isinstance(e, Frac):
            go(e.num, above)
            go(e.den, not above)
        elif isinstance(e, Apply) and len(e.args) == 1:
            found = line(e.args[0], w.s)
            if found is None:
                return
            k = rational_value(found[0])
            if e.fn == "Gamma" and k:
                gammas.append(Gammas(k, found[1], above))
            elif e.fn in ("sin", "cos"):
                waves.append(found)
        else:
            for c in e.children():
                go(c, above)

    go(f, True)
    return gammas, waves


def _places(form: Form) -> Iterator[tuple[Slope, Expr]]:
    """Places ``ks+m`` that can stand for the variable of a row"""
    seen: set[tuple[Slope, Expr]] = set()  # looked up only
    slopes = list(dict.fromkeys(abs(k) for k, _ in form.gammas)) or [Fraction(1)]
    names = [(k, m) for key in form.others for k, m in _own_place(key)]
    slopes += [abs(k) for k, _ in names if abs(k) not in slopes]
    starts = [(k, m) for k, m in (*form.gammas, *names)]
    for t in TIMES:
        for size in slopes:
            for k in (t * size, -t * size):
                own = [neat(product(num(k / j), m)) for j, m in starts if abs(k / j) in TIMES] + [
                    neat(product(num(-k), r)) for r in form.lines
                ]
                for m in dict.fromkeys(own or [ZERO]):
                    for j in range(-SHIFTS, SHIFTS + 1):
                        q = rational_value(m)
                        at = num(q + j) if q is not None else neat(total(m, Int(j)))
                        if (k, at) not in seen:
                            seen.add((k, at))
                            yield k, at


def _own_place(key: object) -> Iterator[tuple[Slope, Expr]]:
    if isinstance(key, tuple) and key[0] == "zeta":
        yield key[1], key[2]


def _kinds(form: Form) -> tuple[int, int, int]:
    """How many zetas, gaps and waves: they must be the same in the row"""
    z = sum(abs(n) for k, n in form.others.items() if isinstance(k, tuple))
    g = sum(abs(n) for k, n in form.others.items() if isinstance(k, Gap))
    v = sum(abs(n) for k, n in form.others.items() if isinstance(k, Wave))
    return z, g, v


@dataclass
class _Numbers:
    """A quick test in numbers before the exact one: for ``F(s) = c\\,B^s\\,H(ks+m)`` the numbers
    ``\\ln|F(s)/H(ks+m)|`` at ``s_0``, ``s_0+h`` and ``s_0+2h`` have equal steps."""

    s: Sym
    env: dict[Sym, Any]
    own: list[Any]

    @classmethod
    def of(cls, w: Work, f: Expr) -> _Numbers | None:
        try:
            env = next(drawn(f, w.x, w.s, (*w.conditions, *w.needs)))
        except (UnsupportedError, StopIteration):
            return None
        own = [cls._size(f, {**env, w.s: v}) for v in SPOTS]
        return None if any(v is None for v in own) else cls(w.s, env, own)

    @staticmethod
    def _size(e: Expr, env: dict[Sym, Any]) -> Any:
        """``\\ln|e|``"""
        try:
            v = mp_value(e, env)
            return None if v is None or v == 0 else mpmath.log(abs(v))
        except (ArithmeticError, ValueError):
            return None

    def can_fit(self, image: Expr, k: Slope, m: Expr) -> bool:
        start = mp_value(m, self.env)
        if start is None:
            return True
        gaps: list[Any] = []
        for v, own in zip(SPOTS, self.own, strict=True):
            size = self._size(image, {**self.env, self.s: v * k.numerator / k.denominator + start})
            if size is None:
                return True
            gaps.append(own - size)
        return bool(abs(gaps[0] - 2 * gaps[1] + gaps[2]) < mpmath.mpf(10) ** -9)


def matches(w: Work, f: Expr, form: Form) -> list[Match]:
    """All rows that fit, the simplest one first"""
    if any(isinstance(k, Name) for k in form.others):
        return []
    if form.square != ZERO:
        found = _gauss(w, form)
        return [] if found is None else [found]
    gammas, waves = written_parts(w, f)
    rows = [*ROWS.values(), *_rows_with_letters(w, gammas, waves)]
    kinds = _kinds(form)
    places = [*_places(form), *_places_of_bessel(gammas)]
    numbers = _Numbers.of(w, f)
    out: list[Match] = []
    before = list(w.needs)
    for row in rows:
        w.needs[:] = before
        if not all(w.is_positive(e) for e in row.needs):
            continue
        image = row.image(w.s)
        own = read_form(w, image)
        if own is None or _kinds(own) != kinds:
            continue
        for k, m in places:
            if numbers is not None and not numbers.can_fit(image, k, m):
                continue
            rest = form.over(own.at(k, m))
            if rest.is_plain() and w.is_positive(rest.base()):
                strip = _strip(w, row.strip, k, m)
                if strip is not None:
                    out.append(Match(row, k, m, rest.constant(), rest.base(), strip))
    w.needs[:] = before
    return sorted(out, key=lambda x: x.cost())


def _strip(w: Work, strip: Strip, k: Slope, m: Expr) -> Strip | None:
    """The strip of the row for ``ks+m``, as one for ``s``"""
    low = tuple(neat(quotient(less(a, m), num(k))) for a in strip.low)
    high = tuple(neat(quotient(less(b, m), num(k))) for b in strip.high)
    found = Strip(low, high) if k > 0 else Strip(high, low)
    return None if is_empty(w, found) else found


def _bessel_pairs(gammas: Sequence[Gammas]) -> Iterator[tuple[Gammas, Gammas]]:
    """``\\frac{\\Gamma(ks+a)}{\\Gamma(b-ks)}``: the order of the Bessel function is ``a+b-1``."""
    for a in gammas:
        for b in gammas:
            if a.above and not b.above and a.k == -b.k:
                yield a, b


def _places_of_bessel(gammas: Sequence[Gammas]) -> Iterator[tuple[Slope, Expr]]:
    for a, b in _bessel_pairs(gammas):
        yield 2 * a.k, neat(total(less(a.m, b.m), ONE))


def _rows_with_letters(
    w: Work, gammas: list[Gammas], waves: list[tuple[Expr, Expr]]
) -> Iterator[Row]:
    sizes: list[Expr] = []
    parts: list[Expr] = []
    for i, a in enumerate(gammas):
        for j, b in enumerate(gammas):
            if i == j:
                continue
            if a.above and b.above and a.k == -b.k and a.k > 0:
                sizes.append(neat(total(a.m, b.m)))
            if a.above and not b.above and a.k == b.k:
                parts.append(neat(less(b.m, a.m)))
    for r in dict.fromkeys([*sizes, Int(2), Int(3), Int(4), num(Fraction(1, 2))]):
        if w.side(r) >= 0:
            yield replace(beta_row(r), needs=(r,))
    for size in dict.fromkeys(parts):
        if w.side(size) >= 0:
            yield replace(part_row(size), needs=(size,))
            yield replace(part_after_row(size), needs=(size,))
    orders = [neat(total(a.m, b.m, Int(-1))) for a, b in _bessel_pairs(gammas)]
    for n in dict.fromkeys(orders):
        if n == ZERO or w.side(n) >= 0:
            yield replace(bessel_row(n), needs=() if n == ZERO else (n,))
    angles: list[Expr] = []
    for theta, _ in waves:
        turn = theta if w.side(theta) > 0 else neat(minus(theta))
        angles.append(turn)
        angles += [neat(quotient(turn, num(abs(g.k)))) for g in gammas if abs(g.k) != 1]
    for theta in dict.fromkeys(angles):
        if w.side(less(quotient(PI, TWO), theta)) > 0:
            yield from damped_rows(theta)
        if w.side(less(PI, theta)) > 0:
            yield quadratic_row(theta)


def _gauss(w: Work, form: Form) -> Match | None:
    """``Ce^{cs^2}B^s``"""
    if form.gammas or form.lines or form.others or not w.is_positive(form.square):
        return None
    row = gauss_row(neat(quotient(ONE, product(Int(4), form.square))))
    front = root(neat(product(Int(4), form.square, PI)))
    c = neat(quotient(form.constant(), front))
    return Match(row, Fraction(1), ZERO, c, form.base(), Strip())


# -- the function ---------------------------------------------------------------------------------
def _square_in(n: int) -> tuple[int, int]:
    """``12 = 2^2 \\cdot 3``: 2 and 3"""
    for k in range(min(isqrt(n), 1000), 1, -1):
        if n % k**2 == 0:
            return k, n // k**2
    return 1, n


def scaled(x: Expr, b: Expr, p: Fraction) -> Expr:
    """``\\left(\\frac xB\\right)^p``"""
    if p < 0:
        return quotient(ONE, scaled(x, b, -p))
    inner = tidy(quotient(x, b))
    if p == 1:
        return inner
    if p == Fraction(1, 2):
        n = rational_value(b)
        if n is None:
            return root(inner)
        (a, above), (c, below) = _square_in(n.denominator), _square_in(n.numerator)
        rest = root(tidy(quotient(product(Int(above), x), Int(below))))
        return tidy(product(num(Fraction(a, c)), rest))
    if b == ONE:
        return Pow(x, num(p))
    front = neat(Pow(b, num(-p)))
    return tidy(product(front, Pow(x, num(p)))) if p.denominator == 1 else Pow(inner, num(p))


def function_of(w: Work, x: Match) -> Expr:
    """``f(x)`` for the row"""
    from incal.solvers.odes.common import evaluated  # noqa: PLC0415 - only here

    t = w.x
    u = scaled(t, x.b, 1 / x.k)
    body = x.row.h(u)
    c = neat(evaluated(quotient(x.c, num(abs(x.k)))))
    n = neat(quotient(x.m, num(x.k)))
    front = ONE if n == ZERO else neat(Pow(x.b, minus(n)))
    power_ = ONE if n == ZERO else Pow(t, n)
    if x.b != ONE and rational_value(x.b) is None and n != ZERO:
        return _function(product(c, Pow(tidy(quotient(t, x.b)), n), body))
    return _function(product(neat(product(c, front)), power_, body))


def _function(e: Expr) -> Expr:
    return _letters_below(tidy(without_gammas(e)))


def _letters_below(e: Expr) -> Expr:
    """``\\frac{\\Gamma(a)}{(1+x)^a}`` for ``(1+x)^{-a}\\Gamma(a)``"""
    below = [
        x
        for x, under in factors(e)
        if not under
        and isinstance(x, Pow)
        and isinstance(x.base, Add)
        and isinstance(x.exp, Neg)
        and rational_value(x.exp) is None
    ]
    if not below:
        return e
    others = [(x, under) for x, under in factors(e) if x not in below]
    powers = [Pow(x.base, minus(x.exp)) for x in below]
    return quotient(
        product(*(x for x, under in others if not under)),
        product(*powers, *(x for x, under in others if under)),
    )


def fits(w: Work, strip: Strip, wanted: Strip) -> bool:
    """The wanted strip is inside."""

    def above(a: Expr, b: Expr) -> bool:
        return w.side(less(a, b)) > 0 or w.same(a, b)

    return all(any(above(b, a) for b in wanted.low) for a in strip.low) and all(
        any(above(b, a) for a in wanted.high) for b in strip.high
    )


def same_ends(w: Work, a: Strip, b: Strip) -> bool:
    a, b = shortened(w, a), shortened(w, b)
    return fits(w, a, b) and fits(w, b, a)


__all__ = ["Match", "fits", "function_of", "matches", "same_ends", "scaled"]
