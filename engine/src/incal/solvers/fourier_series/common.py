r"""Shared parts of the solver for Fourier series: steps, names, written coefficients."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from math import gcd
from typing import Final

from incal.algebra import mpoly
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.nodes import Add, Apply, Expr, Frac, Int, Integral, Mul, Neg, Pow, Sym
from incal.ir.sequences import element
from incal.solvers.analysis.common import fact
from incal.solvers.fourier_series.numbers import (
    CONSTANT,
    ONE,
    PI,
    TURNS,
    ZERO,
    Family,
    Numbers,
    Values,
    Wave,
    family,
)
from incal.solvers.laplace.lowest_terms import Quotient
from incal.solvers.odes.common import factors_of, minus, neat, product, quotient, size, total

type Integrate = Callable[[Integral], Derivation | None]

NAMES: Final = {"cos": "a", "sin": "b"}
"""The names of the coefficients"""


class FourierError(Exception):
    """There is no answer: ``key`` is the message that says why."""

    def __init__(self, key: str) -> None:
        super().__init__(key)
        self.key = key


def step(
    rule: str,
    before: Expr,
    after: Expr,
    params: Mapping[str, Param] | None = None,
    children: Iterable[Step] = (),
    *,
    level: Level = Level.MAJOR,
) -> Step:
    """The step ``fourier-series.<rule>`` with the message ``fourier-series-<rule>``."""
    return fact(
        f"fourier-series.{rule}",
        f"fourier-series-{rule}",
        before,
        after,
        params,
        children=tuple(children),
        level=level,
    )


def named(fn: str, index: Expr) -> Apply:
    """``a_n`` for cosines, ``b_n`` for sines"""
    return element(NAMES[fn], index)


# -- angles ----------------------------------------------------------------------------------
def angle(n: Expr, half: Expr, x: Sym) -> Expr:
    """``\\frac{n\\pi x}{L}``, ``2nx``, ``(2k+1)x``"""
    u = neat(quotient(PI, half))
    top, below = (u.num, u.den) if isinstance(u, Frac) else (u, ONE)
    if n == ONE:
        return quotient(product(top, x), below)
    numbers = [f for f in factors_of(top) if isinstance(f, Int) and f != ONE]
    others = [f for f in factors_of(top) if not isinstance(f, Int)]
    if isinstance(n, Int) and isinstance(below, Int):  # \frac{\pi x}{2} for n = 2, L = 4
        c = n.value
        for f in numbers:
            c *= f.value
        g = gcd(c, below.value)
        front = [Int(c // g)] if c != g else []
        return quotient(product(*front, *others, x), Int(below.value // g))
    return quotient(product(*numbers, n, *others, x), below)


# -- one coefficient for all n ---------------------------------------------------------------
@dataclass(frozen=True)
class Group:
    """A quotient times a sum of waves of ``n``: ``\\frac{2}{\\pi n}(1 - (-1)^n)``."""

    value: Quotient
    waves: tuple[tuple[int, Wave], ...]


def groups(numbers: Numbers, values: Values) -> list[Group]:
    """The coefficient with equal quotients put together."""
    rest = dict(sorted(values.items(), key=lambda item: item[0].rank))
    ways = [_grouped(numbers, rest)]
    if CONSTANT in rest and TURNS in rest:
        one, turns = rest[CONSTANT], rest[TURNS]
        others = {w: a for w, a in rest.items() if w not in (CONSTANT, TURNS)}
        for sign in (1, -1):  # R(1 ± (-1)^n) and what is left of (-1)^n
            left = numbers.plus(turns, one if sign < 0 else numbers.negative(one))
            more = _grouped(numbers, {**others, TURNS: left} if left.top else others)
            ways.append([Group(one, ((1, CONSTANT), (sign, TURNS))), *more])
    return min(ways, key=lambda way: sum(_size(g) for g in way))


def _size(g: Group) -> int:
    return 2 * len(g.value.top) + 2 * len(g.value.below) + len(g.waves)


def _grouped(numbers: Numbers, values: Mapping[Wave, Quotient]) -> list[Group]:
    out: list[Group] = []
    for w, a in values.items():
        for i, g in enumerate(out):
            if a in (g.value, numbers.negative(g.value)):
                sign = 1 if a == g.value else -1
                out[i] = Group(g.value, (*g.waves, (sign, w)))
                break
        else:
            out.append(Group(a, ((1, w),)))
    return out


def formula(numbers: Numbers, values: Values) -> Expr:
    """The coefficient as it is written: ``\\frac{2(1 - (-1)^n)}{\\pi n}``"""
    found = groups(numbers, values)
    one = one_fraction(numbers, values)
    if one is not None:
        sign, front, top, below = one
        return with_sign(sign, over(numbers.written(front), top, below))
    return total(*(_written_group(numbers, g) for g in found)) if found else ZERO


def one_fraction(
    numbers: Numbers, values: Values
) -> tuple[int, Quotient, list[Expr], list[Expr]] | None:
    """Sign, front factor, the factors above and below of a coefficient with several quotients
    over the same denominator: ``\\frac{4}{\\pi^2}``, ``5(-1)^n - 1`` and ``n^2``"""
    found = groups(numbers, values)
    if len(found) < 2:
        return None
    parts = [numbers.apart(g.value) for g in found]
    if any(p.below != parts[0].below for p in parts) or mpoly.as_number(parts[0].below) is not None:
        return None
    front, left = numbers.common([p.front for p in parts])
    if all(mpoly.as_number(c.top) is not None for c in left):  # 1 + 2\\cos nu - 3(-1)^n
        found = [Group(a, ((1, w),)) for w, a in sorted(values.items(), key=lambda x: x[0].rank)]
        parts = [numbers.apart(g.value) for g in found]
        front, left = numbers.common([p.front for p in parts])
    front, lift = numbers.without_powers_below(front)
    n = numbers.n
    same = all(p.top == parts[0].top for p in parts) and not any(p.lift for p in parts)
    terms: list[Expr] = []
    for g, p, c in zip(found, parts, left, strict=True):
        sign, middle = middle_of(g.waves, 1, n)
        if len(g.waves) == 1 and g.waves[0][1] == TURNS:
            sign, middle = g.waves[0][0], turns(n, 0)  # -(-1)^n in a sum
        shown = numbers.written(c, lift)
        if isinstance(shown, Neg):
            sign, shown = -sign, shown.arg
        known = [f for f in factors_of(shown) if isinstance(f, Int) and f != ONE]
        others = [f for f in factors_of(shown) if not isinstance(f, Int)]
        tops = [] if same else numbers.polynomial(p.top, n, p.lift)
        terms.append(with_sign(sign, product(*known, *tops, *others, middle)))
    ordered = sorted(terms, key=lambda e: isinstance(e, Neg))
    turned = all(isinstance(e, Neg) for e in ordered)
    inner = total(*(minus(e) for e in ordered) if turned else ordered)
    top = [*(numbers.polynomial(parts[0].top, n) if same else []), inner]
    below = numbers.polynomial(parts[0].below, n)
    return -1 if turned else 1, front, top, below


def together(numbers: Numbers, a: Values, b: Values) -> Joint | None:
    """Two coefficients with the same bracket ``1 - e^{-1}(-1)^n`` over the same denominator:
    front factor, the bracket, the factors below and what is left of each"""
    one, two = one_fraction(numbers, a), one_fraction(numbers, b)
    if one is None or two is None or one[3] != two[3]:
        return None
    (*first, inner), (*second, other) = one[2], two[2]
    signs = [one[0], two[0]]
    if other == turned_sum(inner):
        signs[1] = -signs[1]
    elif other != inner:
        return None
    front, left = numbers.common([one[1], two[1]])
    rest = [
        with_sign(sign, with_factor(numbers.written(c), more))
        for sign, c, more in zip(signs, left, (first, second), strict=True)
    ]
    if all(isinstance(e, Neg) for e in rest):
        front, rest = numbers.negative(front), [minus(e) for e in rest]
    return numbers.written(front), [inner], one[3], (rest[0], rest[1])


def turned_sum(e: Expr) -> Expr:
    """``e^{-1}(-1)^n - 1`` for ``1 - e^{-1}(-1)^n``"""
    if not isinstance(e, Add):
        return minus(e)
    terms = [minus(t) for t in e.terms]
    return total(*sorted(terms, key=lambda t: isinstance(t, Neg)))


def _written_group(numbers: Numbers, g: Group) -> Expr:
    n = numbers.n
    sign, front, top, below = split(numbers, g.value, n)
    waves = g.waves
    sign, middle = middle_of(waves, sign, n)
    return with_sign(sign, over(front, [*top, middle], below))


def middle_of(waves: Sequence[tuple[int, Wave]], sign: int, n: Expr) -> tuple[int, Expr]:
    """``1 - \\cos nu`` with the sign that is left"""
    if len(waves) == 1:
        s, w = waves[0]
        sign *= s
        return (1, turns(n, 1 if sign < 0 else 0)) if w == TURNS else (sign, w.written(n))
    if sign < 0 and any(s < 0 for s, _ in waves):
        waves, sign = tuple((-s, w) for s, w in waves), 1
    ordered = sorted(waves, key=lambda x: x[0] < 0)
    shown = (w.written(n) if s > 0 else Neg(w.written(n)) for s, w in ordered)
    return sign, total(*shown)


def split(numbers: Numbers, a: Quotient, n: Expr) -> tuple[int, Expr, list[Expr], list[Expr]]:
    """Sign, front factor and the factors with ``n``: ``-1``, ``\\frac{4}{\\pi}``, ``[]`` and
    ``[n^2 - 1]`` for ``-\\frac{4}{\\pi(n^2-1)}``"""
    found = numbers.apart(a)
    shown = numbers.written(found.front)
    sign = 1
    if isinstance(shown, Neg):
        sign, shown = -1, shown.arg
    top = numbers.polynomial(found.top, n, found.lift)
    return sign, shown, top, numbers.polynomial(found.below, n)


def over(front: Expr, top: Sequence[Expr], below: Sequence[Expr]) -> Expr:
    """``\\frac{4\\sin nx}{\\pi n}`` for the front factor ``\\frac{4}{\\pi}``"""
    above, low = (front.num, front.den) if isinstance(front, Frac) else (front, ONE)
    return quotient(product(above, *top), product(low, *below))


def with_sign(sign: int, e: Expr) -> Expr:
    return Neg(e) if sign < 0 and e != ZERO else e


def turns(n: Expr, more: int) -> Expr:
    """``(-1)^{n+1}``"""
    if not more:
        return Pow(Neg(ONE), n)
    if isinstance(n, Add) and isinstance(n.terms[-1], Int):
        end = n.terms[-1].value + more
        return Pow(Neg(ONE), total(*n.terms[:-1], Int(end)) if end else total(*n.terms[:-1]))
    return Pow(Neg(ONE), Add((n, Int(more))))


type Joint = tuple[Expr, list[Expr], list[Expr], tuple[Expr, Expr]]


def joined(numbers: Numbers, a: Values, b: Values) -> Joint | None:
    """Two coefficients over one denominator: front factor, ``(-1)^n``, the factors below and
    what is left of each. ``None`` when that is not shorter."""
    first, second = family(numbers, a), family(numbers, b)
    if first is None or second is None or first.sign != second.sign:
        return None
    if not first.step == second.step == 1 or a.keys() != b.keys():
        return None
    parts = numbers.apart(first.value), numbers.apart(second.value)
    same = parts[0].below == parts[1].below
    one_term = all(len(p.top) == 1 for p in parts)
    if not same or not one_term or all(mpoly.as_number(p.top) is not None for p in parts):
        return None
    front, left = numbers.common([p.front for p in parts])
    n = numbers.n
    inner = [
        with_factor(numbers.written(g), numbers.polynomial(p.top, n))
        for g, p in zip(left, parts, strict=True)
    ]
    turn = []
    if first.sign < 0:  # (-1)^{n-1} = -(-1)^n
        turn, inner = [turns(n, 0)], [minus(e) for e in inner]
    if isinstance(inner[0], Neg) and isinstance(inner[1], Neg):
        front, inner = numbers.negative(front), [minus(e) for e in inner]
    shown = numbers.written(front)
    return shown, turn, numbers.polynomial(parts[0].below, n), (inner[0], inner[1])


def with_factor(e: Expr, factors: Sequence[Expr]) -> Expr:
    """``2n\\pi`` for ``2\\pi`` and ``n``"""
    if isinstance(e, Neg):
        return Neg(with_factor(e.arg, factors))
    if isinstance(e, Frac):
        return quotient(with_factor(e.num, factors), e.den)
    known = [f for f in factors_of(e) if isinstance(f, Int) and f != ONE]
    others = [f for f in factors_of(e) if not isinstance(f, Int)]
    return product(*known, *factors, *others)


def times_wave(e: Expr, wave: Expr) -> Expr:
    """``-n\\sin nx``"""
    return Neg(product(e.arg, wave)) if isinstance(e, Neg) else product(e, wave)


# -- the terms that are there --------------------------------------------------------------------
@dataclass(frozen=True)
class Row:
    """The terms of a series: ``front · sign^k · top / below`` times the wave of ``index``."""

    index: Expr
    """``n``, ``2k + 1``"""
    letter: Sym
    start: int
    front: Expr
    sign: int
    """The sign of ``front``"""
    turn: Expr | None
    """``(-1)^k``"""
    top: tuple[Expr, ...]
    below: tuple[Expr, ...]

    def coefficient(self) -> Expr:
        """``\\frac{4}{\\pi(2k+1)}``"""
        turn = [] if self.turn is None else [self.turn]
        return with_sign(self.sign, over(self.front, [*turn, *self.top], self.below))

    def body(self, wave: Expr) -> Expr:
        """The term without its front factor: ``\\frac{\\sin((2k+1)x)}{2k+1}``"""
        above = [*([] if self.turn is None else [self.turn]), *self.top]
        if not above:
            return quotient(wave, product(*self.below))
        return product(quotient(product(*above), product(*self.below)), wave)


def row(numbers: Numbers, f: Family, k: Sym) -> Row:
    """The terms of a family in the letter ``k`` (in ``n`` when none is left out)."""
    if f.step == 1:
        n: Sym = numbers.n
        sign, front, top, below = split(numbers, f.value, n)
        turn = None
        if f.sign < 0:  # (-1)^{n-1} = (-1)^{n+1}
            turn, sign = turns(n, 1 if sign > 0 else 0), 1
        return Row(n, n, 1, front, sign, turn, tuple(top), tuple(below))
    first, start = (0, 1) if f.first == f.step else (f.first, 0)
    index = total(product(Int(f.step), k), Int(first)) if first else product(Int(f.step), k)
    sign, front, top, below = split(numbers, numbers.moved(f.value, f.step, first), k)
    turn = None
    if f.sign < 0:
        if start == 1:  # sign^{k-1}
            sign = -sign
        turn, sign = turns(k, 1 if sign < 0 else 0), 1
    return Row(index, k, start, front, sign, turn, tuple(top), tuple(below))


def wave_of(r: Row, fn: str, f: Family, half: Expr, x: Sym) -> Expr:
    """``\\sin((2k+1)x)``; ``\\cos((2k+1)\\pi x)`` and not ``\\cos\\frac{(4k+2)\\pi x}{2}``"""
    return Apply(fn, (angle_of(r, f, half, x),))


def angle_of(r: Row, f: Family, half: Expr, x: Sym) -> Expr:
    if f.step == 1:
        return angle(r.index, half, x)
    first = 0 if f.first == f.step else f.first
    g = gcd(f.step, first)
    if g > 1 and first:
        inner = total(product(Int(f.step // g), r.letter), Int(first // g))
        return angle(inner, neat(quotient(half, Int(g))), x)
    if not first:
        return angle(r.letter, neat(quotient(half, Int(f.step))), x)
    return angle(r.index, half, x)


def shorter(*ways: Expr) -> Expr:
    return min(ways, key=size)


def is_sum(e: Expr) -> bool:
    return isinstance(e, Add) or (isinstance(e, Mul) and any(isinstance(f, Add) for f in e.factors))


__all__ = [
    "FourierError",
    "Integrate",
    "Row",
    "angle",
    "formula",
    "groups",
    "joined",
    "middle_of",
    "named",
    "over",
    "row",
    "split",
    "step",
    "times_wave",
    "turns",
    "wave_of",
    "with_sign",
]
