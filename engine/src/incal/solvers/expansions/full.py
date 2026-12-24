r"""Expansions with a general term (ADR-0019 §5, P5.6).

* **Laurent series** at a number: the way of :mod:`incal.solvers.taylor`, which
  also works with negative powers.
* **Series in another letter** (:mod:`incal.solvers.expansions.change`):
  ``\ln(1+x) = \ln x + \ln(1+\frac{1}{x})`` at infinity is ``\ln x`` and a series in
  ``t = \frac{1}{x}``. The parts that are not series in ``t`` stay as they are.
* **Sums that end**: ``\frac{x+1}{x^2} = \frac{1}{x} + \frac{1}{x^2}``.

Series of roots, whose general term is a quotient of factorials, are written
with their first terms and ``O(\dots)`` instead, except for the Laurent series.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

import mpmath

from incal.algebra.simplify import tidy
from incal.core.rules import Context
from incal.core.steps import Derivation, Param, Step, VStatus
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    REALS,
    Add,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Le,
    Lt,
    Meta,
    Mul,
    Neg,
    Or,
    Pow,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.expansions.change import Change, all_factors, changes
from incal.solvers.expansions.first import Place
from incal.solvers.expansions.forms import absolute_values, rewritten, shortened
from incal.solvers.expansions.logarithms import split_logarithms
from incal.solvers.sums.common import Chain
from incal.solvers.taylor.rewrite import constant
from incal.solvers.taylor.series import Series as Found
from incal.solvers.taylor.series import (
    Setting,
    collected,
    find_series,
    finite_series,
    first_terms,
    put_in,
)
from incal.solvers.taylor.solve import complete, conditions_for, holes_of, valid, with_ends
from incal.solvers.taylor.sums import Reach
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.convergence import constant_value
from incal.verify.defined import Line, natural_set
from incal.verify.evaluate import mp_value
from incal.verify.expansions import Asked, Side, asked, sign_of
from incal.verify.growth import LAST, LOGARITHMS, Series
from incal.verify.local import Expansion, NoSeriesError, TooShortError
from incal.verify.pieces import same_on, turning_numbers
from incal.verify.power_series import is_true, zeros_of
from incal.verify.series_functions import at_number

_ONE: Final = Int(1)
_PARTS: Final = Meta(hints=("parts",))
_ONE_SIDED: Final = (
    "series.absolute",
    "series.large",
    "series.other_names",
    "series.logarithm",
)
"""Rewritings that may hold on one side of the point only."""
_OK: Final = (VStatus.PASSED, VStatus.NUMERIC)
_DIGITS: Final = 40
_SMALL: Final = 1e-20
_CLOSE: Final = Fraction(1, 10**6)


@dataclass(frozen=True)
class Full:
    """A solution with a general term, or with finitely many terms."""

    d: Derivation
    where: Expr
    """The numbers ``x`` for which it holds."""
    holes: tuple[Expr, ...] = ()
    is_changed: bool = False
    """Not a series in powers of ``x - a``."""
    is_own: bool = False
    """The function is written as its expansion already."""


def full_series(q: Asked, side: Side, ctx: Context, *, powers: bool = True) -> Iterator[Full]:
    """The solutions with a general term, the simplest one first. Without
    ``powers`` the function itself is not looked at as a power series."""
    if powers and not side.infinite and _has_powers(q.f, q.x, q.a):
        s = Setting(q.f, q.x, q.a, ctx)
        series = find_series(s)
        # \\frac{1+x^2}{(1+x^2)x^2} ends: it is no series that holds on an interval
        t = complete(s, series) if series is not None and series.total.parts else None
        if t is not None:
            assert t.where is not None
            yield Full(t.d, t.where, t.holes)
            return
    place = Place.of(side)
    try:
        chain = _moved(q, place)
        if not side.infinite and _has_large_exponent(chain.current, place.near):
            # \\cosh\\frac{1}{x} at 0 is a series in \\frac{1}{x}
            yield from _changed(_Way(q, place, _moved(q, place), ctx))
        rewritten(chain, place.letter, place.near)
        ended = _ended(q, place, chain, ctx)
        if ended is not None and not ended.is_own:
            yield ended
            return
        split_logarithms(chain, place.letter, place.near)
    except (UnsupportedError, UndecidedError):
        return
    yield from _changed(_Way(q, place, chain, ctx))
    if ended is not None:
        yield ended


@dataclass(frozen=True)
class _Way:
    """What is expanded, and the steps to the form in which that is done."""

    q: Asked
    place: Place
    chain: Chain
    ctx: Context

    @property
    def back(self) -> dict[Expr, Expr]:
        """``x - a`` for its letter."""
        return {self.place.letter: self.place.power}

    def steps(self, *more: Step) -> tuple[Step, ...]:
        """The steps so far and ``more``, in ``x``."""
        every = (*self.chain.steps, *more)
        return tuple(put_in(z, self.back) for z in every) if self.place.is_moved else every


def _moved(q: Asked, place: Place) -> Chain:
    """The function with ``t`` for ``x - a``."""
    chain = Chain(q.f)
    if place.is_moved and rational_value(q.a) is None:
        shortened(chain, q.x, place.side)
    if place.is_moved:
        g = collected(substitute(chain.current, {q.x: place.whole}), place.letter)
        whole = Eq(q.x, substitute(place.whole, {place.letter: place.power}))
        params: dict[str, Param] = {"x": q.x, "power": place.power, "whole": whole}
        chain.go(g, "series.center", "taylor-center", params)
    return chain


def _has_large_exponent(g: Expr, side: Side) -> bool:
    """``e^{\\frac{1}{x}}`` at 0: a power with an exponent that grows like a
    power of ``\\frac{1}{x}``."""
    try:
        s = asked(side, lambda reader: reader.of(g))
    except (UnsupportedError, UndecidedError):
        return False
    exponents = [g for _, m in s.terms for g, _ in m.log if g not in (*LOGARITHMS, LAST)]
    return any(all(f == LOGARITHMS[0] for f, _ in g.log) for g in exponents)


# -- sums that end ---------------------------------------------------------------------------------
def _ended(q: Asked, place: Place, chain: Chain, ctx: Context) -> Full | None:
    """``\\frac{x+1}{x^2} = \\frac{1}{x} + \\frac{1}{x^2}``, and functions that
    are written like that already."""
    try:
        s = asked(place.near, lambda reader: _sorted_out(reader.of(chain.current)))
    except (UnsupportedError, UndecidedError):
        return None
    if s.rest is not None:
        return None
    way = _Way(q, place, chain, ctx)
    p = substitute(place.scale.plain(s), way.back)
    domain = _domain_of(q, place, p)
    if domain is None:
        return None
    where, holes, given = domain
    params: dict[str, Param] = {"f": q.f, "x": q.x}
    claim = valid(where, holes, Setting(q.f, q.x, q.a, ctx), given)
    if set(_terms(p)) == set(_terms(q.f)):
        own = Apply(q.name, (q.x,))
        answer = Tuple((Eq(own, q.f), claim), _PARTS)
        last = Chain(Eq(own, q.f))
        last.go(answer, "series.finite", "series-own", params)
        return Full(Derivation(q.f, answer, tuple(last.steps), 1.0), where, holes, is_own=True)
    answer = Tuple((Eq(q.f, p), claim), _PARTS)
    last = Chain(chain.current)
    last.go(answer, "series.finite", "series-cancels" if s.is_zero else "series-ends", params)
    steps = way.steps(*last.steps)
    return Full(Derivation(q.f, answer, steps, float(len(steps))), where, holes)


def _sorted_out(s: Series) -> Series:
    for c, _ in s.terms:
        c.sign()
    return s


def _domain_of(
    q: Asked, place: Place, p: Expr
) -> tuple[Expr, tuple[Expr, ...], tuple[Expr, ...]] | None:
    """Where ``f = P``: everywhere where ``f`` has a value, or, for a form that
    was made for one side of the point, on this side."""
    whole = natural_set(q.f, q.x)
    if whole is not None and (q.f == p or _is_same(q, p, whole[0], whole[1])):
        return whole
    line = None if whole is None else _pieces_of(q, whole[0], whole[1])
    best, size = None, 0
    reach = None if line is None else _reach_of(q, place.side, p, line)
    for within in (_with_signs(q, place.side), reach):
        found = None if within is None else natural_set(q.f, q.x, within)
        if found is None or not _is_same(q, p, found[0], found[1]):
            continue
        count = 1
        if line is not None:
            count += sum(is_true(found[0], q.x, v) is True for v in line.numbers())
        if count > size:
            best, size = found, count
    return natural_set(q.f, q.x, place.side.condition) if best is None else best


def _is_same(q: Asked, p: Expr, where: Expr, holes: tuple[Expr, ...]) -> bool:
    """``f = P`` on the set."""
    return same_on(q.f, p, q.x, where, holes).status in _OK


def _with_signs(q: Asked, side: Side, where: Expr | None = None) -> Expr | None:
    """The numbers (in the set ``where``) for which the ``u`` in every ``|u|``
    has the sign that it has close to the point; ``None`` without ``|u|``."""
    signs = [] if where is None else [where]
    for u in absolute_values(q.f):
        if u.free_of(q.x):
            continue
        if zeros_of(u, q.x) is None:
            here = _around(q, side)  # |\\ln x|: the zeros are known in another way
            return None if here is None else here if where is None else And((where, here))
        signs.append((Ge if sign_of(u, side) >= 0 else Le)(u, Int(0)))
    if len(signs) == (where is not None):
        found = _around(q, side)
        if found is None:
            return None
        signs.append(found)
    return signs[0] if len(signs) == 1 else And(tuple(signs))


def _around(q: Asked, side: Side) -> Expr | None:
    """The numbers around the point as far as the formula of the function does
    not change: ``x \\le 1`` for ``\\sqrt{x^2-2x+1}`` at 0."""
    found = natural_set(q.f, q.x)
    line = None if found is None else _pieces_of(q, found[0], found[1])
    if line is None:
        return None
    k = _piece_at(side, line)
    return _between(q.x, line, k, k)


def _pieces_of(q: Asked, where: Expr, holes: tuple[Expr, ...]) -> Line | None:
    """The numbers where the formula of the function may change."""
    turns = turning_numbers(q.f, q.x, where, holes)
    return Line.of(q.x, turns) if turns else None


def _piece_at(side: Side, line: Line) -> int:
    here = side.near(_CLOSE)[0]
    return sum(v < here for v in line.values)


def _between(x: Sym, line: Line, first: int, last: int) -> Expr | None:
    """The pieces from ``first`` to ``last`` with their ends."""
    low = (Ge(x, line.cuts[first - 1]),) if first > 0 else ()
    high = (Le(x, line.cuts[last]),) if last < len(line.cuts) else ()
    ends = (*low, *high)
    return None if not ends else ends[0] if len(ends) == 1 else And(ends)


def _reach_of(q: Asked, side: Side, p: Expr, line: Line) -> Expr | None:
    """The pieces around the point on which ``f = P``: ``x \\ge -1`` for
    ``|x^2+x| \\cdot |x|`` to the right of ``-1``."""

    def holds(i: int) -> bool:
        within = _between(q.x, line, i, i)
        found = None if within is None else natural_set(q.f, q.x, within)
        return found is not None and _is_same(q, p, found[0], found[1])

    first = last = _piece_at(side, line)
    while first > 0 and holds(first - 1):
        first -= 1
    while last < len(line.cuts) and holds(last + 1):
        last += 1
    return _between(q.x, line, first, last)


# -- a series in another letter --------------------------------------------------------------------
@dataclass(frozen=True)
class _Pieces:
    """``f = rest + front \\cdot h(t)``."""

    rest: Expr | None
    front: Expr
    h: Expr

    @property
    def is_whole(self) -> bool:
        return self.rest is None and self.front == _ONE

    def around(self, e: Expr, *, spread: bool = False) -> Expr:
        """The rest and ``front \\cdot e``; ``spread``: each term by itself."""
        terms = e.terms if isinstance(e, Add) else (e,)
        if self.front != _ONE:
            terms = tuple(tidy(mul(self.front, t)) for t in terms) if spread else (e,)
            if not spread:
                terms = (mul(self.front, e),)
        return add(*(() if self.rest is None else _terms(self.rest)), *terms)


def _changed(way: _Way) -> Iterator[Full]:
    place, g = way.place, way.chain.current
    taken = (way.q.x.name, place.letter.name)
    t = Sym(next(n for n in ("t", "u", "w") if n not in taken))
    positive = place.near.sign > 0
    for change in changes(g, place.letter, t, infinite=place.side.infinite, positive=positive):
        pieces = _pieces(g, change)
        found = None if pieces is None else _in_letter(way, change, pieces)
        if found is not None:
            yield found


def _in_letter(way: _Way, change: Change, pieces: _Pieces) -> Full | None:
    """The series of ``h(t)``, and with ``x`` for ``t`` again."""
    q, back = way.q, way.back
    is_same = change.is_trivial and not way.place.is_moved  # x itself
    if is_same:
        own: dict[Expr, Expr] = {change.t: change.x}
        pieces = replace(pieces, h=substitute(pieces.h, own))
        change = replace(change, t=change.x)
    s = Setting(pieces.h, change.t, Int(0), way.ctx)
    series = find_series(s) or finite_series(s)
    if series is None or any(a.binomials for p in series.total.parts for a in p.terms):
        return None
    value = substitute(change.value, back)
    params: dict[str, Param] = {
        "letter": Eq(change.t, value),
        "t": change.t,
        "value": value,
        "part": pieces.h,
        "f": q.f,
        "x": way.place.power,
    }
    letter = Chain(way.chain.current)
    key = "series-letter" if pieces.is_whole else "series-letter-part"
    letter.go(pieces.around(pieces.h), "series.letter", key, params)
    found = substitute(pieces.around(change.back(series.d.result)), back)
    if not series.total.parts:
        domain = _domain_of(q, way.place, found)
        if domain is None:
            return None
        where, holes, given = domain
        inner = series.d
        said: Expr = Eq(q.f, found)
    else:
        placed = next(_placed(way, change, pieces, s, series), None)
        whole = complete(s, series)
        if placed is None or whole is None:
            return None
        where, holes, given = placed
        inner = whole.d
        few = substitute(change.back(first_terms(series.total, change.t)), back)
        shown = substitute(pieces.around(few, spread=True), back)
        said = Claim("expansion", (q.f, found, shown))
    answer = Tuple((said, valid(where, holes, Setting(q.f, q.x, q.a, way.ctx), given)), _PARTS)
    last = Chain(inner.result)
    last.go(answer, "series.result", f"series-back{'-same' * is_same}", params)
    if is_same:
        steps = way.steps(*inner.steps, *last.steps)
    else:
        steps = (*way.steps(*letter.steps), *inner.steps, *last.steps)
    d = Derivation(q.f, answer, steps, float(len(steps)))
    return Full(d, where, holes, is_changed=True)


def _placed(
    way: _Way, change: Change, pieces: _Pieces, s: Setting, series: Found
) -> Iterator[tuple[Expr, tuple[Expr, ...], tuple[Expr, ...]]]:
    """The numbers ``x`` for which the series in ``t`` holds: those on both
    sides of the point, or else on one side."""
    q, reach = way.q, series.reach
    if reach.radius is not None:
        if not way.place.side.infinite and change.kind == "power" and change.c < 0:
            return  # t grows without bound
        reach, _ = with_ends(s, series.d.result, reach)
    both = not _is_one_sided(change, pieces)
    sets: list[tuple[Expr | None, bool]] = []
    if both:
        sets = [(w, False) for w in _on_both_sides(way, _set(change, reach, way.place))]
    if not both or any(z.rule_id in _ONE_SIDED for z in way.chain.steps):
        sets.append((_set(change, reach, way.place, one_sided=True), True))
    for where, one_sided in sets:
        if where is None:
            continue
        holes = holes_of(q.f, q.x, where)
        here = where
        if q.a in holes or (one_sided and _jumps(way)):
            here = _open(where, q.a)
            if here != where:
                holes = tuple(v for v in holes if v != q.a)
        given = conditions_for(q.f, q.x, here, holes)
        if given is not None:
            yield here, holes, given


def _on_both_sides(way: _Way, where: Expr | None) -> Iterator[Expr]:
    """The set, if the form for one side is the function on all of it, and
    its part where the numbers in absolute values keep their signs."""
    q = way.q
    if where is None:
        return
    if not any(z.rule_id in _ONE_SIDED for z in way.chain.steps):
        yield where
        return
    written = substitute(way.chain.current, way.back)
    if _is_same(q, written, where, holes_of(q.f, q.x, where)):
        yield where
        return
    signs = _with_signs(q, way.place.side, where)
    found = None if signs is None else natural_set(q.f, q.x, signs)
    if found is not None and _is_same(q, written, found[0], found[1]):
        yield found[0]


def _jumps(way: _Way) -> bool:
    """The function has another value at the point than the form on this side:
    ``\\operatorname{arccot} 0 = \\frac{\\pi}{2}``, and ``\\operatorname{arccot} x =
    -\\frac{\\pi}{2} - \\arctan x`` for ``x < 0``."""
    if way.place.side.infinite:
        return False
    here: dict[Expr, Expr] = {way.q.x: way.q.a}
    written = substitute(way.chain.current, way.back)
    with mpmath.workdps(_DIGITS):
        one, other = (mp_value(at_number(e, here), {}) for e in (way.q.f, written))
        return one is not None and other is not None and abs(one - other) > _SMALL


def _is_one_sided(change: Change, pieces: _Pieces) -> bool:
    """Powers with fractions and logarithms need ``x > 0``."""
    if change.kind != "power" or change.c.denominator != 1:
        return change.kind != "decay"
    others = (pieces.front, *(() if pieces.rest is None else (pieces.rest,)))
    return any(isinstance(n, Apply) and n.fn == "ln" for e in others for _, n in e.walk())


def _open(where: Expr, a: Expr) -> Expr:
    """``x > 0`` for ``x \\ge 0``."""
    if isinstance(where, And):
        return And(tuple(_open(w, a) for w in where.items))
    if isinstance(where, (Ge, Le)) and a in (where.lhs, where.rhs):
        return (Gt if isinstance(where, Ge) else Lt)(where.lhs, where.rhs)
    return where


def _set(change: Change, reach: Reach, place: Place, *, one_sided: bool = False) -> Expr | None:
    """``|t| < R`` as a statement about ``x``."""
    x, a = place.side.x, place.side.a
    sign = place.side.sign
    after = (Gt, Ge) if sign > 0 else (Lt, Le)
    radius = reach.radius
    # on the left of the point t < 0, unless it is a power of a - x
    is_in = reach.high if place.near.sign > 0 or change.kind == "decay" else reach.low
    if change.kind == "own":
        return Gt(x, a) if radius is None else None
    if change.kind == "decay":
        if radius is None:
            return In(x, REALS)
        rate = num(change.c)
        if change.base != Const(ConstKind.E):
            rate = mul(rate, Apply("ln", (change.base,)))
        end = Int(0) if radius == _ONE else constant(Frac(Apply("ln", (radius,)), rate))
        return after[is_in](x, end)
    start = Int(0) if place.side.infinite else a
    if radius is None:
        if not one_sided:
            return In(x, REALS)
        return after[change.c > 0](x, start)
    size = _ONE if radius == _ONE else constant(tidy(Pow(radius, num(1 / change.c))))
    upper, lower = constant(add(start, size)), constant(add(start, Neg(size)))
    if change.is_trivial and not one_sided:
        return reach.statement(x, a)
    if change.c > 0:
        if sign > 0:
            return And((Le(start, x), Le(x, upper) if is_in else Lt(x, upper)))
        return And((Le(lower, x) if is_in else Lt(lower, x), Le(x, start)))
    if one_sided:
        return after[is_in](x, upper if sign > 0 else lower)
    # t = 1/x: the end t = R is x = 1/R, and t = -R is x = -1/R
    left = Le(x, lower) if reach.low else Lt(x, lower)
    right = Ge(x, upper) if reach.high else Gt(x, upper)
    return Or((left, right))


# -- which parts are series in t? ------------------------------------------------------------------
def _pieces(g: Expr, change: Change) -> _Pieces | None:
    """``g`` as ``rest + front \\cdot h(t)``; ``None`` when no part is a series
    that does not end, or two such parts have other factors in front."""
    found: list[tuple[Expr, Expr, Expr]] = []  # (term, front, part in t)
    for term in _terms(g):
        sign = isinstance(term, Neg)
        body = term.arg if isinstance(term, Neg) else term
        front, pure = _separated(body, change)
        found.append((term, front, tidy(Neg(pure)) if sign and pure != _ONE else pure))
        if sign and pure == _ONE:
            found[-1] = (term, front, Int(-1))
    fronts = dict.fromkeys(f for _, f, h in found if not _ends(h, change.t))
    if len(fronts) != 1:
        return None
    (front,) = fronts
    own = [h for _, f, h in found if f == front]
    rest = [t for t, f, _ in found if f != front]
    h = add(*own)
    return _Pieces(add(*rest) if rest else None, front, h)


def _separated(e: Expr, change: Change) -> tuple[Expr, Expr]:
    """``(\\ln x, \\frac{t}{1+t})`` for ``\\frac{\\ln x}{x+1}``."""
    whole = _series_part(e, change)
    if whole is not None:
        return _ONE, whole
    other: list[tuple[Expr, bool]] = []
    pure: list[tuple[Expr, bool]] = []
    for f, is_above in all_factors(e):
        (other if _series_part(f, change) is None else pure).append((f, is_above))
    front, inner = _product(other), _product(pure)
    found = _series_part(inner, change)
    return (e, _ONE) if found is None else (front, found)


def _product(factors: list[tuple[Expr, bool]]) -> Expr:
    above = [f for f, up in factors if up]
    below = [f for f, up in factors if not up]
    top = mul(*above) if above else _ONE
    return Frac(top, mul(*below)) if below else top


def _series_part(e: Expr, change: Change) -> Expr | None:
    """``e`` in terms of ``t``, if that has a series in whole powers."""
    h = change.applied(e)
    if h is None or not (h.free_of(change.t) or _has_powers(h, change.t, Int(0))):
        return None
    return h


def _has_powers(f: Expr, x: Sym, a: Expr) -> bool:
    """``f`` has a series in whole powers of ``x - a``."""
    centre = constant_value(a)
    if centre is None or centre[0]:
        return False
    try:
        Expansion(x, centre[1], 4).of(f)
    except TooShortError:
        return True
    except (NoSeriesError, UnsupportedError, UndecidedError):
        return False
    return True


def _ends(h: Expr, t: Sym) -> bool:
    """``h`` has finitely many powers of ``t``."""
    return Change(t, t, "power").powers(h) is not None


def _factors(e: Expr) -> tuple[Expr, ...]:
    return e.factors if isinstance(e, Mul) else (e,)


def _terms(e: Expr) -> tuple[Expr, ...]:
    return e.terms if isinstance(e, Add) else (e,)


__all__ = ["Full", "full_series"]
