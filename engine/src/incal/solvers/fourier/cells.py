r"""Functions with steps, bars and cases, cut into parts of the whole line.

``u(t+1) - u(t-1)`` is 1 on ``-1 < t < 1`` and 0 elsewhere: three parts. A letter gets the
condition that the order of the places needs, ``a > 0`` for ``|t| < a``.
"""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, replace
from typing import Final

from incal.algebra.terms import expand
from incal.ir.nodes import (
    And,
    Apply,
    Claim,
    Eq,
    Expr,
    Ge,
    Gt,
    Int,
    Le,
    Lt,
    Ne,
    Neg,
    Or,
    Piecewise,
    Rat,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.fourier.common import INF, MINUS_INF, ONE, ZERO, Work
from incal.solvers.fourier.table import line
from incal.solvers.laplace.common import depends, joined
from incal.solvers.odes.common import evaluated, minus, neat, product, quotient, total
from incal.verify.constants import UnsupportedError
from incal.verify.signs import number_sign
from incal.verify.transform_terms import Reader, Term

JUMPS: Final = ("step", "sgn", "rect")
"""Functions that have different values on two sides of a place"""
BARS: Final = ("abs", "tri")
SWITCHES: Final = (*JUMPS, *BARS)
MAX_CELLS: Final = 12
_RELATIONS: Final = (Lt, Le, Gt, Ge, Eq, Ne)
HALF: Final[Expr] = Rat(1, 2)


@dataclass(frozen=True)
class Cell:
    """The function on ``low < x < high``; the ends can be infinite."""

    low: Expr
    high: Expr
    f: Expr

    @property
    def is_bounded(self) -> bool:
        return self.low != MINUS_INF and self.high != INF


def has_switches(f: Expr, x: Sym) -> bool:
    return any(
        isinstance(n, Piecewise)
        or (isinstance(n, Apply) and n.fn in SWITCHES and depends(n.args[0], x))
        for _, n in f.walk()
    )


def cells_of(w: Work, f: Expr) -> tuple[Cell, ...] | None:
    """The parts of ``f`` from left to right; ``None`` when they are not known."""
    try:
        return _Cut(w).cells(f)
    except UnsupportedError:
        return None


def in_line(w: Work, places: Sequence[Expr]) -> list[Expr]:
    """From left to right"""
    out: list[Expr] = []
    for z in places:
        _Cut(w).put(out, z)
    return out


@dataclass
class _Cut:
    w: Work

    def cells(self, f: Expr) -> tuple[Cell, ...]:
        x = self.w.t
        places: list[Expr] = []
        for u in self._edges(f):
            for z in self._zeros(u):
                if not any(_is_nothing(total(z, minus(o))) for o in places):
                    self.put(places, z)
        if len(places) >= MAX_CELLS:
            raise UnsupportedError("too many parts")
        ends = [MINUS_INF, *places, INF]
        out: list[Cell] = []
        for i in range(len(places) + 1):
            value = shortened(self._opened(f, i, places), x)
            if out and out[-1].f == value:
                out[-1] = replace(out[-1], high=ends[i + 1])
            else:
                out.append(Cell(ends[i], ends[i + 1], value))
        return tuple(out)

    def _edges(self, f: Expr) -> Iterator[Expr]:
        """The functions whose zeros are the places"""
        x = self.w.t
        for _, n in f.walk():
            if isinstance(n, Apply) and n.fn in SWITCHES and depends(n.args[0], x):
                u = n.args[0]
                if n.fn in ("abs", "step", "sgn", "tri"):
                    yield u
                if n.fn in ("rect", "tri"):
                    edge = HALF if n.fn == "rect" else ONE
                    yield from (total(u, edge), total(u, minus(edge)))
            elif isinstance(n, Piecewise):
                for _, c in n.pieces:
                    for _, r in c.walk():
                        if isinstance(r, _RELATIONS):
                            yield total(r.lhs, minus(r.rhs))

    def _zeros(self, u: Expr) -> list[Expr]:
        """The places where ``u`` changes its sign, also for ``1 - |t|``"""
        inner = _bar(u, self.w.t)
        if inner is not None:
            v = inner.args[0]
            sides = (substitute(u, {inner: v}), substitute(u, {inner: minus(v)}))
            return [z for side in sides for z in self._zeros(side)]
        k, b = self._line(u)
        if _is_nothing(k):
            return []
        return [neat(quotient(minus(b), k))]

    def _line(self, u: Expr) -> tuple[Expr, Expr]:
        found = line(self.w, u)
        if found is None:
            raise UnsupportedError("not a line")
        return found

    def put(self, places: list[Expr], z: Expr) -> None:
        at = len(places)
        for i, o in enumerate(places):
            found = order(self.w, z, o)
            if not found:
                raise UnsupportedError("the order of two places")
            if found > 0:
                at = i
                break
        places.insert(at, z)

    def _sign(self, u: Expr, i: int, places: Sequence[Expr]) -> int:
        """The sign of ``u`` between the places ``i - 1`` and ``i``"""
        u = self._opened(u, i, places)
        k, b = self._line(u)
        if _is_nothing(k):
            return order(self.w, ZERO, b)
        z = neat(quotient(minus(b), k))
        at = next((j for j, p in enumerate(places) if _is_nothing(total(p, minus(z)))), None)
        if at is None:
            raise UnsupportedError("a place that is not known")
        return order(self.w, ZERO, k) * (1 if i > at else -1)

    def _opened(self, f: Expr, i: int, places: Sequence[Expr]) -> Expr:
        """The formula of ``f`` on one part"""
        if isinstance(f, Piecewise):
            for value, c in f.pieces:
                if self._holds(c, i, places):
                    return self._opened(value, i, places)
            return ZERO
        if isinstance(f, Apply) and f.fn in SWITCHES and depends(f.args[0], self.w.t):
            u = f.args[0]
            if f.fn == "rect":
                left = self._sign(total(u, HALF), i, places)
                right = self._sign(total(u, minus(HALF)), i, places)
                return Int(int(left > 0 > right))
            sign = self._sign(u, i, places)
            if not sign:
                raise UnsupportedError("a sign that is not known")
            if f.fn == "step":
                return Int(int(sign > 0))
            if f.fn == "sgn":
                return Int(sign)
            inner = self._opened(u, i, places)
            size = inner if sign > 0 else minus(inner)
            if f.fn == "abs":
                return size
            is_small = self._sign(total(u, minus(Int(sign))), i, places) == -sign
            return total(ONE, minus(size)) if is_small else ZERO
        children = f.children()
        if not children:
            return f
        new = f.rebuild(tuple(self._opened(c, i, places) for c in children))
        return new if new == f else product(new)

    def _holds(self, c: Expr, i: int, places: Sequence[Expr]) -> bool:
        if isinstance(c, Claim) and c.kind == "otherwise":
            return True
        if isinstance(c, And):
            return all(self._holds(x, i, places) for x in c.items)
        if isinstance(c, Or):
            return any(self._holds(x, i, places) for x in c.items)
        if not isinstance(c, _RELATIONS):
            raise UnsupportedError("a condition of this form")
        sign = self._sign(total(c.lhs, minus(c.rhs)), i, places)
        if isinstance(c, (Eq, Ne)):
            return isinstance(c, Ne)
        return sign < 0 if isinstance(c, (Lt, Le)) else sign > 0


def _bar(u: Expr, x: Sym) -> Apply | None:
    found = (n for _, n in u.walk() if isinstance(n, Apply) and n.fn == "abs")
    return next((n for n in found if depends(n, x)), None)


def _is_nothing(e: Expr) -> bool:
    return rational_value(neat(e)) == 0


def order(w: Work, a: Expr, b: Expr) -> int:
    """1 for ``a < b``, -1 for ``a > b``, 0 when they are equal or when it is not known"""
    gap = neat(total(b, minus(a)))
    if not free_letters(gap):
        found = number_sign(gap)
        return 0 if found is None else found[0]
    for sign in (1, -1):
        if w.is_positive_now(gap if sign > 0 else minus(gap)):
            return sign
    for sign in (1, -1):
        if w.is_positive(gap if sign > 0 else minus(gap)):
            return sign
    return 0


def shortened(e: Expr, x: Sym) -> Expr:
    """``1 - x`` for ``1 \\cdot (1 - x) + 0``"""
    del x
    return neat(evaluated(e)) if e.children() else e


def terms_of_cell(w: Work, f: Expr) -> tuple[Term, ...] | None:
    """``f`` as a sum of terms ``c\\,x^p e^{rx}\\cos(kx)`` with whole numbers ``p``"""
    if has_switches(f, w.t):
        return None  # the reader is made for x >= 0
    try:
        got = Reader(w.t, (*w.conditions, *w.needs)).read(f)
    except UnsupportedError:
        return None
    if got.spikes or any(t.start is not None for t in got.terms):
        return None
    out = joined(got)
    for t in out:
        q = rational_value(t.p)
        if q is None or q.denominator != 1 or not 0 <= q <= 12:
            return None
    return tuple(out)


@dataclass(frozen=True)
class Shape:
    """A function in parts whose integral with ``e^{-iWx}`` exists: every part is a sum of
    terms, and those on the unbounded parts fall like ``e^{-a|x|}``."""

    cells: tuple[Cell, ...]
    terms: tuple[tuple[Term, ...], ...]
    symmetry: str = ""
    """``even``, ``odd`` or nothing"""

    @property
    def kept(self) -> tuple[tuple[Cell, tuple[Term, ...]], ...]:
        """The parts where the function is not 0"""
        return tuple((c, t) for c, t in zip(self.cells, self.terms, strict=True) if t)

    @property
    def is_bounded(self) -> bool:
        return all(c.is_bounded for c, _ in self.kept)


def shape_of(w: Work, f: Expr) -> Shape | None:
    """The parts of ``f`` when the integral of the definition exists for them"""
    cells = cells_of(w, f)
    if cells is None:
        return None
    out: list[tuple[Term, ...]] = []
    for c in cells:
        got = () if c.f == ZERO else terms_of_cell(w, c.f)
        if got is None:
            return None
        out.append(got)
    for c, terms in zip(cells, out, strict=True):
        for t in terms:
            for end, sign in ((c.high, -1), (c.low, 1)):
                if end not in (INF, MINUS_INF):
                    continue
                rate = t.rate if sign > 0 else minus(t.rate)
                if _is_nothing(rate) or not w.is_positive(neat(rate)):
                    return None
    return Shape(cells, tuple(out), symmetry_of(w, cells))


def symmetry_of(w: Work, cells: Sequence[Cell]) -> str:
    """``f(-x) = f(x)`` or ``f(-x) = -f(x)``, seen on the parts"""
    n = len(cells)
    x = w.t
    kinds = {"even", "odd"}
    for i in range((n + 1) // 2):
        a, b = cells[i], cells[n - 1 - i]
        if a.low != MINUS_INF and not _is_nothing(total(a.low, b.high)):
            return ""
        if a.high != INF and b.low != MINUS_INF and not _is_nothing(total(a.high, b.low)):
            return ""
        there = substitute(a.f, {x: Neg(x)})
        if not _is_nothing(_worked(total(there, minus(b.f)))):
            kinds.discard("even")
        if not _is_nothing(_worked(total(there, b.f))):
            kinds.discard("odd")
    return next((k for k in ("even", "odd") if k in kinds), "")


def _worked(e: Expr) -> Expr:
    return neat(expand(evaluated(neat(e))))


def right_half(cells: Sequence[Cell]) -> tuple[Cell, ...]:
    """The parts on the right of 0"""
    n = len(cells)
    if n % 2:
        middle = cells[n // 2]
        return (replace(middle, low=ZERO), *cells[n // 2 + 1 :])
    return tuple(cells[n // 2 :])


def in_cases(w: Work, cells: Sequence[Cell]) -> Expr:
    """The function in cases: ``\\begin{cases}1 & |t| < 1\\\\ 0 & |t| > 1\\end{cases}``"""
    x = w.t
    pieces: list[tuple[Expr, Expr]] = []
    for c in cells:
        if c.low == MINUS_INF:
            where: Expr = Lt(x, c.high)
        elif c.high == INF:
            where = Gt(x, c.low)
        else:
            where = And((Lt(c.low, x), Lt(x, c.high)))
        pieces.append((c.f, where))
    return Piecewise(tuple(pieces))


__all__ = [
    "Cell",
    "Shape",
    "cells_of",
    "has_switches",
    "in_cases",
    "in_line",
    "order",
    "right_half",
    "shape_of",
    "shortened",
    "symmetry_of",
    "terms_of_cell",
]
