r"""Sets of real numbers for the answers of inequalities: intervals and
points with exact ends, joined and intersected exactly (ADR-0017 §4).

Ends are numbers. Rational numbers and quadratic surds ``p + q\sqrt{d}``
are ordered exactly; other real numbers (``\ln 5``, ``e^2``) by their
values at 50 digits when clearly apart. When two ends cannot be ordered
the operation refuses (``None``) rather than guess.

A set is kept as its pieces from left to right, none touching another:
the union or intersection is read off cell by cell, a cell being an end
or the open interval between two neighbouring ends.
"""

from __future__ import annotations

import functools
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass

from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    Const,
    ConstKind,
    Expr,
    FiniteSet,
    In,
    Interval,
    NamedSet,
    Neg,
    SetKind,
    Sym,
    Union,
)
from incal.verify.signs import number_sign

INF = Const(ConstKind.INF)
NEG_INF = Const(ConstKind.NEG_INF)


class UnorderedError(Exception):
    """Two ends that cannot be ordered."""


@dataclass(frozen=True, slots=True)
class Piece:
    """An interval from ``lo`` to ``hi`` (``±∞`` allowed, then open), or the
    point ``lo = hi`` with both ends closed."""

    lo: Expr
    hi: Expr
    lo_closed: bool
    hi_closed: bool


RealSet = tuple[Piece, ...]
"""Pieces from left to right; ``()`` is the empty set."""

ALL: RealSet = (Piece(NEG_INF, INF, False, False),)


def compare(a: Expr, b: Expr) -> int:
    """``-1``, ``0`` or ``1`` as ``a < b``, ``a = b``, ``a > b``; raises
    :class:`UnorderedError` when that cannot be told."""
    if a == b:
        return 0
    if a == NEG_INF or b == INF:
        return -1
    if a == INF or b == NEG_INF:
        return 1
    found = number_sign(Add((a, Neg(b))))
    if found is None:
        raise UnorderedError(f"{a} and {b}")
    return found[0]


def point(v: Expr) -> RealSet:
    return (Piece(v, v, True, True),)


def ray(end: Expr, upper: bool, closed: bool) -> RealSet:
    """``x < end`` (``upper``) or ``x > end``, with the end when ``closed``."""
    if upper:
        return (Piece(NEG_INF, end, False, closed),)
    return (Piece(end, INF, closed, False),)


def without(v: Expr) -> RealSet:
    """Every real number but ``v``."""
    return (Piece(NEG_INF, v, False, False), Piece(v, INF, False, False))


def interval(lo: Expr, hi: Expr, lo_closed: bool, hi_closed: bool) -> RealSet | None:
    """The numbers between ``lo`` and ``hi`` (none when ``lo > hi``)."""
    lo_closed &= lo != NEG_INF
    hi_closed &= hi != INF
    try:
        order = compare(lo, hi)
    except UnorderedError:
        return None
    if order > 0 or (order == 0 and not (lo_closed and hi_closed)):
        return ()
    return (Piece(lo, hi, lo_closed, hi_closed),)


def unite(sets: Sequence[RealSet]) -> RealSet | None:
    return _combine(sets, any)


def intersect(sets: Sequence[RealSet]) -> RealSet | None:
    return _combine(sets, all)


def _combine(sets: Sequence[RealSet], rule: Callable[[list[bool]], bool]) -> RealSet | None:
    try:
        return _normal(_cells(p for s in sets for p in s), list(sets), rule)
    except UnorderedError:
        return None


def _cells(pieces: Iterable[Piece]) -> list[Expr]:
    """The finite ends of ``pieces``, ordered, each once."""
    ends: list[Expr] = []
    for p in pieces:
        for e in (p.lo, p.hi):
            if e not in (INF, NEG_INF) and e not in ends:
                ends.append(e)
    ends.sort(key=functools.cmp_to_key(compare))
    out: list[Expr] = []
    for e in ends:
        if not out or compare(out[-1], e) != 0:
            out.append(e)
    return out


def _contains_point(s: RealSet, v: Expr) -> bool:
    for p in s:
        low, high = compare(p.lo, v), compare(v, p.hi)
        if (low < 0 or (low == 0 and p.lo_closed)) and (high < 0 or (high == 0 and p.hi_closed)):
            return True
    return False


def _contains_gap(s: RealSet, lo: Expr, hi: Expr) -> bool:
    """The open interval from ``lo`` to ``hi`` (no end of ``s`` inside) is
    in ``s``."""
    return any(
        compare(p.lo, lo) <= 0 and compare(hi, p.hi) <= 0 and compare(p.lo, p.hi) < 0 for p in s
    )


def _normal(ends: list[Expr], sets: list[RealSet], rule: Callable[[list[bool]], bool]) -> RealSet:
    """The set whose cells are those where ``rule`` holds of the membership
    in each of ``sets``."""
    cells: list[tuple[Expr, Expr, bool]] = []  # (lo, hi, is a point), left to right
    bounds = [NEG_INF, *ends, INF]
    for i, e in enumerate(ends):
        cells.append((bounds[i], e, False))
        cells.append((e, e, True))
    cells.append((bounds[-2], INF, False))
    kept = [
        rule([_contains_point(s, lo) if is_point else _contains_gap(s, lo, hi) for s in sets])
        for lo, hi, is_point in cells
    ]
    out: list[Piece] = []
    i = 0
    while i < len(cells):
        if not kept[i]:
            i += 1
            continue
        j = i
        while j + 1 < len(cells) and kept[j + 1]:
            j += 1
        first, last = cells[i], cells[j]
        out.append(Piece(first[0], last[1], first[2], last[2]))
        i = j + 1
    return tuple(out)


# -- to and from the IR ---------------------------------------------------------------------
def from_answer(answer: Expr, x: Sym) -> RealSet | None:
    """The set of an answer ``x \\in S``."""
    if not (isinstance(answer, In) and answer.element == x):
        return None
    return from_set(answer.set)


def from_set(s: Expr) -> RealSet | None:
    if isinstance(s, NamedSet):
        return ALL if s.kind is SetKind.REALS else None
    if isinstance(s, FiniteSet):
        return unite([point(v) for v in s.items])
    if isinstance(s, Interval):
        return interval(s.lo, s.hi, not s.left_open, not s.right_open)
    if isinstance(s, Union):
        parts = [from_set(i) for i in s.items]
        if any(p is None for p in parts):
            return None
        return unite([p for p in parts if p is not None])
    return None


def to_answer(s: RealSet, x: Sym) -> In:
    """``x \\in S`` with neighbouring points written as one finite set."""
    if not s:
        return In(x, EMPTY_SET)
    if s == ALL:
        return In(x, REALS)
    items: list[Expr] = []
    points: list[Expr] = []
    for p in s:
        if p.lo == p.hi:
            points.append(p.lo)
            continue
        if points:
            items.append(FiniteSet(tuple(points)))
            points = []
        items.append(Interval(p.lo, p.hi, not p.lo_closed, not p.hi_closed))
    if points:
        items.append(FiniteSet(tuple(points)))
    return In(x, items[0] if len(items) == 1 else Union(tuple(items)))
