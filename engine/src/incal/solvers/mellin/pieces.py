r"""Functions in pieces by the definition: ``\int_0^1 x^{s-1} \cdot x\,dx`` and so on.

A piece is a sum of powers. The first one, from 0 on, gives the left end of the strip, and
the last one, up to infinity, the right end.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import cmp_to_key
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Param
from incal.ir.nodes import Apply, Claim, Expr, Ge, Gt, Int, Integral, Le, Lt, Piecewise, Pow
from incal.ir.subst import substitute
from incal.solvers.mellin.common import (
    INF,
    ONE,
    ZERO,
    Found,
    Image,
    MellinError,
    Strip,
    Work,
    depends,
    is_empty,
    less,
    minus,
    monomial,
    neat,
    product,
    quotient,
    step,
    tidy,
    total,
)
from incal.solvers.mellin.table import step_place
from incal.solvers.odes.common import evaluated, terms_of

MAX_PIECES: Final = 8


@dataclass(frozen=True)
class Piece:
    """``e`` for ``a < x < b``; ``b`` is ``None`` for the last one."""

    a: Expr
    b: Expr | None
    e: Expr


def by_definition(w: Work, f: Expr) -> Image | None:
    """``None`` when the function has no pieces, or a piece is no sum of powers"""
    if not any(_has_place(n) for _, n in f.walk()):
        return None
    pieces = cut(w, f)
    if pieces is None:
        return None
    rows: list[tuple[Piece, list[tuple[Expr, Expr]]]] = []
    for p in pieces:
        powers = [monomial(t, w.x) for t in terms_of(tidy(expand(p.e)))]
        if p.e == ZERO:
            continue
        found = [x for x in powers if x is not None]
        if len(found) != len(powers):
            return None
        rows.append((p, found))
    goal = w.goal(f)
    if not rows:
        return Image(Found(goal, ZERO, (step("zero", goal, ZERO, {}),)), Strip())
    s = w.s
    low: list[Expr] = []
    high: list[Expr] = []
    areas: list[Expr] = []
    values: list[Expr] = []
    for p, powers_ in rows:
        front = Pow(w.x, less(s, ONE))
        areas.append(Integral(product(front, p.e), w.x, p.a, INF if p.b is None else p.b))
        for c, n in powers_:
            below = tidy(total(s, n))
            if p.a == ZERO:
                low.append(neat(minus(n)))
            if p.b is None:
                high.append(neat(minus(n)))
            top = ZERO if p.b is None else Pow(p.b, below)
            start = ZERO if p.a == ZERO else Pow(p.a, below)
            values.append(quotient(product(c, less(_one(top), _one(start))), below))
    strip = Strip(tuple(low), tuple(high))
    if is_empty(w, strip):
        raise MellinError("mellin-none-strip", {"f": f})
    middle, value = total(*areas), total(*values)
    params: dict[str, Param] = {"many": Int(len(rows))}
    one = len(rows) == 1 and len(rows[0][1]) == 1
    steps = (
        step("definition", goal, middle, params),
        step("power-integral" if one else "power-integrals", middle, value, {}),
    )
    return Image(Found(goal, value, steps), strip)


def _one(e: Expr) -> Expr:
    return ONE if isinstance(e, Pow) and e.base == ONE else e


def _has_place(n: Expr) -> bool:
    return isinstance(n, Piecewise) or (isinstance(n, Apply) and n.fn in ("step", "rect"))


def cut(w: Work, f: Expr) -> list[Piece] | None:
    """The function between the places at which it changes"""
    places: list[Expr] = []

    def add(place: Expr) -> bool:
        if w.side(place) < 0 or place == ZERO:
            return True
        if w.side(place) == 0 and not w.is_positive(place):
            return False
        if not any(w.same(place, p) for p in places):
            places.append(place)
        return True

    for _, n in f.walk():
        if isinstance(n, Piecewise):
            for _, c in n.pieces:
                ends = [] if isinstance(c, Claim) else _ends(w, c)
                if ends is None or not all(add(e) for e in ends):
                    return None
        elif isinstance(n, Apply) and n.fn == "step" and depends(n, w.x):
            found = step_place(w, n)
            if found is None:
                if w.side(neat(quotient(n.args[0], w.x))) == 0 and _sign_all(w, n.args[0]) == 0:
                    return None
            elif not add(found[0]):
                return None
        elif isinstance(n, Apply) and n.fn == "abs" and depends(n, w.x):
            found = step_place(w, Apply("step", n.args))
            if found is None or not add(found[0]):
                return None
        elif isinstance(n, Apply) and n.fn == "rect" and depends(n, w.x):
            return None
    if len(places) > MAX_PIECES:
        return None
    ordered = _in_order(w, places)
    if ordered is None:
        return None
    out: list[Piece] = []
    ends_ = [ZERO, *ordered]
    for i, a in enumerate(ends_):
        b = ends_[i + 1] if i + 1 < len(ends_) else None
        inside = _between(w, f, a, b)
        if inside is None:
            return None
        out.append(Piece(a, b, neat(evaluated(inside))))
    return out


def _sign_all(w: Work, e: Expr) -> int:
    """The sign for all ``x > 0``: 1 for ``x + 1``, 0 when it is not known"""
    signs = {w.side(product(t)) if not depends(t, w.x) else _of_power(w, t) for t in terms_of(e)}
    return signs.pop() if len(signs) == 1 else 0


def _of_power(w: Work, t: Expr) -> int:
    found = monomial(t, w.x)
    return 0 if found is None else w.side(found[0])


def _ends(w: Work, c: Expr) -> list[Expr] | None:
    out: list[Expr] = []
    for _, n in c.walk():
        if isinstance(n, (Lt, Le, Gt, Ge)):
            sides = [n.lhs, n.rhs]
            if w.x not in sides:
                return None
            other = sides[1] if sides[0] == w.x else sides[0]
            if depends(other, w.x):
                return None
            if other != INF:
                out.append(other)
    return out or None


def _in_order(w: Work, places: list[Expr]) -> list[Expr] | None:
    unknown = False

    def compare(a: Expr, b: Expr) -> int:
        nonlocal unknown
        side = w.side(less(a, b))
        if side == 0:
            unknown = True
        return side

    out = sorted(places, key=cmp_to_key(compare))
    return None if unknown else out


def _between(w: Work, f: Expr, a: Expr, b: Expr | None) -> Expr | None:
    """``f`` for ``a < x < b`` without steps, bars and pieces"""
    here = neat(quotient(total(a, b), Int(2))) if b is not None else neat(total(a, ONE))

    def sign(u: Expr) -> int:
        return w.side(neat(substitute(u, {w.x: here}))) or _sign_all(w, u)

    def inside(e: Expr) -> Expr | None:
        if isinstance(e, Piecewise):
            for piece, c in e.pieces:
                held = True if isinstance(c, Claim) else _holds(c, sign)
                if held is None:
                    return None
                if held:
                    return inside(piece)
            return ZERO
        if isinstance(e, Apply) and e.fn in ("step", "abs") and depends(e, w.x):
            side = sign(e.args[0])
            if side == 0:
                return None
            if e.fn == "step":
                return ONE if side > 0 else ZERO
            return e.args[0] if side > 0 else minus(e.args[0])
        children = e.children()
        new = []
        for c in children:
            value = inside(c)
            if value is None:
                return None
            new.append(value)
        return e if tuple(new) == children else tidy(e.rebuild(tuple(new)))

    return inside(f)


def _holds(c: Expr, sign: object) -> bool | None:
    assert callable(sign)
    if isinstance(c, (Lt, Le, Gt, Ge)):
        gap = less(c.rhs, c.lhs) if isinstance(c, (Lt, Le)) else less(c.lhs, c.rhs)
        if INF in (c.lhs, c.rhs):
            return True
        side = sign(gap)
        return None if side == 0 else side > 0
    parts = [_holds(x, sign) for x in c.children()]
    if None in parts or not parts:
        return None
    return all(parts)


__all__ = ["Piece", "by_definition", "cut"]
