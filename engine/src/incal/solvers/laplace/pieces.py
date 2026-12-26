r"""Sums with step functions as functions in pieces: ``0`` for ``t < 2`` and ``t - 2`` for
``t \ge 2`` for ``(t-2)u(t-2)``."""

from __future__ import annotations

from typing import Final

from incal.algebra.terms import expand
from incal.ir.nodes import Add, And, Apply, Expr, Frac, Ge, Int, Le, Lt, Mul, Neg, Piecewise, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.laplace.common import (
    ONE,
    PI,
    ZERO,
    Work,
    is_letter_free,
    minus,
    neat,
    product,
    quotient,
    terms_of,
    tidy,
    total,
)
from incal.solvers.odes.common import shortest
from incal.verify.constants import UnsupportedError
from incal.verify.signs import number_sign
from incal.verify.transform_terms import Reader

MAX_PIECES: Final = 5


def in_pieces(w: Work, value: Expr) -> Piecewise | None:
    """``value`` as a function in pieces; ``None`` without a step function, with an impulse,
    or when the order of the places is not known."""
    jumps = [n for _, n in value.walk() if isinstance(n, Apply) and n.fn == "step"]
    if not jumps or any(isinstance(n, Apply) and n.fn == "impulse" for _, n in value.walk()):
        return None
    places: dict[Expr, Expr] = {}
    for n in jumps:
        try:
            k, b = w.reader().line(n.args[0])
        except UnsupportedError:
            return None
        if tidy(k) != ONE:
            return None
        places[n] = tidy(minus(b))
    order = in_order(list(dict.fromkeys(places.values())))
    if order is None or len(order) + 1 > MAX_PIECES:
        return None
    rows: list[tuple[Expr, Expr]] = []
    for i in range(len(order) + 1):
        done = order[:i]
        on = {n: ONE if a in done else ZERO for n, a in places.items()}
        body = without_zeros(substitute(value, on))
        rows.append((_short(turned_back(body, w.t, w.reader())), _condition(w, order, i)))
    return Piecewise(tuple(rows))


def _condition(w: Work, order: list[Expr], i: int) -> Expr:
    t = w.t
    if i == 0:
        return Lt(t, order[0])
    if i == len(order):
        return Ge(t, order[-1])
    return And((Le(order[i - 1], t), Lt(t, order[i])))


def in_order(places: list[Expr]) -> list[Expr] | None:
    """The places from left to right."""
    out: list[Expr] = []
    for a in places:
        at = len(out)
        for i, b in enumerate(out):
            gap = neat(total(a, minus(b)))
            found = number_sign(gap) if is_letter_free(gap) else None
            if found is None:
                return None
            if found[0] < 0:
                at = i
                break
        out.insert(at, a)
    return out


def without_zeros(e: Expr) -> Expr:
    """Products with a factor 0 are left out, factors 1 too."""
    if isinstance(e, Add):
        return total(*(without_zeros(x) for x in e.terms))
    if isinstance(e, Neg):
        inner = without_zeros(e.arg)
        return ZERO if inner == ZERO else minus(inner)
    if isinstance(e, Mul):
        parts = [without_zeros(x) for x in e.factors]
        if ZERO in parts:
            return ZERO
        kept = [x for x in parts if x != ONE]
        return ONE if not kept else kept[0] if len(kept) == 1 else Mul(tuple(kept))
    if isinstance(e, Frac):
        top = without_zeros(e.num)
        return ZERO if top == ZERO else Frac(top, e.den)
    return e


def turned_back(e: Expr, t: Sym, reader: Reader) -> Expr:
    """``-\\sin t`` for ``\\sin(t - \\pi)``: quarter turns are taken out of the angles."""
    children = e.children()
    if children:
        e = e.rebuild(tuple(turned_back(c, t, reader) for c in children))
    if not (isinstance(e, Apply) and e.fn in {"sin", "cos"}):
        return e
    try:
        k, b = reader.line(e.args[0])
    except UnsupportedError:
        return e
    n = rational_value(tidy(product(Int(2), quotient(b, PI))))
    if n is None or n.denominator != 1 or n == 0 or k == ZERO:
        return e
    angle = tidy(product(k, t))
    turns = int(n) % 4 + (0 if e.fn == "sin" else 1)  # cos u = sin(u + a quarter turn)
    wave = Apply("sin" if turns % 2 == 0 else "cos", (angle,))
    return minus(wave) if turns % 4 in {2, 3} else wave


def _short(e: Expr) -> Expr:
    if len(terms_of(e)) == 1 and not any(isinstance(n, Add) for _, n in e.walk()):
        return tidy(e)
    return shortest(tidy(e), tidy(expand(e)), neat(e))


__all__ = ["in_order", "in_pieces", "without_zeros"]
