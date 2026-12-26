r"""Places on a line in order, and functions without bars between them.

``|x|`` on ``-\pi < x < \pi`` is ``-x`` on the left part and ``x`` on the right part."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from fractions import Fraction
from itertools import pairwise
from typing import Final

from incal.algebra import poly
from incal.ir.build import num
from incal.ir.nodes import Apply, Const, ConstKind, Expr, Int, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.integral.common import as_poly
from incal.solvers.odes.common import evaluated, minus, neat, product, quotient, total
from incal.verify.constants import UnsupportedError
from incal.verify.fourier_series import Part
from incal.verify.given import sign_given
from incal.verify.signs import number_sign
from incal.verify.transform_terms import Reader

ZERO: Final[Expr] = Int(0)
PI: Final = Const(ConstKind.PI)
MAX_TURNS: Final = 20
"""Zeros of ``\\sin ax`` that are looked for on each side of 0."""
MAX_PARTS: Final = 12
SWITCHES: Final = ("abs", "step")


def is_nothing(e: Expr) -> bool:
    """``e`` is 0, seen by algebra"""
    return rational_value(neat(e)) == 0


def order(a: Expr, b: Expr, given: Sequence[Expr]) -> int:
    """1 for ``a < b``, -1 for ``a > b``, 0 when they are equal or when it is not known"""
    gap = neat(total(b, minus(a)))
    if not free_letters(gap):
        found = number_sign(gap)
        return 0 if found is None else found[0]
    return sign_given(gap, given)


def without_bars(parts: Sequence[Part], x: Sym, given: Sequence[Expr]) -> tuple[Part, ...]:
    """The function on smaller parts, each without ``|u|`` and ``u(x - a)``."""
    out: list[Part] = []
    for p in parts:
        inside: list[Expr] = []
        for u in _switches(p.f):
            for z in _zeros(u, x, p, given):
                if not any(is_nothing(total(z, minus(o))) for o in inside):
                    inside.append(z)
        ends = [p.low, *_in_order(inside, given), p.high]
        out += [Part(a, b, _opened(p.f, x, (a, b), given)) for a, b in pairwise(ends)]
        if len(out) > MAX_PARTS:
            raise UnsupportedError("too many parts")
    return tuple(_joined(out))


def _joined(parts: list[Part]) -> list[Part]:
    """One part for two neighbours with the same formula"""
    out = parts[:1]
    for p in parts[1:]:
        if out[-1].f == p.f:
            out[-1] = Part(out[-1].low, p.high, p.f)
        else:
            out.append(p)
    return out


def _switches(f: Expr) -> list[Expr]:
    found = (n.args[0] for _, n in f.walk() if isinstance(n, Apply) and n.fn in SWITCHES)
    return [u for u in dict.fromkeys(found) if free_letters(u)]


def _in_order(places: list[Expr], given: Sequence[Expr]) -> list[Expr]:
    out: list[Expr] = []
    for e in places:
        at = len(out)
        for i, o in enumerate(out):
            found = order(e, o, given)
            if not found:
                raise UnsupportedError("the order of two places")
            if found > 0:
                at = i
                break
        out.insert(at, e)
    return out


def _zeros(u: Expr, x: Sym, p: Part, given: Sequence[Expr]) -> list[Expr]:
    """The places inside of the part at which ``u`` can change its sign"""
    if u.free_of(x):
        return []
    out = []
    for z in _candidates(u, x):
        left, right = order(p.low, z, given), order(z, p.high, given)
        if left > 0 and right > 0:
            out.append(z)
        for side, end in ((left, p.low), (right, p.high)):
            if not side and not is_nothing(total(z, minus(end))):
                raise UnsupportedError("a place that is not known")
    return out


def _candidates(u: Expr, x: Sym) -> Iterator[Expr]:
    try:
        k, b = Reader(x).line(u)
    except UnsupportedError:
        yield from _other_zeros(u, x)
        return
    yield neat(quotient(minus(b), k))


def _other_zeros(u: Expr, x: Sym) -> Iterator[Expr]:
    if isinstance(u, Apply) and u.fn in ("sin", "cos"):
        k, b = Reader(x).line(u.args[0])
        turn = Fraction(0) if u.fn == "sin" else Fraction(1, 2)
        for m in range(-MAX_TURNS, MAX_TURNS + 1):
            yield neat(quotient(total(product(num(m + turn), PI), minus(b)), k))
        return
    p = as_poly(u, x)
    if p is None:
        raise UnsupportedError("a function with bars of this kind")
    roots = poly.rational_roots(p) or ()
    yield from (num(r) for r in roots)
    if not roots and poly.degree(p) == 2:
        c, b1, a = p
        inside = b1 * b1 - 4 * a * c
        if inside > 0:
            root = Root(num(inside), Int(2))
            yield neat(quotient(total(num(-b1), Neg(root)), num(2 * a)))
            yield neat(quotient(total(num(-b1), root), num(2 * a)))
    elif poly.count_real_roots(poly.squarefree(p)) != len(roots):
        raise UnsupportedError("a function with bars of this kind")


def _opened(f: Expr, x: Sym, ends: tuple[Expr, Expr], given: Sequence[Expr]) -> Expr:
    """``-x`` for ``|x|`` on the left of 0"""
    if isinstance(f, Apply) and f.fn in SWITCHES:
        u = f.args[0]
        middle = quotient(total(*ends), Int(2))
        at = evaluated(neat(substitute(u, {x: neat(middle)})))
        sign = order(ZERO, at, given)
        if not sign:
            raise UnsupportedError("a sign that is not known")
        if f.fn == "step":
            return Int(int(sign > 0))
        inner = _opened(u, x, ends, given)
        return inner if sign > 0 else minus(inner)
    if isinstance(f, Pow) and isinstance(f.base, Apply) and f.base.fn == "abs":
        q = rational_value(f.exp)
        if q is not None and q.denominator == 1 and q % 2 == 0:
            return Pow(_opened(f.base.args[0], x, ends, given), f.exp)
    children = f.children()
    if not children:
        return f
    new = f.rebuild(tuple(_opened(c, x, ends, given) for c in children))
    return new if new == f else product(new)


__all__ = ["is_nothing", "order", "without_bars"]
