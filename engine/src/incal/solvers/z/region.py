r"""Where a Z transform exists.

The sum of a one-sided sequence converges outside of the smallest circle that has all
singular places of ``X(z)`` inside or on it. So the region is read from the value that was
found: ``|z| > 3`` for ``\frac{z}{z-2} + \frac{z}{z-3}``. A sequence for ``n < 0`` converges
inside of the largest circle without singular places. The verifier finds the same radius from
the numbers ``x[n]`` themselves.
"""

from __future__ import annotations

from collections.abc import Iterable, Iterator

from incal.ir.nodes import And, Apply, Const, Expr, Frac, Gt, Lt, Mul, Ne, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters
from incal.solvers.fourier.common import complex_parts, has_i
from incal.solvers.laplace.common import Work as LaplaceWork
from incal.solvers.laplace.fractions import polynomial, read_fraction, square_root
from incal.solvers.odes.common import neat
from incal.solvers.z.common import (
    ONE,
    TWO,
    ZERO,
    E,
    Work,
    ZError,
    depends,
    minus,
    product,
    quotient,
    root,
    tidy,
    total,
)
from incal.solvers.z.forms import arranged
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.signs import number_sign
from incal.verify.transform_terms import Reader


def modulus(w: Work, e: Expr) -> Expr:
    """``|e|``: 2 for -2, ``|a|``, 1 for ``e^{i\\omega}``"""
    q = rational_value(e)
    if q is not None:
        return tidy(minus(e)) if q < 0 else e
    if isinstance(e, Neg):
        return modulus(w, e.arg)
    if isinstance(e, Root) and e.index == TWO:
        plain = square_root(e.radicand)
        if plain is not None:
            return modulus(w, plain)
    if isinstance(e, Mul):
        return neat(product(*(modulus(w, x) for x in e.factors)))
    if isinstance(e, Frac):
        return neat(quotient(modulus(w, e.num), modulus(w, e.den)))
    if isinstance(e, Pow) and e.base == E:
        parts = complex_parts(e.exp)
        if parts is not None:
            return ONE if parts[0] == ZERO else Pow(E, parts[0])
    if isinstance(e, Pow) and not has_i(e.exp):
        return neat(Pow(modulus(w, e.base), e.exp))
    if isinstance(e, Const) and has_i(e):
        return ONE
    if has_i(e):
        parts = complex_parts(e)
        if parts is not None:
            return root(tidy(total(Pow(parts[0], TWO), Pow(parts[1], TWO))))
    if not free_letters(e):
        sign = number_sign(e)
        if sign is not None:
            return neat(minus(e)) if sign[0] < 0 else e
    if w.is_positive_now(e):
        return e
    return Apply("abs", (e,))


def singular(w: Work, v: Expr) -> list[Expr] | None:
    """The distances of the singular places of ``v`` from 0; ``None`` when they are not
    known"""
    out: list[Expr] = []
    for below in _below(v, w.s):
        found = _distances(w, below)
        if found is None:
            return None
        out += [r for r in found if r not in out]
    return out


def _below(v: Expr, z: Sym) -> Iterator[Expr]:
    """What must not be 0, also inside of logarithms"""
    for _, x in v.walk():
        if isinstance(x, Frac) and depends(x.den, z):
            yield x.den
        elif isinstance(x, Pow) and depends(x.base, z):
            k = rational_value(x.exp)
            if k is None or k < 0 or k.denominator != 1:
                yield x.base
        elif isinstance(x, Apply) and x.fn == "ln":
            u = x.args[0]
            yield u.num if isinstance(u, Frac) else u
        elif isinstance(x, Apply) and x.fn == "arctan" and depends(x, z):  # u^2 = -1
            u = x.args[0]
            top, low = (u.num, u.den) if isinstance(u, Frac) else (u, ONE)
            yield tidy(total(_squared(top), _squared(low)))


def _squared(e: Expr) -> Expr:
    return e.radicand if isinstance(e, Root) and e.index == TWO else Pow(e, TWO)


def _distances(w: Work, below: Expr) -> list[Expr] | None:
    z = w.s
    parts = below.factors if isinstance(below, Mul) else (below,)
    out: list[Expr] = []
    for x in parts:
        base = x.base if isinstance(x, Pow) and depends(x.base, z) else x
        base = base.radicand if isinstance(base, Root) else base
        if not depends(base, z):
            continue
        found = _of_polynomial(w, base)
        if found is None:
            return None
        out += found
    return out


def _of_polynomial(w: Work, e: Expr) -> list[Expr] | None:
    z = w.s
    p = polynomial(e, z, Reader(z, ()))
    if p is None:
        return _line_with_i(w, e)
    if len(p) == 2:
        return [modulus(w, neat(quotient(p[0], p[1])))] if p[0] != ZERO else [ZERO]
    if len(p) == 3 and (free_letters(e) - {z} or _waves_in(p[1])):
        found = _two_places(w, *p)
        if found is not None or free_letters(e) - {z}:
            return found
    h = LaplaceWork(z, z, w.ctx, w.conditions, needs=w.needs, used=w.used)
    r = read_fraction(h, quotient(ONE, e))
    if r is None:
        return None
    out: list[Expr] = []
    for f in r.factors:
        if f.gamma is None:
            out.append(modulus(w, f.at))
            continue
        sign = _sign(f.gamma)
        if sign is None:
            return None
        if sign > 0:
            out.append(neat(root(neat(total(product(f.at, f.at), f.gamma)))))
        else:
            r_ = neat(root(neat(minus(f.gamma))))
            out += [modulus(w, neat(total(f.at, r_))), modulus(w, neat(total(f.at, minus(r_))))]
    return out


def _line_with_i(w: Work, e: Expr) -> list[Expr] | None:
    """``z - e^{i\\omega}``"""
    terms = getattr(e, "terms", (e,))
    if [t for t in terms if depends(t, w.s)] != [w.s]:
        return None
    rest = [t for t in terms if t != w.s]
    return [modulus(w, rest[0] if len(rest) == 1 else tidy(total(*rest)))] if rest else [ZERO]


def _waves_in(e: Expr) -> set[str]:
    names = {x.fn for _, x in e.walk() if isinstance(x, Apply)}
    return names if names & {"cos", "sin", "cosh", "sinh"} else set()


def _two_places(w: Work, c: Expr, b: Expr, a: Expr) -> list[Expr] | None:
    """``z^2 - 2az\\cos b + a^2``: both places have the distance ``|a|``"""
    square = neat(quotient(c, a))
    waves = _waves_in(b)
    if waves & {"cosh", "sinh"}:
        (u,) = {x.args[0] for _, x in b.walk() if isinstance(x, Apply)} or (ZERO,)
        far = modulus(w, u)
        front = modulus(w, neat(root(square)))
        return [neat(product(front, Pow(E, far)))]
    if waves and waves <= {"cos", "sin"}:
        return [modulus(w, neat(root(square)))]
    return None


def _sign(e: Expr) -> int | None:
    try:
        found = number_sign(e)
    except (UndecidedError, UnsupportedError):
        return None
    return None if found is None else found[0]


# -- the largest and the smallest circle -----------------------------------------------------
def extreme(w: Work, circles: Iterable[Expr], *, largest: bool = True) -> list[Expr]:
    """The circles that count: of the numbers only the largest one"""
    numbers: list[Expr] = []
    others: list[Expr] = []
    for r in circles:
        (others if free_letters(r) else numbers).append(r)
    best: Expr | None = None
    for r in numbers:
        if best is None or (_sign(neat(total(r, minus(best)))) or 0) * (1 if largest else -1) > 0:
            best = r
    out = [] if best is None or (best == ZERO and others) else [best]
    for r in others:
        if r not in out:
            out.append(r)
    return out


def outside(w: Work, value: Expr) -> tuple[Expr, ...] | None:
    """``|z| > 3``, or ``z \\ne 0`` for a function with no other singular place"""
    circles = singular(w, value)
    if circles is None:
        return None
    if not circles:
        return ()
    kept = extreme(w, circles)
    if kept == [ZERO]:
        return (Ne(w.s, ZERO),)
    size = Apply("abs", (w.s,))
    return tuple(Gt(size, arranged(r, w.s)) for r in kept)


def need_ring(w: Work, low: Expr, high: Expr) -> None:
    """``|a| < |b|`` when the transform exists only then; :class:`ZError` when no ``z`` is
    left"""
    if low == ZERO:
        return
    if not (free_letters(low) or free_letters(high)):
        if (_sign(neat(total(high, minus(low)))) or 0) <= 0:
            raise ZError("z-none-ring", {"low": low, "high": high})
        return
    need: Lt | Gt = Lt(low, ONE) if neat(product(low, high)) == ONE else Lt(low, high)
    if isinstance(low, Pow) and low.base == E and isinstance(high, Pow) and high.base == E:
        need = Lt(low.exp, high.exp)  # e^{-a} < e^{a}
        if neat(total(low.exp, high.exp)) == ZERO:
            need = Gt(high.exp, ZERO)
    if not w.is_positive_now(neat(total(need.rhs, minus(need.lhs)))) and need not in w.needs:
        w.needs.append(need)


def between(w: Work, right: Expr | None, left: Expr | None) -> tuple[Expr, ...] | None:
    """``r_1 < |z| < r_2`` for the values of the two parts of a two-sided transform"""
    size = Apply("abs", (w.s,))
    low = [] if right is None else singular(w, right)
    high = [] if left is None else singular(w, left)
    if low is None or high is None:
        return None
    inner = extreme(w, low)
    outer = extreme(w, [r for r in high if r != ZERO], largest=False)
    inner, outer = ([arranged(r, w.s) for r in side] for side in (inner, outer))
    if len(inner) == 1 and len(outer) == 1:
        need_ring(w, inner[0], outer[0])
    if len(inner) > 1 or len(outer) > 1:
        return (*(Gt(size, r) for r in inner), *(Lt(size, r) for r in outer))
    if not outer:
        return outside(w, right) if right is not None else ()
    if not inner:
        return (Lt(size, outer[0]),)
    return (And((Lt(inner[0], size), Lt(size, outer[0]))),)


__all__ = ["between", "extreme", "modulus", "need_ring", "outside", "singular"]
