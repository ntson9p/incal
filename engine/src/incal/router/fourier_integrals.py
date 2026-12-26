r"""The Fourier transform written as its integral (ADR-0022 §5):
``\int_{-\infty}^{\infty} f(t)e^{-i\omega t}\,dt`` asks for the transform of ``f``, and
``\frac{1}{2\pi}\int_{-\infty}^{\infty} F(\omega)e^{i\omega t}\,d\omega`` for the inverse one.
The factor in front, the sign and ``2\pi`` in the exponent say which definition it is; an
integral that fits none of them stays an integral."""

from __future__ import annotations

from dataclasses import replace
from typing import Final

from incal.algebra.terms import normalize
from incal.ir.nodes import (
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Integral,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
    Transform,
    Tuple,
)

_ONE, _TWO = Int(1), Int(2)
_PI, _I, _E = Const(ConstKind.PI), Const(ConstKind.I), Const(ConstKind.E)
_INF: Final = Const(ConstKind.INF)
_MINUS_INF: Final = Const(ConstKind.NEG_INF)
_TURN: Final = Frac(_ONE, Mul((_TWO, _PI)))
_HALF_TURN: Final = Frac(_ONE, Root(Mul((_TWO, _PI)), _TWO))
_KINDS: Final = {
    (_ONE, False, -1): "fourier",
    (_TURN, False, 1): "inverse_fourier",
    (_HALF_TURN, False, -1): "fourier_unitary",
    (_HALF_TURN, False, 1): "inverse_fourier_unitary",
    (_ONE, True, -1): "fourier_frequency",
    (_ONE, True, 1): "inverse_fourier_frequency",
}
"""The factor in front, whether ``2\\pi`` is in the exponent, and its sign"""


def with_transform(e: Expr) -> Expr | None:
    """``e`` with the transform for the integral at its start; ``None`` without one."""
    if isinstance(e, Tuple) and "bare" in e.hints() and e.items:
        first = with_transform(e.items[0])
        return None if first is None else replace(e, items=(first, *e.items[1:]))
    front, area = _split(e)
    if area is None or area.upper != _INF or area.lower not in (Neg(_INF), _MINUS_INF):
        return None
    f, below = (area.expr.num, area.expr.den) if isinstance(area.expr, Frac) else (area.expr, _ONE)
    factors = list(f.factors) if isinstance(f, Mul) else [f]
    for i, x in enumerate(factors):
        found = _wave(x, area.var)
        if found is None:
            continue
        frequency, turns, sign = found
        kind = _KINDS.get((front, turns, sign))
        rest = factors[:i] + factors[i + 1 :]
        g: Expr = Mul(tuple(rest)) if len(rest) > 1 else rest[0] if rest else _ONE
        if kind is None or frequency in (*g.free_symbols(), *below.free_symbols()):
            return None
        return Transform(kind, g if below == _ONE else Frac(g, below), area.var, frequency)
    return None


def _split(e: Expr) -> tuple[Expr, Integral | None]:
    """``\\frac{1}{2\\pi}`` and the integral"""
    if isinstance(e, Integral):
        return _ONE, e
    if isinstance(e, Mul) and len(e.factors) == 2 and isinstance(e.factors[1], Integral):
        return _plain(e.factors[0]), e.factors[1]
    if isinstance(e, Frac) and isinstance(e.num, Integral):
        return _plain(Frac(_ONE, e.den)), e.num
    return e, None


def _plain(e: Expr) -> Expr:
    return next((x for x in (_TURN, _HALF_TURN) if normalize(e) == normalize(x)), e)


def _wave(e: Expr, x: Sym) -> tuple[Sym, bool, int] | None:
    """``\\omega``, no and ``-1`` for ``e^{-i\\omega x}``; yes for ``e^{-2\\pi i\\xi x}``"""
    if not (isinstance(e, Pow) and e.base == _E):
        return None
    sign, rest = _factors(e.exp)
    for needed in (_I, x):
        if rest.count(needed) != 1:
            return None
        rest.remove(needed)
    turns = _PI in rest and _TWO in rest
    if turns:
        rest.remove(_PI)
        rest.remove(_TWO)
    if len(rest) != 1 or not isinstance(rest[0], Sym):
        return None
    return rest[0], turns, sign


def _factors(e: Expr) -> tuple[int, list[Expr]]:
    if isinstance(e, Neg):
        sign, rest = _factors(e.arg)
        return -sign, rest
    if not isinstance(e, Mul):
        return 1, [e]
    sign, out = 1, list[Expr]()
    for f in e.factors:
        s, rest = _factors(f)
        sign *= s
        out += rest
    return sign, out


__all__ = ["with_transform"]
