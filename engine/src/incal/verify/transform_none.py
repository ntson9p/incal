r"""Proofs that a function has no Laplace transform.

``\int_0^\infty e^{-st}f(t)\,dt`` has no value for any ``s`` in three cases:

* near 0 the function is as large as ``1/t`` (:class:`NotIntegrableError` of
  :mod:`incal.verify.transform_terms`);
* it has a pole at a place ``t_0 > 0``: ``f = N/D`` with ``D(t_0) = 0`` and
  ``N(t_0) \neq 0``. ``D`` is smooth there, so ``|D(t)| \le C|t - t_0|``, and ``|f|`` is at
  least as large as ``c/|t - t_0|``, which has no integral;
* it grows faster than every ``e^{ct}``: one term ``c t^p e^{q(t)}`` with a polynomial ``q``
  of degree 2 or more and a positive leading coefficient is larger than all other terms.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.convergence import sequence_limit
from incal.verify.growth import OscillationError
from incal.verify.signs import number_sign
from incal.verify.transform_terms import Reader, is_zero

BOUNDED: Final = frozenset({"sin", "cos", "arctan", "tanh", "erf", "erfc", "step"})
SMOOTH: Final = frozenset({"sin", "cos", "sinh", "cosh"})
_IMPULSES: Final = 4
"""``1, s, s^2, s^3`` are the transforms of impulses that are looked at."""
_E: Final = Const(ConstKind.E)
_PI: Final = Const(ConstKind.PI)
_PERIODIC: Final = {"tan": ("sin", "cos"), "sec": (None, "cos"), "csc": (None, "sin")} | {
    "cot": ("cos", "sin")
}


@dataclass(frozen=True)
class Pole:
    """``f`` has a pole at ``at``."""

    at: Expr


@dataclass(frozen=True)
class TooFast:
    """``f`` grows faster than every ``e^{ct}``; ``term`` is its largest term."""

    term: Expr


def why_none(f: Expr, t: Sym) -> Pole | TooFast | None:
    """Why ``f`` has no transform; ``None`` when no reason is found."""
    try:
        pole = _pole(f, t)
        return Pole(pole) if pole is not None else _too_fast(f, t)
    except (UnsupportedError, UndecidedError):
        return None


# -- poles -----------------------------------------------------------------------------
def goes_to_zero(f: Expr, s: Sym) -> bool | None:
    """``f(s) \\to 0`` for ``s \\to \\infty`` over the whole numbers; ``None``: not known."""
    if any(x != s for x in f.free_symbols()):
        return None
    try:
        found = sequence_limit(f, s)
    except (UnsupportedError, UndecidedError, OscillationError):
        return None
    return found is not None and found[0] == 0 and found[1].sign() == 0


def has_no_function(f: Expr, s: Sym) -> bool:
    """Is it proved that no function has the transform ``f(s)``, and is an answer with
    impulses out of the question? For large ``s``, ``\\int_0^\\infty e^{-st}f(t)\\,dt`` goes to
    0; so ``f(s)`` must do it too, also when ``s`` is a whole number. An impulse has the
    transform 1, and its derivatives have ``s``, ``s^2``, …"""
    if goes_to_zero(f, s) is not False:
        return False
    for n in range(_IMPULSES):
        try:
            found = sequence_limit(Frac(f, Pow(s, Int(n))) if n else f, s)
        except (UnsupportedError, UndecidedError, OscillationError):
            return False
        if found is not None and found[0] == 0 and found[1].sign() != 0:
            return False
    return True


def _factors(e: Expr) -> Iterator[tuple[Expr, bool]]:
    """The factors, with ``True`` for those below."""
    if isinstance(e, Neg):
        yield from _factors(e.arg)
    elif isinstance(e, Mul):
        for x in e.factors:
            yield from _factors(x)
    elif isinstance(e, Frac):
        yield from _factors(e.num)
        for x, below in _factors(e.den):
            yield x, not below
    elif isinstance(e, Apply) and e.fn in _PERIODIC:
        top, low = _PERIODIC[e.fn]
        if top is not None:
            yield Apply(top, e.args), False
        yield Apply(low, e.args), True
    elif isinstance(e, Pow) and (rational_value(e.exp) or 0) < 0:
        q = rational_value(e.exp)
        assert q is not None
        yield Pow(e.base, num(-q)), True
    else:
        yield e, False


def _pole(f: Expr, t: Sym) -> Expr | None:
    """The first place ``t_0 > 0`` with a pole of ``f``."""
    if isinstance(f, Add):  # a pole of one term, where all others are smooth
        for x in f.terms:
            at = _pole(x, t)
            others = [y for y in f.terms if y is not x]
            if at is not None and all(_is_smooth(y, t) for y in others):
                return at
        return None
    top = [x for x, below in _factors(f) if not below]
    low = [x for x, below in _factors(f) if below]
    if not all(_is_smooth(x, t) for x in top):
        return None
    for d in low:
        base, order = (d.base, rational_value(d.exp)) if isinstance(d, Pow) else (d, Fraction(1))
        if order is None or order < 1 or not _is_smooth(base, t):
            continue
        for at in _zeros(base, t):
            if all(_sign(substitute(x, {t: at})) != 0 for x in top):
                return at
    return None


def _sign(e: Expr) -> int:
    found = number_sign(e)
    if found is None:
        raise UndecidedError("a number without a known sign")
    return found[0]


def _is_smooth(e: Expr, t: Sym) -> bool:
    """A formula with a derivative at every place ``t > 0``."""
    if e.free_of(t) or e == t:
        return not any(isinstance(n, Sym) and n != t for _, n in e.walk())
    if isinstance(e, (Neg, Add, Mul)):
        return all(_is_smooth(x, t) for x in e.children())
    if isinstance(e, Frac):
        return e.den.free_of(t) and _is_smooth(e.num, t) and _is_smooth(e.den, t)
    if isinstance(e, Pow):
        q = rational_value(e.exp)
        if q is not None and q.denominator == 1 and q >= 0:
            return _is_smooth(e.base, t)
        return e.base == _E and _is_smooth(e.exp, t)
    return isinstance(e, Apply) and e.fn in SMOOTH and _is_smooth(e.args[0], t)


def _zeros(d: Expr, t: Sym) -> Iterator[Expr]:
    """Places ``t_0 > 0`` with ``d(t_0) = 0``."""
    reader = Reader(t)
    if isinstance(d, Apply) and d.fn in ("sin", "cos"):
        k, b = reader.line(d.args[0])
        first = Int(0) if d.fn == "sin" else Frac(_PI, Int(2))
        for n in range(-6, 7):
            u = Add((first, Mul((Int(n), _PI)), Neg(b))) if n else Add((first, Neg(b)))
            yield from _checked(d, t, Frac(u, k))
        return
    if isinstance(d, Add) or d == t:
        parts = reader.read(d)
        powers: dict[int, Expr] = {}
        for x in parts.terms:
            q = rational_value(x.p)
            if q is None or q.denominator != 1 or q < 0 or x.wave or x.start is not None:
                return
            if rational_value(x.rate) != 0:
                return
            powers[int(q)] = Add((powers[int(q)], x.c)) if int(q) in powers else x.c
        for at in _roots(powers):
            yield from _checked(d, t, at)


def _roots(powers: dict[int, Expr]) -> Iterator[Expr]:
    a, b, c = (powers.get(k, Int(0)) for k in (2, 1, 0))
    if max(powers, default=0) == 1:
        yield Frac(Neg(c), b)
    elif max(powers, default=0) == 2:
        if b == Int(0):
            yield Root(Frac(Neg(c), a), Int(2))
            return
        inside = Add((Pow(b, Int(2)), Neg(Mul((Int(4), a, c)))))
        if _sign(inside) >= 0:
            for sign in (1, -1):
                root = Root(inside, Int(2))
                top = Add((Neg(b), root if sign > 0 else Neg(root)))
                yield Frac(top, Mul((Int(2), a)))


def _checked(d: Expr, t: Sym, at: Expr) -> Iterator[Expr]:
    from incal.algebra.simplify import simplified  # noqa: PLC0415 - next to its use

    short = simplified(at)
    if _sign(at) > 0 and is_zero(substitute(d, {t: short})):
        yield short


# -- growth ----------------------------------------------------------------------------
def _too_fast(f: Expr, t: Sym) -> TooFast | None:
    terms = f.terms if isinstance(f, Add) else (f,)
    sizes = [_size(x, t) for x in terms]
    if any(x is None for x in sizes):
        return None
    known = [x for x in sizes if x is not None]
    best = max(range(len(terms)), key=lambda i: known[i][0])
    exponent, exact = known[best]
    if not exact or len([k for k, _ in known if k == exponent]) > 1:
        return None
    degree = len(exponent) - 1
    if degree < 2 or exponent[0] <= 0:
        return None
    return TooFast(terms[best])


def _size(e: Expr, t: Sym) -> tuple[tuple[Fraction, ...], bool] | None:
    """The polynomial ``q`` in ``c t^p e^{q}`` as its coefficients from ``t^4`` down, and
    whether the size is exact (no factor that can be near 0)."""
    exponent, exact = [Fraction(0)] * (_TOP + 1), True
    for x, below in _factors(e):
        if x.free_of(t):
            _sign(x)
            continue
        base = x.base if isinstance(x, Pow) and x.base != _E else x
        if base == t:
            continue
        if isinstance(x, Pow) and x.base == _E:
            q = _polynomial(x.exp, t)
            if q is None:
                return None
            for k, c in q.items():
                exponent[_TOP - k] += -c if below else c
            continue
        if isinstance(x, Apply) and x.fn in BOUNDED and not below:
            exact = False
            continue
        return None
    first = next((i for i, c in enumerate(exponent) if c), _TOP)
    return (tuple(exponent[first:]) if exact or exponent[first] else (Fraction(0),)), exact


_TOP: Final = 4


def _polynomial(e: Expr, t: Sym) -> dict[int, Fraction] | None:
    out: dict[int, Fraction] = {}
    for x in Reader(t).read(e).terms:
        n, c = rational_value(x.p), rational_value(x.c)
        if n is None or n.denominator != 1 or not 0 <= n <= _TOP or c is None:
            return None
        if x.wave or x.start is not None or rational_value(x.rate) != 0:
            return None
        out[int(n)] = out.get(int(n), Fraction(0)) + c
    return out


__all__ = ["Pole", "TooFast", "goes_to_zero", "has_no_function", "why_none"]
