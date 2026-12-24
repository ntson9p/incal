r"""The terms of a series with a letter ``x``, read in three forms.

* :func:`read_powers`: ``h(x)\, c_n\, g(x)^n``, a power series in ``g(x)``;
* :func:`read_gaps`: ``h(x)\, c_n\, g(x)^{e(n)}`` with whole exponents that
  grow faster than ``n``, such as ``n^2``, ``n!`` and ``2^n``: a power series
  with larger and larger gaps;
* :func:`bound_everywhere`: a number ``M_n`` with ``|a_n(x)| \le M_n`` for
  every ``x``, such as ``\frac{1}{n^2}`` for ``\frac{\cos nx}{n^2}``.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

from incal.algebra.simplify import CANCEL
from incal.algebra.terms import Options, expand, normalize, read_sum, write_sum
from incal.ir.build import add, mul, neg, num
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
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters
from incal.verify.constants import ZERO, UndecidedError, UnsupportedError
from incal.verify.convergence import sequence_limit
from incal.verify.polynomial import read_polynomial
from incal.verify.relations import domain_conditions
from incal.verify.tendency import sign_from

_EXPANDED: Final = Options(expand=True, combine=True)
_ONE: Final = Int(1)


# -- powers with n in the exponent -------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Powers:
    """``a_n = front \\cdot c \\cdot (ratio \\cdot base)^n``: ``front`` and
    ``base`` have the letters, ``c`` has ``n``, and ``ratio`` is a number.
    With an ``exponent`` it stands there instead of ``n``."""

    front: Expr
    c: Expr
    ratio: Expr
    base: Expr
    exponent: Expr | None = None

    @property
    def main(self) -> Expr:
        """``w = ratio \\cdot base``."""
        return normalize(mul(self.ratio, self.base), CANCEL)


def read_powers(a: Expr, n: Sym) -> Powers | None:
    """``a`` in this form; ``None`` when it does not have it or has no letter
    besides ``n`` in the base."""
    front: list[Expr] = []
    numbers: list[Expr] = []
    ratio: list[Expr] = []
    base: list[Expr] = []
    for b, k in powers_of(a, n):
        plain = not any(s != n for e in (b, k) for s in free_letters(e))
        line = line_in(k, n) if b.free_of(n) else None
        if line is None:
            if not plain:
                return None
            numbers.append(to_power(b, k))
            continue
        slope, rest = line
        if rational_value(slope) != 0:
            (ratio if plain else base).append(to_power(b, slope))
        (numbers if plain else front).append(to_power(b, rest))
    if not base:
        return None
    parts = (normalize(mul(*p), CANCEL) if p else Int(1) for p in (front, numbers, ratio, base))
    return Powers(*parts)


def powers_of(e: Expr, n: Sym) -> list[tuple[Expr, Expr]]:
    """``e`` as a product of powers. ``(uv)^k = u^k v^k`` is used for whole
    exponents only, so it holds for negative numbers too."""
    if isinstance(e, Neg):
        return [(Int(-1), Int(1)), *powers_of(e.arg, n)]
    if isinstance(e, Mul):
        return [f for x in e.factors for f in powers_of(x, n)]
    if isinstance(e, Frac):
        below = [(b, neg(k)) for b, k in powers_of(e.den, n)]
        return [*powers_of(e.num, n), *below]
    if isinstance(e, Pow) and _is_whole(e.exp, n):
        return [(b, mul(k, e.exp)) for b, k in powers_of(e.base, n)]
    if isinstance(e, Pow):
        return [(e.base, e.exp)]
    return [(e, Int(1))]


def _is_whole(k: Expr, n: Sym) -> bool:
    p = read_polynomial(k, n)
    return p is not None and all(c.denominator == 1 for c in p)


def to_power(b: Expr, k: Expr) -> Expr:
    """``b^k``, as ``\\frac{1}{b^{-k}}`` for a negative number ``k``."""
    k = normalize(k, CANCEL)
    v = rational_value(k)
    if v == 1:
        return b
    if v == 0:
        return Int(1)
    if v is not None and v < 0:
        return Frac(Int(1), b if v == -1 else Pow(b, num(-v)))
    return Pow(b, k)


def line_in(k: Expr, n: Sym) -> tuple[Expr, Expr] | None:
    """``(s, t)`` with ``k = sn + t``, both without ``n``."""
    slope: list[Expr] = []
    rest: list[Expr] = []
    for t in read_sum(expand(k), _EXPANDED):
        moving = [f for f in t.factors if f[0] == n]
        whole = write_sum([replace(t, factors=tuple(f for f in t.factors if f[0] != n))])
        if not whole.free_of(n) or (moving and moving[0][1] != 1):
            return None
        (slope if moving else rest).append(whole)
    return add(*slope) if slope else Int(0), add(*rest) if rest else Int(0)


# -- the numbers w for which \\sum c_n w^n converges -------------------------------------------


# -- exponents that grow faster than n ---------------------------------------------------------
def read_gaps(a: Expr, n: Sym) -> Powers | None:
    """``a`` with one power of the letters whose exponent grows faster than
    ``n``; ``None`` for anything else."""
    front: list[Expr] = []
    numbers: list[tuple[Expr, Expr]] = []
    moving: dict[Expr, list[Expr]] = {}
    for b, k in powers_of(a, n):
        if not free_letters(b) - {n} and not free_letters(k) - {n}:
            numbers.append((b, k))
        elif not b.free_of(n) or free_letters(k) - {n}:
            return None
        elif k.free_of(n):
            front.append(to_power(b, k))
        else:
            moving.setdefault(b, []).append(k)
    exponents = {normalize(add(*ks), _EXPANDED) for ks in moving.values()}
    if len(exponents) != 1:
        return None
    (e,) = exponents
    if not _grows_fast(e, n):
        return None
    ratio: list[Expr] = []
    rest: list[Expr] = []
    for b, k in numbers:
        signs = [s for s in (1, -1) if _is_zero(add(k, neg(e) if s > 0 else e))]
        if signs and b.free_of(n):
            ratio.append(to_power(b, Int(signs[0])))
        else:
            rest.append(to_power(b, k))
    parts = (normalize(mul(*p), CANCEL) if p else _ONE for p in (front, rest, ratio, [*moving]))
    return replace(Powers(*parts), exponent=e)


def _is_zero(e: Expr) -> bool:
    return rational_value(normalize(e, _EXPANDED)) == 0


def _grows_fast(e: Expr, n: Sym) -> bool:
    """Whole numbers ``e(n)`` with ``\\frac{e(n)}{n} \\to \\infty``."""
    if not _is_whole_valued(e, n):
        return False
    try:
        return sequence_limit(Frac(e, n), n) == (1, ZERO)
    except (UndecidedError, UnsupportedError):
        return False


def _is_whole_valued(e: Expr, n: Sym) -> bool:
    """A whole number for every ``n`` from 1 on: ``\\frac{n(n+1)}{2}``,
    ``n!``, ``2^n``, and sums and products of such."""
    p = read_polynomial(e, n)
    if p is not None:
        values = (sum((c * i**k for k, c in enumerate(p)), Fraction(0)) for i in range(len(p) + 1))
        return all(v.denominator == 1 for v in values)
    if isinstance(e, (Add, Mul, Neg)):
        return all(_is_whole_valued(c, n) for c in e.children())
    if not isinstance(e, (Apply, Pow)):
        return False
    line = read_polynomial(e.children()[-1], n)
    if line is None or any(c.denominator != 1 or c < 0 for c in line):
        return False
    base = rational_value(e.base) if isinstance(e, Pow) else None
    if isinstance(e, Apply):
        return e.fn == "factorial"
    return base is not None and base > 0 and base.denominator == 1


# -- one bound for every x -----------------------------------------------------------------------
_AT_MOST: Final[dict[str, Expr]] = {
    "sin": _ONE,
    "cos": _ONE,
    "tanh": _ONE,
    "arctan": Frac(Const(ConstKind.PI), Int(2)),
}
"""Functions that have a value for every number, and a bound of their size."""


@dataclass(frozen=True, slots=True)
class _Place:
    """The index, the first number it stands for, and the variable."""

    n: Sym
    first: int
    x: Sym

    def sign(self, e: Expr, *, weak: bool = False) -> int | None:
        return sign_from(e, self.n, self.first, weak=weak)

    def has_values(self, e: Expr) -> bool:
        return domain_conditions(e, self.x) == ()


def bound_everywhere(a: Expr, n: Sym, x: Sym, first: int) -> Expr | None:
    """``M_n \\ge |a_n(x)|`` without ``x``, for every real ``x`` and ``n \\ge``
    ``first``; then ``a_n(x)`` has a value for every ``x`` too. ``None``: not
    found."""
    if free_letters(a) - {n, x} or a.free_of(x):
        return None
    found = _bound(a, _Place(n, first, x))
    return None if found is None else normalize(found, CANCEL)


def _bound(e: Expr, at: _Place) -> Expr | None:
    if e.free_of(at.x):
        sign = at.sign(e, weak=True)
        return Apply("abs", (e,)) if sign is None else neg(e) if sign < 0 else e
    if isinstance(e, Neg):
        return _bound(e.arg, at)
    if isinstance(e, (Add, Mul)):
        parts = [_bound(c, at) for c in e.children()]
        known = [p for p in parts if p is not None]
        if len(known) < len(parts):
            return None
        return add(*known) if isinstance(e, Add) else mul(*known)
    if isinstance(e, Frac):
        top, low = _bound(e.num, at), _least(e.den, at)
        return None if top is None or low is None else Frac(top, low)
    if isinstance(e, Apply) and len(e.args) == 1:
        inside = e.args[0]
        if e.fn == "abs":
            return _bound(inside, at)
        return _AT_MOST.get(e.fn) if at.has_values(inside) else None
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        if k is not None and k.denominator == 1 and k > 0:
            inner = _bound(e.base, at)
            return None if inner is None else Pow(inner, e.exp)
        if _is_above_one(e.base) and isinstance(e.exp, Neg) and _is_never_negative(e.exp.arg, at):
            return _ONE  # e^{-n x^2}
    return None


def _least(e: Expr, at: _Place) -> Expr | None:
    """A positive number below ``e`` for every ``x``: ``n^2`` for ``n^2 +
    x^2``."""
    if e.free_of(at.x):
        return e if at.sign(e) == 1 else None
    if isinstance(e, Add):
        kept = [t for t in e.terms if t.free_of(at.x)]
        if not all(_is_never_negative(t, at) for t in e.terms if not t.free_of(at.x)):
            return None
        return _least(add(*kept), at) if kept else None
    if isinstance(e, Mul):
        parts = [_least(f, at) for f in e.factors]
        known = [p for p in parts if p is not None]
        return mul(*known) if len(known) == len(parts) else None
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        if k is not None and k.denominator == 1 and k > 0:
            inner = _least(e.base, at)
            return None if inner is None else Pow(inner, e.exp)
        if _is_above_one(e.base) and _is_never_negative(e.exp, at):
            return _ONE
    return None


def _is_above_one(e: Expr) -> bool:
    q = rational_value(e)
    return e == Const(ConstKind.E) or (q is not None and q > 1)


def _is_never_negative(e: Expr, at: _Place) -> bool:
    """A value that is not negative, for every ``x``: ``n x^2``, ``\\sin^2 x``."""
    if e.free_of(at.x):
        return at.sign(e, weak=True) in (0, 1)
    if isinstance(e, (Add, Mul)):
        return all(_is_never_negative(c, at) for c in e.children())
    if isinstance(e, Apply) and e.fn == "abs":
        return at.has_values(e)
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        even = k is not None and k.denominator == 1 and k > 0 and k % 2 == 0
        if even or _is_above_one(e.base):
            return at.has_values(e)
    return False


__all__ = [
    "Powers",
    "bound_everywhere",
    "line_in",
    "powers_of",
    "read_gaps",
    "read_powers",
    "to_power",
]
