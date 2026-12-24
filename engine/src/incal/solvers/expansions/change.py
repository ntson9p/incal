r"""A new letter for a series that is not in whole powers of ``x - a``.

``\arctan x`` at infinity is a series in ``t = \frac{1}{x}``, ``\cos\sqrt x`` one
in ``t = \sqrt{x}``, ``\tanh x`` one in ``t = e^{-2x}``, and ``x^x`` one in ``t = x
\ln x``. The function is written with ``t``, its Laurent series at ``t = 0`` is
found by :mod:`incal.solvers.taylor`, and the powers of ``t`` are written with
``x`` again.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm
from typing import Final, Literal

from incal.algebra.simplify import tidy
from incal.ir.build import add, mul, num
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
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.solvers.expansions.scale import power_of
from incal.solvers.taylor.rewrite import constant
from incal.solvers.taylor.table import is_negative, minus
from incal.verify.polynomial import read_polynomial

_ONE: Final = Int(1)
_E: Final = Const(ConstKind.E)
MAX_POWER: Final = 60
"""The largest power of ``t`` in the function."""

type Kind = Literal["power", "decay", "own"]


@dataclass(frozen=True)
class Change:
    """``t = x^c``, ``t = e^{cx}`` or ``t = x\\ln x``."""

    t: Sym
    x: Sym
    kind: Kind
    c: Fraction = Fraction(1)
    base: Expr = _E
    """3 for ``t = 3^{cx}``."""

    @property
    def is_trivial(self) -> bool:
        return self.kind == "power" and self.c == 1

    @property
    def value(self) -> Expr:
        """``t`` in terms of ``x``."""
        return self.power(_ONE)

    # -- from t to x ------------------------------------------------------------------------------
    def factors(self, k: Expr) -> tuple[list[Expr], list[Expr]]:
        """``t^k`` as what stands above and below the line."""
        q = rational_value(k)
        if self.kind == "own":
            t = mul(self.x, Apply("ln", (self.x,)))
            return [t if q == 1 else Pow(t, k)], []
        if self.kind == "decay":
            return [Pow(self.base, _times(self.c, k, self.x))], []
        if q is not None:
            q *= self.c
            if q == 0:
                return [], []
            return ([power_of(self.x, q)], []) if q > 0 else ([], [power_of(self.x, -q)])
        size = _times(abs(self.c), k, None)
        return ([Pow(self.x, size)], []) if self.c > 0 else ([], [Pow(self.x, size)])

    def power(self, k: Expr) -> Expr:
        above, below = self.factors(k)
        top = mul(*above) if above else _ONE
        return Frac(top, mul(*below)) if below else top

    def back(self, e: Expr) -> Expr:
        """``e`` with ``x``: ``\\frac{(-1)^n}{x^{n+1}}`` for ``(-1)^n t^{n+1}``."""
        if e.free_of(self.t):
            return e
        if isinstance(e, Add):
            return add(*(self.back(t) for t in e.terms))
        if isinstance(e, Neg):
            return Neg(self.back(e.arg))
        if isinstance(e, Sum):
            return e.rebuild(tuple(self.back(c) if c == e.expr else c for c in e.children()))
        above: list[Expr] = []
        below: list[Expr] = []
        for f, stands_above in sorted(all_factors(e), key=lambda p: not p[0].free_of(self.t)):
            is_above = stands_above
            if f.free_of(self.t):
                (above if is_above else below).append(f)
                continue
            k = f.exp if isinstance(f, Pow) and f.base == self.t else _ONE if f == self.t else None
            if k is None:  # a sum with powers of t in a product
                (above if is_above else below).append(self.back(f))
                continue
            if self.kind == "decay" and not is_above:
                k, is_above = tidy(Neg(k)), True
            up, down = self.factors(k)
            above += up if is_above else down
            below += down if is_above else up
        above = [f for f in above if f != _ONE]
        below = [f for f in below if f != _ONE]
        top = mul(*above) if above else _ONE
        return Frac(top, mul(*below)) if below else top

    # -- from x to t ------------------------------------------------------------------------------
    def applied(self, e: Expr) -> Expr | None:
        """``e`` with ``t`` for ``x``; ``None`` when that has other parts."""
        found = self._applied(e)
        return None if found is None or not found.free_of(self.x) else found

    def _applied(self, e: Expr) -> Expr | None:
        if e.free_of(self.x):
            return e
        p = self.powers(e)
        if p is not None:
            return _laurent(p, self.t)
        if isinstance(e, Frac):
            quotient = self._quotient(e)
            if quotient is not None:
                return quotient
        if self.kind == "own" and isinstance(e, Pow) and e.base == _E:
            k = tidy(Frac(e.exp, mul(self.x, Apply("ln", (self.x,)))))
            return Pow(_E, tidy(mul(k, self.t))) if k.free_of(self.x) else None
        if isinstance(e, Pow) and e.exp.free_of(self.x):
            base = self._applied(e.base)
            return None if base is None else Pow(base, e.exp)
        kids = [self._applied(c) for c in e.children()]
        if None in kids:
            return None
        return e.rebuild(tuple(k for k in kids if k is not None))

    def _quotient(self, e: Frac) -> Expr | None:
        """``\\frac{t}{1+t}`` for ``\\frac{1}{x+1}``."""
        top, below = self.powers(e.num), self.powers(e.den)
        if below is None or not below:
            return None
        low = min(below)
        bottom = {k - low: c for k, c in below.items()}
        if top is None:
            inner = self._applied(e.num)
            if inner is None:
                return None
            rest = _laurent(bottom, self.t)
            if low <= 0:
                parts = [f for f in (_monomial(self.t, -low), *_factors(inner)) if f != _ONE]
                return _over(mul(*parts), bottom, self.t)
            under = [f for f in (_monomial(self.t, low), rest) if f != _ONE]
            return Frac(inner, mul(*under))
        if not top:
            return None
        first = min(top)
        k = first - low
        above = _laurent({j - first: c for j, c in top.items()}, self.t)
        if k > 0:
            factors = [_monomial(self.t, k), above]
            above = mul(*(f for f in factors if f != _ONE)) if above != _ONE else factors[0]
        if k >= 0:
            return _over(above, bottom, self.t)
        rest = _laurent(bottom, self.t)
        front = _monomial(self.t, -k)
        return Frac(above, front if rest == _ONE else mul(front, rest))

    def powers(self, e: Expr) -> dict[int, Expr] | None:
        """``e`` as a sum of constants times powers of ``t``."""
        if e.free_of(self.x):
            return {0: e} if rational_value(e) != 0 else {}
        own = self._own_power(e)
        if own is not None:
            c, k = own
            return {k: c} if abs(k) <= MAX_POWER else None
        if isinstance(e, Neg):
            inner = self.powers(e.arg)
            return None if inner is None else {k: _minus(c) for k, c in inner.items()}
        if isinstance(e, Add):
            return _added([self.powers(t) for t in e.terms])
        if isinstance(e, Mul):
            return _product([self.powers(f) for f in e.factors])
        if isinstance(e, Frac):
            top, below = self.powers(e.num), self.powers(e.den)
            if top is None or below is None or len(below) != 1:
                return None
            ((k, c),) = below.items()
            return {j - k: _constant(Frac(d, c)) for j, d in top.items()}
        if isinstance(e, Pow):
            n = rational_value(e.exp)
            inner = self.powers(e.base)
            if inner is None or n is None or n.denominator != 1 or not -MAX_POWER <= n <= 8:
                return None
            if n < 0:
                if len(inner) != 1:
                    return None
                ((k, c),) = inner.items()
                return {k * int(n): _constant(Pow(c, num(n)))}
            return _product([inner] * int(n))
        return None

    def _own_power(self, e: Expr) -> tuple[Expr, int] | None:
        """``(c, k)`` for ``c\\,t^k``."""
        if self.kind == "decay":
            if not (isinstance(e, Pow) and e.base == self.base):
                return None
            p = read_polynomial(e.exp, self.x)
            if p is None or len(p) > 2:
                return None
            k = p[1] / self.c
            c = _constant(Pow(self.base, num(p[0]))) if p[0] else _ONE
            return (c, int(k)) if k.denominator == 1 else None
        if self.kind == "own":
            return None
        q = _exponent(e, self.x)
        if q is None:
            return None
        q /= self.c
        return (_ONE, int(q)) if q.denominator == 1 else None


def _exponent(e: Expr, x: Sym) -> Fraction | None:
    """``\\frac{1}{2}`` for ``\\sqrt{x}``."""
    if e == x:
        return Fraction(1)
    if isinstance(e, Root) and e.radicand == x:
        k = rational_value(e.index)
        return None if not k else 1 / k
    if isinstance(e, Pow):
        inner, k = _exponent(e.base, x), rational_value(e.exp)
        return None if inner is None or k is None else inner * k
    return None


# -- which letter? ---------------------------------------------------------------------------------
def changes(e: Expr, x: Sym, t: Sym, *, infinite: bool, positive: bool) -> Iterator[Change]:
    """The letters in which ``e`` may be a series; ``positive``: ``x > 0``."""
    k = lcm(*(q.denominator for q in _exponents(e, x))) if positive else 1
    way = -1 if infinite else 1
    if k > 1 or infinite:
        yield Change(t, x, "power", Fraction(way, k))
    if infinite:
        for base, rates in _rates(e, x).items():
            d = lcm(*(q.denominator for q in rates))
            rate = Fraction(gcd(*(int(q * d) for q in rates)), d)
            yield Change(t, x, "decay", -rate if positive else rate, base)
        return
    if k == 1:
        yield Change(t, x, "power")
    if positive and any(isinstance(n, Apply) and n.fn == "ln" for _, n in e.walk()):
        yield Change(t, x, "own")
    if k == 1:
        yield Change(t, x, "power", Fraction(-1))


def _exponents(e: Expr, x: Sym) -> list[Fraction]:
    found = [_exponent(n, x) for _, n in e.walk()]
    return [q for q in found if q is not None] or [Fraction(1)]


def _rates(e: Expr, x: Sym) -> dict[Expr, list[Fraction]]:
    """2 for ``e^{2x+1}``, for each base larger than 1."""
    out: dict[Expr, list[Fraction]] = {}
    for _, n in e.walk():
        if isinstance(n, Pow) and n.base.free_of(x) and not n.exp.free_of(x):
            p, b = read_polynomial(n.exp, x), rational_value(n.base)
            if p is not None and len(p) == 2 and (n.base == _E or (b is not None and b > 1)):
                out.setdefault(n.base, []).append(abs(p[1]))
    return out


# -- small helpers ---------------------------------------------------------------------------------
def _times(c: Fraction, k: Expr, x: Sym | None) -> Expr:
    """``c\\,k\\,x``: ``-(n+1)x``, ``-2nx``, ``n - \\frac{1}{2}``."""
    letters = k.free_symbols()
    if x is None:
        out = tidy(mul(num(c), k)) if c != 1 else k
        if isinstance(k, Add) and c != 1:
            out = add(*(tidy(mul(num(c), t)) for t in k.terms))
        return out
    q = rational_value(k)
    if q is not None:
        return tidy(mul(num(c * q), x))
    size = abs(c)
    whole = mul(*(f for f in (num(size) if size != 1 else None, k, x) if f is not None))
    if size != 1 and not isinstance(k, Add) and letters:
        whole = tidy(whole)
    return Neg(whole) if c < 0 else whole


def _monomial(t: Sym, k: int) -> Expr:
    return _ONE if k == 0 else t if k == 1 else Pow(t, Int(k))


def _laurent(p: dict[int, Expr], t: Sym) -> Expr:
    """``\\frac{1}{t} + 2 + t``."""
    terms = []
    for k in sorted(p):
        c = p[k]
        minus_ = is_negative(c)
        size = minus(c) if minus_ else c
        top, below = (size.num, size.den) if isinstance(size, Frac) else (size, _ONE)
        above = [f for f in (top, _monomial(t, max(k, 0))) if f != _ONE]
        under = [f for f in (below, _monomial(t, max(-k, 0))) if f != _ONE]
        out = mul(*above) if above else _ONE
        if under:
            out = Frac(out, mul(*under))
        terms.append(Neg(out) if minus_ else out)
    return add(*terms) if terms else Int(0)


def _over(top: Expr, below: dict[int, Expr], t: Sym) -> Expr:
    rest = _laurent(below, t)
    return top if rest == _ONE else Frac(top, rest)


def _minus(c: Expr) -> Expr:
    return minus(c) if is_negative(c) else _constant(Neg(c))


def _constant(c: Expr) -> Expr:
    q = rational_value(c)
    return constant(c) if q is None else num(q)


def _added(parts: list[dict[int, Expr] | None]) -> dict[int, Expr] | None:
    out: dict[int, Expr] = {}
    for p in parts:
        if p is None:
            return None
        for k, c in p.items():
            out[k] = _constant(add(out[k], c)) if k in out else c
    return {k: c for k, c in out.items() if rational_value(c) != 0}


def _product(parts: list[dict[int, Expr] | None]) -> dict[int, Expr] | None:
    out: dict[int, Expr] = {0: _ONE}
    for p in parts:
        if p is None:
            return None
        new = [
            {j + k: d if c == _ONE else c if d == _ONE else _constant(mul(c, d))}
            for j, c in out.items()
            for k, d in p.items()
        ]
        joined = _added(list(new))
        if joined is None or len(joined) > MAX_POWER:
            return None
        out = joined
    return out


def all_factors(e: Expr) -> list[tuple[Expr, bool]]:
    """The factors of ``e``, and whether they stand above the line."""
    if isinstance(e, Mul):
        return [p for f in e.factors for p in all_factors(f)]
    if isinstance(e, Frac):
        above, below = all_factors(e.num), all_factors(e.den)
        return [*above, *((f, not up) for f, up in below)]
    return [(e, True)]


def _factors(e: Expr) -> tuple[Expr, ...]:
    return e.factors if isinstance(e, Mul) else (e,)


__all__ = ["Change", "all_factors", "changes"]
