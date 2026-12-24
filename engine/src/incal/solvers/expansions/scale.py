r"""Terms of an expansion as expressions: ``\frac{7x^3}{360}``,
``\frac{x\ln x}{2}``, ``-2e^{-2x}``, ``O(x^{5/2})``.

The verifier's expansions (:mod:`incal.verify.growth`) are sums of constants
times monomials in a number ``n \to \infty``. Here ``n = \frac{1}{x}`` for ``x \to
0^+`` and ``n = -\frac{1}{x}`` for ``x \to 0^-``, or ``n = \pm x`` for ``x \to
\pm\infty``. (A point ``a \ne 0`` is moved to 0 first.)
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from math import lcm, prod
from typing import Final

from incal.algebra.simplify import tidy
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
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
from incal.verify.constants import (
    E_ATOM,
    ONE,
    Key,
    Num,
    UnsupportedError,
    exponential,
    inverse,
    number_expr,
    of,
)
from incal.verify.growth import LAST, LOGARITHMS, UNIT, Mono, N, Series, times, to_power

_ONE: Final = Int(1)
_E: Final = Const(ConstKind.E)
_L1, _L2, _L3 = LOGARITHMS
_Q0: Final = Fraction(0)


@dataclass
class _Factors:
    """A product: a sign, and what stands above and below the line."""

    sign: int = 1
    above: list[Expr] = field(default_factory=list)
    below: list[Expr] = field(default_factory=list)

    def put(self, base: Expr, k: Expr) -> None:
        """Times ``base^k``."""
        q = rational_value(k)
        if q == 0:
            return
        if isinstance(base, Neg) and q is not None and q.denominator == 1:
            base = base.arg
            self.sign *= -1 if q % 2 else 1
        if q is not None and q < 0:
            self.below.append(power_of(base, -q))
        elif q is not None:
            self.above.append(power_of(base, q))
        else:
            self.above.append(Pow(base, k))


def power_of(base: Expr, q: Fraction) -> Expr:
    """``x``, ``x^3``, ``\\sqrt{x}``, ``x^{3/2}``."""
    if q == 1:
        return base
    if q.numerator == 1:
        return Root(base, Int(q.denominator))
    return Pow(base, num(q))


@dataclass(frozen=True)
class Scale:
    """How a monomial is written in ``x``; ``sign`` is -1 for ``x \\to 0^-``
    and ``x \\to -\\infty``."""

    x: Sym
    sign: int
    infinite: bool

    @property
    def size(self) -> Expr:
        """``|x|``: ``x`` or ``-x``."""
        return self.x if self.sign > 0 else Neg(self.x)

    # -- monomials --------------------------------------------------------------------------
    def factors(self, m: Mono, power_of_e: Fraction = _Q0) -> _Factors:
        """The monomial, times a power of ``e`` that is put into its
        exponent: ``e^{x + \\frac{1}{2}}``."""
        out = _Factors()
        for g, k in m.log:
            if g == _L1:  # n^k
                out.put(self.size, _constant(k if self.infinite else -k))
            elif g == _L2:  # (\\ln n)^k
                out.put(self.log_n(), _constant(k))
            elif g == _L3:
                out.put(Apply("ln", (self.log_n(),)), _constant(k))
            elif g == LAST:
                out.put(Apply("ln", (Apply("ln", (self.log_n(),)),)), _constant(k))
        out.above += self._powers(dict(_exponentials(m)), power_of_e, out.below)
        return out

    def _powers(
        self, parts: dict[Mono, Num], power_of_e: Fraction, below: list[Expr]
    ) -> list[Expr]:
        """``e^{\\sum k g}``: ``x^x`` for ``g = x\\ln x``, ``2^x`` for ``k = \\ln
        2``, ``(\\frac{x}{e})^x`` for ``x\\ln x - x``; ``4^n`` goes ``below`` for
        ``k = -\\ln 4``."""
        out: list[Expr] = []
        plain = dict(parts)
        for g, power in parts.items():
            k = power
            if g.log[0][0] == _L1 and (_L2, ONE) in g.log:
                inner = times(g, to_power(_L1, -ONE))
                size = self.size
                if self.infinite and inner in plain:
                    found = _over_e(plain[inner] * inverse(k), size)
                    if found is not None:
                        del plain[inner]
                        size = found
                if isinstance(size, Frac) and k.sign() < 0:
                    size, k = Frac(size.den, size.num), -k
                out.append(Pow(size, self.term(k if self.infinite else -k, inner)))
                del plain[g]
        for g, k in parts.items():
            base = _base_of(k) if g in plain else None
            if base is not None and self.x.domain is Domain.INTEGER:  # 4^n
                whole = exponential(k).rational
                base = base if whole is None or whole > _READABLE else (num(whole), ONE)
            if base is None:
                continue
            del plain[g]
            if isinstance(base[0], Frac) and base[0].num == _ONE:  # \\frac{1}{4^n}
                below.append(Pow(base[0].den, self.term(base[1], g)))
            else:
                out.append(Pow(base[0], self.term(base[1], g)))
        exponent = [self.term(k, g) for g, k in plain.items()]
        if not exponent:  # e\\,x^x
            return [power_of(_E, power_of_e), *out] if power_of_e else out
        if power_of_e:
            exponent.append(num(power_of_e))
        return [*out, Pow(_E, add(*exponent))]

    def log_n(self) -> Expr:
        """``\\ln n``: ``\\ln x`` at infinity, ``-\\ln x`` for a small ``x``."""
        log = Apply("ln", (self.size,))
        return log if self.infinite else Neg(log)

    # -- terms ------------------------------------------------------------------------------
    def term(self, c: Num, m: Mono) -> Expr:
        """``c m``."""
        c, moved = _without_e(c) if _has_exponential(m) else (c, _Q0)
        found = self.factors(m, moved)
        minus = (c.sign() < 0) is not (found.sign < 0)
        value = _constant(-c if c.sign() < 0 else c)
        if isinstance(value, Neg):  # \\ln 5 \\sin 4 is less than 0
            value, minus = value.arg, not minus
        value, turned = _with_fewer_minus(value)
        minus = minus is not turned
        top, below = (value.num, value.den) if isinstance(value, Frac) else (value, _ONE)
        front = [f for f in _split(top) if f != _ONE]
        under = [f for f in _split(below) if f != _ONE]
        named: list[Expr] = [f for f in front if isinstance(f, Apply) and found.above]
        front = [f for f in front if f not in named]
        above = [*front, *_ordered(found.above, named)]
        beneath = [*under, *found.below]
        root = _is_root(self.size)
        if any(_is_any_root(self.size)(f) for f in found.above):
            above = _together(above)
        elif any(root(f) for f in found.below):
            over = next((f for f in front if _is_square_root(f)), None)
            low = None if over is None else _rationalized(over, under)
            if over is not None and low is not None:  # \\frac{1}{\\sqrt{2\\pi x}}
                above = [f for f in above if f != over]
                beneath = [*low, *found.below]
            elif isinstance(over, Root):  # \\sqrt{\\frac{2\\pi}{x}}, \\sqrt{\\frac{3}{4\\pi x}}
                down: Expr = self.size
                if any(_is_square_root(f) for f in under):
                    squares = [
                        f.radicand if isinstance(f, Root) else tidy(Pow(f, Int(2))) for f in under
                    ]
                    down = mul(*squares, down)
                    beneath = found.below
                inside = Root(Frac(over.radicand, down), Int(2))
                above = [inside if f == over else f for f in above]
                beneath = [f for f in beneath if not root(f)]
            beneath = _together(beneath)
        out = mul(*above) if above else _ONE
        if beneath:
            out = Frac(out, mul(*beneath))
        return Neg(out) if minus else out

    def sum(self, terms: Sequence[tuple[Num, Mono]]) -> Expr:
        written = [self.term(c, m) for c, m in terms]
        return add(*written) if written else Int(0)

    def order(self, m: Mono) -> Expr:
        """``O(x^3)``."""
        found = self.term(ONE, m)
        return Apply("O", (found.arg if isinstance(found, Neg) else found,))

    def written(self, s: Series) -> Expr:
        """The terms and the order of the rest, with a common exponential
        factor in front of a bracket."""
        if common(s):
            c, m = s.terms[0]
            back = to_power(m, -ONE)
            unit = inverse(c)
            inner = Series(
                tuple((d * unit, times(k, back)) for d, k in s.terms),
                None if s.rest is None else times(s.rest, back),
            )
            first = self.term(c, m)
            minus = isinstance(first, Neg)
            whole = mul(*_split(first.arg if isinstance(first, Neg) else first), self.plain(inner))
            return Neg(whole) if minus else whole
        return self.plain(s)

    def plain(self, s: Series) -> Expr:
        """The terms, and the order of the rest."""
        terms: list[Expr] = []
        for c, m in s.terms:
            t = self.term(c, m)
            terms += _spread(t) if m == UNIT else [t]
        if s.rest is not None:
            terms.append(self.order(s.rest))
        return Add(tuple(terms)) if len(terms) > 1 else terms[0] if terms else Int(0)


def _with_fewer_minus(v: Expr) -> tuple[Expr, bool]:
    """``-v`` and ``True`` when more than half of the terms in a bracket have a
    minus sign; a term without one comes first."""
    if isinstance(v, Frac):
        top, turned = _with_fewer_minus(v.num)
        return Frac(top, v.den), turned
    if isinstance(v, Mul):
        parts = [_with_fewer_minus(f) for f in v.factors]
        return Mul(tuple(f for f, _ in parts)), sum(t for _, t in parts) % 2 == 1
    if not isinstance(v, Add):
        return v, False
    terms, count = v.terms, sum(isinstance(t, Neg) for t in v.terms)
    turned = (2 * count, isinstance(terms[0], Neg)) > (len(terms), False)
    if turned:
        terms = tuple(t.arg if isinstance(t, Neg) else Neg(t) for t in terms)
    return Add(_positive_first(terms)), turned


def _positive_first(terms: tuple[Expr, ...]) -> tuple[Expr, ...]:
    k = next((i for i, t in enumerate(terms) if not isinstance(t, Neg)), 0)
    return (terms[k], *terms[:k], *terms[k + 1 :])


def _spread(e: Expr) -> tuple[Expr, ...]:
    """The terms of a constant, without a bracket around them."""
    if isinstance(e, Neg) and isinstance(e.arg, Add):
        turned = (t.arg if isinstance(t, Neg) else Neg(t) for t in e.arg.terms)
        return _positive_first(tuple(turned))
    return e.terms if isinstance(e, Add) else (e,)


def common(s: Series) -> bool:
    """Every term has the same exponential factor, as ``x^x e^{-x}``: the
    first term stands in front of a bracket."""
    if len(s.terms) < 2 or not _has_exponential(s.terms[0][1]):
        return False
    first = _exponentials(s.terms[0][1])
    others = [m for _, m in s.terms] + ([] if s.rest is None else [s.rest])
    return all(_exponentials(m) == first for m in others)


def _exponentials(m: Mono) -> tuple[tuple[Mono, Num], ...]:
    """The part ``e^{g}`` of a monomial, without powers and logarithms."""
    return tuple((g, k) for g, k in m.log if g not in (*LOGARITHMS, LAST))


def _has_exponential(m: Mono) -> bool:
    return bool(_exponentials(m))


def _without_e(c: Num) -> tuple[Num, Fraction]:
    """``(\\frac{9}{128}, \\frac{1}{2})`` for ``\\frac{9\\sqrt{e}}{128}``."""
    if len(c.parts) != 1:
        return c, _Q0
    key, _ = c.parts[0]
    k = dict(key).get(E_ATOM, _Q0)
    return (c * exponential(of(-k)), k) if k else (c, _Q0)


def _over_e(c: Num, size: Expr) -> Expr | None:
    """``\\frac{2x}{e}`` for ``x e^c`` with ``c = \\ln 2 - 1``, ``2x`` for ``c =
    \\ln 2``."""
    for k in (0, 1):
        q = exponential(c + of(k)).rational
        if q is not None:
            top = size if q.numerator == 1 else mul(Int(q.numerator), size)
            below: list[Expr] = [Int(q.denominator)] if q.denominator != 1 else []
            below += [_E] * k
            return Frac(top, mul(*below)) if below else top
    return None


def _base_of(k: Num) -> tuple[Expr, Num] | None:
    """``(2, 3)`` for ``3\\ln 2``: ``e^{3x\\ln 2} = 2^{3x}``, and ``(\\frac{3}{2}, 1)``
    for ``\\ln 3 - \\ln 2``."""
    if len(k.parts) != 1:
        q = exponential(k).rational
        return None if q is None else (num(q), ONE)
    (key, q) = k.parts[0]
    if len(key) != 1 or key[0][1] != 1 or key[0][0].log_of is None:
        return None
    base = number_expr(exponential(k.scaled(1 / q)), named=True)
    return None if base is None or isinstance(base, Frac) else (base, of(q))


def _one_logarithm(c: Num) -> Expr | None:
    """``\\frac{\\ln(2\\pi)}{2}`` for ``\\frac{\\ln 2}{2} + \\frac{\\ln\\pi}{2}``,
    also with a common factor such as ``\\frac{1}{e}``."""
    if len(c.parts) < 2:
        return None
    logs: list[tuple[Key, Fraction]] = []
    others: set[Key] = set()
    for key, q in c.parts:
        own = tuple(a for a in key if a[0].log_of is not None)
        if len(own) != 1 or own[0][1] != 1:
            return None
        logs.append((own, q))
        others.add(tuple(a for a in key if a not in own))
    if len(others) != 1:
        return None
    d = lcm(*(q.denominator for _, q in logs))
    whole = Num(tuple((k, q * d) for k, q in logs))
    inside = number_expr(exponential(whole), named=True)
    if inside is None or any(isinstance(n, Int) and n.value > _READABLE for _, n in inside.walk()):
        return None
    (rest,) = others
    front = number_expr(Num(((rest, Fraction(1, d)),)), named=True)
    if front is None:
        return None
    log = Apply("ln", (inside,))
    if isinstance(front, Frac):
        return Frac(log if front.num == _ONE else mul(front.num, log), front.den)
    return log if front == _ONE else mul(front, log)


_READABLE: Final = 10**6


def _constant(c: Num) -> Expr:
    found = _one_logarithm(c) or number_expr(c, named=True)
    if found is None:
        raise UnsupportedError("a constant without a name")
    return _one_root(found)


def _one_root(e: Expr) -> Expr:
    """``\\sqrt{2\\pi}`` for ``\\sqrt{2}\\sqrt{\\pi}``."""
    if isinstance(e, Frac):
        return Frac(_one_root(e.num), _one_root(e.den))
    return mul(*_together(list(e.factors))) if isinstance(e, Mul) else e


def _together(factors: list[Expr]) -> list[Expr]:
    """The square roots of a product as one: ``\\sqrt{6\\pi x}``, and also the
    other roots."""
    indices = dict.fromkeys(f.index for f in factors if isinstance(f, Root))
    for index in indices:
        factors = _as_one(factors, index)
    return factors


def _as_one(factors: list[Expr], index: Expr) -> list[Expr]:
    roots = [f for f in factors if isinstance(f, Root) and f.index == index]
    if len(roots) < 2:
        return factors
    parts = [g for f in roots for g in _split(f.radicand)]
    number = prod(g.value for g in parts if isinstance(g, Int))
    inside = [g for g in parts if not isinstance(g, Int)]
    if number != 1:
        inside.insert(0, Int(number))
    out: list[Expr] = []
    for f in factors:
        if f not in roots:
            out.append(f)
        elif f == roots[0]:
            out.append(Root(mul(*inside), index))
    return out


def _is_square_root(e: Expr) -> bool:
    return isinstance(e, Root) and rational_value(e.index) == 2


def _rationalized(root: Expr, below: list[Expr]) -> list[Expr] | None:
    """``\\sqrt{2}\\sqrt{\\pi}`` for ``\\frac{\\sqrt{2}}{2\\sqrt{\\pi}} =
    \\frac{1}{\\sqrt{2}\\sqrt{\\pi}}``."""
    s = root.radicand if isinstance(root, Root) else None
    if not isinstance(s, Int) or not below or not isinstance(below[0], Int):
        return None
    d, left = divmod(below[0].value, s.value)
    if left:
        return None
    return [*([] if d == 1 else [Int(d)]), root, *below[1:]]


def _is_root(size: Expr) -> Callable[[Expr], bool]:
    """``\\sqrt{x}``."""
    return lambda e: e == Root(size, Int(2))


def _is_any_root(size: Expr) -> Callable[[Expr], bool]:
    """``\\sqrt{x}``, ``\\sqrt[4]{x}``, …"""
    return lambda e: isinstance(e, Root) and e.radicand == size


def _split(e: Expr) -> list[Expr]:
    return list(e.factors) if isinstance(e, Mul) else [e]


def _ordered(factors: list[Expr], named: list[Expr]) -> list[Expr]:
    """Powers of ``x`` first, then functions and powers of ``e``:
    ``x\\ln x``, ``\\sqrt{x}\\,e^{-x}``."""
    logs = [f for f in factors if _is_log(f)]
    powers = [f for f in factors if isinstance(f, Pow) and f.base == _E]
    plain = [f for f in factors if f not in logs and f not in powers]
    return [*plain, *powers, *named, *logs]


def _is_log(e: Expr) -> bool:
    base = e.base if isinstance(e, Pow) else e.radicand if isinstance(e, Root) else e
    return isinstance(base, Apply)


__all__ = ["LOGARITHMS", "UNIT", "N", "Scale", "common", "power_of"]
