r"""Terms made of factorials: ``\binom{n}{k}^2 x^k``, ``\frac{(-1)^k (2k)!}{4^k
k!^2 (2k+1)}``.

Such a term is a polynomial times powers of factorials ``(an + bk + c)!`` with
whole ``a``, ``b``, ``c``, linear factors below the fraction bar, and powers
``b^{un + vk + w}``. The quotient of two neighbours, for ``k`` or for ``n``, is then
a rational function. :class:`Term` holds one exactly.

A factorial of a negative number below the fraction bar makes the term 0, as in
``\binom{3}{5} = 0``. In this sense a term has a value for every ``k`` for which
the factorials above the bar have one.
"""

from __future__ import annotations

import math
from collections import Counter
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field, replace
from fractions import Fraction
from functools import reduce
from itertools import product as each_with_each
from typing import Final

from incal.algebra import mpoly
from incal.algebra.closed_form import Form, Quotient, factors_of, write_form
from incal.algebra.mpoly import MPoly
from incal.ir.build import mul
from incal.ir.nodes import Add, Apply, Domain, Expr, Frac, Int, Mul, Neg, Pow, Product, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute

Linear = tuple[int, ...]
"""``a_0 x_0 + a_1 x_1 + … + c``: the coefficients of the letters, then ``c``."""
Key = tuple[tuple[tuple[int, ...], Fraction], ...]
"""A polynomial as a hashable key."""

MAX_EXPONENT: Final = 40
MOVING: Final = 2
"""The first two letters are ``k`` and ``n``; no base of a power has them."""


_FACTOR: Final = Sym("factor#", Domain.INTEGER)
"""The index of a product."""


class NotProperError(Exception):
    """The expression is not a term of this kind."""


# -- linear forms -----------------------------------------------------------------------------
def as_linear(p: MPoly, size: int) -> Linear | None:
    """A polynomial of degree 1 with whole coefficients."""
    out = [0] * (size + 1)
    for m, v in p.items():
        if sum(m) > 1 or v.denominator != 1:
            return None
        out[m.index(1) if sum(m) else size] = int(v)
    return tuple(out)


def polynomial(u: Linear) -> MPoly:
    size = len(u) - 1
    out: MPoly = {}
    for i, c in enumerate(u[:-1]):
        if c:
            out |= mpoly.scaled(mpoly.letter(i, size), c)
    return mpoly.plus(out, mpoly.constant(u[-1], size))


def moved(u: Linear, i: int, by: int) -> Linear:
    """``u`` with ``x_i + by`` for the letter ``i``."""
    return (*u[:-1], u[-1] + u[i] * by)


def rising(u: Linear, count: int) -> list[Linear]:
    """``\\frac{(u + count)!}{u!} = (u+1) \\cdots (u+count)``."""
    return [(*u[:-1], u[-1] + i) for i in range(1, count + 1)]


def product_of(us: Iterable[Linear], size: int) -> MPoly:
    return reduce(mpoly.product, (polynomial(u) for u in us), mpoly.constant(1, size))


# -- terms ------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Term:
    r"""``top \cdot \prod_u (u!)^e \cdot \prod_v v^{-e} \cdot \prod_b b^u``"""

    letters: tuple[Sym, ...]
    top: MPoly
    factorials: tuple[tuple[Linear, int], ...] = ()
    below: tuple[tuple[Linear, int], ...] = ()
    """Linear factors of the denominator with their exponents."""
    powers: tuple[tuple[Key, Linear], ...] = ()

    @property
    def size(self) -> int:
        return len(self.letters)

    def moved(self, i: int, by: int) -> Term:
        """The term with ``x_i + by`` for the letter ``i``."""
        return replace(
            self,
            top=mpoly.shifted(self.top, i, by),
            factorials=tuple((moved(u, i, by), e) for u, e in self.factorials),
            below=tuple((moved(u, i, by), e) for u, e in self.below),
            powers=tuple((b, moved(u, i, by)) for b, u in self.powers),
        )

    def times(self, p: MPoly) -> Term:
        return replace(self, top=mpoly.product(self.top, p))

    def value(self, at: Mapping[Sym, Fraction]) -> Fraction | None:
        """The value for whole numbers, or ``None`` when there is none."""
        xs = [at[s] for s in self.letters]

        def linear(u: Linear) -> Fraction:
            return sum((a * x for a, x in zip(u, xs, strict=False)), Fraction(u[-1]))

        out = mpoly.value(self.top, xs)
        nothing = False
        real = [i for i, s in enumerate(self.letters) if s.domain is not Domain.INTEGER]
        least: dict[tuple[int, ...], Fraction] = {}
        left: Counter[tuple[int, ...]] = Counter()
        for u, e in self.factorials:
            kind = tuple(u[i] for i in real)
            if any(kind):
                least[kind] = min(linear(u), least.get(kind, linear(u)))
                left[kind] += e
        if any(left.values()):
            return None
        for u, e in self.factorials:
            v = linear(u)
            kind = tuple(u[i] for i in real)
            if kind in least:  # \frac{x!}{(x-k)!}: as many above as below, so x! is not needed
                gap = v - least[kind]
                if gap.denominator != 1:
                    return None
                for i in range(int(gap)):
                    if not v - i and e < 0:
                        return None
                    out *= (v - i) ** e
                continue
            if v.denominator != 1 or (v < 0 and e > 0):
                return None
            if v < 0:
                nothing = True
            else:
                out *= Fraction(math.factorial(int(v))) ** e
        for u, e in self.below:
            v = linear(u)
            if not v:
                return None
            out /= v**e
        for b, u in self.powers:
            base, v = mpoly.value(dict(b), xs), linear(u)
            if v.denominator != 1 or (not base and v < 0):
                return None
            out *= base ** int(v)
        return Fraction(0) if nothing else out


@dataclass
class _Reader:
    letters: tuple[Sym, ...]
    top: MPoly = field(default_factory=dict)
    factorials: dict[Linear, int] = field(default_factory=dict)
    below: dict[Linear, int] = field(default_factory=dict)
    powers: dict[Key, Linear] = field(default_factory=dict)

    @property
    def size(self) -> int:
        return len(self.letters)

    def polynomial(self, e: Expr) -> MPoly | None:
        v = rational_value(e)
        if v is not None:
            return mpoly.constant(v, self.size)
        if isinstance(e, Sym):
            return mpoly.letter(self.letters.index(e), self.size) if e in self.letters else None
        if isinstance(e, Neg):
            p = self.polynomial(e.arg)
            return None if p is None else mpoly.scaled(p, -1)
        if isinstance(e, (Add, Mul)):
            parts = [p for c in e.children() if (p := self.polynomial(c)) is not None]
            if len(parts) < len(e.children()):
                return None
            return reduce(mpoly.plus if isinstance(e, Add) else mpoly.product, parts)
        if isinstance(e, Frac):
            p, low = self.polynomial(e.num), rational_value(e.den)
            return None if p is None or not low else mpoly.scaled(p, 1 / low)
        if isinstance(e, Pow):
            p, k = self.polynomial(e.base), rational_value(e.exp)
            if p is None or k is None or k.denominator != 1 or not 0 <= k <= MAX_EXPONENT:
                return None
            return mpoly.power(p, int(k), self.size)
        return None

    def linear(self, e: Expr, *, real: bool = False) -> Linear:
        """``e`` as a linear form of whole letters (or ``real`` ones too)."""
        p = self.polynomial(e)
        u = None if p is None else as_linear(p, self.size)
        if u is None or not (
            real
            or all(s.domain is Domain.INTEGER for a, s in zip(u, self.letters, strict=False) if a)
        ):
            raise NotProperError
        return u

    def factorial(self, u: Linear, k: int) -> None:
        if u[-1] < 0 and not any(u[:-1]):
            raise NotProperError  # \\binom{2}{3}
        self.factorials[u] = self.factorials.get(u, 0) + k

    def binomial(self, above: Expr, chosen: Expr, k: int) -> None:
        r"""``\binom{x}{k} = \frac{x!}{k!(x-k)!}``, also for a real ``x``."""
        u, v = self.linear(above, real=True), self.linear(chosen)
        w = tuple(a - b for a, b in zip(u, v, strict=True))
        if w[-1] < 0 and not any(w[:-1]) and any(u[:-1]) and k > 0:
            self.top = {}  # \binom{n}{n+1} = 0 for n >= 0
            return
        self.factorial(u, k)
        self.factorial(v, -k)
        self.factorial(w, -k)

    def product(self, e: Product, k: int) -> None:
        r"""``\prod_{i=1}^{n} (x + i) = \frac{(x+n)!}{x!}``, also for a real ``x``."""
        if e.is_infinite:
            raise NotProperError
        inner = _Reader((*self.letters, _FACTOR), mpoly.constant(1, self.size + 1))
        inner.take(substitute(e.expr, {e.var: _FACTOR}), 1)
        low, high = self.linear(e.lower), self.linear(e.upper)
        if inner.factorials or inner.powers:
            raise NotProperError
        content, found = factors_of(inner.top, tuple(range(self.size + 1)))
        parts = [(as_linear(dict(key), self.size + 1), n) for key, n in found.items()]
        for u, n in (*parts, *((v, -n) for v, n in inner.below.items())):
            if u is None or abs(u[-2]) != 1:
                raise NotProperError
            if u[-2] == -1 and n % 2:  # x - i
                content = -content
            rest = tuple(x * u[-2] for x in (*u[:-2], u[-1]))
            self.run(rest, low, high, n * k, up=u[-2] == 1 or not any(rest[:-1]))
        if content != 1:
            many = tuple(b - a for a, b in zip(low, high, strict=True))
            self.power(mpoly.constant(content, self.size), (*many[:-1], many[-1] + 1), k)

    def run(self, u: Linear, low: Linear, high: Linear, k: int, *, up: bool) -> None:
        r"""``\\prod (u + i)^k``: ``\\frac{(u+high)!}{(u+low-1)!}``. When the factors are
        ``x - i``, the same with ``-u``: ``\\frac{(x-low)!}{(x-high-1)!}`` and a sign."""
        first, last = (tuple(a + b for a, b in zip(u, x, strict=True)) for x in (low, high))
        if up:
            self.factorial(last, k)
            self.factorial((*first[:-1], first[-1] - 1), -k)
            return
        self.factorial(tuple(-x for x in first), k)
        self.factorial((*(-x for x in last[:-1]), -last[-1] - 1), -k)
        if k % 2:
            many = tuple(b - a for a, b in zip(low, high, strict=True))
            self.power(mpoly.constant(-1, self.size), (*many[:-1], many[-1] + 1), 1)

    def take(self, e: Expr, k: int) -> None:
        """``e^k`` as a factor."""
        p = self.polynomial(e)
        if p is not None:
            self._rational(p, k)
        elif isinstance(e, Neg):
            self.top = mpoly.scaled(self.top, (-1) ** k)
            self.take(e.arg, k)
        elif isinstance(e, Mul):
            for c in e.children():
                self.take(c, k)
        elif isinstance(e, Frac):
            self.take(e.num, k)
            self.take(e.den, -k)
        elif isinstance(e, Apply) and e.fn == "factorial":
            self.factorial(self.linear(e.args[0]), k)
        elif isinstance(e, Apply) and e.fn == "binomial":
            self.binomial(e.args[0], e.args[1], k)
        elif isinstance(e, Product):
            self.product(e, k)
        elif isinstance(e, Pow):
            self._power(e, k)
        else:
            raise NotProperError

    def _rational(self, p: MPoly, k: int) -> None:
        if not p or abs(k) > MAX_EXPONENT:
            raise NotProperError
        if k > 0:
            self.top = mpoly.product(self.top, mpoly.power(p, k, self.size))
            return
        content, q = mpoly.primitive(p)
        self.top = mpoly.scaled(self.top, content**k)
        if mpoly.as_number(q) is not None:
            return
        u = as_linear(q, self.size)
        found = {u: 1} if u is not None else self._linear_factors(q)
        for v, e in found.items():
            self.below[v] = self.below.get(v, 0) - k * e

    def _linear_factors(self, q: MPoly) -> dict[Linear, int]:
        content, found = factors_of(q, tuple(range(self.size)))
        out: dict[Linear, int] = {}
        for key, e in found.items():
            u = as_linear(dict(key), self.size)
            if u is None:
                raise NotProperError
            out[u] = e
        self.top = mpoly.scaled(self.top, 1 / content)
        return out

    def _power(self, e: Pow, k: int) -> None:
        r = rational_value(e.exp)
        if r is not None:
            if r.denominator != 1:
                raise NotProperError
            self.take(e.base, k * int(r))
            return
        p = self.polynomial(e.base)
        u = self.linear(e.exp)
        if not p or any(m[i] for m in p for i in range(MOVING)):
            raise NotProperError  # 0^k, k^k, n^k
        self.power(p, u, k)

    def power(self, p: MPoly, u: Linear, k: int) -> None:
        key = tuple(sorted(p.items()))
        old = self.powers.get(key, (0,) * len(u))
        self.powers[key] = tuple(a + k * b for a, b in zip(old, u, strict=True))


def read_term(e: Expr, letters: tuple[Sym, ...]) -> Term:
    """``e`` as a term in the letters, or :class:`NotProperError`."""
    size = len(letters)
    reader = _Reader(letters, mpoly.constant(1, size))
    reader.take(e, 1)
    return reduced(
        Term(
            letters,
            reader.top,
            tuple(reader.factorials.items()),
            tuple(reader.below.items()),
            tuple(reader.powers.items()),
        )
    )


def read_terms(e: Expr, letters: tuple[Sym, ...]) -> tuple[Term, ...]:
    r"""``e`` as a sum of terms: ``4^n - \binom{2n}{n}``."""
    if rational_value(e) == 0:
        return ()
    try:
        return (read_term(e, letters),)
    except NotProperError:
        if isinstance(e, Neg):
            return tuple(t.times(mpoly.constant(-1, t.size)) for t in read_terms(e.arg, letters))
        if isinstance(e, Add):
            return tuple(t for c in e.terms for t in read_terms(c, letters))
        if isinstance(e, Mul):
            parts = [read_terms(c, letters) for c in e.factors]
        elif isinstance(e, Frac):
            parts = [read_terms(e.num, letters), (read_term(Frac(Int(1), e.den), letters),)]
        else:
            raise
        return tuple(reduce(together, ts) for ts in each_with_each(*parts))


def together(a: Term, b: Term) -> Term:
    """The product of two terms."""
    joined = []
    for x, y in ((a.factorials, b.factorials), (a.below, b.below)):
        found = dict(x)
        for u, e in y:
            found[u] = found.get(u, 0) + e
        joined.append(tuple(found.items()))
    powers = dict(a.powers)
    for base, u in b.powers:
        old = powers.get(base, (0,) * len(u))
        powers[base] = tuple(x + y for x, y in zip(old, u, strict=True))
    top = mpoly.product(a.top, b.top)
    return reduced(Term(a.letters, top, joined[0], joined[1], tuple(powers.items())))


class NoValueError(Exception):
    """The term has no value there."""


def placed(t: Term, at: Mapping[int, int]) -> Term:
    """The term with whole numbers for some letters."""
    size = t.size

    def linear(u: Linear) -> Linear:
        c = u[-1] + sum(u[i] * v for i, v in at.items())
        return (*(0 if i in at else x for i, x in enumerate(u[:-1])), c)

    top = t.top
    for i, v in at.items():
        top = mpoly.composed(top, i, mpoly.constant(v, size))
    factorials: dict[Linear, int] = {}
    for u, e in t.factorials:
        w = linear(u)
        if not any(w[:-1]) and w[-1] < 0:
            if e > 0:
                raise NoValueError
            top = {}
        elif top:
            factorials[w] = factorials.get(w, 0) + e
    below: dict[Linear, int] = {}
    for u, e in t.below:
        w = linear(u)
        if not any(w):
            raise NoValueError
        below[w] = below.get(w, 0) + e
    powers = tuple((b, linear(u)) for b, u in t.powers)
    return standard(
        replace(
            t,
            top=top,
            factorials=tuple(factorials.items()),
            below=tuple(below.items()),
            powers=powers,
        )
    )


def reduced(t: Term) -> Term:
    """The same term with its denominator cancelled, in a fixed order."""
    top, below = cancelled(t.top, t.below)
    return replace(
        t,
        top=top,
        below=below,
        factorials=tuple(sorted((u, e) for u, e in t.factorials if e)),
        powers=tuple((b, u) for b, u in t.powers if any(u)),
    )


def cancelled(
    top: MPoly, below: Iterable[tuple[Linear, int]]
) -> tuple[MPoly, tuple[tuple[Linear, int], ...]]:
    """The factors of the denominator that divide ``top`` are cancelled."""
    left = []
    for u, power in sorted(below):
        e, p = power, polynomial(u)
        while e and top and (rest := mpoly.quotient(top, p)) is not None:
            top, e = rest, e - 1
        if e and top:
            left.append((u, e))
    return top, tuple(left)


# -- terms with the same factorials -----------------------------------------------------------
def standard(t: Term) -> Term:
    """``(n+2)!`` as ``(n+1)(n+2) \\cdot n!`` and ``2^{n+1}`` as ``2 \\cdot 2^n``, so
    that two terms with a rational quotient have the same factorials and
    powers."""
    size, top = t.size, t.top
    below = dict(t.below)
    factorials: dict[Linear, int] = {}
    for u, e in t.factorials:
        if not any(u[:-1]):
            top = mpoly.scaled(top, Fraction(math.factorial(u[-1])) ** e)
            continue
        base, c = (*u[:-1], 0), u[-1]
        between = rising(base, c) if c > 0 else rising(u, -c)
        for v in between:
            if (c > 0) == (e > 0):
                top = mpoly.product(top, mpoly.power(polynomial(v), abs(e), size))
            else:
                below[v] = below.get(v, 0) + abs(e)
        factorials[base] = factorials.get(base, 0) + e
    top, powers = _standard_powers(t, top, below)
    under: dict[Linear, int] = {}
    for v, e in below.items():
        c = math.gcd(*v) * (1 if next(x for x in v if x) > 0 else -1)
        w = tuple(x // c for x in v)
        top = mpoly.scaled(top, Fraction(1, c) ** e)
        under[w] = under.get(w, 0) + e
    return reduced(Term(t.letters, top, tuple(factorials.items()), tuple(under.items()), powers))


def _standard_powers(
    t: Term, top: MPoly, below: dict[Linear, int]
) -> tuple[MPoly, tuple[tuple[Key, Linear], ...]]:
    """The numbers in the exponents of ``t`` go to ``top`` and ``below``."""
    size = t.size
    numbers = [Fraction(1)] * size
    others: dict[Key, Linear] = {}
    for b, u in t.powers:
        v = mpoly.as_number(dict(b))
        if v is not None:
            numbers = [r * v**x for r, x in zip(numbers, u, strict=False)]
            top = mpoly.scaled(top, v ** u[-1])
            continue
        c, base = u[-1], as_linear(dict(b), size)
        if c > 0 or base is not None:
            top = mpoly.product(top, mpoly.power(dict(b), max(c, 0), size))
            u = (*u[:-1], 0)  # noqa: PLW2901 - without the number
        if c < 0 and base is not None:
            below[base] = below.get(base, 0) - c
        others[b] = tuple(x + y for x, y in zip(others.get(b, (0,) * len(u)), u, strict=True))
    powers = [
        (tuple(mpoly.constant(r, size).items()), tuple(int(j == i) for j in range(size + 1)))
        for i, r in enumerate(numbers)
        if r != 1
    ]
    return top, (*powers, *sorted(others.items()))


def added(terms: Iterable[Term]) -> tuple[Term, ...]:
    """The sum, with the terms that have a rational quotient put together.
    It is 0 for all values when nothing is left."""
    groups: dict[object, list[Term]] = {}
    for t in terms:
        if t.top:
            s = standard(t)
            groups.setdefault((s.factorials, s.powers), []).append(s)
    out = []
    for g in groups.values():
        below: dict[Linear, int] = {}
        for t in g:
            for v, e in t.below:
                below[v] = max(e, below.get(v, 0))
        top: MPoly = {}
        for t in g:
            own, part = dict(t.below), t.top
            for v, e in below.items():
                more = mpoly.power(polynomial(v), e - own.get(v, 0), t.size)
                part = mpoly.product(part, more)
            top = mpoly.plus(top, part)
        if top:
            out.append(reduced(replace(g[0], top=top, below=tuple(below.items()))))
    return tuple(out)


# -- written out ------------------------------------------------------------------------------
def rational(letters: tuple[Sym, ...], top: MPoly, below: Iterable[tuple[Linear, int]]) -> Expr:
    """``\\frac{top}{below}``, factored."""
    den = tuple(sorted((tuple(sorted(polynomial(v).items(), reverse=True)), e) for v, e in below))
    return write_form(Form(letters, {(Fraction(1),) * len(letters): Quotient(top, den)}))


def expression(t: Term) -> Expr:
    """The term as an expression, one factor after the other."""
    above: list[Expr] = [rational(t.letters, t.top, t.below)]
    under: list[Expr] = []
    for b, u in t.powers:
        above.append(Pow(_linear(t.letters, dict(b)), _linear(t.letters, polynomial(u))))
    for u, e in t.factorials:
        f: Expr = Apply("factorial", (_linear(t.letters, polynomial(u)),))
        (above if e > 0 else under).extend([f] * abs(e))
    return Frac(mul(*above), mul(*under)) if under else mul(*above)


def _linear(letters: tuple[Sym, ...], p: MPoly) -> Expr:
    return rational(letters, p, ())


__all__ = [
    "Key",
    "Linear",
    "NoValueError",
    "NotProperError",
    "Term",
    "added",
    "as_linear",
    "cancelled",
    "expression",
    "moved",
    "placed",
    "polynomial",
    "product_of",
    "rational",
    "read_term",
    "read_terms",
    "reduced",
    "rising",
    "standard",
    "together",
]
