r"""The general term of a power series as a product of simple parts:
``\frac{(-1)^{n+1}\,3^{2n-1}}{(2n)!}``.

:class:`General` keeps the parts apart, so that the index can be moved, two
series with the same powers of ``x`` can be added (``\frac{1}{n!} +
\frac{1}{(n-1)!} = \frac{n+1}{n!}``), and the result is written as in a
textbook. A :class:`Part` is a series ``\sum_{n \ge m} a_n t^{Kn+M}``.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import reduce
from math import comb, factorial, gcd
from typing import Final

from incal.algebra import poly
from incal.algebra.simplify import tidy
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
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
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.present.latex import to_latex
from incal.solvers.series.numbers import inverse, product, surd, surd_expr

N: Final = Sym("n", Domain.INTEGER)
ONE: Final = Int(1)
_Q1: Final = Fraction(1)
_INF: Final = Const(ConstKind.INF)
_UNIT: Final = (Fraction(1),)
MAX_BASE: Final = 30
"""``9^n`` for ``3^{2n}``, up to this base."""


@dataclass(frozen=True, slots=True)
class Power:
    """``b^{sn + c}``."""

    base: Expr
    slope: int
    offset: int


@dataclass(frozen=True, slots=True)
class General:
    """``q \\cdot front \\cdot (-1)^{sign \\cdot n} \\cdot \\prod b^{sn+c}
    \\cdot \\frac{top(n)}{\\prod (an+b)} \\cdot \\prod ((an+b)!)^e \\cdot \\prod
    \\binom{\\alpha}{n+j}``."""

    q: Fraction = _Q1
    front: Expr = ONE
    """A constant that is not rational."""
    sign: int = 0
    powers: tuple[Power, ...] = ()
    """The bases are whole numbers above 1 or constants that are not
    rational."""
    top: poly.Poly = _UNIT
    below: tuple[tuple[int, int], ...] = ()
    """The factors ``an + b`` of the denominator."""
    factorials: tuple[tuple[int, int, int], ...] = ()
    """``(a, b, e)`` for ``((an+b)!)^e``."""
    binomials: tuple[tuple[Fraction, int], ...] = ()

    # -- arithmetic --------------------------------------------------------------------------
    def times(self, q: Fraction, front: Expr = ONE) -> General:
        whole = self.front if front == ONE else tidy(mul(self.front, front))
        return replace(self, q=self.q * q, front=whole)

    def raised(self, b: Fraction, slope: int, offset: int) -> General:
        """Times ``b^{slope \\cdot n + offset}``."""
        out = self
        if b < 0:
            out = replace(out, sign=(out.sign + slope) % 2, q=-out.q if offset % 2 else out.q)
        for base, s in ((abs(b.numerator), 1), (b.denominator, -1)):
            if base != 1:
                out = out.with_power(Int(base), s * slope, s * offset)
        return out

    def with_power(self, base: Expr, slope: int, offset: int) -> General:
        if isinstance(base, Frac) and base.num == ONE:  # \\frac{1}{e^n}
            base, slope, offset = base.den, -slope, -offset
        if isinstance(base, Int):  # 4^n as 2^{2n}
            root, k = _root_of(base.value)
            base, slope, offset = Int(root), k * slope, k * offset
        kept = []
        for p in self.powers:
            if p.base == base:
                slope, offset = slope + p.slope, offset + p.offset
            else:
                kept.append(p)
        if slope or offset:
            kept.append(Power(base, slope, offset))
        return replace(self, powers=tuple(kept))

    def over(self, a: int, b: int) -> General:
        """Divided by ``an + b``."""
        g = gcd(a, b)
        out = replace(self, q=self.q / g, below=tuple(sorted((*self.below, (a // g, b // g)))))
        return out.cancelled()

    def moved(self, j: int) -> General:
        """``a_{n+j}``."""
        if not j:
            return self
        return replace(
            self,
            q=-self.q if self.sign * j % 2 else self.q,
            powers=tuple(replace(p, offset=p.offset + p.slope * j) for p in self.powers),
            top=_shifted(self.top, j),
            below=tuple(sorted((a, b + a * j) for a, b in self.below)),
            factorials=tuple((a, b + a * j, e) for a, b, e in self.factorials),
            binomials=tuple((alpha, i + j) for alpha, i in self.binomials),
        )

    def stretched(self, k: int, j: int) -> General:
        """``a_{kn+j}``."""
        out = self.moved(j)
        return replace(
            out,
            sign=out.sign * k % 2,
            powers=tuple(replace(p, slope=p.slope * k) for p in out.powers),
            top=poly.trim([c * k**i for i, c in enumerate(out.top)]),
            below=tuple((a * k, b) for a, b in out.below),
            factorials=tuple((a * k, b, e) for a, b, e in out.factorials),
        ).cancelled()

    def cancelled(self) -> General:
        """Common factors of ``top`` and the denominators taken out."""
        top, below, q = self.top, [], self.q
        for a, b in self.below:
            line = (Fraction(b), Fraction(a))
            quotient, rest = poly.divide(top, line)
            if not poly.trim(rest):
                top = quotient
            else:
                below.append((a, b))
        content = _content(top)
        if content != 1:
            top, q = poly.scale(top, 1 / content), q * content
        reduced = []
        for a, b in below:  # \frac{1}{2n+4} = \frac{1}{2(n+2)}
            g = gcd(a, b)
            reduced.append((a // g, b // g))
            q /= g
        return replace(self, q=q, top=top, below=tuple(reduced))

    def simplified(self) -> General:
        """Factors of the numerator and denominator taken into the factorials:
        ``\\frac{n+1}{(n+1)!} = \\frac{1}{n!}``, ``\\frac{(2n+2)!}{2n+1} =
        2(n+1)(2n)!``, and ``\\binom{1/2}{n}`` with factorials when no power is
        left."""
        out = self
        for alpha, j in self.binomials:
            if alpha == Fraction(1, 2):
                rest = list(out.binomials)
                rest.remove((alpha, j))
                turned = replace(
                    out,
                    q=out.q if j % 2 else -out.q,
                    sign=1 - out.sign,
                    below=tuple(sorted((*out.below, (2, 2 * j - 1)))),
                    factorials=((2, 2 * j, 1), (1, j, -2), *out.factorials),
                    binomials=tuple(rest),
                ).with_power(Int(4), -1, -j)
                out = turned if len(turned.powers) < len(out.powers) else out
        for a, b, e in out.factorials:
            for i in (b, b - 1):
                if e == 1 and (a, i) in out.below:
                    below = list(out.below)
                    below.remove((a, i))
                    top = out.top
                    for k in range(i + 1, b + 1):
                        top = poly.mul(top, (Fraction(k), Fraction(a)))
                    factorials = tuple(
                        (a, i - 1, 1) if f == (a, b, e) else f for f in out.factorials
                    )
                    out = replace(out, top=top, below=tuple(below), factorials=factorials)
                    break
        kept: list[tuple[int, int, int]] = []
        for a, b, e in out.factorials:
            line = (Fraction(b), Fraction(a))
            quotient, over = poly.divide(out.top, line)
            left = e
            if e < 0 and not poly.trim(over):
                out = replace(out, top=quotient)
                kept.append((a, b - 1, -1))
                left = e + 1
            if left:
                kept.append((a, b, left))
        return replace(out, factorials=tuple(kept)).cancelled()

    def with_exponents(self) -> General:
        q, powers = _with_exponents(self.q, self.powers)
        return replace(self, q=q, powers=tuple(powers))

    def absorbed(self) -> General:
        """``\\frac{\\varphi^{n+1}}{\\sqrt{5}}`` for ``\\frac{5 + \\sqrt{5}}{10}
        \\varphi^n``, where ``\\varphi = \\frac{1 + \\sqrt{5}}{2}``."""
        front = surd(self.front)
        if front is None or not front[0] or not front[1]:
            return self
        for i, p in enumerate(self.powers):
            base = surd(p.base)
            other = None if base is None else inverse(base)
            if base is None or other is None or not base[1]:
                continue
            for by, k in ((other, 1), (base, -1)):
                rest = product(front, by)
                if rest is None or (rest[0] and rest[1]):
                    continue
                powers = list(self.powers)
                powers[i] = replace(p, offset=p.offset + k)
                size = rest[1] or rest[0]
                root = ONE if not rest[1] else surd_expr((Fraction(0), _Q1, rest[2]))
                q = self.q * size
                if root != ONE and (q.denominator % rest[2]) == 0:  # \\frac{1}{\\sqrt{5}}
                    q, root = q * rest[2], Frac(ONE, root)
                return replace(self, q=q, front=root, powers=tuple(powers))
        return self

    # -- values ------------------------------------------------------------------------------
    def rational_at(self, n: int) -> Fraction:
        """The rational factors at the index ``n``."""
        out = self.q * poly.value(self.top, Fraction(n))
        if self.sign and n % 2:
            out = -out
        for p in self.powers:
            v = rational_value(p.base)
            if v is not None:
                out *= v ** (p.slope * n + p.offset)
        for a, b in self.below:
            out /= a * n + b
        for a, b, e in self.factorials:
            out *= Fraction(factorial(a * n + b)) ** e
        for alpha, j in self.binomials:
            out *= binomial(alpha, n + j)
        return out

    def at(self, n: int) -> Expr:
        """``a_n`` for a number ``n``."""
        others = [
            Pow(p.base, Int(k)) if k > 0 else Frac(ONE, Pow(p.base, Int(-k)))
            for p in self.powers
            if rational_value(p.base) is None and (k := p.slope * n + p.offset)
        ]
        q = self.rational_at(n)
        if not q or (self.front == ONE and not others):
            return num(q)
        whole = tidy(mul(num(q), self.front, *others))
        root = surd(whole)
        return whole if root is None else surd_expr(root)

    def is_defined(self, n: int) -> bool:
        """The term has a value at the index ``n``."""
        return (
            n >= 0
            and all(a * n + b for a, b in self.below)
            and all(a * n + b >= 0 for a, b, _ in self.factorials)
            and all(n + j >= 0 for _, j in self.binomials)
        )

    # -- writing -----------------------------------------------------------------------------
    def written(self, *factors: Expr) -> Expr:
        """The term with more factors, without ``front``."""
        q, whole = _with_exponents(self.q, self.powers)
        above: list[Expr] = []
        below: list[Expr] = []
        minus = q < 0 and not self.sign
        if self.sign:
            above.append(Pow(Int(-1), _line(1, 1 if q < 0 else 0)))
        for p in whole:
            up = p.slope > 0 or (p.slope == 0 and p.offset > 0)
            s = 1 if up else -1
            exponent = _line(s * p.slope, s * p.offset)
            (above if up else below).append(p.base if exponent == ONE else Pow(p.base, exponent))
        above += _polynomial(self.top)
        above += [Apply("binomial", (num(a), _line(1, j))) for a, j in self.binomials]
        lines = [_line(a, b) for a, b in self.below]
        same = {(a, b) for a, b, _ in self.factorials} & set(self.below)
        under: list[Expr] = []
        for a, b, e in self.factorials:
            f: Expr = Apply("factorial", (_line(a, b),))
            (above if e > 0 else under).append(f if abs(e) == 1 else Pow(f, Int(abs(e))))
        below += [*lines, *under] if same else [*under, *lines]
        q = abs(q)
        if q.numerator != 1:
            above.insert(0, Int(q.numerator))
        if q.denominator != 1:
            below.insert(0, Int(q.denominator))
        above += [f for f in factors if f != ONE]
        top = mul(*above) if above else ONE
        out = top if not below else Frac(top, mul(*below))
        return Neg(out) if minus else out


def _line(a: int, b: int) -> Expr:
    """``an + b``."""
    if a == 0:
        return num(Fraction(b))
    whole = N if abs(a) == 1 else mul(Int(abs(a)), N)
    if a < 0:
        return add(num(Fraction(b)), Neg(whole)) if b else Neg(whole)
    return add(whole, num(Fraction(b))) if b else whole


def _with_exponents(q: Fraction, powers: Iterable[Power]) -> tuple[Fraction, list[Power]]:
    """Powers of a base that are in the number ``q`` go into the exponent:
    ``\\frac{1}{2} \\cdot 2^{2n} = 2^{2n-1}`` and ``\\frac{1}{3} \\cdot
    \\frac{1}{3^n} = \\frac{1}{3^{n+1}}``."""
    out: list[Power] = []
    for p in powers:
        base = rational_value(p.base)
        if base is None:
            out.append(p)
            continue
        slope, offset = p.slope, p.offset
        if not slope:
            q *= base**offset
            continue
        while q.numerator % base == 0:
            q, offset = q / base, offset + 1
        while q.denominator % base == 0:
            q, offset = q * base, offset - 1
        k = gcd(slope, offset)
        if base**k > MAX_BASE:
            k = 1
        out.append(Power(num(base**k), slope // k, offset // k))
    return q, out


def _root_of(b: int) -> tuple[int, int]:
    """``(r, k)`` with ``b = r^k`` and the largest ``k``."""
    for k in range(b.bit_length(), 1, -1):
        r = round(b ** (1 / k))
        for c in (r - 1, r, r + 1):
            if c > 1 and c**k == b:
                return c, k
    return b, 1


def _polynomial(p: poly.Poly) -> list[Expr]:
    """A polynomial in ``n`` with whole coefficients, as linear factors
    where they are rational."""
    if poly.degree(p) == 0:
        return [num(p[0])] if p[0] != 1 else []
    out: list[Expr] = []
    rest = p
    for r in sorted(poly.rational_roots(p) or (), reverse=True):
        line = (Fraction(-r.numerator), Fraction(r.denominator))
        times = 0
        while poly.degree(rest) > 0:
            quotient, over = poly.divide(rest, line)
            if poly.trim(over):
                break
            rest, times = quotient, times + 1
        body = _line(r.denominator, -r.numerator)
        if times:
            out.append(body if times == 1 else Pow(body, Int(times)))
    if poly.degree(rest) > 0:
        terms = [
            mul(*([num(abs(c))] if abs(c) != 1 or not i else []), *([_nth(i)] if i else []))
            for i, c in enumerate(rest)
        ]
        shown = [Neg(t) if c < 0 else t for t, c in zip(terms, rest, strict=True) if c]
        out.append(add(*reversed(shown)))
    elif rest[0] != 1:
        out.insert(0, num(rest[0]))
    return out


def _nth(i: int) -> Expr:
    return N if i == 1 else Pow(N, Int(i))


def _shifted(p: poly.Poly, j: int) -> poly.Poly:
    """``p(n + j)``."""
    out: poly.Poly = ()
    for c in reversed(p):
        out = poly.add(poly.mul(out, (Fraction(j), Fraction(1))), (c,))
    return poly.trim(out)


def _content(p: poly.Poly) -> Fraction:
    """The number to divide by for coprime whole coefficients and a positive
    leading one."""
    if not p:
        return _Q1
    whole = reduce(gcd, (c.numerator for c in p), 0)
    below = reduce(lambda a, b: a * b // gcd(a, b), (c.denominator for c in p))
    size = Fraction(whole, below)
    return -size if p[-1] < 0 else size


def binomial(alpha: Fraction, k: int) -> Fraction:
    """``\\binom{\\alpha}{k}``."""
    if alpha.denominator == 1 and alpha >= 0:
        return Fraction(comb(int(alpha), k))
    out = _Q1
    for i in range(k):
        out *= (alpha - i) / (i + 1)
    return out


# -- adding two general terms ---------------------------------------------------------------------
def added(a: General, b: General) -> General | None:
    """``a_n + b_n`` as one product; ``None`` when they have different powers,
    signs or factorials."""
    if (a.front, a.sign, a.binomials) != (b.front, b.sign, b.binomials):
        return None
    slopes = [sorted(((p.base, p.slope) for p in g.powers), key=str) for g in (a, b)]
    if slopes[0] != slopes[1]:
        return None
    lines = [[(s, e) for s, _, e in g.factorials] for g in (a, b)]
    if lines[0] != lines[1]:
        return None
    offsets = {p.base: p.offset for p in a.powers}
    q = b.q
    for p in b.powers:
        v = rational_value(p.base)
        gap = p.offset - offsets[p.base]
        if v is None and gap:
            return None
        if v is not None:
            q *= v**gap
    tops = [poly.scale(a.top, a.q), poly.scale(b.top, q)]
    factorials = []
    for (s, i, e), (_, j, _) in zip(a.factorials, b.factorials, strict=True):
        kept = max(i, j) if e < 0 else min(i, j)
        factorials.append((s, kept, e))
        for which, own in enumerate((i, j)):
            between = range(min(own, kept) + 1, max(own, kept) + 1)
            for k in between:
                for _ in range(abs(e)):
                    tops[which] = poly.mul(tops[which], (Fraction(k), Fraction(s)))
    common = list(a.below)
    missing = list(a.below)
    for line in b.below:
        if line in missing:
            missing.remove(line)
        else:
            common.append(line)
            tops[0] = poly.mul(tops[0], (Fraction(line[1]), Fraction(line[0])))
    for line in missing:  # not in b
        tops[1] = poly.mul(tops[1], (Fraction(line[1]), Fraction(line[0])))
    top = poly.trim(poly.add(*tops))
    if not top:
        return replace(a, q=Fraction(0))
    return replace(
        a, q=_Q1, top=top, below=tuple(sorted(common)), factorials=tuple(factorials)
    ).cancelled()


# -- a series ------------------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Part:
    """``\\sum_{n \\ge first} (a_n + \\cdots) t^{step \\cdot n + start}``."""

    terms: tuple[General, ...]
    step: int
    start: int
    first: int

    def moved(self, j: int) -> Part:
        """With ``n + j`` in place of ``n``."""
        return Part(
            tuple(a.moved(j) for a in self.terms),
            self.step,
            self.start + self.step * j,
            self.first - j,
        )

    def exponent(self, n: int) -> int:
        return self.step * n + self.start

    def at(self, n: int) -> Expr:
        values = [a.at(n) for a in self.terms]
        total = sum((r for v in values if (r := rational_value(v)) is not None), Fraction(0))
        others = [v for v in values if rational_value(v) is None]
        if not others:
            return num(total)
        return others[0] if len(values) == 1 else add(*([num(total)] if total else []), *others)

    def is_defined(self, n: int) -> bool:
        return all(a.is_defined(n) for a in self.terms)

    def series(self, t: Expr) -> Expr:
        """The series, with a constant factor and a minus sign in front."""
        shorter = replace(self, terms=tuple(a.absorbed() for a in self.terms))
        return shorter._series(t)

    def _series(self, t: Expr) -> Expr:
        exponent = _line(self.step, self.start)
        power = t if exponent == ONE else Pow(t, exponent)
        if len(self.terms) == 1:
            a = self.terms[0]
            minus = a.q < 0 and not a.sign
            front = a.front
            if minus:
                a = replace(a, q=-a.q)
            if front != ONE:  # \frac{2}{\sqrt{\pi}} in front of the sum
                front, a = tidy(mul(num(abs(a.q)), front)), replace(a, q=_Q1 if a.q > 0 else -_Q1)
            body: Expr = Sum(a.written(power), N, num(Fraction(self.first)), _INF)
            if front != ONE:
                body = mul(*_front(front), body)
            return Neg(body) if minus else body
        body = self._several(power)
        minus = isinstance(body, Neg)
        whole = Sum(body.arg if isinstance(body, Neg) else body, N, num(Fraction(self.first)), _INF)
        return Neg(whole) if minus else whole

    def _several(self, power: Expr) -> Expr:
        """``\\frac{(-1)^n (4^n - 1)}{(2n)!} x^{2n}``, with a common number in
        front of the bracket when that is shorter."""
        found = [self._bracket(power, common) for common in (True, False)]
        return min(found, key=lambda e: len(to_latex(e)))

    def _bracket(self, power: Expr, common: bool) -> Expr:
        terms = [b.with_exponents() for b in self.terms]
        a = terms[0]
        same = all(
            (b.below, b.factorials, b.binomials) == (a.below, a.factorials, a.binomials)
            for b in self.terms
        )
        if not same:
            whole = add(*(self._whole(b) for b in self.terms))
            return mul(whole, power)
        sign = 1 if all(b.sign for b in self.terms) else 0
        size = reduce(  # \\frac{1}{15 \\cdot 3^n} is \\frac{1}{5} times \\frac{1}{3^{n+1}}
            lambda u, v: Fraction(
                gcd(u.numerator, v.numerator),
                u.denominator * v.denominator // gcd(u.denominator, v.denominator),
            ),
            (abs(b.q) for b in terms),
        )
        if not common:
            size = _Q1
        front = a.front if all(b.front == a.front for b in self.terms) else ONE
        first = max(terms, key=lambda b: b.q > 0)
        minus = first.q < 0
        inner = [
            replace(
                b,
                q=(-b.q if minus else b.q) / size,
                front=ONE if front != ONE else b.front,
                sign=b.sign - sign,
                below=(),
                factorials=(),
                binomials=(),
            )
            for b in sorted(terms, key=lambda b: (b.q < 0) != minus)
        ]
        outer = General(
            q=-size if minus else size,
            sign=sign,
            below=a.below,
            factorials=a.factorials,
            binomials=a.binomials,
        )
        whole = add(*(self._whole(b) for b in inner))
        body = outer.written(whole, power)
        if front == ONE:
            return body
        if isinstance(body, Neg):
            return neg(tidy_product(front, body.arg))
        return tidy_product(front, body)

    @staticmethod
    def _whole(b: General) -> Expr:
        if b.sign and b.q < 0:  # 1 - (-1)^n
            return neg(Part._whole(replace(b, q=-b.q)))
        w = b.written()
        if b.front == ONE:
            return w
        if isinstance(w, Neg):
            return neg(tidy_product(b.front, w.arg))
        return tidy_product(b.front, w)


def tidy_product(front: Expr, w: Expr) -> Expr:
    """``\\frac{\\varphi^{n+1}}{\\sqrt{5}}``."""
    top, below = (front.num, front.den) if isinstance(front, Frac) else (front, ONE)
    over, under = (w.num, w.den) if isinstance(w, Frac) else (w, ONE)
    factors = [g for f in (top, over) for g in (f.factors if isinstance(f, Mul) else (f,))]
    factors = [f for f in factors if f != ONE]
    above = mul(*factors) if factors else ONE
    beneath = [f for f in (under, below) if f != ONE]
    beneath.sort(key=lambda f: rational_value(f) is None)
    return Frac(above, mul(*beneath)) if beneath else above


def _front(e: Expr) -> list[Expr]:
    return list(e.factors) if isinstance(e, Mul) else [e]


__all__ = ["ONE", "General", "N", "Part", "Power", "added", "binomial"]
