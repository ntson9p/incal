r"""The value of a sum with factorials the way a textbook writes it (P5.7):
``\frac{1}{4^n}\binom{2n}{n}`` for ``\frac{4^{-n}(2n)!}{(n!)^2}``.

The value is read as a sum of terms (:mod:`incal.algebra.hypergeometric`). In each term
the factorials become binomials when nothing else is left of them; otherwise the
factors next to them are taken in: ``(2n+1) \cdot (2n)! = (2n+1)!``.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field, replace
from fractions import Fraction
from itertools import product as pairs_of
from math import gcd
from typing import Final

from incal.algebra import mpoly
from incal.algebra.closed_form import closed_form, factors_of
from incal.algebra.hypergeometric import (
    Key,
    Linear,
    NotProperError,
    Term,
    added,
    as_linear,
    expression,
    polynomial,
    rational,
    read_terms,
    rising,
)
from incal.algebra.mpoly import MPoly
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import Add, Apply, Domain, Expr, Frac, Int, Mul, Neg, Pow, Product, Sym
from incal.ir.subst import free_letters
from incal.solvers.sums.forms import gathered, size

Powers = tuple[tuple[Key, Linear], ...]
"""Bases and exponents: ``2^n``."""
NEAR: Final = (0, 1, -1, 2)
"""``\\binom{2n+a}{n+b}`` is tried for these ``a`` and ``b``."""


def readable(e: Expr, n: Sym, first: int = 0) -> Expr:
    """``e`` in this form, or ``e`` itself when it is of another kind. It has a
    value from ``n = first`` on when ``e`` has one."""
    others = sorted(free_letters(e) - {n}, key=lambda s: (s.domain is not Domain.INTEGER, s.name))
    try:
        # the reader takes no powers of its first two letters, k and n
        terms = added(read_terms(e, (_INDEX, n, *others)))
    except NotProperError:
        return e
    if not terms:
        return Int(0)
    try:
        return _all_written(terms, first)
    except NotProperError:
        return e


def with_binomials(e: Expr) -> Expr | None:
    """``e`` with a binomial coefficient for its factorials, when that is
    shorter."""
    inside = [f.args[0] for _, f in e.walk() if isinstance(f, Apply) and f.fn == "factorial"]
    whole = [s for u in inside for s in u.free_symbols() if s.domain is Domain.INTEGER]
    if len(inside) < 2 or not whole:
        return None
    nice = readable(e, whole[0])
    has_one = any(isinstance(f, Apply) and f.fn == "binomial" for _, f in nice.walk())
    return nice if has_one and size(nice) < size(e) else None


def _with_common_front(terms: tuple[Term, ...], first: int) -> Expr | None:
    """``\\frac{(n+1)((-1)^n + 1)}{n+2}``: terms that differ by a number and by
    powers only."""
    one, *others = terms
    _, top = mpoly.primitive(one.top)
    same = all(
        (t.below, t.factorials, mpoly.primitive(t.top)[1]) == (one.below, one.factorials, top)
        for t in others
    )
    is_number = mpoly.as_number(top) is not None and not one.below and not one.factorials
    if not others or not same or is_number:
        return None
    unit = mpoly.constant(1, one.size)
    inside = closed_form(
        add(
            *(
                expression(
                    Term(t.letters, mpoly.scaled(unit, mpoly.primitive(t.top)[0]), (), (), t.powers)
                )
                for t in terms
            )
        )
    )
    front = _written(replace(one, top=top, powers=()), first)
    if not isinstance(inside, (Add, Frac)) or isinstance(front, Neg):
        return None
    (a, b), (c, d) = (
        (x.num, x.den) if isinstance(x, Frac) else (x, Int(1)) for x in (front, inside)
    )
    above, below = _product([a, c]), _product([b, d])
    return above if below == Int(1) else Frac(above, below)


def _all_written(terms: tuple[Term, ...], first: int) -> Expr:
    together = _with_common_front(terms, first)
    if together is not None:
        return together
    plain = [t for t in terms if not t.factorials]
    parts = [_written(t, first) for t in terms if t.factorials]
    if any(mpoly.as_number(dict(b)) is None for t in plain for b, _ in t.powers):
        parts = [*(_written(t, first) for t in plain), *parts]  # (x+1)^n - 1
    elif plain:
        value = closed_form(add(*(expression(t) for t in plain)))
        parts.insert(0, gathered(value) or value)
    return _over_one_number(parts)


_INDEX: Final = Sym("k#", Domain.INTEGER)


def _over_one_number(parts: list[Expr]) -> Expr:
    """``\\frac{4^n + \\binom{2n}{n}}{2}``"""
    terms = [t for p in parts for t in (p.terms if isinstance(p, Add) else (p,))]
    if len(terms) == 1:
        return terms[0]
    split = [_apart(t) for t in terms]
    (_, below), *others = split
    if below == Int(1) or any(d != below for _, d in others):
        return add(*terms)
    return Frac(add(*(top for top, _ in split)), below)


def _apart(e: Expr) -> tuple[Expr, Expr]:
    """``e`` as a value over a denominator: ``\\frac{1}{2}\\binom{2n}{n}``."""
    if isinstance(e, Neg):
        top, below = _apart(e.arg)
        return neg(top), below
    first, *others = e.factors if isinstance(e, Mul) else (e,)
    if not isinstance(first, Frac):
        return e, Int(1)
    return _product([first.num, *others]), first.den


@dataclass
class _Parts:
    """A term as a product: a number, powers, linear factors, another
    polynomial, factorials."""

    letters: tuple[Sym, ...]
    number: Fraction
    linear: dict[Linear, int]
    rest: MPoly
    factorials: dict[Linear, int]
    binomials: list[tuple[Linear, Linear, int]] = field(default_factory=list)
    first: int = 0
    """The first ``n``."""

    @property
    def size(self) -> int:
        return len(self.letters)

    def cost(self) -> int:
        return sum(abs(e) for e in self.linear.values()) + (self.number != 1)

    def copy(self) -> _Parts:
        return _Parts(
            self.letters,
            self.number,
            dict(self.linear),
            self.rest,
            dict(self.factorials),
            list(self.binomials),
            self.first,
        )

    def zeros(self) -> int:
        """How many factors below are 0 for some ``n`` from the first on:
        ``\\frac{1}{n}\\binom{2n}{n-1}`` has no value for ``n = 0``."""
        return sum(-e for u, e in self.linear.items() if e < 0 and self.can_be_zero(u))

    def can_be_zero(self, u: Linear) -> bool:
        """``n - 3``, and ``n - m`` for another whole letter ``m``"""
        others = [i for i, x in enumerate(u[:-1]) if x and i > 1]
        if any(self.letters[i].domain is not Domain.INTEGER for i in others):
            return False
        if not others:
            return bool(u[1]) and u[-1] % u[1] == 0 and -u[-1] // u[1] >= self.first
        at_first = u[1] * self.first + u[-1]
        rises, falls = (all(x * s >= 0 for x in u[1:-1]) for s in (1, -1))
        return not ((rises and at_first > 0) or (falls and at_first < 0))

    def times(self, u: Linear, e: int) -> None:
        """``u^e`` as a factor."""
        c = gcd(*u) * (1 if next(x for x in u if x) > 0 else -1)
        self.number *= Fraction(c) ** e
        v = tuple(x // c for x in u)
        if any(v[:-1]):
            new = self.linear.get(v, 0) + e
            self.linear.pop(v, None)
            if new:
                self.linear[v] = new

    def taken(self, u: Linear, e: int) -> bool:
        """The factor ``u^e`` taken out, when it is there."""
        sign = 1 if next((x for x in u if x), 1) > 0 else -1
        v = tuple(sign * x for x in u)
        if self.linear.get(v, 0) != e:
            return False
        del self.linear[v]
        self.number *= sign ** abs(e)
        return True

    def move(self, u: Linear, by: int, e: int) -> Linear:
        """``(u!)^e`` written with ``(u + by)!``."""
        self.factorials[u] = self.factorials.get(u, 0) - e
        if not self.factorials[u]:
            del self.factorials[u]
        new = (*u[:-1], u[-1] + by)
        for v in rising(min(u, new), abs(by)):
            self.times(v, -e if by > 0 else e)
        self.factorials[new] = self.factorials.get(new, 0) + e
        return new


def _written(t: Term, first: int) -> Expr:
    p = replace(_parts(t), first=first)
    products = _products(p)
    p = _with_binomials(p) or _absorbed(p)
    size = p.size
    powers = _with_number(_with_letters(t.powers, p), p)
    top = mpoly.scaled(p.rest, p.number.numerator)
    below = mpoly.constant(p.number.denominator, size)
    for u, e in p.linear.items():
        power = mpoly.power(polynomial(u), abs(e), size)
        if e > 0:
            top = mpoly.product(top, power)
        else:
            below = mpoly.product(below, power)
    front = closed_form(Frac(rational(p.letters, top, ()), rational(p.letters, below, ())))
    negative = isinstance(front, Neg)
    if isinstance(front, Neg):
        front = front.arg
    above, under = (front.num, front.den) if isinstance(front, Frac) else (front, Int(1))
    tops: list[Expr] = [above]
    downs: list[Expr] = [under]
    for power_ in _powers(p.letters, powers):
        if isinstance(power_, Frac):
            tops.append(power_.num)
            downs.append(power_.den)
        else:
            tops.append(power_)
    made = [
        (Apply("factorial", (_form(p.letters, u),)), e)
        for u, e in sorted(p.factorials.items(), reverse=True)
    ]
    for f, e in (*made, *products):
        (tops if e > 0 else downs).append(f if abs(e) == 1 else Pow(f, Int(abs(e))))
    rows = [_binomial(p.letters, u, v, e) for u, v, e in p.binomials]
    down = _product(downs)
    out = _product(tops) if down == Int(1) else Frac(_product(tops), down)
    out = _product([out, *rows])
    return neg(out) if negative else out


def _product(factors: Iterable[Expr]) -> Expr:
    kept = [x for f in factors for x in (f.factors if isinstance(f, Mul) else (f,))]
    kept = [x for x in kept if x != Int(1)]
    return mul(*kept) if len(kept) > 1 else kept[0] if kept else Int(1)


def _binomial(letters: tuple[Sym, ...], u: Linear, v: Linear, e: int) -> Expr:
    row = Apply("binomial", (_form(letters, u), _form(letters, v)))
    return row if e == 1 else Pow(row, Int(e))


def _form(letters: tuple[Sym, ...], u: Linear) -> Expr:
    """``m + n``, ``2n - k + 1``"""
    known = sorted((x < 0, s.name, x, s) for x, s in zip(u, letters, strict=False) if x)
    terms: list[Expr] = []
    for negative, _, x, s in known:
        t = s if abs(x) == 1 else mul(Int(abs(x)), s)
        terms.append(neg(t) if negative else t)
    if u[-1] or not terms:
        terms.append(num(Fraction(u[-1])))
    return add(*terms) if len(terms) > 1 else terms[0]


def _with_letters(powers: Powers, p: _Parts) -> Powers:
    """``x^{n+2}`` for ``x^2 x^n``: the factor is taken out of ``p``."""
    out: list[tuple[Key, Linear]] = []
    for b, u in powers:
        v = as_linear(dict(b), p.size)
        e = p.linear.pop(v, 0) if v is not None else 0
        out.append((b, (*u[:-1], u[-1] + e)))
    return tuple(out)


def _with_number(powers: Powers, p: _Parts) -> Powers:
    """``2^{n+1}`` for ``2 \\cdot 2^n``: the number is taken out of ``p``."""
    out: list[tuple[Key, Linear]] = []
    for b, u in powers:
        v = mpoly.as_number(dict(b))
        by, left = 0, abs(p.number.numerator)
        if v is not None and v.denominator == 1 and v > 1:
            while left % v.numerator == 0:
                left, by = left // v.numerator, by + 1
        if by and left == 1:
            p.number /= Fraction(v or 1) ** by
        out.append((b, (*u[:-1], u[-1] + (by if left == 1 else 0))))
    return tuple(out)


def _powers(letters: tuple[Sym, ...], powers: Powers) -> list[Expr]:
    """``\\frac{1}{4^n}``, ``(-1)^n``, ``(x+1)^n``"""
    out: list[Expr] = []
    for b, u in powers:
        exp = _form(letters, u)
        v = mpoly.as_number(dict(b))
        if v is None:
            out.append(Pow(_poly(letters, dict(b)), exp))
            continue
        top: Expr = Int(1) if v.numerator == 1 else Pow(num(Fraction(v.numerator)), exp)
        out.append(top if v.denominator == 1 else Frac(top, Pow(Int(v.denominator), exp)))
    return out


def _poly(letters: tuple[Sym, ...], p: MPoly) -> Expr:
    return closed_form(rational(letters, p, ()))


def _parts(t: Term) -> _Parts:
    content, found = factors_of(t.top, tuple(range(t.size)))
    out = _Parts(t.letters, content, {}, mpoly.constant(1, t.size), dict(t.factorials))
    for key, e in found.items():
        u = as_linear(dict(key), t.size)
        if u is None:
            out.rest = mpoly.product(out.rest, mpoly.power(dict(key), e, t.size))
        else:
            out.times(u, e)
    for u, e in t.below:
        out.times(u, -e)
    return out


# -- products for real letters -------------------------------------------------------------------
def _products(p: _Parts) -> list[tuple[Expr, int]]:
    r"""``\\prod_{k=1}^{n} (x+k)`` for ``\\frac{(x+n)!}{x!}``: a factorial of a real
    ``x`` has no meaning by itself. These are taken out of ``p``."""
    real = [i for i, s in enumerate(p.letters) if s.domain is not Domain.INTEGER]
    out: list[tuple[Expr, int]] = []
    index = next(s for c in "kjil" if (s := Sym(c, Domain.INTEGER)) not in p.letters)
    while pair := _real_pair(p, real):
        u, v = pair
        down = tuple(b - a for a, b in zip(u, v, strict=True))
        if all(x >= 0 for x in down[:-1]) and any(down[:-1]):  # x!/(x-n)! = \\binom{x}{n} n!
            e = p.factorials.pop(v)
            del p.factorials[u]
            while p.taken(v, -e):
                v = (*v[:-1], v[-1] - 1)
            while p.taken(u, e):
                u = (*u[:-1], u[-1] - 1)
            down = tuple(b - a for a, b in zip(u, v, strict=True))
            p.binomials.append((v, down, e))
            p.factorials[down] = p.factorials.get(down, 0) + e
            if not p.factorials[down]:
                del p.factorials[down]
            continue
        e = p.factorials.pop(u)
        del p.factorials[v]
        base = tuple(x if i in real else 0 for i, x in enumerate(v))
        low = v[-1] + 1
        while p.taken((*base[:-1], low - 1), e):
            low -= 1
        while p.taken(u, -e):
            u = (*u[:-1], u[-1] - 1)
        high = tuple(0 if i in real else x for i, x in enumerate(u))
        factor = add(*(t for t in (_form(p.letters, base), index)))
        out.append((Product(factor, index, Int(low), _form(p.letters, high)), e))
    return out


def _real_pair(p: _Parts, real: list[int]) -> tuple[Linear, Linear] | None:
    """``(x+n)!`` and ``x!`` with opposite exponents."""
    found = [u for u in sorted(p.factorials) if any(u[i] for i in real)]
    for u, v in ((u, v) for u in found for v in found if u != v):
        same = all(u[i] == v[i] for i in real) and p.factorials[u] == -p.factorials[v]
        if same and not any(x for i, x in enumerate(v[:-1]) if i not in real):
            return u, v
    if found:
        raise NotProperError
    return None


# -- binomials --------------------------------------------------------------------------------
def _with_binomials(p: _Parts) -> _Parts | None:
    """The factorials as binomials, when none is left over."""
    work = [p]
    while work:
        now = work.pop()
        if not now.factorials:
            return now
        found = _one_binomial(now)
        if found is None:
            return None
        work.append(found)
    return None


def _one_binomial(p: _Parts) -> _Parts | None:
    """The shortest way to write one factorial above and two below as a
    binomial."""
    tops = [u for u, e in p.factorials.items() if e > 0]
    lows = [u for u, e in p.factorials.items() if e < 0]
    ways: list[tuple[int, int, int, _Parts]] = []
    for u, v, w in ((u, v, w) for u in tops for v in lows for w in lows if v <= w):
        if tuple(a + b for a, b in zip(v[:-1], w[:-1], strict=True)) != u[:-1]:
            continue
        e = min(p.factorials[u], -p.factorials[v], -p.factorials[w])
        if v == w:
            e = min(p.factorials[u], -p.factorials[v] // 2)
        if not e:
            continue
        for i, (a, b) in enumerate(pairs_of(NEAR, NEAR)):
            if u[-1] + a < 0:
                continue  # \\frac{1}{2}\\binom{2n}{n} is not \\binom{2n-1}{n} for n = 0
            c = u[-1] + a - v[-1] - b - w[-1]
            new = p.copy()
            top = new.move(u, a, e)
            low, other = new.move(v, b, -e), new.move(w, c, -e)
            for x, k in ((top, -e), (low, e), (other, e)):
                new.factorials[x] = new.factorials.get(x, 0) + k
                if not new.factorials[x]:
                    del new.factorials[x]
            new.binomials.append((top, _nicer(low, other), e))
            ways.append((new.zeros(), new.cost(), i, new))
    return min(ways, key=lambda x: x[:3])[3] if ways else None


def _nicer(v: Linear, w: Linear) -> Linear:
    """``\\binom{n}{m}`` for ``\\binom{n}{n - m}``, ``\\binom{m+n}{n}``."""

    def rank(u: Linear) -> tuple[object, ...]:
        return (sum(x < 0 for x in u), sum(1 for x in u if x), not u[1], u[-1], sum(map(abs, u)))

    return min((v, w), key=rank)


# -- factors taken in ----------------------------------------------------------------------------
def _absorbed(p: _Parts) -> _Parts:
    """``(2n+1) \\cdot (2n)!`` as ``(2n+1)!``, and ``\\frac{n!}{n}`` as
    ``(n-1)!``."""
    changed = True
    while changed:
        changed = False
        for u, e in sorted(p.factorials.items()):
            for by, at in ((1, (*u[:-1], u[-1] + 1)), (-1, u)):
                new = p.copy()
                new.move(u, by, e)
                gone = e < 0 and u[-1] + by < 0  # \\frac{n}{n!} has a value for n = 0
                gone = gone or new.zeros() > p.zeros()
                if not gone and at[-1] >= 0 and new.cost() < p.cost():
                    p, changed = new, True
                    break
            if changed:
                break
    return p


__all__ = ["readable", "with_binomials"]
