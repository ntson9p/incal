r"""Zeilberger's algorithm: a recurrence for ``S_n = \sum_k F(n, k)``.

For a term ``F`` made of factorials (:mod:`.hypergeometric`) it finds polynomials
``c_0(n), …, c_J(n)`` and a term ``G`` with

    c_0 F(n, k) + c_1 F(n+1, k) + … + c_J F(n+J, k) = G(n, k+1) - G(n, k).

Adding this up over ``k`` leaves a recurrence for ``S_n``:

1. The left side is ``p(k) \cdot \bar F(k)`` with one common term ``\bar F``, and a
   polynomial ``p`` in which the unknown ``c_j`` stand linearly.
2. The quotient ``\frac{\bar F(k+1)}{\bar F(k)}`` is brought to the form ``\frac{p_0(k+1)}{p_0(k)}
   \cdot \frac{q(k)}{r(k+1)}`` of Gosper's algorithm. As every factor is linear, this is a
   matter of comparing numbers.
3. A polynomial ``s(k)`` and the ``c_j`` with ``p_0 p = q(k) s(k+1) - r(k) s(k)`` are the
   solution of linear equations whose coefficients are polynomials in ``n``.
   Then ``G = \frac{r s}{p_0} \bar F``.

:func:`ends` works out what is left at the two ends. ``G`` has poles where ``F``
is 0, so its value there is a limit, taken exactly.

(D. Zeilberger, 1991; Petkovšek, Wilf, Zeilberger, *A = B*, chapter 6.) The result
is checked by :mod:`incal.verify.telescoping`, which does not depend on how it was
found.
"""

from __future__ import annotations

import math
from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

from incal.algebra import mpoly
from incal.algebra.closed_form import factors_of
from incal.algebra.hypergeometric import (
    Linear,
    Term,
    added,
    as_linear,
    cancelled,
    moved,
    polynomial,
    product_of,
    rising,
    standard,
)
from incal.algebra.mpoly import MPoly, TooLongError

K: Final = 0
"""The place of the index of the sum among the letters."""
N: Final = 1
"""The place of the letter of the recurrence."""
MAX_ORDER: Final = 4
MAX_WORK: Final = 400_000
"""So many products of two monomials are made in one search."""


class NoEndError(Exception):
    """The sum has a term without a value, or its ends are not known."""


@dataclass(frozen=True)
class Certificate:
    r"""``\sum_j c_j F(n+j, k) = G(n, k+1) - G(n, k)`` with ``G =
    \frac{top}{below} \bar F``."""

    term: Term
    coefficients: tuple[MPoly, ...]
    top: MPoly
    below: tuple[tuple[Linear, int], ...]
    bar: Term

    @property
    def order(self) -> int:
        return len(self.coefficients) - 1

    @property
    def right(self) -> Term:
        """``G(n, k)``."""
        return replace(self.bar, top=self.top, below=self.below)


# -- the common term --------------------------------------------------------------------------
@dataclass(frozen=True)
class Common:
    r"""``F(n+j, k) = \frac{tops_j}{below} \bar F`` for ``j = 0, …, J``."""

    bar: Term
    tops: tuple[MPoly, ...]
    below: tuple[tuple[Linear, int], ...]


def common(t: Term, order: int) -> Common:
    """The smallest factorials above the fraction bar and the largest ones
    below it are common to all ``F(n+j, k)``."""
    size = t.size
    tops = [mpoly.shifted(t.top, N, j) for j in range(order + 1)]
    bar: dict[Linear, int] = {}
    for u, e in t.factorials:
        ends = sorted((u, moved(u, N, order)))
        base = ends[0] if e > 0 else ends[1]
        bar[base] = bar.get(base, 0) + e
        for j in range(order + 1):
            at = moved(u, N, j)
            more = rising(min(base, at), abs(at[-1] - base[-1]))
            tops[j] = mpoly.product(tops[j], mpoly.power(product_of(more, size), abs(e), size))
    below: dict[Linear, int] = {}
    for v, e in t.below:
        for j in range(order + 1):
            at = moved(v, N, j)
            below[at] = max(e, below.get(at, 0))
    for v, e in below.items():
        for j in range(order + 1):
            own = sum(d for w, d in t.below if moved(w, N, j) == v)
            tops[j] = mpoly.product(tops[j], mpoly.power(polynomial(v), e - own, size))
    powers = []
    for b, u in t.powers:
        low = min(0, u[N] * order)
        powers.append((b, (*u[:-1], u[-1] + low)))
        for j in range(order + 1):
            tops[j] = mpoly.product(tops[j], mpoly.power(dict(b), u[N] * j - low, size))
    one = mpoly.constant(1, size)
    factorials = tuple(sorted((u, e) for u, e in bar.items() if e))
    out = Term(t.letters, one, factorials, (), tuple(powers))
    return Common(out, tuple(tops), tuple(sorted(below.items())))


def next_quotient(t: Term) -> tuple[MPoly, list[Linear], MPoly, list[Linear]]:
    r"""``\frac{t(k+1)}{t(k)}`` of a term with ``top = 1``: a factor without ``k``
    and linear factors, above and below the fraction bar."""
    size = t.size
    above: list[Linear] = []
    under: list[Linear] = []
    front = [mpoly.constant(1, size), mpoly.constant(1, size)]
    for u, e in t.factorials:
        b = u[K]
        new = rising(u, b) if b > 0 else rising(moved(u, K, 1), -b)
        (above if (b > 0) == (e > 0) else under).extend(new * abs(e))
    for v, e in t.below:
        if v[K]:
            above.extend([v] * e)
            under.extend([moved(v, K, 1)] * e)
    for base, u in t.powers:
        i = 0 if u[K] > 0 else 1
        front[i] = mpoly.product(front[i], mpoly.power(dict(base), abs(u[K]), size))
    return front[0], above, front[1], under


# -- Gosper's form ----------------------------------------------------------------------------
@dataclass(frozen=True)
class _Form:
    r"""``\frac{p(k+1)}{p(k)} \cdot \frac{q(k)}{r(k+1)}``"""

    p: tuple[Linear, ...]
    q: MPoly
    r: MPoly


def _gosper_form(t: Term) -> _Form:
    front, above, under_front, under = next_quotient(t)
    number = Fraction(1)
    qs: list[Linear] = []
    rs: list[Linear] = []
    for u in above:
        c, v = _unit(u)
        number *= c
        qs.append(v)
    for u in under:
        c, v = _unit(u)
        number /= c
        rs.append(moved(v, K, -1))
    ps: list[Linear] = []
    while (found := _nearest(qs, rs)) is not None:
        j, u, v = found
        qs.remove(u)
        rs.remove(v)
        ps += [moved(u, K, -i) for i in range(1, j)]
    q = mpoly.scaled(mpoly.product(product_of(qs, t.size), front), number)
    return _Form(tuple(ps), q, mpoly.product(product_of(rs, t.size), under_front))


def _unit(u: Linear) -> tuple[int, Linear]:
    """``u = c v`` with coprime coefficients, the one of ``k`` positive."""
    c = math.gcd(*u) * (1 if u[K] > 0 else -1)
    return c, tuple(x // c for x in u)


def _nearest(qs: list[Linear], rs: list[Linear]) -> tuple[int, Linear, Linear] | None:
    """A common factor of ``q(k)`` and ``r(k+j)``, with the least ``j \\ge 1``."""
    found = [
        ((u[-1] - v[-1]) // u[K], u, v)
        for u in qs
        for v in rs
        if u[:-1] == v[:-1] and (u[-1] - v[-1]) % u[K] == 0 and u[-1] - v[-1] >= u[K]
    ]
    return min(found, default=None)


# -- the search -------------------------------------------------------------------------------
def find(t: Term, order: int, work: list[int] | None = None) -> Certificate | None:
    """The certificate of the given order, or ``None`` when there is none of
    this form. :class:`TooLongError` after :data:`MAX_WORK`."""
    work = work if work is not None else [MAX_WORK]
    size = t.size
    c = common(t, order)
    form = _gosper_form(replace(c.bar, below=c.below))
    p0 = product_of(form.p, size)
    left = [mpoly.product(p0, x) for x in c.tops]
    most = _degree(max(mpoly.degree(x, K) for x in left), form)
    columns = list(left)
    for i in range(most + 1):
        here = mpoly.product(form.r, mpoly.monomial(K, i, size))
        there = mpoly.product(form.q, mpoly.shifted(mpoly.monomial(K, i, size), K, 1))
        columns.append(mpoly.plus(here, there, -1))
    found = _kernel(columns, order + 1, size, work)
    if found is None:
        return None
    s: MPoly = {}
    for i, x in enumerate(found[order + 1 :]):
        s = mpoly.plus(s, mpoly.product(x, mpoly.monomial(K, i, size)))
    below = Counter(dict(c.below))
    below.update(form.p)
    coefficients, factors = _without_common(found[: order + 1], size, work)
    below.update(factors)
    top, under = cancelled(mpoly.product(form.r, s), below.items())
    return Certificate(t, tuple(coefficients), top, under, c.bar)


def _without_common(
    cs: list[MPoly], size: int, work: list[int]
) -> tuple[list[MPoly], dict[Linear, int]]:
    """``S_{n+1} = 4S_n`` for ``(n+1)S_{n+1} = 4(n+1)S_n``: the linear factors
    that all coefficients have are divided out."""
    common_part = mpoly.gcd_of(cs, work)
    factors: dict[Linear, int] = {}
    whole = mpoly.constant(1, size)
    if mpoly.as_number(common_part) is None:
        for key, e in factors_of(common_part, tuple(range(size)))[1].items():
            u = as_linear(dict(key), size)
            if u is not None:
                factors[u] = e
                whole = mpoly.product(whole, mpoly.power(dict(key), e, size))
    out = [q for p in cs if (q := mpoly.quotient(p, whole)) is not None]
    return out, factors


def _degree(high: int, form: _Form) -> int:
    """The highest degree that ``s(k)`` can have, for a left side of degree
    ``high``."""
    q, r = mpoly.by_powers(form.q, K), mpoly.by_powers(form.r, K)
    d = max(len(q), len(r)) - 1
    if len(q) != len(r) or q[d] != r[d]:
        return high - d
    out = high - d + 1
    gap = mpoly.plus(r[d - 1], q[d - 1], -1) if d else {}
    rate = mpoly.quotient(gap, q[d]) if gap else {}
    v = None if rate is None else mpoly.as_number(rate)
    return max(out, int(v)) if v is not None and v.denominator == 1 else out


def _kernel(columns: list[MPoly], first: int, size: int, work: list[int]) -> list[MPoly] | None:
    """Polynomials ``x_i`` in the letters other than ``k`` with ``\\sum x_i
    columns_i = 0``, not all of the ``first`` ones 0 (fraction-free elimination)."""
    powers = [mpoly.by_powers(c, K) for c in columns]
    height = max(len(p) for p in powers)
    # the first ones last, so that one of them is the free unknown
    order = [*range(first, len(columns)), *range(first)]
    rows: list[list[MPoly]] = [
        [powers[i][d] if d < len(powers[i]) else {} for i in order] for d in range(height)
    ]
    before = mpoly.constant(1, size)
    pivots: list[int] = []
    for col in range(len(order)):
        at = len(pivots)
        choices = [i for i in range(at, height) if rows[i][col]]
        if not choices:
            if col < len(columns) - first:
                continue
            x: list[MPoly] = [{} for _ in order]
            x[order[col]] = before
            for i, p in enumerate(pivots):
                x[order[p]] = mpoly.scaled(rows[i][col], -1)
            return _primitive(x, first, work)
        pivot = min(choices, key=lambda i: (len(rows[i][col]), i))
        rows[at], rows[pivot] = rows[pivot], rows[at]
        lead = rows[at][col]
        for i in range(height):
            if i != at:
                rows[i] = _eliminated(rows[i], rows[at], col, before, work)
        before = lead
        pivots.append(col)
    return None


def _eliminated(
    row: list[MPoly], pivot: list[MPoly], col: int, before: MPoly, work: list[int]
) -> list[MPoly]:
    """``\\frac{lead \\cdot row - row_{col} \\cdot pivot}{before}``, without a rest."""
    lead, front = pivot[col], row[col]
    out = []
    for u, v in zip(row, pivot, strict=True):
        work[0] -= len(u) * len(lead) + len(front) * len(v)
        if work[0] < 0:
            raise TooLongError
        new = mpoly.plus(mpoly.product(u, lead), mpoly.product(front, v), -1)
        exact = mpoly.quotient(new, before) if new else {}
        assert exact is not None
        out.append(exact)
    return out


def _primitive(x: list[MPoly], first: int, work: list[int]) -> list[MPoly]:
    """Without a common divisor; whole coprime numbers in the ``first`` ones,
    and a positive leading one in the last of them."""
    common_part = mpoly.gcd_of(x, work)
    out = [q for p in x if (q := mpoly.quotient(p, common_part)) is not None]
    numbers = [v for p in out[:first] for v in p.values()]
    lcm = math.lcm(*(v.denominator for v in numbers))
    gcd = math.gcd(*(int(v * lcm) for v in numbers))
    last = next(p for p in reversed(out[:first]) if p)
    c = Fraction(lcm, gcd) * (1 if last[max(last)] > 0 else -1)
    return [mpoly.scaled(p, c) for p in out]


# -- the two ends -----------------------------------------------------------------------------
@dataclass(frozen=True)
class Bounds:
    """``\\sum_{k=low}^{high}`` with linear bounds; ``low`` without ``n``."""

    low: Linear
    high: Linear
    least: tuple[int | None, ...]
    """The least value of each other whole letter, ``None`` for a real one
    (the places of ``k`` and ``n`` say nothing)."""


@dataclass(frozen=True)
class Relation:
    r"""``\sum_j c_j S_{n+j} = rest`` for every whole ``n \ge start``."""

    certificate: Certificate
    bounds: Bounds
    rest: tuple[Term, ...]
    start: int


def ends(c: Certificate, b: Bounds) -> Relation:
    """The certificate added up over ``k = low, …, high(n)``. The terms of
    ``S_{n+j}`` that are missing then are added on both sides."""
    t, size = c.term, c.term.size
    start = Start(b.least, generic=is_rational_in_letters(t))
    start.at_least(_minus(b.high, b.low), -1)
    if b.high[N] < 0 or b.low[N]:
        raise NoEndError
    for j in range(c.order + 1):
        here = t.moved(N, j)
        for u, e in here.factorials:
            if e > 0:
                for end in (b.low, b.high):
                    start.at_least(with_index(u, end), 0)
    after = moved((*b.high[:-1], b.high[-1] + 1), K, 0)
    parts = []
    for end, sign in ((after, 1), (b.low, -1)):
        value = at_index(c.right, end, start)
        if value is not None:
            parts.append(value.times(mpoly.constant(sign, size)))
    for j, front in enumerate(c.coefficients):
        for i in range(1, b.high[N] * j + 1):
            value = at_index(t.moved(N, j), (*b.high[:-1], b.high[-1] + i), start)
            if value is not None and front:
                parts.append(value.times(front))
    return Relation(c, b, added(parts), start.n)


def _minus(u: Linear, v: Linear) -> Linear:
    return tuple(x - y for x, y in zip(u, v, strict=True))


def with_index(u: Linear, end: Linear) -> Linear:
    """``u`` with ``k = end``."""
    return tuple(0 if i == K else x + u[K] * y for i, (x, y) in enumerate(zip(u, end, strict=True)))


class Start:
    """The least ``n`` from which on everything has a value."""

    def __init__(self, least: tuple[int | None, ...], *, generic: bool, n: int = 0) -> None:
        self.n = n
        self.least = least
        self.generic = generic
        """:func:`is_rational_in_letters`"""

    def least_value(self, u: Linear) -> int | None:
        """The least value of ``u`` at ``n = 0``, when it does not fall in any
        other letter."""
        out = u[-1]
        for i, x in enumerate(u[:-1]):
            if i in (K, N) or not x:
                continue
            least = self.least[i]
            if x < 0 or least is None:
                return None
            out += x * least
        return out

    def is_real(self, u: Linear) -> bool:
        """There is a letter for any real number in ``u``. The factorials of
        such forms come in pairs, ``\\frac{(x+n)!}{x!}``, which have a value."""
        return self.generic and any(
            x and self.least[i] is None for i, x in enumerate(u[:-1]) if i not in (K, N)
        )

    def at_least(self, u: Linear, value: int) -> None:
        """``u \\ge value`` from ``self.n`` on."""
        if self.is_real(u):
            return
        v = self.least_value(u)
        if v is None or u[N] < 0 or (u[N] == 0 and v < value):
            raise NoEndError
        if v < value:
            self.n = max(self.n, -((v - value) // u[N]))

    def not_zero(self, u: Linear) -> None:
        """``u \\ne 0`` from ``self.n`` on.

        With another letter, and everything a rational function of it for a
        given ``n``, a relation that holds for all but finitely many of its
        values holds for all of them, so that ``u = 0`` does not matter."""
        letters = {i for i, x in enumerate(u[:-1]) if x}
        if letters == {N}:
            root = Fraction(-u[-1], u[N])
            if root.denominator == 1 and root >= self.n:
                self.n = int(root) + 1
        elif letters and not self.generic:
            kept = self.n
            for sign in (1, -1):
                try:
                    self.at_least(tuple(sign * x for x in u), 1)
                except NoEndError:
                    self.n = kept
                else:
                    return
            raise NoEndError

    def is_negative(self, u: Linear) -> bool:
        """``u < 0`` for all values of the letters, from ``self.n`` on (which
        is raised when that is needed)."""
        if any(x > 0 for x in u[:-1]) or self.is_real(u):
            return False
        v = u[-1]
        for i, x in enumerate(u[:-1]):
            if x and i not in (K, N):
                v += x * (self.least[i] or 0)
        if v >= 0:
            if not u[N]:
                return False
            self.n = max(self.n, v // -u[N] + 1)
        return True


def is_rational_in_letters(t: Term) -> bool:
    r"""For given whole ``k`` and ``n`` the term is a rational function of the
    other letters: ``\frac{m!}{(m-k)!}``, not ``\frac{1}{(k-m)!}``. The
    factorials with the same letters then come in pairs."""
    pairs: Counter[tuple[int, ...]] = Counter()
    for u, e in t.factorials:
        pairs[u[N + 1 : -1]] += e
    if any(any(x) and (e or min(x) < 0) for x, e in pairs.items()):
        return False
    return not any(any(u[N + 1 : -1]) for _, u in t.powers)


def at_index(t: Term, end: Linear, start: Start) -> Term | None:
    r"""The limit of ``t`` for ``k \to end``, or ``None`` when it is 0.

    Near ``k = end + \varepsilon`` a factorial of the negative number ``-m-1`` is
    ``\frac{(-1)^m}{m!\, b\varepsilon}``, and a linear factor that is 0 there is
    ``b\varepsilon``. The powers of ``\varepsilon`` are counted, so that the
    limit is 0 when one is left over. It has to be a limit for ``k`` alone, so
    no other factor of the denominator may be 0 (:meth:`Start.not_zero`)."""
    size = t.size
    top = mpoly.composed(t.top, K, mpoly.plus(polynomial(end), mpoly.letter(K, size)))
    if not top:
        return None
    order = min(m[K] for m in top)
    top = {(0, *m[1:]): v for m, v in top.items() if m[K] == order}
    number, known = Fraction(1), True
    below: Counter[Linear] = Counter()
    for v, e in t.below:
        at = with_index(v, end)
        if any(at):
            start.not_zero(at)
            below[at] += e
        elif v[K]:
            order -= e
            number /= Fraction(v[K]) ** e
        else:
            raise NoEndError
    factorials: Counter[Linear] = Counter()
    for u, e in t.factorials:
        at = with_index(u, end)
        if not start.is_negative(at):
            if e > 0:
                start.at_least(at, 0)
            factorials[at] += e
            continue
        if not u[K] and e > 0:
            raise NoEndError
        order -= e
        if u[K] and not any(at[:-1]):
            m = -at[-1] - 1
            number *= (Fraction((-1) ** m, math.factorial(m)) / u[K]) ** e
        else:
            known = False
    if order > 0 or (order == 0 and known and _vanishes(top, factorials)):
        return None
    if order < 0 or not known:
        raise NoEndError
    powers = tuple((b, with_index(u, end)) for b, u in t.powers)
    return standard(
        Term(
            t.letters,
            mpoly.scaled(top, number),
            tuple(factorials.items()),
            tuple(below.items()),
            powers,
        )
    )


def _vanishes(top: MPoly, factorials: Counter[Linear]) -> bool:
    r"""``\frac{m}{(-m)!}`` is 0 for every ``m \ge 0``."""
    for u, e in factorials.items():
        falling = [i for i, x in enumerate(u[:-1]) if x]
        if e < 0 and len(falling) == 1 and u[falling[0]] < 0 and not u[-1]:
            (i,) = falling
            if all(m[i] for m in top):
                return True
    return False


__all__ = [
    "MAX_ORDER",
    "Bounds",
    "Certificate",
    "NoEndError",
    "Relation",
    "Start",
    "TooLongError",
    "at_index",
    "common",
    "ends",
    "find",
    "is_rational_in_letters",
    "next_quotient",
    "with_index",
]
