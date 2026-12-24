r"""Sums with the same terms (ADR-0019 §6, P5.7).

``\sum_{k=0}^{n} \frac{1}{k!(n-k)!} = \frac{1}{n!} \sum_{k=0}^{n} \binom{n}{k}`` and
``\sum_{k=1}^{n} \binom{n}{k} = \sum_{k=0}^{n} \binom{n}{k} - 1`` do not need the value of any
sum. The difference of the two sides is written as ``\sum_i c_i S_i + d`` with sums ``S_i``
over the same index (or one that is moved by a number) and factors ``c_i`` without it. It is
0 when

* the terms ``\sum_i c_i t_i(k)`` are 0 for every index that all sums have: brought
  to the same factorials, a polynomial that is 0, and
* the terms before and after these indices, whose number does not depend on ``n``,
  add up to 0 together with ``d``.

The first ``n``, where the sums have too few terms for this, are added up one by one.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace
from fractions import Fraction

from incal.algebra.hypergeometric import (
    Linear,
    NotProperError,
    NoValueError,
    Term,
    added,
    placed,
    read_terms,
    together,
)
from incal.algebra.zeilberger import (
    Bounds,
    K,
    N,
    NoEndError,
    Start,
    at_index,
    is_rational_in_letters,
)
from incal.core.steps import Verification, VStatus
from incal.ir.build import mul, neg
from incal.ir.nodes import Add, Expr, Frac, Int, Mul, Neg, Sum, Sym
from incal.ir.subst import free_letters, substitute
from incal.verify.evaluate import exact_value
from incal.verify.telescoping import (
    MAX_DIRECT,
    TRIED,
    Question,
    draws,
    least_value_of,
    moving_letters,
    question,
    sum_at,
    values_from,
)

MAX_PARTS = 8
"""Sums and other terms on both sides together."""
MAX_ENDS = 12
"""Terms of a sum before and after the indices that all sums have."""


@dataclass(frozen=True)
class _Part:
    """``factor \\cdot total``"""

    factor: tuple[Term, ...]
    total: Question


def same_terms(a: Expr, b: Expr, conditions: tuple[Expr, ...] = ()) -> Verification | None:
    """The proof of ``a = b`` from the terms of the sums on both sides, or
    ``None``."""
    parts = [*_linear_parts(a), *((neg(c), s) for c, s in _linear_parts(b))]
    sums = [s for _, s in parts if s is not None]
    if len(sums) < 2 or len(parts) > MAX_PARTS:
        return None
    for n in moving_letters(sums[0]):
        try:
            if (
                _all_zero(parts, sums[0].var, n, conditions)
                or _all_zero(parts, sums[0].var, n, conditions, aligned=True)
            ) and _values_agree(a, b, n, conditions):
                return Verification(VStatus.PASSED, "the same terms on both sides")
        except (NotProperError, NoEndError, NoValueError):
            continue
    return None


def _linear_parts(e: Expr) -> Iterator[tuple[Expr, Sum | None]]:
    """``e`` as factors times sums, and terms without a sum."""
    if isinstance(e, Sum):
        yield Int(1), e
    elif isinstance(e, Add):
        for t in e.terms:
            yield from _linear_parts(t)
    elif isinstance(e, Neg):
        yield from ((neg(c), s) for c, s in _linear_parts(e.arg))
    elif isinstance(e, Frac) and not _has_sum(e.den):
        yield from ((_over(c, e.den), s) for c, s in _linear_parts(e.num))
    elif isinstance(e, Mul) and sum(map(_has_sum, e.factors)) == 1:
        front = [x for x in e.factors if not _has_sum(x)]
        (inner,) = (x for x in e.factors if _has_sum(x))
        yield from ((mul(*front, c), s) for c, s in _linear_parts(inner))
    else:
        yield e, None


def _has_sum(e: Expr) -> bool:
    return any(isinstance(x, Sum) for _, x in e.walk())


def _over(c: Expr, den: Expr) -> Expr:
    return Frac(c, den)


def _all_zero(
    parts: list[tuple[Expr, Sum | None]],
    k: Sym,
    n: Sym,
    conditions: tuple[Expr, ...],
    *,
    aligned: bool = False,
) -> bool:
    """``\\sum c_i S_i + d = 0``; ``aligned`` counts every sum from the same
    index on."""
    used = {x for c, s in parts for e in (c, s) if e is not None for x in free_letters(e)}
    if k in used:
        return False
    letters = (k, n, *sorted(used - {n}, key=lambda x: (x.name, x.domain.value)))
    rest: list[Term] = []
    products: list[_Part] = []
    for c, s in parts:
        factor = read_terms(c, letters)
        if s is None:
            rest += factor
            continue
        q = question(_with_index(s, k), n, conditions, letters)
        if q is None:
            return False
        products.append(_Part(factor, _from(q, products[0].total) if aligned and products else q))
    start = Start(
        products[0].total.bounds.least,
        generic=all(is_rational_in_letters(t) for t in _all_terms(rest, products)),
        n=max(p.total.first for p in products),
    )
    first = start.n
    for c, _ in parts:
        values_from(c, letters, start)
    for t in (*rest, *(t for p in products for t in p.factor)):
        for v, _ in t.below:
            start.not_zero(v)
    if start.n > first and len(letters) > N + 1:
        return False  # a factor may have no value there
    low = _last([p.total.bounds.low for p in products])
    high = _last([tuple(-x for x in p.total.bounds.high) for p in products])
    high = tuple(-x for x in high)
    start.at_least(tuple(y - x for x, y in zip(low, high, strict=True)), -1)
    if added(together(c, p.total.term) for p in products for c in p.factor):
        return False
    ends = [
        together(c, t)
        for p in products
        for t in _outside(p.total, low, high, start)
        for c in p.factor
    ]
    if added([*rest, *ends]) or start.n - first > MAX_DIRECT:
        return False
    return all(_zero_at(rest, products, i) for i in range(first, start.n))


def _all_terms(rest: list[Term], products: list[_Part]) -> Iterator[Term]:
    yield from rest
    for p in products:
        yield p.total.term
        yield from p.factor


def _with_index(s: Sum, k: Sym) -> Sum:
    """``s`` with ``k`` for its index."""
    if s.var == k:
        return s
    if not s.expr.free_of(k):
        raise NotProperError
    return Sum(substitute(s.expr, {s.var: k}), k, s.lower, s.upper, s.meta)


def _from(q: Question, first: Question) -> Question:
    """``q`` with another index, whose first value is that of ``first``."""
    low, high, least = q.bounds.low, q.bounds.high, q.bounds.least
    by = low[-1] - first.bounds.low[-1]
    bounds = Bounds((*low[:-1], low[-1] - by), (*high[:-1], high[-1] - by), least)
    return replace(q, term=q.term.moved(K, by), bounds=bounds)


def _last(ends: list[Linear]) -> Linear:
    """The largest of the bounds, which may differ by a number only."""
    if any(e[:-1] != ends[0][:-1] for e in ends):
        raise NotProperError
    return max(ends)


def _outside(q: Question, low: Linear, high: Linear, start: Start) -> Iterator[Term]:
    """The terms of a sum for the indices before ``low`` and after ``high``."""
    before = range(q.bounds.low[-1], low[-1])
    after = range(high[-1] + 1, q.bounds.high[-1] + 1)
    if len(before) + len(after) > MAX_ENDS:
        raise NoEndError
    for end in (*((*low[:-1], c) for c in before), *((*high[:-1], c) for c in after)):
        t = at_index(q.term, end, start)
        if t is not None:
            yield t


def _zero_at(rest: list[Term], products: list[_Part], n: int) -> bool:
    """The equality, added up for one ``n``."""
    found = [placed(t, {N: n}) for t in rest]
    for p in products:
        for c in p.factor:
            found += [together(placed(c, {N: n}), t) for t in sum_at(p.total, n)]
    return not added(found)


def _values_agree(a: Expr, b: Expr, n: Sym, conditions: tuple[Expr, ...]) -> bool:
    """The reading of the terms, tried on the values of both sides."""
    letters = sorted(
        {x for e in (a, b) for x in free_letters(e)} - {n}, key=lambda x: (x.name, x.domain.value)
    )
    others = draws(letters)
    first = least_value_of(n, conditions, 0) + MAX_ENDS
    for i in range(first, first + TRIED):
        at = {**others, n: Fraction(i)}
        u, v = exact_value(a, at), exact_value(b, at)
        if u is None or u != v:
            return False
    return True


__all__ = ["same_terms"]
