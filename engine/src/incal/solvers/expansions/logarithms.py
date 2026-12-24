r"""``\ln(1+x) = \ln x + \ln(1+\frac{1}{x})`` for a large ``x``: the largest term
is taken out of the logarithms, so that a series in a small letter is left
(ADR-0019 §5, P5.6)."""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Final

from incal.algebra.simplify import tidy
from incal.core.steps import Param
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Int,
    Meta,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.solvers.sums.common import Chain
from incal.verify.constants import ONE
from incal.verify.expansions import Side, asked, sign_of
from incal.verify.growth import Mono, Series, direction, times, to_power

_ONE: Final = Int(1)
_BARE: Final = Meta(hints=("bare",))


def split_logarithms(chain: Chain, x: Sym, side: Side) -> None:
    """One step that splits every logarithm of a sum that grows without bound
    or tends to 0."""
    work = _Split(x, side)
    after = work.of(chain.current)
    if not work.seen:
        return
    if any(work.splits(n) for _, n in after.walk()):  # \ln(x^2) next to 2\ln x
        work = _Split(x, side, products=True)
        after = work.of(chain.current)
    items = tuple(Eq(a, b) for a, b in work.seen.items())
    listed = items[0] if len(items) == 1 else Tuple(items, _BARE)
    params: dict[str, Param] = {"identity": listed, "x": x, "side": side.condition}
    done = counted([u for t in _terms(after) for u in spread(t)])
    chain.go(done, "series.logarithm", "series-logarithm", params)


@dataclass
class _Split:
    x: Sym
    side: Side
    products: bool = False
    """Also ``\\ln(x^2) = 2\\ln x``."""
    seen: dict[Expr, Expr] = field(default_factory=dict)

    def of(self, e: Expr) -> Expr:
        """``e`` with its logarithms split, the inner ones first."""
        if e.free_of(self.x):
            return e
        kids = tuple(self.of(c) for c in e.children())
        out = e if kids == e.children() else e.rebuild(kids)
        if isinstance(out, Add) and out != e:
            return counted([u for t in out.terms for u in spread(t)])
        if not (isinstance(out, Apply) and out.fn == "ln"):
            return out
        terms = self.sum(out.args[0])
        if terms is None:
            if not (self.products and self.splits(out)):
                return out
            terms = self.product(out.args[0])
        self.seen[out] = add(*terms)
        return self.seen[out]

    def splits(self, e: Expr) -> bool:
        """``\\ln(x^2)``, ``\\ln\\frac{1}{x}``: a logarithm of a product."""
        if not (isinstance(e, Apply) and e.fn == "ln") or e.free_of(self.x):
            return False
        return self.product(e.args[0]) not in ([e], [Apply("ln", (Neg(e.args[0]),))])

    def sum(self, u: Expr) -> list[Expr] | None:
        """The terms for ``\\ln u`` when ``u`` has a sum with a largest term."""
        if isinstance(u, (Pow, Root)):
            k = u.exp if isinstance(u, Pow) else tidy(Frac(_ONE, u.index))
            inner = None if rational_value(k) is None else self.sum(_base(u))
            if inner is None or (isinstance(u, Pow) and self.sign(u.base) < 0):
                return None
            return spread(mul(k, add(*inner)))
        if isinstance(u, (Frac, Mul)):
            factors = u.children()
            if not any(isinstance(_inside(f), Add) for f in factors) or self.is_fixed(u):
                return None
            parts = [self.sum(f) or self.product(f) for f in factors]
            if isinstance(u, Frac):
                parts[1] = [Neg(t) for t in parts[1]]
            return [t for p in parts for t in p]
        found = self.largest_first(u) if isinstance(u, Add) else None
        if found is None:
            return None
        front, rest = found
        inside = add(_ONE, *(tidy(Frac(t, front)) for t in rest))
        return [*self.product(front), Apply("ln", (inside,))]

    def product(self, u: Expr) -> list[Expr]:
        """The terms for ``\\ln|u|``: ``2\\ln x`` for ``\\ln(x^2)``, and
        ``2\\ln(-x)`` where ``x < 0``."""
        if isinstance(u, Neg):
            return self.product(u.arg)
        if isinstance(u, Mul):
            return [t for f in u.factors for t in self.product(f)]
        if isinstance(u, Frac):
            return [*self.product(u.num), *(Neg(t) for t in self.product(u.den))]
        if u == _ONE:
            return []
        if isinstance(u, Pow) and u.base == Const(ConstKind.E):
            return [u.exp]
        k = u.exp if isinstance(u, Pow) else None
        k = tidy(Frac(_ONE, u.index)) if isinstance(u, Root) else k
        if k is not None and rational_value(k) is not None:
            return spread(mul(k, add(*self.product(_base(u)))))
        return [Apply("ln", (Neg(u) if self.sign(u) < 0 else u,))]

    def sign(self, u: Expr) -> int:
        return 1 if u.free_of(self.x) else sign_of(u, self.side)

    def is_fixed(self, u: Expr) -> bool:
        """``u`` tends to a number other than 0."""
        return direction(asked(self.side, lambda r: r.of(u)).leading[1]) == 0

    def largest_first(self, u: Add) -> tuple[Expr, list[Expr]] | None:
        """The largest term, when it is not a constant."""
        found = [(t, asked(self.side, lambda r, t=t: r.of(t))) for t in u.terms]  # type: ignore[misc]
        best = None
        for t, s in found:
            if s.rest is not None or len(s.terms) != 1:
                return None
            if best is None or direction(_ratio(s, best[1])) > 0:
                best = (t, s)
        assert best is not None
        t, s = best
        if direction(s.terms[0][1]) == 0:
            return None
        return t, [e for e, _ in found if e is not t]


def _base(u: Expr) -> Expr:
    assert isinstance(u, (Pow, Root))
    return u.base if isinstance(u, Pow) else u.radicand


def _inside(e: Expr) -> Expr:
    """``x + 1`` for ``\\sqrt{x+1}`` and ``2(x+1)^3``."""
    while isinstance(e, (Pow, Root)):
        e = _base(e)
    if isinstance(e, Mul):
        return next((s for f in e.factors if isinstance(s := _inside(f), Add)), e)
    return e


def _ratio(a: Series, b: Series) -> Mono:
    return times(a.terms[0][1], to_power(b.terms[0][1], -ONE))


# -- sums of logarithms ----------------------------------------------------------------------------
def counted(terms: list[Expr]) -> Expr:
    """The sum, with equal terms put together: ``\\ln x - \\ln x`` is left
    out."""
    found: dict[Expr, Fraction] = {}
    count: dict[Expr, int] = {}
    parts = [_times(t) for t in terms]
    for q, e in parts:
        found[e] = found.get(e, Fraction(0)) + q
        count[e] = count.get(e, 0) + 1
    out: list[Expr] = []
    for t, (_, e) in zip(terms, parts, strict=True):
        if count[e] == 1:
            out.append(t)
        elif e in found:
            total = found.pop(e)
            if total:
                out.append(tidy(mul(num(total), e)))
    return add(*out) if out else Int(0)


def spread(t: Expr) -> list[Expr]:
    """``2\\ln x`` and ``2\\ln(1+\\frac{1}{x})`` for ``2(\\ln x +
    \\ln(1+\\frac{1}{x}))``."""
    if isinstance(t, Neg):
        return [u.arg if isinstance(u, Neg) else Neg(u) for u in spread(t.arg)]
    if isinstance(t, Frac) and _is_sum_of_logarithms(t.num):
        return [v for u in _terms(t.num) for v in spread(_over(u, t.den))]
    if isinstance(t, Mul):
        for i, f in enumerate(t.factors):
            if _is_sum_of_logarithms(f):
                others = [g for j, g in enumerate(t.factors) if j != i]
                return [v for u in _terms(f) for v in spread(_product_of(others, u))]
    return list(_terms(t))


def _is_sum_of_logarithms(e: Expr) -> bool:
    if not isinstance(e, Add):
        return False
    return any(isinstance(b, Apply) and b.fn == "ln" for b in (_times(u)[1] for u in e.terms))


def _over(u: Expr, den: Expr) -> Expr:
    if isinstance(u, Neg):
        return Neg(_over(u.arg, den))
    return tidy(Frac(u, den)) if rational_value(den) is not None else Frac(u, den)


def _product_of(others: list[Expr], u: Expr) -> Expr:
    if isinstance(u, Neg):
        return Neg(_product_of(others, u.arg))
    factors = [*others, *(u.factors if isinstance(u, Mul) else (u,))]
    numbers = sum(rational_value(f) is not None for f in factors)
    quotients = any(isinstance(f, Frac) for f in factors)
    out = mul(*factors)
    return tidy(out) if numbers > 1 or quotients or len(set(factors)) < len(factors) else out


def _times(t: Expr) -> tuple[Fraction, Expr]:
    """``(2, \\ln x)`` for ``2\\ln x``."""
    if isinstance(t, Neg):
        q, e = _times(t.arg)
        return -q, e
    if isinstance(t, Mul) and (first := rational_value(t.factors[0])) is not None:
        return first, mul(*t.factors[1:])
    if isinstance(t, Frac) and (below := rational_value(t.den)):
        q, e = _times(t.num)
        return q / below, e
    return Fraction(1), t


def _terms(e: Expr) -> tuple[Expr, ...]:
    return e.terms if isinstance(e, Add) else (e,)


__all__ = ["counted", "split_logarithms", "spread"]
