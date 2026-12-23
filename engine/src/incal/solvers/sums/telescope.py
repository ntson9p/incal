r"""Telescoping sums: ``\sum_{k=1}^{n} \left(\frac{1}{k} -
\frac{1}{k+1}\right) = 1 - \frac{1}{n+1}``.

**The core** (:func:`collapse`) reads a term as ``\sum_s c_s \cdot g(k+s)``
with one or more functions ``g``. When the ``c_s`` of each ``g`` add up to
0, every part in the middle cancels and only those at the two ends stay.

**Ways to get there** (:func:`rewritings`), each an equality for the term:

* the term is such a difference already (``\sqrt{k+1} - \sqrt{k}``);
* partial fractions (``\frac{1}{k(k+2)}``);
* the rules of logarithms (``\ln \frac{k+1}{k}``);
* the conjugate (``\frac{1}{\sqrt{k} + \sqrt{k+1}}``);
* a difference found by Gosper's algorithm (``k \cdot k! = (k+1)! - k!``,
  :mod:`incal.solvers.sums.gosper`);
* formulas from trigonometry (:mod:`incal.solvers.sums.waves`), and other
  fractions that split (:mod:`incal.solvers.sums.terms_apart`).
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Final

from incal.algebra import poly
from incal.algebra.closed_form import closed_form
from incal.algebra.factorials import difference, has_combinatorial, shifted
from incal.algebra.simplify import simplified, tidy
from incal.algebra.terms import Options, Term, expand, read_sum, write_sum
from incal.core.steps import Param
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    Eq,
    Expr,
    Frac,
    Int,
    Meta,
    Ne,
    Neg,
    Pow,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import as_poly, poly_expr
from incal.solvers.integral.rational import cover_up, decompose, factor
from incal.solvers.sums.common import Chain
from incal.solvers.sums.forms import combined, gentle, is_long, positive_first, whole_number
from incal.solvers.sums.writing import neat

MAX_SHIFT: Final = 8
"""``g(k)`` and ``g(k+8)`` cancel after 8 terms at each end; not more."""


def normal(e: Expr) -> Expr:
    """``e`` with every sum in it, and every argument and exponent, multiplied
    out, so that equal ones look equal: ``\\cos(2(k+1))`` is ``\\cos(2k+2)``."""
    kids = e.children()
    new = tuple(normal(c) for c in kids)
    if isinstance(e, Apply):
        new = tuple(_flat_exponents(combined(expand(c))) for c in new)
    elif isinstance(e, Pow):
        new = (new[0], combined(expand(new[1])))
    out = e if new == kids else e.rebuild(new)
    return expand(out) if isinstance(out, Add) else out


def _flat_exponents(e: Expr) -> Expr:
    """``2^{-k-1}`` for ``2^{-(k+1)}``, which ``\\frac{1}{2^{k+1}}`` gives."""
    kids = e.children()
    new = tuple(_flat_exponents(c) for c in kids)
    if isinstance(e, Pow):
        new = (new[0], combined(expand(new[1])))
    return e if new == kids else e.rebuild(new)


def moved(g: Expr, k: Sym, s: int) -> Expr:
    """``g(k + s)``."""
    if s == 0:
        return g
    return tidy(normal(substitute(g, {k: add(k, num(s))})))


# -- the core -------------------------------------------------------------------------------
@dataclass
class Family:
    """``\\sum_s c_s g(k+s)``, or ``\\prod_s g(k+s)^{c_s}``."""

    g: Expr
    shifts: dict[int, Fraction] = field(default_factory=dict)

    @property
    def telescopes(self) -> bool:
        return sum(self.shifts.values()) == 0


def families(t: Expr, k: Sym) -> list[Family]:
    """The terms of ``t`` grouped by the function they are shifts of."""
    terms = read_sum(t, Options())
    return group([(write_sum([Term(Fraction(1), u.factors)]), u.coef) for u in terms], k)


def group(parts: list[tuple[Expr, Fraction]], k: Sym) -> list[Family]:
    """Functions with their coefficients (or exponents), those that are
    shifts of each other together."""
    out: list[Family] = []
    keys: list[dict[str, int]] = []
    for part, c in parts:
        g = tidy(normal(part))
        key = canonical_key(g)
        for family, known in zip(out, keys, strict=True):
            if key in known:
                s = known[key]
                family.shifts[s] = family.shifts.get(s, Fraction(0)) + c
                break
        else:
            out.append(Family(g, {0: c}))
            keys.append(
                {canonical_key(moved(g, k, s)): s for s in range(-MAX_SHIFT, MAX_SHIFT + 1)}
            )
    return out


def telescopes(t: Expr, k: Sym) -> bool:
    """Every part of ``t`` cancels against a later one."""
    found = families(t, k)
    return bool(found) and all(f.telescopes for f in found)


def is_difference(t: Expr, k: Sym) -> bool:
    """``t`` is written as a difference of two neighbours: ``k^3 -
    (k-1)^3``, which is not multiplied out."""
    if not isinstance(t, Add) or len(t.terms) != 2:
        return False
    if sum(isinstance(p, Neg) for p in t.terms) != 1:
        return False
    one, two = (normal(p.arg if isinstance(p, Neg) else p) for p in t.terms)
    if one.free_of(k):
        return False
    return any(_equal(two, substitute(one, {k: add(k, num(s))})) for s in (-1, 1))


def _equal(e: Expr, f: Expr) -> bool:
    return canonical_key(tidy(normal(e))) == canonical_key(tidy(normal(f)))


def collapse(op: Sum) -> Chain | None:
    """The parts at the two ends of a telescoping sum."""
    k = op.var
    found = families(op.expr, k)
    if not found or not all(f.telescopes for f in found):
        return None
    ends: list[Expr] = []
    for f in found:
        shifts = sorted(s for s, c in f.shifts.items() if c)
        total = Fraction(0)
        low: list[Expr] = []
        high: list[Expr] = []
        for s in range(shifts[0], shifts[-1]) if shifts else ():
            total += f.shifts.get(s, Fraction(0))
            if total:
                low.append(_times(total, _at(f.g, k, op.lower, s)))
                high.append(_times(-total, _at(f.g, k, op.upper, s + 1)))
        ends += [*low, *high]
    ends = positive_first([e for e in map(neat, ends) if rational_value(e) != 0])
    chain = Chain(op)
    second = combined(add(op.lower, Int(1)))
    params: dict[str, Param] = {
        "one": _shown(op.expr, k, op.lower),
        "two": _shown(op.expr, k, second),
        "last": _shown(op.expr, k, op.upper),
    }
    chain.go(add(*ends), "sum.telescope", "sum-telescope", params, cost=1.5)
    return chain


def _at(g: Expr, k: Sym, bound: Expr, s: int) -> Expr:
    there = substitute(g, {k: combined(add(bound, num(s)))})
    out = gentle(normal(there))
    return gentle(there) if is_long(out) else out  # 3^{2048} - 1 stays


def _times(c: Fraction, g: Expr) -> Expr:
    if c < 0:
        return Neg(_times(-c, g))
    return gentle(mul(num(c), g)) if c != 1 else g


def _shown(t: Expr, k: Sym, at: Expr) -> Expr:
    """The term at one index with its parts side by side, so that the
    reader sees what cancels: ``(2! - 1!)``, not 1."""
    parts = []
    for p in t.terms if isinstance(t, Add) else (t,):
        value = normal(substitute(p, {k: at}))
        value = value if has_combinatorial(value) else gentle(value)
        parts.append(Neg(value) if value == Int(0) and isinstance(p, Neg) else value)
    parts = positive_first(parts)
    return Add(tuple(parts), Meta(hints=("paren",))) if len(parts) > 1 else parts[0]


# -- ways to a difference -------------------------------------------------------------------------
@dataclass(frozen=True)
class Rewriting:
    """``\\sum t = factor \\cdot \\sum after``, with the step that says why."""

    after: Expr
    rule: str
    message: str
    params: dict[str, Param] = field(default_factory=dict)
    factor: Expr | None = None
    conditions: tuple[Expr, ...] = ()


def rewritings(op: Sum) -> Iterator[Rewriting]:
    """The term as other expressions, in the order they are tried."""
    from incal.solvers.sums.gosper import neighbours  # noqa: PLC0415 - cycle

    t, k = op.expr, op.var
    yield from _partial_fractions(t, k)
    yield from _logarithms(op)
    yield from _conjugate(t, k)
    yield from _pascal(op)
    found = neighbours(op)
    if found is not None:
        yield Rewriting(found, "sum.difference", "sum-difference", {"identity": Eq(t, found)})


def _partial_fractions(t: Expr, k: Sym) -> Iterator[Rewriting]:
    whole = t if isinstance(t, Frac) else tidy(t)
    if not isinstance(whole, Frac):
        return
    n, d = as_poly(whole.num, k), as_poly(whole.den, k)
    if n is None or d is None:
        found = cover_up(whole, k)
        if found is not None:
            after, conditions = found
            yield _fractions(t, after, tuple(c for c in conditions if not _always(c)))
        return
    if poly.degree(d) < 1 or not n:
        return
    quotient, rest = poly.divide(n, d)
    parts = decompose(rest, d, k) if rest and poly.degree(d) > 1 else None
    if parts is None:
        if not quotient or not rest:
            return
        parts = tidy(Frac(poly_expr(rest, k), whole.den))
    yield _fractions(t, add(poly_expr(quotient, k), parts) if quotient else parts)


def _always(c: Expr) -> bool:
    """``a \\ne a + 1``: true for every value of the letters."""
    if not isinstance(c, Ne):
        return False
    return rational_value(combined(add(c.lhs, Neg(c.rhs)))) not in (None, 0)


def _fractions(t: Expr, after: Expr, conditions: tuple[Expr, ...] = ()) -> Rewriting:
    if isinstance(after, Add):
        after = add(*positive_first(after.terms))
    return Rewriting(
        after,
        "sum.partial_fractions",
        "sum-partial-fractions",
        {"identity": Eq(t, after)},
        conditions=conditions,
    )


def _logarithms(op: Sum) -> Iterator[Rewriting]:
    r"""``\ln \frac{k+1}{k} = \ln(k+1) - \ln k``, where every argument is
    positive from the lower bound on."""
    k, lower = op.var, whole_number(op.lower)
    if lower is None:
        return
    out: list[Expr] = []
    changed = False
    for term in read_sum(op.expr, Options()):
        moving = [f for f in term.factors if not f[0].free_of(k)]
        if len(moving) != 1 or moving[0][1] != 1:
            return
        log = moving[0][0]
        if not isinstance(log, Apply) or log.fn not in ("ln", "log"):
            return
        parts = split_logarithm(log, k, lower)
        if parts is None:
            return
        rest = write_sum([Term(term.coef, tuple(f for f in term.factors if f != moving[0]))])
        out += [tidy(mul(rest, p)) for p in parts]
        changed = changed or len(parts) > 1
    if changed:
        after = add(*out)
        yield Rewriting(after, "sum.log_rules", "sum-log-rules", {"identity": Eq(op.expr, after)})


def split_logarithm(log: Apply, k: Sym, lower: int) -> list[Expr] | None:
    u = tidy(_one_fraction(log.args[-1]))
    top, bottom = (u.num, u.den) if isinstance(u, Frac) else (u, Int(1))
    out: list[Expr] = []
    for part, sign in ((top, 1), (bottom, -1)):
        p = as_poly(part, k)
        if not p:
            return None
        if poly.degree(p) == 0:
            c, factors = p[0], None
        else:
            found = factor(p)
            if found is None:
                return None
            c, factors = found
        if c <= 0:
            return None
        if c != 1:
            out.append(_log_term(log, num(c), Fraction(sign)))
        for f in factors or ():
            if poly.value(f.p, Fraction(lower)) <= 0 or poly.count_real_roots(
                f.p, Fraction(lower), None
            ):
                return None
            out.append(_log_term(log, poly_expr(f.p, k), Fraction(sign * f.multiplicity)))
    return out


def _one_fraction(e: Expr) -> Expr:
    """``1 - \\frac{1}{k^2}`` as ``\\frac{k^2 - 1}{k^2}``."""
    return closed_form(e) if isinstance(e, Add) else e


def _log_term(log: Apply, u: Expr, c: Fraction) -> Expr:
    body = Apply(log.fn, (*log.args[:-1], u))
    return body if c == 1 else tidy(mul(num(c), body))


def _conjugate(t: Expr, k: Sym) -> Iterator[Rewriting]:
    r"""``\frac{1}{\sqrt{k+1} + \sqrt{k}} = \sqrt{k+1} - \sqrt{k}``."""
    whole = t if isinstance(t, Frac) else tidy(t)
    if not isinstance(whole, Frac) or not isinstance(whole.den, Add):
        return
    if len(whole.den.terms) != 2 or not any(isinstance(n, Root) for _, n in whole.den.walk()):
        return
    a, b = whole.den.terms
    b = b.arg if isinstance(b, Neg) else Neg(b)  # the conjugate a + b
    d = expand(add(_squared(a), Neg(_squared(b))))
    p = as_poly(d, k)
    if not p:
        return
    parts: list[Expr] = []
    for root in (a, b):
        part = simplified(Frac(mul(whole.num, root), closed_form(d)))
        parts.append(part)
    if any(isinstance(x, Neg) for x in parts[:1]):
        parts.reverse()
    after = tidy(add(*parts))
    conjugate = add(a, b)
    yield Rewriting(
        after,
        "sum.conjugate",
        "sum-conjugate",
        {"conjugate": conjugate, "identity": Eq(t, after)},
    )


def _squared(e: Expr) -> Expr:
    return tidy(mul(e, e))


def _pascal(op: Sum) -> Iterator[Rewriting]:
    r"""``\binom{k}{m} = \binom{k+1}{m+1} - \binom{k}{m+1}`` for a fixed ``m``
    (Pascal's rule), in ``\sum_{k=m}^{n} \binom{k}{m}``."""
    t, k = op.expr, op.var
    if not isinstance(t, Apply) or t.fn != "binomial":
        return
    top, low = t.args
    gap = combined(add(top, Neg(low)))
    if not low.free_of(k) and gap.free_of(k):  # \binom{m+k}{k} = \binom{m+k}{m}
        low = gap
    if not low.free_of(k) or difference(moved(top, k, 1), top) != 1:
        return
    above = shifted(low, 1)
    after = add(Apply("binomial", (shifted(top, 1), above)), Neg(Apply("binomial", (top, above))))
    yield Rewriting(after, "sum.pascal", "sum-pascal", {"identity": Eq(t, after)})


__all__ = [
    "Rewriting",
    "collapse",
    "families",
    "is_difference",
    "moved",
    "normal",
    "rewritings",
    "split_logarithm",
    "telescopes",
]
