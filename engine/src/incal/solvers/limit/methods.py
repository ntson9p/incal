r"""Algebraic methods for limits (docs/06 §3, Phase 3 work package P3.3).

Each method rewrites the body of a limit into one with the same limit,
``\lim_{t\to p} f = \lim_{t\to p} g`` where ``g = f`` near ``p`` (``t ≠ p``),
as steps a student would write. The solver (:mod:`.solver`) then finishes
the new limit, by continuity or by the facts of :mod:`.analysis`, or
rewrites it again. Every step is checked by the verifier, which compares
the two limits numerically, or the two bodies at points of the approach
(:mod:`incal.verify.limits`).

* **factor and cancel** (``\frac{0}{0}`` at a finite point): a polynomial
  factor of the numerator or the denominator that is 0 at ``t = p`` has
  the factor ``t - p``. We factor it out, then cancel the common power of
  ``t - p``, since ``t ≠ p`` while ``t → p``:
  ``\lim_{x\to 1}\frac{x^2-1}{x-1} = \lim_{x\to 1}\frac{(x-1)(x+1)}{x-1}
  = \lim_{x\to 1}(x+1)``;
* **the conjugate** of a difference with a square root, ``A - B`` that tends
  to 0 at a finite point (in the numerator or the denominator) or is
  ``∞ - ∞`` at ``±∞``: multiplied by ``\frac{A + B}{A + B}``, the product
  ``(A - B)(A + B) = A^2 - B^2`` has no square root left
  (``\frac{\sqrt{x+4}-2}{x} = \frac{x}{x(\sqrt{x+4}+2)}``);
* **the highest power** in the denominator, at ``±∞``: numerator and
  denominator divided by ``t^k``, each term on its own; under a square root
  ``t^k = \sqrt{t^{2k}}`` for ``t > 0`` (and ``-\sqrt{t^{2k}}`` for ``t < 0``,
  ``k`` odd);
* **a common denominator** for a sum of quotients of polynomials
  (``\frac{1}{x-1} - \frac{2}{x^2-1} = \frac{x-1}{x^2-1}``), before the
  common factor is cancelled.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction

import mpmath

from incal.algebra import poly
from incal.algebra.terms import normalize
from incal.core.steps import Derivation, Param, Step
from incal.ir.build import num
from incal.ir.nodes import Add, Expr, Frac, Int, Limit, Mul, Neg, Pow, Root, Sym
from incal.ir.subst import substitute
from incal.solvers.integral.common import (
    FULL,
    as_poly,
    bracketed,
    depends,
    poly_expr,
    rational,
    rewrite_step,
)
from incal.solvers.limit.analysis import Approach, analyze
from incal.verify.evaluate import mp_value
from incal.verify.limits import infinity_sign

REWRITE_COST = 0.3
"""The cost of one rewrite of a limit's body: cheaper than a gap, dearer
than reading a fact off directly (so direct facts win when they apply)."""

DIGITS = 40
TINY = mpmath.mpf(10) ** (10 - DIGITS)

Method = Callable[[Limit], Derivation | None]


def rewrites(goal: Limit) -> tuple[Derivation, ...]:
    """The derivations from ``goal`` to another limit with the same value,
    one per method that applies, in a fixed order."""
    found = (method(goal) for method in METHODS)
    return tuple(d for d in found if d is not None)


def _derivation(goal: Limit, *steps: Step) -> Derivation:
    return Derivation(goal, steps[-1].after, steps, sum(s.cost for s in steps))


def _step(rule: str, before: Limit, after: Limit, params: dict[str, Param]) -> Step:
    message = "lim-" + rule.split(".", 1)[1].replace("_", "-")
    return rewrite_step(rule, message, before, after, params, cost=REWRITE_COST)


def _same_limit(goal: Limit, body: Expr) -> Limit:
    return Limit(body, goal.var, goal.point, goal.side)


# -- products of factors ---------------------------------------------------------------------------
@dataclass(frozen=True)
class _Product:
    """``coef · Π base^exp`` in written order."""

    coef: Fraction
    factors: tuple[tuple[Expr, int], ...]

    def expr(self) -> Expr:
        parts = [b if e == 1 else Pow(b, Int(e)) for b, e in self.factors]
        if not parts:
            return num(self.coef)
        body = parts[0] if len(parts) == 1 else Mul(tuple(parts))
        if self.coef == 1:
            return body
        if self.coef == -1:
            return Neg(body)
        return Mul((num(self.coef), *parts))


def _product(e: Expr) -> _Product:
    """``e`` read as a product (a single factor when it is not one)."""
    if isinstance(e, Neg):
        inner = _product(e.arg)
        return _Product(-inner.coef, inner.factors)
    c = rational(e)
    if c is not None:
        return _Product(c, ())
    if isinstance(e, Mul):
        coef = Fraction(1)
        factors: list[tuple[Expr, int]] = []
        for f in e.factors:
            p = _product(f)
            coef *= p.coef
            factors.extend(p.factors)
        return _Product(coef, tuple(factors))
    if isinstance(e, Pow):
        k = rational(e.exp)
        if k is not None and k.denominator == 1 and k > 0:
            return _Product(Fraction(1), ((e.base, int(k)),))
    return _Product(Fraction(1), ((e, 1),))


def _split_at(p: _Product, t: Sym, a: Fraction) -> tuple[_Product, int]:
    """``p`` with ``(t - a)^m`` taken out of each polynomial factor that is
    0 at ``a`` (``x^2 - 1 → (x - 1)(x + 1)`` at 1), and the total power ``m``
    of ``t - a`` in it."""
    linear = poly_expr((-a, Fraction(1)), t)
    coef, out, total = p.coef, [], 0
    for base, e in p.factors:
        q = as_poly(base, t)
        if q is None or poly.degree(q) < 1:
            out.append((base, e))
            continue
        m, rest = _divide_out(q, a)
        if m == 0:
            out.append((base, e))
            continue
        total += m * e
        out.append((linear, m * e))
        if poly.degree(rest) == 0:
            coef *= rest[0] ** e
        else:
            out.append((poly_expr(rest, t), e))
    return _Product(coef, _merge(out)), total


def _merge(factors: list[tuple[Expr, int]]) -> tuple[tuple[Expr, int], ...]:
    """Equal bases combined (first occurrence keeps its place)."""
    order: dict[Expr, int] = {}
    for b, e in factors:
        order[b] = order.get(b, 0) + e
    return tuple((b, e) for b, e in order.items() if e)


def _without(p: _Product, base: Expr, k: int) -> _Product:
    return _Product(p.coef, _merge([*p.factors, (base, -k)]))


def _divide_out(p: poly.Poly, a: Fraction) -> tuple[int, poly.Poly]:
    """``(m, q)`` with ``p = (t - a)^m q`` and ``q(a) ≠ 0``."""
    m = 0
    linear = (-a, Fraction(1))
    while p and poly.degree(p) >= 1:
        q, rest = poly.divide(p, linear)
        if rest:
            break
        p, m = q, m + 1
    return m, p


def _quotient(top: _Product, bottom: _Product) -> Expr:
    """``top / bottom`` with the coefficients put together."""
    if not bottom.factors:
        return _Product(top.coef / bottom.coef, top.factors).expr()
    c = top.coef / bottom.coef
    return Frac(
        _Product(Fraction(c.numerator), top.factors).expr(),
        _Product(Fraction(c.denominator), bottom.factors).expr(),
    )


# -- factor and cancel -----------------------------------------------------------------------------
def factor_and_cancel(goal: Limit) -> Derivation | None:
    """``\\frac{N}{D}`` with a power of ``t - p`` in both, at a finite
    rational point ``p``: factor it out, then cancel it."""
    f, t, p = goal.expr, goal.var, goal.point
    a = rational(p)
    if a is None or infinity_sign(p) or not isinstance(f, Frac):
        return None
    top, m = _split_at(_product(f.num), t, a)
    bottom, n = _split_at(_product(f.den), t, a)
    k = min(m, n)
    if k == 0:
        return None
    linear = poly_expr((-a, Fraction(1)), t)
    factor: Expr = linear if k == 1 else Pow(linear, Int(k))
    params: dict[str, Param] = {"t": t, "p": p, "factor": factor}
    factored = _same_limit(goal, Frac(top.expr(), bottom.expr()))
    cancelled = _same_limit(goal, _quotient(_without(top, linear, k), _without(bottom, linear, k)))
    steps = []
    if factored != goal:
        steps.append(_step("lim.factor", goal, factored, params))
    steps.append(_step("lim.cancel", factored, cancelled, params))
    return _derivation(goal, *steps)


# -- the conjugate ---------------------------------------------------------------------------------
def conjugate(goal: Limit) -> Derivation | None:
    """``A - B`` with a square root, multiplied by ``\\frac{A + B}{A + B}``."""
    f, t = goal.expr, goal.var
    if infinity_sign(goal.point):
        if not _difference_with_root(f, t) or not _infinite_difference(goal, f):
            return None
        assert isinstance(f, Add)
        conj = _conjugate_of(f)
        widened = Frac(Mul((bracketed(f), conj)), conj)
        squared = Frac(_difference_of_squares(f), conj)
    else:
        if not isinstance(f, Frac):
            return None
        side = next(
            (
                s
                for s in (f.num, f.den)
                if _difference_with_root(s, t) and _vanishes(s, t, goal.point)
            ),
            None,
        )
        if side is None or not _vanishes(f.num if side is f.den else f.den, t, goal.point):
            return None
        assert isinstance(side, Add)
        conj = _conjugate_of(side)
        widened = Frac(Mul((bracketed(f.num), conj)), Mul((bracketed(f.den), conj)))
        if side is f.num:
            squared = Frac(_difference_of_squares(side), Mul((bracketed(f.den), conj)))
        else:
            squared = Frac(Mul((bracketed(f.num), conj)), _difference_of_squares(side))
    params: dict[str, Param] = {"conjugate": conj, "t": t}
    middle = _same_limit(goal, widened)
    first = _step("lim.conjugate", goal, middle, params)
    second = _step("lim.difference_of_squares", middle, _same_limit(goal, squared), params)
    return _derivation(goal, first, second)


def _difference_with_root(e: Expr, t: Sym) -> bool:
    """A sum of two terms, one of them with a square root of ``t``."""
    return (
        isinstance(e, Add)
        and len(e.terms) == 2
        and any(_has_square_root(term, t) for term in e.terms)
    )


def _has_square_root(e: Expr, t: Sym) -> bool:
    return any(
        isinstance(n, Root) and rational(n.index) == 2 and depends(n.radicand, t)
        for _, n in e.walk()
    )


def _conjugate_of(e: Add) -> Expr:
    first, second = e.terms
    return Add((first, second.arg if isinstance(second, Neg) else Neg(second)))


def _difference_of_squares(e: Add) -> Expr:
    """``A^2 - B^2`` for ``A ± B``, worked out (``(\\sqrt{u})^2 = u``)."""
    first, second = e.terms
    b = second.arg if isinstance(second, Neg) else second
    return normalize(Add((_square(first), Neg(_square(b)))), FULL)


def _square(e: Expr) -> Expr:
    """``e^2``, with ``(c\\sqrt{u})^2 = c^2 u`` (``u ≥ 0`` where the root is
    defined)."""
    if isinstance(e, Neg):
        return _square(e.arg)
    if isinstance(e, Root) and rational(e.index) == 2:
        return e.radicand
    if isinstance(e, Mul):
        return Mul(tuple(bracketed(_square(f)) for f in e.factors))
    return Pow(bracketed(e), Int(2))


def _vanishes(e: Expr, t: Sym, p: Expr) -> bool:
    """``e`` is defined and 0 at ``t = p``."""
    with mpmath.workdps(DIGITS):
        v = mp_value(substitute(e, {t: p}), {})
    return v is not None and abs(v) < TINY


def _infinite_difference(goal: Limit, f: Expr) -> bool:
    """``f = A + B`` with ``A`` and ``B`` tending to infinities of opposite
    signs (``∞ - ∞``), by the facts of :mod:`.analysis`."""
    assert isinstance(f, Add)
    at = Approach(goal.var, goal.point, infinity_sign(goal.point))
    signs = []
    for term in f.terms:
        fact = analyze(term, at)
        signs.append(0 if fact is None else fact.infinite)
    return 0 not in signs and signs[0] != signs[1]


# -- the highest power -----------------------------------------------------------------------------
def highest_power(goal: Limit) -> Derivation | None:
    """At ``±∞``: numerator and denominator divided by the highest power
    ``t^k`` of the denominator, term by term."""
    f, t = goal.expr, goal.var
    d = infinity_sign(goal.point)
    if not d or not isinstance(f, Frac):
        return None
    k = _degree(f.den, t)
    if k is None or k.denominator != 1 or k < 1 or _degree(f.num, t) is None:
        return None
    power = t if k == 1 else Pow(t, Int(int(k)))
    top, bottom = _divided(f.num, t, int(k), d), _divided(f.den, t, int(k), d)
    if top is None or bottom is None:
        return None
    params: dict[str, Param] = {"t": t, "power": power}
    shown = Frac(Frac(bracketed(f.num), power), Frac(bracketed(f.den), power))
    first = _step("lim.highest_power", goal, _same_limit(goal, shown), params)
    second = _step(
        "lim.divide_terms_root" if _has_square_root(f, t) else "lim.divide_terms",
        _same_limit(goal, shown),
        _same_limit(goal, Frac(top, bottom)),
        {**params, "sign": Int(d)},
    )
    return _derivation(goal, first, second)


def _degree(e: Expr, t: Sym) -> Fraction | None:
    """The growth power of a sum of terms ``c t^j`` and ``c\\sqrt{u}`` with
    polynomials ``u`` (``\\sqrt{x^2+1}`` has power 1)."""
    p = as_poly(e, t)
    if p is not None:
        return Fraction(poly.degree(p)) if p else None
    terms = e.terms if isinstance(e, Add) else (e,)
    degrees: list[Fraction] = []
    for term in terms:
        inner = term.arg if isinstance(term, Neg) else term
        pr = _product(inner)
        total = Fraction(0)
        for base, exp in pr.factors:
            if isinstance(base, Root) and rational(base.index) == 2:
                q = as_poly(base.radicand, t)
                if q is None or not q:
                    return None
                total += Fraction(poly.degree(q), 2) * exp
                continue
            q = as_poly(base, t)
            if q is None or not q:
                return None
            total += poly.degree(q) * exp
        degrees.append(total)
    return max(degrees) if degrees else None


def _divided(e: Expr, t: Sym, k: int, d: int) -> Expr | None:
    """``e / t^k`` term by term, in written order: ``c t^j → c t^{j-k}``,
    and ``c\\sqrt{u} → ±c\\sqrt{u / t^{2k}}`` (the sign of ``t^k`` for
    ``t → d·∞``) with ``u / t^{2k}`` written term by term too."""
    terms = e.terms if isinstance(e, Add) else (e,)
    out: list[Expr] = []
    for term in terms:
        negative = isinstance(term, Neg)
        inner = term.arg if isinstance(term, Neg) else term
        pieces = _divide_term(inner, t, k, d)
        if pieces is None:
            return None
        out.extend(_negated(x) if negative else x for x in pieces)
    if not out:
        return Int(0)
    return out[0] if len(out) == 1 else Add(tuple(out))


def _divide_term(term: Expr, t: Sym, k: int, d: int) -> list[Expr] | None:
    roots = [
        n
        for _, n in term.walk()
        if isinstance(n, Root) and rational(n.index) == 2 and depends(n.radicand, t)
    ]
    if not roots:
        q = as_poly(term, t)
        return None if q is None else _over_power(q, k, t)
    pr = _product(term)
    if len(roots) != 1 or (roots[0], 1) not in pr.factors:
        return None
    root = roots[0]
    q = as_poly(root.radicand, t)
    if q is None or poly.degree(q) > 2 * k:
        return None
    rest = _Product(pr.coef, tuple(f for f in pr.factors if f != (root, 1)))
    if any(depends(b, t) for b, _ in rest.factors):
        return None
    inside = _over_power(q, 2 * k, t)
    radicand = inside[0] if len(inside) == 1 else Add(tuple(inside))
    value: Expr = Root(radicand)
    if rest.factors or rest.coef != 1:
        value = _Product(rest.coef, (*rest.factors, (value, 1))).expr()
    sign = d if k % 2 else 1
    return [_negated(value) if sign < 0 else value]


def _over_power(q: poly.Poly, k: int, t: Sym) -> list[Expr]:
    """The terms of ``q / t^k``, highest power first: ``c t^j / t^k`` is
    ``c t^{j-k}``, ``c`` or ``\\frac{c}{t^{k-j}}``."""
    out: list[Expr] = []
    for j in range(len(q) - 1, -1, -1):
        c = q[j]
        if not c:
            continue
        m = j - k
        magnitude = abs(c)
        if m == 0:
            term: Expr = num(magnitude)
        elif m > 0:
            power: Expr = t if m == 1 else Pow(t, Int(m))
            term = power if magnitude == 1 else Mul((num(magnitude), power))
        else:
            power = t if m == -1 else Pow(t, Int(-m))
            den = magnitude.denominator
            below = power if den == 1 else Mul((Int(den), power))
            term = Frac(Int(magnitude.numerator), below)
        out.append(Neg(term) if c < 0 else term)
    return out


def _negated(e: Expr) -> Expr:
    return e.arg if isinstance(e, Neg) else Neg(e)


# -- a common denominator --------------------------------------------------------------------------
def common_denominator(goal: Limit) -> Derivation | None:
    """A sum of quotients of polynomials as one quotient (not yet in lowest
    terms: cancelling is the next step's)."""
    f, t = goal.expr, goal.var
    if not isinstance(f, Add):
        return None
    parts = [_poly_quotient(term, t) for term in f.terms]
    if any(p is None for p in parts) or not any(poly.degree(p[1]) >= 1 for p in parts if p):
        return None
    den: poly.Poly = (Fraction(1),)
    for part in parts:
        assert part is not None
        den = poly.mul(den, poly.divide(part[1], poly.gcd(den, part[1]))[0])
    top: poly.Poly = ()
    for part in parts:
        assert part is not None
        top = poly.add(top, poly.mul(part[0], poly.divide(den, part[1])[0]))
    scale = 1 / den[-1]
    top, den = poly.scale(top, scale), poly.scale(den, scale)
    body = Frac(poly_expr(top, t), poly_expr(den, t)) if top else Int(0)
    params: dict[str, Param] = {"t": t, "denominator": poly_expr(den, t)}
    return _derivation(goal, _step("lim.common_denominator", goal, _same_limit(goal, body), params))


def _poly_quotient(term: Expr, t: Sym) -> tuple[poly.Poly, poly.Poly] | None:
    """``(N, D)`` for a term ``±N/D`` with polynomials ``N``, ``D``."""
    if isinstance(term, Neg):
        inner = _poly_quotient(term.arg, t)
        return None if inner is None else (poly.scale(inner[0], Fraction(-1)), inner[1])
    if isinstance(term, Frac):
        n, d = as_poly(term.num, t), as_poly(term.den, t)
        if n is None or d is None or not d:
            return None
        return n, d
    n = as_poly(term, t)
    return None if n is None else (n, (Fraction(1),))


METHODS: tuple[Method, ...] = (factor_and_cancel, conjugate, common_denominator, highest_power)
"""The methods, in the order they are tried (ties in cost keep the first)."""


__all__ = [
    "METHODS",
    "REWRITE_COST",
    "common_denominator",
    "conjugate",
    "factor_and_cancel",
    "highest_power",
    "rewrites",
]
