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
  common factor is cancelled;
* **standard limits** (P3.4, :mod:`.standard`): a factor ``N(u)`` of a
  standard limit with ``u → 0`` is multiplied and divided by ``u^m``, so
  that its quotient appears (``\frac{\sin 3x}{x} =
  \frac{\sin 3x}{3x} \cdot \frac{3x}{x}``), and the rest, a rational
  function, is simplified (``\frac{3x}{x} = 3``); in a sum, term by term;
* **splitting a fraction** whose numerator is a sum of such factors, or of
  pieces with a finite limit over the denominator
  (``\frac{\sin x - \sin 2x}{x} = \frac{\sin x}{x} - \frac{\sin 2x}{x}``);
* **L'Hôpital's rule** (P3.5) for ``\frac{0}{0}`` and ``\frac{∞}{∞}``:
  ``\lim \frac{f}{g} = \lim \frac{f'}{g'}`` when ``g' ≠ 0`` near the point
  and the new limit exists (the solver finds it, or the rewrite is
  dropped); the derivatives are sub-steps from the derivative solver. It
  costs more than the methods above, so they are preferred when they work.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, replace
from fractions import Fraction

import mpmath

from incal.algebra import poly
from incal.algebra.terms import normalize
from incal.core.rules import Context
from incal.core.steps import Derivation, Param, Step
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Derivative,
    Expr,
    Frac,
    Int,
    Limit,
    Mul,
    Ne,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.subst import substitute
from incal.solvers.derivative import solve_derivative
from incal.solvers.integral.common import (
    FULL,
    as_poly,
    bracketed,
    depends,
    poly_expr,
    rational,
    rewrite_step,
    subproblem,
)
from incal.solvers.limit import parametric
from incal.solvers.limit.analysis import Approach, analyze, condition_param
from incal.solvers.limit.parametric import as_ppoly, divide_linear, ppoly_expr
from incal.solvers.limit.standard import Standard, standard
from incal.verify.evaluate import mp_value
from incal.verify.limits import infinity_sign

REWRITE_COST = 0.3
"""The cost of one rewrite of a limit's body: cheaper than a gap, dearer
than reading a fact off directly (so direct facts win when they apply)."""

LHOPITAL_COST = 1.5
"""L'Hôpital's rule costs more than the algebraic methods and the
standard limits (docs/06 §3: they are preferred when they work)."""

DIGITS = 40
TINY = mpmath.mpf(10) ** (10 - DIGITS)

Method = Callable[[Limit], Derivation | None]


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


def _split_at_parametric(p: _Product, t: Sym, a: Expr) -> tuple[_Product, int]:
    """:func:`_split_at` for coefficients and a point that may hold
    parameters (:mod:`.parametric`)."""
    linear = _minus(t, a)
    coef, out, total = p.coef, [], 0
    for base, e in p.factors:
        q = as_ppoly(base, t) if depends(base, t) else None
        if q is None or parametric.degree(q) < 1:
            out.append((base, e))
            continue
        m = 0
        while parametric.degree(q) >= 1:
            quotient, rest = divide_linear(q, a)
            if not parametric.is_zero(rest):
                break
            q, m = quotient, m + 1
        if m == 0:
            out.append((base, e))
            continue
        total += m * e
        out.append((linear, m * e))
        if parametric.degree(q) == 0:
            c = rational(q[0])
            if c is not None:
                coef *= c**e
            else:
                out.append((q[0], e))
        else:
            out.append((ppoly_expr(q, t), e))
    return _Product(coef, _merge(out)), total


def _minus(t: Sym, a: Expr) -> Expr:
    """``t - a`` as written: ``x - a``, ``x + a`` for ``a = -b``, ``h`` at 0."""
    c = rational(a)
    if c is not None:
        return poly_expr((-c, Fraction(1)), t)
    return Add((t, a.arg)) if isinstance(a, Neg) else Add((t, Neg(a)))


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
    point ``p``: factor it out, then cancel it. The point and the
    coefficients may hold parameters (``\\frac{x^2 - a^2}{x - a}`` at
    ``a``, ``\\frac{(x + h)^2 - x^2}{h}`` at 0)."""
    f, t, p = goal.expr, goal.var, goal.point
    if infinity_sign(p) or depends(p, t) or not isinstance(f, Frac):
        return None
    a = rational(p)
    k = 0
    if a is not None:
        top, m = _split_at(_product(f.num), t, a)
        bottom, n = _split_at(_product(f.den), t, a)
        k = min(m, n)
        linear = poly_expr((-a, Fraction(1)), t)
    if k == 0:
        top, m = _split_at_parametric(_product(f.num), t, p)
        bottom, n = _split_at_parametric(_product(f.den), t, p)
        k = min(m, n)
        linear = _minus(t, p)
    if k == 0:
        return None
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
            if not depends(base, t):
                continue  # a parameter: degree 0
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
        return _monomial_over_power(term, k, t) if q is None else _over_power(q, k, t)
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


def _monomial_over_power(term: Expr, k: int, t: Sym) -> list[Expr] | None:
    """``c t^j / t^k`` for a term ``c t^j`` whose coefficient ``c`` holds
    parameters (``a x → a`` for ``k = 1``)."""
    pr = _product(term)
    j = 0
    rest: list[tuple[Expr, int]] = []
    for base, e in pr.factors:
        if base == t:
            j += e
        elif depends(base, t):
            return None
        else:
            rest.append((base, e))
    if not rest:
        return None  # a number times a power: the rational reading
    m = j - k
    c = _Product(abs(pr.coef), tuple(rest)).expr()
    if m == 0:
        piece: Expr = c
    elif m > 0:
        piece = Mul((c, t if m == 1 else Pow(t, Int(m))))
    else:
        piece = Frac(c, t if m == -1 else Pow(t, Int(-m)))
    return [Neg(piece) if pr.coef < 0 else piece]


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


# -- standard limits -------------------------------------------------------------------------------
@dataclass(frozen=True)
class _Standardized:
    """A term written with the quotients of standard limits."""

    body: Expr
    """The quotients times the rest, as first written."""
    simplified: Expr
    """The same with the rest simplified."""
    rest: Expr
    rest_simplified: Expr
    found: tuple[Standard, ...]


def standard_form(goal: Limit) -> Derivation | None:
    """Each factor ``N(u)`` of a standard limit with ``u → 0`` multiplied
    and divided by ``u^m``; then the rest simplified."""
    f = goal.expr
    terms = f.terms if isinstance(f, Add) else (f,)
    done = [_standardized(term, goal) for term in terms]
    if all(d is None for d in done):
        return None
    body = [term if d is None else d.body for term, d in zip(terms, done, strict=True)]
    simple = [term if d is None else d.simplified for term, d in zip(terms, done, strict=True)]
    found = [s for d in done if d is not None for s in d.found]
    us = list(dict.fromkeys(s.u for s in found))
    powers = list(dict.fromkeys(s.power() for s in found))
    params: dict[str, Param] = {
        "t": goal.var,
        "p": goal.point,
        "u": _listed(us),
        "power": _listed(powers),
    }
    rule = "lim.standard_form" if len(found) == 1 else "lim.standard_form_many"
    written = _same_limit(goal, _summed(body))
    first = rewrite_step(
        rule,
        "lim-standard-form-one" if len(found) == 1 else "lim-standard-form",
        goal,
        written,
        params,
        cost=REWRITE_COST,
    )
    if simple == body:
        return _derivation(goal, first)
    rests = [d.rest for d in done if d is not None and d.rest != d.rest_simplified]
    simpler = [d.rest_simplified for d in done if d is not None and d.rest != d.rest_simplified]
    simplified = _same_limit(goal, _summed(simple))
    second = rewrite_step(
        "lim.simplify_rest",
        "lim-simplify-rest-infinity" if infinity_sign(goal.point) else "lim-simplify-rest",
        written,
        simplified,
        {"t": goal.var, "p": goal.point, "before": _listed(rests), "after": _listed(simpler)},
        cost=REWRITE_COST,
    )
    return _derivation(goal, first, second)


def _standardized(e: Expr, goal: Limit) -> _Standardized | None:
    """``e`` (a product or a quotient) with the quotients of its standard
    limits made to appear, and everything else put into one fraction;
    ``None`` when it has none, or is one already."""
    t = goal.var
    negative = isinstance(e, Neg)
    inner = e.arg if isinstance(e, Neg) else e
    up: list[tuple[Expr, int]] = []
    down: list[tuple[Expr, int]] = []
    ratios: list[Expr] = []
    coef = _flatten(inner, 1, up, down, known=ratios, is_known=lambda f: _known_ratio(f, goal))
    found: list[Standard] = []
    top: list[tuple[Expr, int]] = []
    bottom: list[tuple[Expr, int]] = []
    for factors, here, flip in ((up, top, False), (down, bottom, True)):
        for base, k in factors:
            s = standard(base, t)
            ratio = (
                None if s is None else (Frac(s.power(), base) if flip else Frac(base, s.power()))
            )
            if s is None or ratio is None or not _is_standard(ratio, goal, s):
                here.append((base, k))
                continue
            ratios.append(ratio if k == 1 else Pow(ratio, Int(k)))
            here.append((s.power(), k))
            found.append(s)
    if not found:
        return None
    rest = _quotient(_Product(coef, tuple(top)), _Product(Fraction(1), tuple(bottom)))
    simpler = _simplified(rest, t)

    def product(r: Expr) -> Expr:
        one = rational(r) == 1
        parts = ratios if one else [*ratios, bracketed(r) if isinstance(r, Add) else r]
        whole = parts[0] if len(parts) == 1 else Mul(tuple(parts))
        return Neg(whole) if negative else whole

    return _Standardized(product(rest), product(simpler), rest, simpler, tuple(found))


def _flatten(
    e: Expr,
    k: int,
    up: list[tuple[Expr, int]],
    down: list[tuple[Expr, int]],
    *,
    known: list[Expr],
    is_known: Callable[[Expr], bool],
) -> Fraction:
    """The factors of ``e^k`` into ``up`` (numerator) and ``down``
    (denominator), in written order, and quotients of standard limits that
    are already there into ``known``; returns the numeric coefficient."""
    c = rational(e)
    if c is not None:
        return c**k if c else Fraction(0)
    if k > 0 and is_known(e):
        known.append(e)
        return Fraction(1)
    if isinstance(e, Neg):
        return -_flatten(e.arg, k, up, down, known=known, is_known=is_known)
    if isinstance(e, Mul):
        coef = Fraction(1)
        for f in e.factors:
            coef *= _flatten(f, k, up, down, known=known, is_known=is_known)
        return coef
    if isinstance(e, Frac):
        top = _flatten(e.num, k, up, down, known=known, is_known=is_known)
        return top * _flatten(e.den, -k, up, down, known=known, is_known=is_known)
    if isinstance(e, Pow):
        n = rational(e.exp)
        if n is not None and n.denominator == 1 and n > 0 and not isinstance(e.base, Frac):
            (up if k > 0 else down).append((e.base, int(n)))
            return Fraction(1)
    (up if k > 0 else down).append((e, 1))
    return Fraction(1)


def _known_ratio(e: Expr, goal: Limit) -> bool:
    """A quotient the analysis already reads as a standard limit."""
    if not isinstance(e, Frac):
        return False
    for at in _approaches(goal):
        fact = analyze(e, at)
        if fact is None or not fact.rule.startswith("lim.standard_"):
            return False
    return True


def _simplified(rest: Expr, t: Sym) -> Expr:
    """``rest`` simplified when that helps: a rational function in lowest
    terms; otherwise a shorter form with no new functions
    (``\\frac{x}{\\sqrt{x}} = \\sqrt{x}``)."""
    simple = normalize(rest, FULL)
    if _rational_function(rest, t):
        return simple

    def functions(e: Expr) -> set[str]:
        return {n.fn for _, n in e.walk() if isinstance(n, Apply)}

    if _size(simple) < _size(rest) and functions(simple) <= functions(rest):
        return simple
    return rest


def _size(e: Expr) -> int:
    return sum(1 for _ in e.walk())


def _power_of(b: Expr, k: int) -> Expr:
    """``b^k``, a negative power as a quotient."""
    if k < 0:
        return Frac(Int(1), _power_of(b, -k))
    return b if k == 1 else Pow(b, Int(k))


def _is_standard(ratio: Expr, goal: Limit, s: Standard) -> bool:
    """The analysis reads ``ratio`` as the standard limit ``s`` (so ``u → 0``
    and ``u ≠ 0`` near the point) on every side of the approach."""
    for at in _approaches(goal):
        fact = analyze(ratio, at)
        if fact is None or fact.rule != s.rule:
            return False
    return True


def _approaches(goal: Limit) -> tuple[Approach, ...]:
    d = infinity_sign(goal.point)
    if d:
        return (Approach(goal.var, goal.point, d),)
    if goal.side is not None:
        return (Approach(goal.var, goal.point, 1 if goal.side == "+" else -1),)
    return (Approach(goal.var, goal.point, 1), Approach(goal.var, goal.point, -1))


def _rational_function(e: Expr, t: Sym) -> bool:
    """Built from ``t`` and rational numbers by arithmetic and integer
    powers."""
    for _, n in e.walk():
        if isinstance(n, Pow):
            if rational(n.exp) is None or rational(n.exp) != int(rational(n.exp) or 0):
                return False
        elif isinstance(n, (Add, Mul, Frac, Neg, Int)) or n == t:
            continue
        elif rational(n) is None:
            return False
    return True


def _summed(terms: list[Expr]) -> Expr:
    return terms[0] if len(terms) == 1 else Add(tuple(terms))


def _listed(items: list[Expr]) -> Expr:
    from incal.ir.nodes import Meta, Tuple  # noqa: PLC0415 - only for messages

    return items[0] if len(items) == 1 else Tuple(tuple(items), Meta(hints=("bare",)))


def split_fraction(goal: Limit) -> Derivation | None:
    """``\\frac{A ± B}{C}`` as ``\\frac{A}{C} ± \\frac{B}{C}`` when every
    piece has a finite limit the analysis finds, or a factor of a standard
    limit (the next step makes its quotient appear)."""
    f = goal.expr
    if not isinstance(f, Frac) or not isinstance(f.num, Add):
        return None
    pieces: list[Expr] = []
    for term in f.num.terms:
        negative = isinstance(term, Neg)
        piece: Expr = Frac(term.arg if isinstance(term, Neg) else term, f.den)
        if not _has_standard(piece, goal):
            return None
        pieces.append(Neg(piece) if negative else piece)
    body = _same_limit(goal, Add(tuple(pieces)))
    return _derivation(goal, _step("lim.split_fraction", goal, body, {"t": goal.var}))


def _has_standard(piece: Expr, goal: Limit) -> bool:
    """A piece with a finite limit the analysis finds (``\\frac{\\sin x}{x}``,
    ``\\frac{\\cos x}{x}`` at ``∞``), or a product with a factor of a
    standard limit that can be made to appear."""
    if all((fact := analyze(piece, at)) is not None and fact.finite for at in _approaches(goal)):
        return True
    return _standardized(piece, goal) is not None


# -- L'Hôpital's rule ------------------------------------------------------------------------------
def lhopital(goal: Limit) -> Derivation | None:
    """``\\lim \\frac{f}{g} = \\lim \\frac{f'}{g'}`` for ``\\frac{0}{0}`` or
    ``\\frac{∞}{∞}`` on every side of the approach, with ``g' ≠ 0`` near
    the point. Where that needs an expression in the parameters not to be 0
    (``g' = b\\cos bx`` near 0 needs ``b ≠ 0``), the step states it."""
    f, t = goal.expr, goal.var
    if not isinstance(f, Frac):
        return None
    quotient = _indeterminate_quotient(f, goal)
    if quotient is None:
        return None
    form, conditions = quotient
    ctx = Context(variable=t)
    top = solve_derivative(Derivative(f.num, t), ctx)
    bottom = solve_derivative(Derivative(f.den, t), ctx)
    if top is None or bottom is None or rational(bottom.result) == 0:
        return None
    for at in _approaches(goal):
        nonzero = _nonzero_near_point(bottom.result, at)
        if nonzero is None:
            return None
        conditions += nonzero
    body = Frac(top.result, bottom.result)
    after = _same_limit(goal, body)
    params: dict[str, Param] = {"t": t, "p": goal.point, "form": form}
    step = rewrite_step("lim.lhopital", "lim-lhopital", goal, after, params, cost=LHOPITAL_COST)
    children = (subproblem(top.start, top), subproblem(bottom.start, bottom))
    conditions = tuple(dict.fromkeys(conditions))
    if conditions:
        params["condition"] = condition_param(conditions)
        step = rewrite_step(
            "lim.lhopital", "lim-lhopital-condition", goal, after, params, cost=LHOPITAL_COST
        )
    first = replace(step, children=children, conditions_added=conditions)
    simple = _simplified(body, t)
    if simple == body:
        return _derivation(goal, first)
    second = rewrite_step(
        "lim.simplify_quotient",
        "lim-simplify-quotient-infinity" if infinity_sign(goal.point) else "lim-simplify-quotient",
        after,
        _same_limit(goal, simple),
        {"t": t, "p": goal.point, "before": body, "after": simple},
        cost=REWRITE_COST,
    )
    return _derivation(goal, first, second)


def _indeterminate_quotient(f: Frac, goal: Limit) -> tuple[str, tuple[Expr, ...]] | None:
    """``"0/0"`` or ``"∞/∞"`` when the numerator and the denominator both
    tend to 0, or both to an infinity, on every side of the approach; with
    the conditions on the parameters those limits need."""
    forms = set()
    conditions: tuple[Expr, ...] = ()
    for at in _approaches(goal):
        top, bottom = analyze(f.num, at), analyze(f.den, at)
        if top is None or bottom is None or top.value is None or bottom.value is None:
            return None
        if rational(top.value) == 0 and rational(bottom.value) == 0:
            forms.add("0/0")
        elif top.infinite and bottom.infinite:
            forms.add("∞/∞")
        else:
            return None
        conditions += top.conditions + bottom.conditions
    return (forms.pop(), conditions) if len(forms) == 1 else None


def _nonzero_near_point(e: Expr, at: Approach) -> tuple[Expr, ...] | None:
    """The conditions on the parameters under which ``e ≠ 0`` near the
    point (``t ≠ p``), or ``None`` when that is not shown: a nonzero or
    infinite limit, or 0 approached from one side or at a known speed. A
    limit in the parameters that is not 0 for every value of them
    (``b``) is not 0 where the condition ``b ≠ 0`` holds; then ``e``, which
    tends to it, is not 0 near the point."""
    fact = analyze(e, at)
    if fact is None or fact.value is None:
        return None
    if fact.infinite:
        return fact.conditions
    v = rational(fact.value)
    if v is not None and v == 0:
        return fact.conditions if fact.side or fact.order is not None else None
    if v is not None or _nonzero_number(fact.value):
        return fact.conditions
    if fact.value.free_symbols() and not parametric.is_zero(fact.value):
        return (*fact.conditions, Ne(fact.value, Int(0)))
    return None


def _nonzero_number(e: Expr) -> bool:
    with mpmath.workdps(DIGITS):
        v = mp_value(e, {})
    return v is not None and abs(v) > TINY


METHODS: tuple[Method, ...] = (
    factor_and_cancel,
    conjugate,
    common_denominator,
    highest_power,
    standard_form,
    split_fraction,
    lhopital,
)
"""The methods, in the order they are tried (ties in cost keep the first)."""


__all__ = [
    "METHODS",
    "REWRITE_COST",
    "common_denominator",
    "conjugate",
    "factor_and_cancel",
    "highest_power",
    "lhopital",
    "split_fraction",
    "standard_form",
]
