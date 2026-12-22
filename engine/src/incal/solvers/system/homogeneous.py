r"""Two equations in two unknowns, one of them homogeneous of degree 2
(ADR-0017 §6): ``x^2 - 3xy + 2y^2 = 0`` has every term of degree 2, so it
factors like a quadratic, ``(x - y)(x - 2y) = 0``, and gives ``x = y`` or
``x = 2y``; each case is then finished by substitution
(:func:`.substitution.finish_isolated`).

1. every term on the left and 0 on the right, the terms in order and the
   first one positive (``sys.move_all``), when it is not written so
   already;
2. the left side factored (``sys.factor``): ``a u^2 + b uw + c w^2`` with
   rational ``a``, ``b``, ``c`` and a discriminant ``b^2 - 4ac`` that is
   the square of a rational number, so its factors ``\alpha u + \beta w``
   have rational coefficients (written with whole ones);
3. each factor set to 0 and solved for the unknown that every factor has
   (``sys.zero_product``).

A discriminant that is not a square (factors with roots), or negative
(only ``u = w = 0``), is left to other methods.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction

from incal.algebra.terms import expand, read_sum
from incal.core.rules import Context
from incal.core.steps import Derivation, Param
from incal.ir.build import add, mul, num, sub
from incal.ir.nodes import Add, Eq, Expr, Int, Mul, Neg, Or, Pow, Sym
from incal.solvers.equation.common import is_polynomial
from incal.solvers.integral.common import EXPANDED, PAREN
from incal.solvers.system.common import SystemSteps, from_cases, items_of, linear_expr, used
from incal.solvers.system.substitution import finish_isolated

Form = tuple[Fraction, Fraction, Fraction]
"""``(a, b, c)`` of ``a u^2 + b uw + c w^2``."""

Factor = tuple[int, int]
"""``(\\alpha, \\beta)`` of ``\\alpha u + \\beta w``, whole and coprime."""


def by_factoring(goal: Expr, unknowns: tuple[Sym, ...], ctx: Context) -> Derivation | None:
    """Steps for two equations in two unknowns where one is homogeneous of
    degree 2 and factors over the rationals, or ``None``."""
    items = items_of(goal)
    if len(items) != 2 or len(unknowns) != 2:
        return None
    for i, item in enumerate(items):
        form = _form(item, unknowns)
        if form is None:
            continue
        if (form[0] or form[1]) < 0:  # 3xy = x^2 + 2y^2: x^2 - 3xy + 2y^2 = 0
            form = (-form[0], -form[1], -form[2])
        found = _factors(form)
        if found is None:
            continue
        k, factors = found
        v = _solved_unknown(factors, unknowns)
        if v is None:
            continue
        s = SystemSteps(goal)
        _factor(s, i, form, k=k, factors=factors, unknowns=unknowns)
        _zero_product(s, i, factors, v, unknowns)
        if finish_isolated(s, i, v, unknowns, ctx):
            return s.derivation()
    return None


def _form(item: Expr, unknowns: tuple[Sym, ...]) -> Form | None:
    """``lhs − rhs`` as ``a u^2 + b uw + c w^2`` with rational numbers, or
    ``None`` when a term has another degree (or a side is not written as a
    polynomial)."""
    if not isinstance(item, Eq) or len(used(item, unknowns)) != 2:
        return None
    u, w = unknowns
    for side in (item.lhs, item.rhs):
        if not all(is_polynomial(side, v) for v in unknowns):
            return None
    coefs = {(2, 0): Fraction(0), (1, 1): Fraction(0), (0, 2): Fraction(0)}
    for t in read_sum(expand(sub(item.lhs, item.rhs)), EXPANDED):
        powers = {u: 0, w: 0}
        for base, exp in t.factors:
            if base not in powers or not isinstance(exp, Fraction) or exp.denominator != 1:
                return None
            powers[base] += int(exp)
        key = (powers[u], powers[w])
        if key not in coefs:
            return None
        coefs[key] += t.coef
    a, b, c = coefs[(2, 0)], coefs[(1, 1)], coefs[(0, 2)]
    return (a, b, c) if a or b or c else None


def _square_root(q: Fraction) -> Fraction | None:
    if q < 0:
        return None
    n, d = math.isqrt(q.numerator), math.isqrt(q.denominator)
    return Fraction(n, d) if n * n == q.numerator and d * d == q.denominator else None


def _primitive(alpha: Fraction, beta: Fraction) -> tuple[Factor, Fraction]:
    """``\\alpha u + \\beta w`` as ``m (p u + q w)`` with whole coprime ``p``,
    ``q`` and the first one that is not 0 positive: ``((p, q), m)``."""
    scale = math.lcm(alpha.denominator, beta.denominator)
    p, q = int(alpha * scale), int(beta * scale)
    g = math.gcd(p, q)
    if (p if p else q) < 0:
        g = -g
    return (p // g, q // g), Fraction(g, scale)


def _factors(form: Form) -> tuple[Fraction, list[Factor]] | None:
    """``a u^2 + b uw + c w^2`` as ``k`` times linear factors with whole
    coefficients (a repeated one twice), or ``None``."""
    a, b, c = form
    if a:
        root = _square_root(b * b - 4 * a * c)
        if root is None:
            return None
        r1, r2 = sorted(((-b - root) / (2 * a), (-b + root) / (2 * a)))  # u = r w
        (f1, m1), (f2, m2) = _primitive(Fraction(1), -r1), _primitive(Fraction(1), -r2)
        return a * m1 * m2, [f1, f2]
    if not b:
        return None  # c w^2: an equation in one unknown
    (f2, m2) = _primitive(b, c)
    return m2, [(0, 1), f2]  # w (b u + c w)


def _solved_unknown(factors: Sequence[Factor], unknowns: tuple[Sym, ...]) -> Sym | None:
    """The unknown that every factor has, the first one first."""
    u, w = unknowns
    if all(p for p, _ in factors):
        return u
    if all(q for _, q in factors):
        return w
    return None


def _factor_expr(f: Factor, unknowns: tuple[Sym, ...]) -> Expr:
    (p, q), (u, w) = f, unknowns
    e = linear_expr([(Fraction(p), u), (Fraction(q), w)], Fraction(0))
    return Add(e.terms, PAREN) if isinstance(e, Add) else e


def _form_expr(form: Form, unknowns: tuple[Sym, ...]) -> Expr:
    """``a u^2 + b uw + c w^2`` in that order."""
    (a, b, c), (u, w) = form, unknowns
    terms: list[Expr] = []
    for coef, monomial in ((a, (Pow(u, Int(2)),)), (b, (u, w)), (c, (Pow(w, Int(2)),))):
        if not coef:
            continue
        factors = monomial if abs(coef) == 1 else (num(abs(coef)), *monomial)
        body = factors[0] if len(factors) == 1 else Mul(factors)
        terms.append(body if coef > 0 else Neg(body))
    return add(*terms)


def _factor(
    s: SystemSteps,
    i: int,
    form: Form,
    *,
    k: Fraction,
    factors: list[Factor],
    unknowns: tuple[Sym, ...],
) -> None:
    items = items_of(s.current)
    item = items[i]
    poly = _form_expr(form, unknowns)
    written = Eq(poly, Int(0))
    if written != item:
        items[i] = written
        s.go(from_cases([items]), "sys.move_all", "sys-move-all", {"equation": item})
    parts: list[Expr] = []
    if factors[0] == factors[1]:
        parts.append(Pow(_factor_expr(factors[0], unknowns), Int(2)))
    else:
        parts.extend(_factor_expr(f, unknowns) for f in factors)
    if k != 1:
        parts.insert(0, num(k))
    product = mul(*parts) if len(parts) > 1 else parts[0]
    items = items_of(s.current)
    items[i] = Eq(product, Int(0))
    u, w = unknowns
    params: dict[str, Param] = {"poly": poly, "u": u, "w": w}
    s.go(from_cases([items]), "sys.factor", "sys-factor", params)


def _zero_product(
    s: SystemSteps, i: int, factors: list[Factor], v: Sym, unknowns: tuple[Sym, ...]
) -> None:
    u, w = unknowns
    other = w if v == u else u
    solved: list[Eq] = []
    for p, q in factors:
        a, b = (p, q) if v == u else (q, p)  # a v + b other = 0
        value = linear_expr([(Fraction(-b, a), other)], Fraction(0))
        eq = Eq(v, value)
        if eq not in solved:
            solved.append(eq)
    items = items_of(s.current)
    items[i] = solved[0] if len(solved) == 1 else Or(tuple(solved))
    s.go(from_cases([items]), "sys.zero_product", "sys-zero-product", {"u": v, "w": other})
