r"""Linear equations of the first order, ``y' + P(x)y = Q(x)`` (ADR-0020 §6): the
integrating factor ``\mu = e^{\int P\,dx}`` makes the left side a derivative,
``(\mu y)' = \mu Q``. When it is one already, as in ``xy' + y = \sin x``, no factor is
needed."""

from __future__ import annotations

from collections.abc import Iterator

from incal.algebra.terms import expand
from incal.core.steps import Step
from incal.ir.nodes import (
    Apply,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Frac,
    Integral,
    Meta,
    Neg,
    Pow,
    Sym,
)
from incal.solvers.integral.common import constant_coefficients, derivative
from incal.solvers.odes.common import (
    ONE,
    Question,
    Solution,
    linear_in,
    minus,
    neat,
    product,
    quotient,
    same,
    shortest,
    size,
    terms_of,
    total,
    without_inner,
)
from incal.solvers.odes.reading import slope_of
from incal.solvers.odes.relation import Right, exponential, spread


def linear(q: Question) -> Iterator[Solution]:
    """``y' + P(x)y = Q(x)``"""
    s = slope_of(q)
    if s is None or not s.n.free_of(q.y) or s.m.free_of(q.y):
        return
    found = linear_in(s.m, q.y)
    if found is None or not (found[0].free_of(q.y) and found[1].free_of(q.y)):
        return
    a, b = found  # n y' + a y + b = 0
    slope = derivative(s.n, q.x)
    if s.n != ONE and slope is not None and same(slope.result, a):
        yield from _as_derivative(q, s.n, neat(minus(b)), ())
        return
    p, r = neat(quotient(a, s.n)), neat(quotient(minus(b), s.n))
    standard = q.eq(total(q.slope, product(p, q.y)), r)
    steps: list[Step] = []
    if standard != q.ode.equations[0]:
        steps.append(q.fact("standard", q.ode.equations[0], standard, {"slope": q.said(q.slope)}))
    integral = q.antiderivative(p, q.x)
    if integral is None:
        return
    exponent, inner = integral
    mu = q.names.new("mu nu")
    factor = exponential(exponent)
    params = {"mu": mu, "p": p, "integral": Integral(p, q.x), "exponent": exponent}
    said = Eq(mu, factor)
    rule = "factor-of-integration"
    size_of = Apply("abs", (q.x,))
    key = f"{rule}-positive" if q.positive and _has(inner, size_of) else rule
    steps.append(q.fact(rule, standard, said, params, inner, key=key))
    yield from _as_derivative(q, factor, neat(product(factor, r)), tuple(steps), {"mu": mu})


def _ways(c: Sym, front: Expr, a: Expr, x: Sym) -> Iterator[Expr]:
    """Other forms of ``a + C f``: multiplied out, which joins the numbers in ``\\frac{x^2 +
    5}{2} + \\frac{1}{4}``; and over one denominator, when every term has the same one."""
    terms = terms_of(expand(a))
    if all(constant_coefficients(t, x) is not None for t in terms):
        terms = tuple(sorted(terms, key=lambda t: t.free_of(x)))  # x^2 - 2x + 3
    ordered = total(*terms)
    yield Right(c, ordered, front).expr
    below = {_denominator(t) for t in (*terms_of(a), front)}
    if len(below) == 1 and not next(iter(below)).free_of(x):
        yield neat(total(a, product(c, front)))


def _has_opposite_powers(e: Expr) -> bool:
    """``e^{-3x}(\\frac{5}{3}e^{3x} + C)``: a product that is shorter multiplied out."""
    exponents = [n.exp for _, n in e.walk() if isinstance(n, Pow) and n.base == Const(ConstKind.E)]
    return any(same(a, minus(b)) for a in exponents for b in exponents)


def _denominator(t: Expr) -> Expr:
    inner = t.arg if isinstance(t, Neg) else t
    return inner.den if isinstance(inner, Frac) else ONE


def _has(steps: tuple[Step, ...], e: Expr) -> bool:
    return any(n == e for s in steps for _, n in s.after.walk())


def _as_derivative(
    q: Question,
    factor: Expr,
    right: Expr,
    steps: tuple[Step, ...],
    names: dict[str, Expr] | None = None,
) -> Iterator[Solution]:
    """``(\\mu y)' = r`` integrated and solved for ``y``."""
    left = neat(product(factor, q.y))
    left = product(factor, q.y) if size(left) >= size(product(factor, q.y)) else left
    shown = Eq(Derivative(q.said(left), q.x, 1, Meta()), right)
    standard = steps[0].before if len(steps) == 1 else steps[0].after if steps else None
    before = q.ode.equations[0] if standard is None else standard
    params: dict[str, Expr | str | int] = {"left": q.said(left), "factor": factor, **(names or {})}
    key = "multiply" if names else "product-rule"
    first = q.fact(key, before, shown, params)
    found = q.antiderivative(right, q.x)
    if found is None:
        return
    value, inner = found
    c = q.names.constant()
    side = Right(c, value).expr
    whole = q.eq(left, side)
    second = q.fact("integrate-product", shown, whole, {"c": c}, inner)
    own = spread(quotient(ONE, factor), value, q.x)
    parts = Right(c, without_inner(own), neat(quotient(ONE, factor))).expr
    together = neat(quotient(side, factor))
    ways = [*_ways(c, neat(quotient(ONE, factor)), without_inner(own), q.x), parts]
    if not _has_opposite_powers(together):
        ways.append(together)
    formula = q.eq(q.y, shortest(*ways))
    last = q.fact("divide", whole, formula, {"factor": factor})
    yield Solution((formula,), (*steps, first, second, last), (c,))


__all__ = ["linear"]
