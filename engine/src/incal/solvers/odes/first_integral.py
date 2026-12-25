r"""Equations whose left side is a derivative (P5.11): ``(1 + x^2)y'' + 4xy' + 2y = 0`` says
``\left((1 + x^2)y' + 2xy\right)' = 0``, so ``(1 + x^2)y' + 2xy`` is a constant. That is an
equation of a lower order."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace

from incal.core.steps import Step
from incal.ir.nodes import Derivative, Eq, Expr, Meta, Sym
from incal.ir.normal import rational_value
from incal.solvers.integral.common import derivative
from incal.solvers.odes.common import (
    ZERO,
    Method,
    Question,
    Solution,
    linear_in,
    minus,
    neat,
    product,
    same,
    size,
    total,
)
from incal.solvers.odes.higher_form import Linear, left_side, linear_form
from incal.solvers.odes.lowering import collected


def first_integral(solve: Method) -> Method:
    """Integrate the whole equation once, when that is possible as it stands."""

    def method(q: Question) -> Iterator[Solution]:
        eq = q.equation
        if q.order < 2 or total(eq.lhs, minus(eq.rhs)).free_of(q.y):
            return
        form = linear_form(q)
        found = _curved(q) if form is None else _linear(form)
        if found is None:
            return
        left, g, right, inner = found
        if form is None and _is_steady(q, left, right):
            return  # y' - y^2 = C_1: through y' = v(y), which looks at the sign of C_1
        c = q.names.constant()
        after = q.eq(left, total(right, c))
        whole = Eq(Derivative(q.said(left), q.x, 1, Meta()), q.said(g))
        said = {"c": c, "whole": whole}
        step = q.fact("first-integral", q.ode.equations[0], after, said, inner)
        step = replace(step, bindings=(("whole", whole),))
        first = Solution((after,), (), (c,))
        yield from collected(q, solve, first, [after], (step,))

    return method


def _is_steady(q: Question, left: Expr, right: Expr) -> bool:
    """``y' = f(y) + C``"""
    parts = linear_in(left, q.slope) if q.order == 2 and right.free_of(q.x) else None
    return parts is not None and rational_value(parts[0]) is not None and left.free_of(q.x)


type _Found = tuple[Expr, Expr, Expr, tuple[Step, ...]] | None
"""``F``, ``g`` and ``\\int g\\,dx`` with its steps, for the equation ``F' = g``."""


def _rate(e: Expr, s: Sym) -> Expr | None:
    found = derivative(e, s)
    return None if found is None else neat(found.result)


def _linear(form: Linear) -> _Found:
    """``a_n y^{(n)} + … + a_0 y = g`` is ``\\left(b_{n-1}y^{(n-1)} + … + b_0 y\\right)' = g``
    with ``b_{n-1} = a_n`` and ``b_{k-1} = a_k - b_k'``, when ``a_0 = b_0'``."""
    q = form.q
    b = [form.a[-1]]
    for a in reversed(form.a[:-1]):
        rate = _rate(b[-1], q.x)
        if rate is None:
            return None
        rest = neat(total(a, minus(rate)))
        b.append(ZERO if same(rest, ZERO) else rest)
    if b.pop() != ZERO:
        return None
    found = q.antiderivative(form.g, q.x)
    if found is None:
        return None
    return q.read(left_side(q, tuple(reversed(b)))), form.g, found[0], found[1]


def _curved(q: Question) -> _Found:
    """``yy'' + (y')^2 = x`` is ``(yy')' = x``: with ``Ay'' + B = 0`` the left side is the
    derivative of ``\\int A\\,dy' + \\psi(x, y)``."""
    if q.order != 2:
        return None
    eq, x, y, p = q.equation, q.x, q.y, q.slope
    split = linear_in(total(eq.lhs, minus(eq.rhs)), q.letter(2))
    if split is None:
        return None
    a, b = split
    if not a.free_of(p) or not a.free_of(q.letter(2)):
        return None
    ax, ay = _rate(a, x), _rate(a, y)
    if ax is None or ay is None:
        return None
    rest = neat(total(b, minus(product(ax, p)), minus(product(ay, p, p))))
    parts = linear_in(rest, p)
    if parts is None or not (parts[0].free_of(p) and parts[1].free_of(p)):
        return None
    n, m = parts
    ny, mx = _rate(n, x), _rate(m, y)
    if ny is None or mx is None or not same(ny, mx):
        return None
    of_y = q.antiderivative(n, y) if n != ZERO else (ZERO, ())
    if of_y is None:
        return None
    known = _rate(of_y[0], x)
    if known is None:
        return None
    left = neat(total(m, minus(known)))
    if not left.free_of(y):
        return None
    g = ZERO if left == ZERO else neat(minus(left))
    of_x = q.antiderivative(g, x)
    if of_x is None:
        return None
    front = product(a, p)
    front = front if size(front) <= size(neat(front)) else neat(front)
    return total(front, of_y[0]), g, of_x[0], (*of_y[1], *of_x[1])


__all__ = ["first_integral"]
