r"""Answers with a parameter (ADR-0020 §6): equations ``y = g(x, y')`` and ``x = g(y, y')``.

For ``p = y'`` the equation ``y = g(x, p)`` is differentiated: ``p = g_x + g_p\frac{dp}{dx}``.
Turned over, ``\frac{dx}{dp} = \frac{g_p}{p - g_x}`` is an equation for ``x`` as a function of
the slope, linear when ``g`` is (Lagrange's equation ``y = x\varphi(y') + \psi(y')``) and an
integral for ``y = g(y')``. Its solution ``x = X(p)`` and ``y = g(X(p), p)`` are the points of a
solution. A slope with ``p = g_x`` for all ``x`` gives a line."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace
from itertools import islice

from incal.algebra.terms import expand
from incal.core.steps import Step
from incal.ir.nodes import And, Apply, Derivative, Eq, Expr, Int, Meta, Or, Root, Sym
from incal.ir.subst import substitute
from incal.solvers.equation.solver import solve_equation
from incal.solvers.integral.common import constant_coefficients, derivative
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    Method,
    Question,
    Solution,
    either,
    evaluated,
    linear_in,
    minus,
    neat,
    one_fraction,
    product,
    quotient,
    same,
    shortest,
    total,
)
from incal.solvers.odes.reading import is_solution

WAYS = 2
"""Answers for ``x(p)`` that are tried."""


@dataclass(frozen=True)
class _Form:
    """``w = g(v, p)``: ``y = g(x, p)`` or ``x = g(y, p)``."""

    g: Expr
    w: Sym
    v: Sym
    p: Sym
    by_v: Expr
    """``g_v``"""
    by_p: Expr
    """``g_p``"""

    def rest(self, x: Sym) -> Expr:
        """``p - g_x``, or ``1 - pg_y``: 0 on a solution that is no curve with this parameter."""
        if self.v == x:
            return neat(total(self.p, minus(self.by_v)))
        return neat(total(ONE, minus(product(self.p, self.by_v))))

    def rate(self, x: Sym) -> Expr:
        """``\\frac{dv}{dp}``"""
        above = self.by_p if self.v == x else product(self.p, self.by_p)
        return neat(quotient(above, self.rest(x)))


def by_parameter(solve: Method) -> Method:
    """``y = g(x, y')`` and ``x = g(y, y')`` with the slope as a parameter."""

    def method(q: Question) -> Iterator[Solution]:
        for form in _forms(q):
            if not same(form.rest(q.x), ZERO):  # else it is Clairaut's equation
                yield from _solutions(q, form, solve)

    return method


def _forms(q: Question) -> Iterator[_Form]:
    p = q.names.new("p q r s")
    gap = substitute(total(q.equation.lhs, minus(q.equation.rhs)), {q.slope: p})
    for w, v in ((q.y, q.x), (q.x, q.y)):
        line = linear_in(gap, w)
        if line is None or line[0] == ZERO or not all(line[0].free_of(s) for s in (q.x, q.y)):
            continue
        whole = neat(quotient(minus(line[1]), line[0]))
        g = shortest(whole, neat(expand(whole)))
        by_v, by_p = derivative(g, v), derivative(g, p)
        if by_v is not None and by_p is not None and not same(by_p.result, ZERO):
            yield _Form(g, w, v, p, neat(by_v.result), neat(by_p.result))


def _solutions(q: Question, form: _Form, solve: Method) -> Iterator[Solution]:
    p, forward = form.p, form.v == q.x
    before = q.ode.equations[0]
    slope = q.said(q.slope)
    solved = q.eq(form.w, form.g)
    said: dict[str, Expr | str | int] = {"p": p, "slope": slope, "w": q.said(form.w)}
    said["v"] = q.said(form.v)
    first = q.fact("parameter", before, solved, said)
    name = Apply(p.name, (form.v,), Meta(hints=("dependent",)))
    left = p if forward else quotient(ONE, p)
    change = product(form.by_p, Derivative(name, form.v))
    rated = Eq(left, total(form.by_v, change))
    second = q.fact(
        "parameter-rate", solved, rated, said, key="parameter-rate" if forward else "parameter-by-y"
    )
    function = Apply(form.v.name, (p,), name.meta)
    turned = Eq(Derivative(function, p), substitute(form.rate(q.x), {form.v: function}))
    third = q.fact("parameter-turned", rated, turned, said)
    named = (("p", Eq(p, slope)),)
    steps = tuple(replace(s, bindings=named) for s in (first, second, third))
    lines = _lines(q, form)
    if lines is None:
        return
    inner = q.about(q.ode.about(form.v.name, turned), q.names)
    for found in islice(solve(inner), WAYS):
        yield from _back(q, form, found, steps, lines)


def _lines(q: Question, form: _Form) -> tuple[Eq, ...] | None:
    """The solutions with a constant slope: ``p`` with ``p - g_x = 0`` for every ``x``; None
    when they were not found."""
    rest = form.rest(q.x)
    if isinstance(rest, Expr) and rest.free_of(form.p):
        return ()
    parts = constant_coefficients(rest, form.p)
    if parts is not None and len(parts) == 1:
        return ()
    if not rest.free_of(form.v):
        return ()  # the check says when one is missing
    found = solve_equation(Eq(rest, ZERO), form.p, q.ctx)
    if found is None:
        return None
    items = found.result.items if isinstance(found.result, Or) else (found.result,)
    out = []
    for item in items:
        if not isinstance(item, Eq) or item.lhs != form.p:
            continue
        there = neat(evaluated(neat(substitute(form.g, {form.p: item.rhs}))))
        if form.v == q.x:
            eq = q.eq(q.y, there)
        else:
            line = linear_in(total(q.x, minus(there)), q.y)
            if line is None or line[0] == ZERO:
                continue
            eq = q.eq(q.y, neat(expand(quotient(minus(line[1]), line[0]))))
        if is_solution(q, eq):
            out.append(eq)
    return tuple(dict.fromkeys(out))


def _back(
    q: Question, form: _Form, found: Solution, steps: tuple[Step, ...], lines: tuple[Eq, ...]
) -> Iterator[Solution]:
    """``y = g(X(p), p)`` for ``x = X(p)``"""
    if len(found.parts) != 1 or len(found.constants) != 1 or found.conditions:
        return
    (part,) = found.parts
    function = steps[-1].after
    assert isinstance(function, Eq)
    assert isinstance(function.lhs, Derivative)
    if not isinstance(part, Eq) or part.lhs != function.lhs.expr:
        return
    said: dict[str, Expr | str | int] = {"p": form.p, "slope": q.said(q.slope)}
    said |= {"u": form.v, "w": q.said(form.w), "g": q.said(form.g)}
    solved = q.fact("inner", function, part, said, found.steps, key="parameter-solve")
    own = neat(part.rhs)
    if any(_needs(n, form.p) for _, n in form.g.walk()):
        own = neat(substitute(own, {Apply("abs", (form.p,)): form.p}))  # \\ln p needs p > 0
    own = shortest(own, one_fraction(own, form.p))
    whole = neat(substitute(form.g, {form.v: own}))
    other = shortest(neat(expand(whole)), whole)
    x, y = (own, other) if form.v == q.x else (other, own)
    curve = And((Eq(q.x, x), q.eq(q.y, y)))
    last = q.fact("parameter-back", part, curve, said)
    done = [*steps, solved, last]
    parts: tuple[Expr, ...] = (curve, *lines)
    if lines:
        said = {**said, "lines": either(lines), "others": either(lines)}
        said["where"] = Eq(form.rest(q.x), ZERO)
        done.append(q.fact("parameter-lines", q.ode.equations[0], either(lines), said))
        done.append(q.fact("together", curve, either(parts), said))
    yield Solution(parts, tuple(done), found.constants)


def _needs(n: Expr, p: Sym) -> bool:
    """``\\ln p`` or ``\\sqrt p``"""
    if isinstance(n, Root):
        return n.radicand == p and n.index == Int(2)
    return isinstance(n, Apply) and n.fn == "ln" and n.args[0] == p


__all__ = ["by_parameter"]
