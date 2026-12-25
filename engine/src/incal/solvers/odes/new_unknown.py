r"""Equations of order 2 that are linear for another unknown function (P5.14).

``y'' = A(y)(y')^2 + B(x)y' + D(x, y)`` has the square of ``y'`` in it. For ``u = g(y)`` with
``g''(y) = -A(y)g'(y)`` this term is gone: ``u' = g'(y)y'`` and ``u'' = g'(y)y'' + g''(y)(y')^2``
give ``u'' = B(x)u' + D(x, y)g'(y)``. When the last term is ``q(x)u + r(x)``, the equation for
``u`` is linear: ``yy'' - (y')^2 = y^2\ln y`` is ``u'' = u`` for ``u = \ln y``."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import islice

from incal.algebra.terms import expand
from incal.core.steps import Step
from incal.ir.build import num
from incal.ir.nodes import Apply, Const, ConstKind, Eq, Expr, Frac, Or, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import constant_coefficients
from incal.solvers.odes.common import (
    ONE,
    PM,
    ZERO,
    Method,
    Question,
    Solution,
    evaluated,
    linear_in,
    minus,
    neat,
    product,
    quotient,
    rate,
    same,
    total,
)
from incal.solvers.odes.higher_form import linear_form
from incal.solvers.odes.reading import is_solution
from incal.solvers.odes.relation import exponential
from incal.verify.odes import Given
from incal.verify.real_values import undefined_part

WAYS = 2
"""Answers for ``u`` that are tried."""


@dataclass(frozen=True)
class _Unknown:
    """``u = g(y)`` and the way back."""

    g: Expr
    slope: Expr
    """``g'(y)``"""
    back: Callable[[Expr], Expr]
    """``y`` for a value of ``u``"""
    both: bool = False
    """Also ``-y``"""
    lost: bool = False
    """``y = 0`` has no ``u``: ``u = \\frac{1}{y}``"""


@dataclass(frozen=True)
class Changed:
    """The equation for ``u``, after the step."""

    new: _Unknown
    inner: Question
    step: Step

    @property
    def function(self) -> Expr:
        return self.inner.ode.function(self.inner.ode.names[0])


def changed(q: Question) -> Changed | None:
    """The linear equation for another unknown, when there is one."""
    parts = _parts(q)
    new = None if parts is None else _unknown(q, parts[0])
    if parts is None or new is None:
        return None
    a, b, d = parts
    lower = _linear(q, new, d)
    if lower is None:
        return None
    u = q.names.new("u v w z")
    inner = q.about(q.ode.about(u.name, q.ode.equations[0]), q.names)
    front, rest = lower
    slope, second = (inner.ode.derivative(u.name, k) for k in (1, 2))
    function = inner.ode.function(u.name)
    left = total(second, minus(product(b, slope)), minus(product(front, function)))
    eq = Eq(neat(left), neat(rest))
    named = q.eq(u, new.g)
    said: dict[str, Expr | str | int] = {
        "u": u,
        "named": named,
        "factor": q.said(a),
        "rate": q.said(new.slope),
        "slope": q.said(q.slope),
        "du": slope,
        "ddu": second,
    }
    step = q.fact("substitute", q.ode.equations[0], eq, said, key="substitute-function")
    inner = replace(inner, ode=replace(inner.ode, equations=(eq,), orders=(2,)))
    inner = replace(inner, names=replace(inner.names.copy(), several=True))
    return Changed(new, inner, replace(step, bindings=(("u", named),)))


def new_unknown(solve: Method) -> Method:
    """Equations with ``(y')^2`` that are linear for ``u = \\ln y``, a power of ``y`` or
    ``e^{ry}``."""

    def method(q: Question) -> Iterator[Solution]:
        one = changed(q)
        for found in () if one is None else islice(solve(one.inner), WAYS):
            assert one is not None
            yield from returned(q, one, found)

    return method


def with_values_for(q: Question, one: Changed) -> tuple[Given, ...] | None:
    """What the given values say about ``u = g(y)``: ``u(0) = g(y(0))`` and
    ``u'(0) = g'(y(0))y'(0)``"""
    out = []
    for g in q.ode.given:
        at = [h.value for h in q.ode.given if h.order == 0 and h.at == g.at]
        if g.order > 1 or not at:
            return None
        put: dict[Expr, Expr] = {q.y: at[0]}
        value = substitute(one.new.g, put)
        if g.order:
            value = product(substitute(one.new.slope, put), g.value)
        value = evaluated(neat(value))
        if undefined_part(value) is not None:
            return None
        out.append(Given(one.inner.ode.names[0], g.order, g.at, value))
    return tuple(out)


def returned(q: Question, one: Changed, found: Solution) -> Iterator[Solution]:
    """The answer for ``y``"""
    new, first, function = one.new, one.step, one.function
    (part, *others) = found.parts
    if others or not isinstance(part, Eq) or part.lhs != function:
        return
    said: dict[str, Expr | str | int] = {"u": _letter(function)}
    before = first.after
    solved = q.fact("inner", before, part, said, found.steps, conditions=found.conditions)
    if q.ode.given:
        solved = replace(solved, bindings=first.bindings)
    value = new.back(part.rhs)
    done: Expr = q.eq(q.y, value)
    if new.both:
        done = Or((q.eq(q.y, value), q.eq(q.y, minus(value))), PM)
    psi = {**said, "psi": q.said(new.g)}
    last = q.fact("back", part, done, psi, key="back-solved")
    steps: tuple[Step, ...] = (first, solved, last)
    zero = q.eq(q.y, ZERO)
    if new.lost and is_solution(q, zero):
        aside = q.fact("constant", q.ode.equations[0], zero, {"solutions": zero}, key="aside")
        whole = Or((done, zero))
        steps = (aside, *steps, q.fact("together", done, whole, {"others": zero}))
        yield Solution((done, zero), steps, found.constants, found.conditions)
        return
    yield Solution((done,), steps, found.constants, found.conditions)


def _letter(function: Expr) -> Sym:
    assert isinstance(function, Apply)
    return Sym(function.fn)


def _linear(q: Question, new: _Unknown, d: Expr) -> tuple[Expr, Expr] | None:
    """``q`` and ``r`` for ``D g'(y) = q(x) g(y) + r(x)``, with ``q`` not 0: without ``u`` the
    equation is one of a lower order for ``u'``, and that way is shorter."""
    whole = neat(product(d, new.slope))
    slope = rate(whole, q.y)
    if slope is None:
        return None
    front = neat(quotient(slope, new.slope))
    if front == ZERO or not front.free_of(q.y):
        return None
    rest = neat(expand(total(whole, minus(product(front, new.g)))))
    return (front, rest) if rest.free_of(q.y) else None


def _unknown(q: Question, a: Expr) -> _Unknown | None:
    """``\\ln y`` for ``A = \\frac{1}{y}``, ``y^{1-c}`` for ``\\frac{c}{y}``, ``e^{-ky}`` for
    a number ``k``"""
    k = rational_value(a)
    if k:
        g = exponential(neat(product(num(-k), q.y)))
        return _Unknown(
            g,
            neat(product(num(-k), g)),
            lambda u: neat(quotient(_logarithm(u), num(-k))),
        )
    c = rational_value(neat(product(a, q.y)))
    if not c:
        return None
    if c == 1:
        both = any(n == Apply("abs", (q.y,)) for _, n in q.equation.walk())
        g = Apply("ln", (Apply("abs", (q.y,)) if both else q.y,))
        return _Unknown(g, Frac(ONE, q.y), lambda u: Pow(Const(ConstKind.E), u), both)
    s = 1 - c
    up = 1 / s
    even = up.denominator % 2 == 0 or (up.numerator % 2 == 0 and _is_even(q))
    slope = neat(product(num(s), _power(q.y, s - 1)))
    return _Unknown(_power(q.y, s), slope, lambda u: neat(_power(u, up)), even, s < 0)


def _logarithm(e: Expr) -> Expr:
    """``x`` for ``\\ln e^x``"""
    if isinstance(e, Pow) and e.base == Const(ConstKind.E):
        return e.exp
    return Apply("ln", (e,))


def _is_even(q: Question) -> bool:
    """With ``y`` also ``-y`` solves the equation."""
    eq = q.equation
    gap = total(eq.lhs, minus(eq.rhs))
    other = substitute(gap, {q.letter(k): minus(q.letter(k)) for k in range(3)})
    return same(other, gap) or same(other, minus(gap))


def _power(e: Expr, n: Fraction) -> Expr:
    if n < 0:
        return Frac(ONE, _power(e, -n))
    if n.denominator > 1:
        inside = e if n.numerator == 1 else Pow(e, num(n.numerator))
        return Root(inside, num(n.denominator))
    return e if n == 1 else Pow(e, num(n))


def _parts(q: Question) -> tuple[Expr, Expr, Expr] | None:
    """``A(y)``, ``B(x)`` and ``D(x, y)``"""
    if q.order != 2 or linear_form(q) is not None:
        return None
    eq = q.equation
    split = linear_in(total(eq.lhs, minus(eq.rhs)), q.letter(2))
    if split is None or not split[0].free_of(q.slope):
        return None
    front, rest = split
    powers = constant_coefficients(rest, q.slope)
    if powers is None or len(powers) != 3:
        return None
    d, b, a = (neat(minus(quotient(e, front))) for e in powers)
    if not a.free_of(q.x) or not b.free_of(q.y):
        return None
    return a, b, d


__all__ = ["Changed", "changed", "new_unknown", "returned", "with_values_for"]
