r"""The methods for differential equations of one function, in the order of ADR-0020 §6."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace

from incal.ir.nodes import Eq, Expr, Sym
from incal.ir.subst import free_letters, substitute
from incal.solvers.odes.change import new_function, new_variable
from incal.solvers.odes.combination import combination
from incal.solvers.odes.common import (
    ZERO,
    Method,
    Question,
    Solution,
    either,
    equations,
    same,
)
from incal.solvers.odes.exact import exact, with_circle, with_factor, written_exactly
from incal.solvers.odes.first_integral import first_integral
from incal.solvers.odes.higher import constant_coefficients, euler
from incal.solvers.odes.known import known_solution
from incal.solvers.odes.linear import linear
from incal.solvers.odes.lowering import by_lower_order, integrated
from incal.solvers.odes.new_unknown import new_unknown
from incal.solvers.odes.parametric import by_parameter
from incal.solvers.odes.powers import by_slope, clairaut
from incal.solvers.odes.reading import constants_where, slope_of
from incal.solvers.odes.separable import direct, separable
from incal.solvers.odes.substitution import (
    bernoulli,
    homogeneous,
    of_line,
    riccati,
    shifted,
)

METHODS: tuple[Method, ...] = (
    direct,
    separable,
    linear,
    exact,
    bernoulli,
    with_factor,
    homogeneous,
    of_line,
    shifted,
    riccati,
    combination,
    with_circle,
)


def methods(q: Question) -> tuple[Method, ...]:
    """The methods in their order. An equation written ``M\\,dx + N\\,dy = 0`` that is
    exact is solved as such, also when it is linear."""
    if q.order > 1:
        return (
            integrated,
            constant_coefficients,
            euler,
            first_integral(solutions),
            new_unknown(solutions),
            by_lower_order(solutions),
            new_variable,
            new_function,
            known_solution,
        )
    if slope_of(q) is None:
        return (clairaut, by_slope(solutions), by_parameter(solutions))
    if written_exactly(q):
        return (direct, separable, exact, *METHODS[2:])
    return METHODS


def solutions(q: Question) -> Iterator[Solution]:
    """The answers that the methods find, the best one first; each of them still has
    to pass the checks."""
    hidden = _of_front(q) if q.order == 1 else ()
    if q.order > 1:
        q = replace(q, names=replace(q.names.copy(), several=True))
    for method in methods(q):
        fresh = replace(q, names=q.names.copy())
        for found in method(fresh):
            yield _with_hidden(q, found, hidden)


def _of_front(q: Question) -> tuple[Eq, ...]:
    """The solutions on which the factor of ``y'`` is 0: ``y = 0`` for ``yy' = y``. They
    are lost when the equation is divided by it."""
    s = slope_of(q)
    return () if s is None or s.n.free_of(q.y) else constants_where(q, s.n)


def _with_hidden(q: Question, found: Solution, hidden: tuple[Eq, ...]) -> Solution:
    """The solutions that the first division lost, said before it."""
    new = tuple(
        eq for eq in hidden if not any(_covers(p, eq, found.constants) for p in found.parts)
    )
    if not new:
        return found
    said = either(new)
    first = q.fact("front", q.ode.equations[0], said, {"solutions": said})
    whole = (*found.parts, *new)
    before = found.steps[-1].after
    params = {"others": said}
    last = q.fact("together", before, either(whole), params)
    return replace(found, parts=whole, steps=(first, *found.steps, last))


def _covers(part: Expr, eq: Eq, constants: tuple[Sym, ...]) -> bool:
    """``eq`` is this part, or the part with ``C = 0``."""
    for own in equations(part):
        if own == eq:
            return True
        at = substitute(own.rhs, dict.fromkeys(constants, ZERO))
        if own.lhs == eq.lhs and not (free_letters(at) & {*constants}) and same(at, eq.rhs):
            return True
    return False


__all__ = ["METHODS", "solutions"]
