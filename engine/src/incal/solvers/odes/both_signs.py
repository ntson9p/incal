r"""``y' = \pm\sqrt{a^2y^2 - b^2}`` with both signs at once (P5.13).

One sign alone has no formula: ``y = \cosh x`` solves ``y' = \sqrt{y^2 - 1}`` for ``x \ge 0``
only. With both signs, ``y = \frac{b}{a}\cosh u`` turns the equation into ``u' = \pm a``, and
because ``\cosh u = \cosh(-u)``, one of the two is enough: ``y = \frac{b}{a}\cosh(ax + C)``.
This is the form of a hanging chain, ``yy'' = 1 + (y')^2``."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from incal.ir.build import num
from incal.ir.nodes import Apply, Eq, Expr, Int, Neg, Or, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.integral.common import constant_coefficients, split_constant
from incal.solvers.odes.characteristic import root_of_square
from incal.solvers.odes.common import (
    ONE,
    PM,
    ZERO,
    Question,
    Solution,
    minus,
    neat,
    product,
    quotient,
    same,
    total,
)
from incal.solvers.odes.reading import is_solution
from incal.verify.positive import sign_where


def by_cosh(q: Question, goals: Sequence[Eq], free: Sequence[Sym] = ()) -> Solution | None:
    """The solutions of the two equations ``goals``. ``free`` are constants that can be any
    number: with one of them in ``a``, ``-a`` gives the solutions below the axis."""
    form = _form(q, goals)
    if form is None:
        return None
    front, a, b = form
    before = Or(tuple(goals), PM)
    c = q.names.constant()
    size = neat(quotient(b, a))
    u = total(neat(product(front, a, q.x)), c)
    wave = neat(product(size, Apply("cosh", (u,))))
    both = any(not a.free_of(s) for s in free)
    done: Expr = q.eq(q.y, wave)
    if not both:
        done = Or((q.eq(q.y, wave), q.eq(q.y, minus(wave))), PM)
    said = {
        "size": size,
        "slope": q.said(q.slope),
        "rate": neat(product(front, a)),
        "put": q.eq(q.y, neat(product(size, Apply("cosh", (Sym("u"),))))),
    }
    steps = [q.fact("both-signs", before, done, said)]
    still = tuple(q.eq(q.y, v) for v in (size, minus(size)))
    parts: tuple[Expr, ...] = (done,)
    if all(is_solution(q, eq) for eq in still):
        flat = Or(still, PM)
        parts = (done, flat)
        steps.append(q.fact("together", done, Or((done, flat)), {"others": flat}))
    return Solution(parts, tuple(steps), (c,))


def _form(q: Question, goals: Sequence[Eq]) -> tuple[Expr, Expr, Expr] | None:
    """``(k, a, b)`` for ``y' = \\pm k\\sqrt{a^2y^2 - b^2}``"""
    if len(goals) != 2:
        return None
    rows = [q.read(eq) for eq in goals]
    values = [eq.rhs for eq in rows if isinstance(eq, Eq) and eq.lhs == q.slope]
    if len(values) != 2 or not same(values[0], minus(values[1])):
        return None
    e = values[0].arg if isinstance(values[0], Neg) else values[0]
    front, root = split_constant(e, q.y) or (ONE, e)
    if isinstance(root, Root) and root.index == Int(2):
        under = root.radicand
    elif isinstance(root, Pow) and rational_value(root.exp) == Fraction(1, 2):
        under = root.base
    else:
        return None
    found = constant_coefficients(under, q.y)
    if found is None or len(found) != 3 or found[1] != ZERO or not front.free_of(q.x):
        return None
    if sign_where(found[0], q.ode.conditions) >= 0:
        return None
    a = root_of_square(found[2]) or _surd(found[2])
    below = neat(minus(found[0]))
    b = root_of_square(below) or _surd(below)
    return None if a is None or b is None else (front, a, b)


def _surd(e: Expr) -> Expr | None:
    """``\\sqrt 2`` for 2"""
    v = rational_value(e)
    return neat(Root(num(v), Int(2))) if v is not None and v > 0 else None


__all__ = ["by_cosh"]
