r"""``y' = \pm\sqrt{a^2y^2 - b^2}`` and ``y' = \pm\sqrt{ae^{ry} + b}`` with both signs at once
(P5.13, P5.14).

One sign alone has no formula: ``y = \cosh x`` solves ``y' = \sqrt{y^2 - 1}`` for ``x \ge 0``
only. With both signs, ``y = \frac{b}{a}\cosh u`` turns the equation into ``u' = \pm a``, and
because ``\cosh u = \cosh(-u)``, one of the two is enough: ``y = \frac{b}{a}\cosh(ax + C)``.
This is the form of a hanging chain, ``yy'' = 1 + (y')^2``.

A solution of ``y'' = e^y`` turns round too: it falls, and then it rises. ``(y')^2 = 2e^y + C``
has the root for every sign of ``C``, and ``e^y`` is ``\frac{C^2}{2\sinh^2 u}``,
``\frac{2}{(x + C)^2}`` or ``\frac{C^2}{2\cos^2 u}``."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from incal.ir.build import num, power
from incal.ir.nodes import Apply, Const, ConstKind, Eq, Expr, Frac, Gt, Int, Neg, Or, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import constant_coefficients, split_constant
from incal.solvers.odes.characteristic import root_of_square
from incal.solvers.odes.common import (
    ONE,
    PM,
    ZERO,
    Question,
    Solution,
    linear_in,
    minus,
    neat,
    product,
    quotient,
    same,
    terms_of,
    total,
)
from incal.solvers.odes.reading import is_solution
from incal.solvers.odes.relation import exponential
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


def by_exponential(q: Question, goals: Sequence[Eq], free: Sequence[Sym] = ()) -> Solution | None:
    """``y' = \\pm k\\sqrt{ae^{ry} + b}``, also with ``b = 0``. ``free`` are constants that can be
    any number except 0."""
    value = _one_value(q, goals)
    form = None if value is None else _of_exponential(q, value)
    if form is None:
        return None
    k, a, r, b = form
    where = (*q.ode.conditions, *(Gt(s, ZERO) for s in free))  # they are in it as C^2
    above, below = sign_where(a, where), sign_where(b, where)
    u, two = Sym("u"), Int(2)
    c = q.names.constant()
    if b == ZERO:
        if above <= 0:
            return None
        front = neat(quotient(Int(4), product(Pow(product(k, r), two), a)))
        line, wave, key = total(q.x, c), power(u, 2), "both-signs-power"
        rate: Expr = ONE
    else:
        name = {(1, 1): "sinh", (-1, 1): "cosh", (1, -1): "cos"}.get((above, below))
        square = b if below > 0 else neat(minus(b))
        size = root_of_square(square) or _surd(square)
        if name is None or size is None:
            return None
        front = neat(quotient(b if below > 0 else minus(b), a if above > 0 else minus(a)))
        rate = neat(quotient(product(k, r, size), two))
        rate = rate.arg if isinstance(rate, Neg) else rate  # the sign of u does not matter
        line, wave, key = total(product(rate, q.x), c), Pow(Apply(name, (u,)), two), "both-signs"
        key = f"both-signs-{name}"
    put = _over(front, wave)
    inside = _over(front, substitute(wave, {u: line}))
    done = q.eq(q.y, neat(quotient(Apply("ln", (inside,)), r)))
    e_power = exponential(neat(product(r, q.y)))
    said = {"put": Eq(q.said(e_power), put), "rate": rate}
    step = q.fact("both-signs", Or(tuple(goals), PM), done, said, key=key)
    return Solution((done,), (step,), (c,))


def _over(front: Expr, wave: Expr) -> Expr:
    """``\\frac{C^2}{2\\cos^2 u}`` for ``\\frac{C^2}{2}`` and ``\\cos^2 u``"""
    if isinstance(front, Frac):
        return Frac(front.num, product(front.den, wave))
    return Frac(front, wave)


def _of_exponential(q: Question, e: Expr) -> tuple[Expr, Expr, Expr, Expr] | None:
    """``(k, a, r, b)`` for ``k\\sqrt{ae^{ry} + b}``, and with ``b = 0`` for ``ke^{ry/2}``"""
    front, core = split_constant(e, q.y) or (ONE, e)
    under = _under_root(core)
    if under is None:
        r = _rate_of(core, q.y)
        return None if r is None else (front, ONE, neat(product(Int(2), r)), ZERO)
    moving = [t for t in terms_of(under) if not t.free_of(q.y)]
    b = total(*(t for t in terms_of(under) if t.free_of(q.y)))
    if len(moving) != 1 or b == ZERO:
        return None
    (term,) = moving
    plain = term.arg if isinstance(term, Neg) else term
    a, core = split_constant(plain, q.y) or (ONE, plain)
    a = minus(a) if isinstance(term, Neg) else a
    r = _rate_of(core, q.y)
    return None if r is None else (front, a, r, b)


def _rate_of(e: Expr, y: Sym) -> Expr | None:
    """``r`` for ``e^{ry}``"""
    if not isinstance(e, Pow) or e.base != Const(ConstKind.E):
        return None
    found = linear_in(e.exp, y)
    return found[0] if found is not None and found[1] == ZERO and found[0].free_of(y) else None


def _one_value(q: Question, goals: Sequence[Eq]) -> Expr | None:
    """``g`` for the two equations ``y' = \\pm g``"""
    if len(goals) != 2:
        return None
    rows = [q.read(eq) for eq in goals]
    values = [eq.rhs for eq in rows if isinstance(eq, Eq) and eq.lhs == q.slope]
    if len(values) != 2 or not same(values[0], minus(values[1])):
        return None
    return values[0].arg if isinstance(values[0], Neg) else values[0]


def _under_root(e: Expr) -> Expr | None:
    if isinstance(e, Root) and e.index == Int(2):
        return e.radicand
    if isinstance(e, Pow) and rational_value(e.exp) == Fraction(1, 2):
        return e.base
    return None


def _form(q: Question, goals: Sequence[Eq]) -> tuple[Expr, Expr, Expr] | None:
    """``(k, a, b)`` for ``y' = \\pm k\\sqrt{a^2y^2 - b^2}``"""
    e = _one_value(q, goals)
    if e is None:
        return None
    front, root = split_constant(e, q.y) or (ONE, e)
    under = _under_root(root)
    if under is None:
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


__all__ = ["by_cosh", "by_exponential"]
