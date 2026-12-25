r"""Conditions for the letters in an equation (ADR-0020 §4): the answer
``y = \frac{b}{a} + Ce^{-ax}`` of ``y' + ay = b`` needs ``a \ne 0``.

They come from the steps of integrals (``ab > 0`` for a logarithm with ``\sqrt{ab}`` in it)
and from what stands below a fraction in the answer. What the equation itself needs, such
as ``K \ne 0`` for ``1 - \frac{y}{K}``, is not said again."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace

from incal.algebra.terms import is_positive
from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Expr, Frac, Ge, Gt, In, Le, Lt, Ne, Neg, Pow, Root, Sym
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import free_letters
from incal.solvers.odes.common import ZERO, Solution, equations, factors_of, minus, total
from incal.verify.ode_search import critical
from incal.verify.odes import Ode
from incal.verify.positive import sign_where


def _is_given(c: Expr, ode: Ode) -> bool:
    """The question says so already: ``m \ne 0`` with ``m > 0``"""
    if not ode.conditions or not isinstance(c, (Ne, Gt, Ge, Lt, Le)):
        return False
    lhs, rhs = c.lhs, c.rhs
    if all(isinstance(e, Apply) and e.fn == "ln" for e in (lhs, rhs)):
        lhs, rhs = lhs.children()[0], rhs.children()[0]  # both are positive, and \\ln rises
    sign = sign_where(total(lhs, minus(rhs)), ode.conditions)
    return sign != 0 if isinstance(c, Ne) else sign == (1 if isinstance(c, (Gt, Ge)) else -1)


def with_letters(ode: Ode, found: Solution) -> Solution:
    """The solution with the conditions on the letters of the equation in front."""
    letters = {*ode.letters}
    own = tuple(
        c for c in found.conditions if not free_letters(c) <= letters or not _is_given(c, ode)
    )
    found = found if own == found.conditions else replace(found, conditions=own)
    if not letters:
        return found
    said = {_key(c) for c in found.conditions}
    asked = [e for eq in ode.equations for e in eq.children()]
    asked += [e for g in ode.given for e in (g.at, g.value)]
    given = [d for e in asked for d in critical(e, soft=False)]
    said |= {_key(c) for d in given for c in _not_zero(d)}
    new: list[Expr] = []
    for c in _needed(found, letters):
        if _key(c) not in said and not _is_given(c, ode):
            said.add(_key(c))
            new.append(c)
    signs = {canonical_key(s) for c in (*new, *found.conditions) for s in _signed(c)}
    kept = [c for c in new if not isinstance(c, (Ne, Ge)) or canonical_key(_gap(c)) not in signs]
    return replace(found, conditions=(*kept, *found.conditions)) if kept else found


def _needed(found: Solution, letters: set[Sym]) -> Iterator[Expr]:
    for step in found.steps:
        for s in step.walk():
            for c in s.conditions_added:
                if free_letters(c) and free_letters(c) <= letters:
                    yield plain_condition(c)
    for part in found.parts:
        for eq in () if isinstance(part, In) else equations(part):
            for e in eq.children():
                for d in critical(e, soft=False):
                    if free_letters(d) and free_letters(d) <= letters:
                        yield from _not_zero(d)


def _not_zero(d: Expr) -> Iterator[Expr]:
    """``a \ne 0`` and ``b \ne 0`` for ``ab``"""
    for f in factors_of(d.arg if isinstance(d, Neg) else d):
        base = f
        while isinstance(base, Pow) and rational_value(base.exp) is not None:
            base = base.base
        if rational_value(base) is None and base.free_symbols() and not is_positive(base):
            yield plain_condition(Ne(base, ZERO))


def plain_condition(c: Expr) -> Expr:
    """``a \ne b`` for ``-a \ne -b`` and for ``a - b \ne 0``, ``b \ne 0`` for ``|b| \ne 0``,
    and ``k > 0`` for ``\\sqrt k \ne 0``"""
    if not isinstance(c, Ne):
        return c
    if isinstance(c.lhs, Root) and c.rhs == ZERO and c.lhs.index == num(2):
        return Gt(c.lhs.radicand, ZERO)
    if isinstance(c.lhs, Apply) and c.lhs.fn == "abs" and c.rhs == ZERO:
        return plain_condition(Ne(c.lhs.args[0], ZERO))
    if c.rhs == ZERO and isinstance(c.lhs, Neg):
        return plain_condition(Ne(c.lhs.arg, ZERO))
    if c.rhs == ZERO and isinstance(c.lhs, Frac) and rational_value(c.lhs.den):
        return plain_condition(Ne(c.lhs.num, ZERO))
    if isinstance(c.lhs, Neg) and isinstance(c.rhs, Neg):
        return Ne(c.lhs.arg, c.rhs.arg)
    if c.rhs == ZERO and isinstance(c.lhs, Add) and len(c.lhs.terms) == 2:
        a, b = c.lhs.terms
        if isinstance(a, Neg) != isinstance(b, Neg):
            return Ne(b, minus(a)) if isinstance(a, Neg) else Ne(a, minus(b))
        if isinstance(a, Sym) and isinstance(b, Sym):
            return Ne(a, minus(b))
    return c


def _signed(c: Expr) -> Iterator[Expr]:
    """What cannot be 0 because it has a sign: ``k > 0``, and ``k`` for ``\frac{g}{k} > 0``."""
    if isinstance(c, (Gt, Lt)) and c.rhs == ZERO:
        yield c.lhs
        for d in critical(c.lhs, soft=False):
            yield from factors_of(d)


def _gap(c: Ne | Ge) -> Expr:
    return c.lhs if c.rhs == ZERO else total(c.lhs, minus(c.rhs))


def _key(c: Expr) -> object:
    """The same for ``a \ne b`` and ``b \ne a``."""
    if isinstance(c, Ne):
        return frozenset({canonical_key(_gap(c)), canonical_key(minus(_gap(c)))})
    return canonical_key(c)


__all__ = ["plain_condition", "with_letters"]
