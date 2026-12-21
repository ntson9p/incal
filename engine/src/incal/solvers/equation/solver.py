r"""Solving an equation in one unknown (ADR-0017).

Each method returns a derivation from the equation to its solved form
(``x = a``, ``x = a \text{ or } x = b``, ``x \in \varnothing``,
``x \in \mathbb{R}``), or ``None`` when it does not apply. Every step
states an equation with the same real solutions as the one before it,
which :mod:`incal.verify.relations` checks.

P4.0 solves equations that are linear once both sides are multiplied out
(:mod:`.linear`), including those that reduce to a true or a false
statement; the methods for polynomials, rational, radical, absolute-value,
exponential, logarithmic and trigonometric equations come in later work
packages.
"""

from __future__ import annotations

from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.ir.nodes import Eq, Sym
from incal.solvers.equation.common import is_solved
from incal.solvers.equation.linear import solve_linear


def solve_equation(goal: Eq, x: Sym, ctx: Context) -> Derivation | None:
    """Steps from ``goal`` to its real solutions in ``x``, or ``None``."""
    if is_solved(goal, x):
        return Derivation.identity(goal)
    return solve_linear(goal, x, ctx)
