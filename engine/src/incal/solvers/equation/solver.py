r"""Solving an equation in one unknown (ADR-0017).

Each method returns a derivation from the equation to its solved form
(``x = a``, ``x = a \text{ or } x = b``, ``x \in \varnothing``,
``x \in \mathbb{R}``), or ``None`` when it does not apply. Every step
states an equation with the same real solutions as the one before it,
which :mod:`incal.verify.relations` checks.

The methods, tried in order:

1. :mod:`.isolate`: equations that are linear once both sides are
   multiplied out (including those that reduce to a true or a false
   statement), and pure powers ``a x^n + b = c x^n + d``, ended by a root;
2. :mod:`.polynomial`: other polynomial equations, by factoring and the
   zero product, or the quadratic formula; each factor is solved by these
   same methods.

Rational, radical, absolute-value, exponential, logarithmic and
trigonometric equations come in later work packages (docs/10, Phase 4).
"""

from __future__ import annotations

from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.ir.nodes import Eq, Sym
from incal.solvers.equation.common import is_solved
from incal.solvers.equation.isolate import solve_linear, solve_power
from incal.solvers.equation.polynomial import solve_polynomial


def solve_equation(goal: Eq, x: Sym, ctx: Context) -> Derivation | None:
    """Steps from ``goal`` to its real solutions in ``x``, or ``None``."""
    if is_solved(goal, x):
        return Derivation.identity(goal)
    for method in (solve_linear, solve_power):
        found = method(goal, x, ctx)
        if found is not None:
            return found
    return solve_polynomial(goal, x, ctx, solve_equation)
