r"""Solving a system of equations in several unknowns (ADR-0017 §6, P4.7).

Each method returns a derivation from the system to its solved form
(``x = a \text{ and } y = b``, an ``or`` of such points, ``(x, y) \in
\varnothing``, or the unknowns that are not free in terms of the free
ones), or ``None`` when it does not apply. Every step states a statement
with the same real solutions as the one before it, which
:mod:`incal.verify.systems` checks.
"""

from __future__ import annotations

from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.ir.nodes import Expr, Sym


def solve_system(goal: Expr, unknowns: tuple[Sym, ...], ctx: Context) -> Derivation | None:
    """Steps from ``goal`` to its real solutions in ``unknowns``, or ``None``."""
    return None
