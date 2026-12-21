r"""Solving an inequality in one unknown (ADR-0017, P4.6).

Each method returns a derivation from the inequality to its answer in
interval notation (``x \in S``), or ``None`` when it does not apply. Every
step states a statement with the same real solutions as the one before it,
which :mod:`incal.verify.relations` checks (mostly with the sign
certificate of :mod:`incal.verify.signs`).
"""

from __future__ import annotations

from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.ir.nodes import Expr, Sym
from incal.solvers.inequality.forms import is_set_answer


def solve_inequality(goal: Expr, x: Sym, ctx: Context) -> Derivation | None:
    """Steps from ``goal`` to its real solutions in ``x``, or ``None``."""
    del ctx
    if is_set_answer(goal, x):
        return Derivation.identity(goal)
    return None
