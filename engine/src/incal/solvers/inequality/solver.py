r"""Solving an inequality in one unknown (ADR-0017, P4.6).

Each method returns a derivation from the inequality to its answer in
interval notation (``x \in S``), or ``None`` when it does not apply. Every
step states a statement with the same real solutions as the one before it,
which :mod:`incal.verify.relations` checks (mostly with the exact sign
certificate of :mod:`incal.verify.signs`).

The methods, tried in order:

1. :mod:`.linear`: inequalities of degree at most 1 once both sides are
   multiplied out (dividing by a negative number turns them around), and
   chains ``a < p x + q \le b`` solved on all three parts at once;
2. :mod:`.chart`: polynomial inequalities of a higher degree and those
   with the unknown in a denominator, by a sign chart of their factors;
3. :mod:`.absolute` and :mod:`.radical`: an absolute value or a root of
   the unknown, isolated and removed (an even root only where it is
   defined and with the other side's sign taken into account);
4. :mod:`.monotone`: a power or a logarithm of the unknown, taken off
   both sides (turning the inequality around for a base below 1).

An ``and`` or an ``or`` (two inequalities, or a chain with the unknown at
its ends) is solved part by part, then the sets are intersected or joined;
an equation met on the way is solved by :mod:`incal.solvers.equation`.
"""

from __future__ import annotations

from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.ir.nodes import And, Eq, Expr, Or, Sym
from incal.solvers.equation import solve_equation
from incal.solvers.equation.common import Steps
from incal.solvers.equation.literal import solve_literal_inequality
from incal.solvers.inequality.absolute import solve_absolute
from incal.solvers.inequality.chart import solve_by_signs
from incal.solvers.inequality.common import from_equation, solve_parts
from incal.solvers.inequality.forms import is_set_answer
from incal.solvers.inequality.linear import solve_chain, solve_linear
from incal.solvers.inequality.monotone import solve_exponential, solve_logarithmic
from incal.solvers.inequality.radical import solve_radical

METHODS = (
    solve_literal_inequality,
    solve_linear,
    solve_chain,
    solve_by_signs,
    solve_absolute,
    solve_radical,
    solve_exponential,
    solve_logarithmic,
)


def solve_inequality(goal: Expr, x: Sym, ctx: Context) -> Derivation | None:
    """Steps from ``goal`` to its real solutions in ``x``, or ``None``."""
    if is_set_answer(goal, x):
        return Derivation.identity(goal)
    if isinstance(goal, Eq):
        d = solve_equation(goal, x, ctx)
        return None if d is None else from_equation(goal, d, x)
    for method in METHODS:
        found = method(goal, x, ctx, solve_inequality)
        if found is not None:
            return found
    if isinstance(goal, (And, Or)):
        s = Steps(goal)
        if solve_parts(s, x, ctx, solve_inequality):
            return s.derivation()
    return None
