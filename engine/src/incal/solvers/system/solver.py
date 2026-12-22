r"""Solving a system of equations in several unknowns (ADR-0017 §6, P4.7).

Each method returns a derivation from the system to its solved form
(``x = a \text{ and } y = b``, an ``or`` of such points, ``(x, y) \in
\varnothing``, or the unknowns that are not free in terms of the free
ones), or ``None`` when it does not apply. Every step states a statement
with the same real solutions as the one before it, which
:mod:`incal.verify.systems` checks.

The method is the one a teacher picks (ADR-0017 §5):

* one unknown: each equation solved on its own, then the common values
  (:mod:`.single`);
* two linear equations in two unknowns: **substitution** when an equation
  has one unknown, is written ``u = E`` already, or has an unknown with
  the coefficient ``1`` or ``-1`` (:mod:`.substitution`); otherwise
  **elimination** (:mod:`.linear`);
* other linear systems: **Gaussian elimination** on the rows, then back
  substitution (:mod:`.linear`); unknowns that start no equation are free;
* two equations in two unknowns that are not both linear: substitution
  (one unknown from an equation where it appears linearly, or from an
  equation in one unknown), the rest solved by the equation methods; else
  elimination when an unknown appears through the same terms in both
  (``x^2 + y^2 = 13``, ``x^2 - y^2 = 5``, or ``\\frac{1}{x} + \\frac{1}{y} = 5``,
  ``\\frac{1}{x} - \\frac{1}{y} = 1``) (:mod:`.powers`); else, when
  one equation is homogeneous of degree 2 (``x^2 - 3xy + 2y^2 = 0``), it is
  factored and each factor gives a case (:mod:`.homogeneous`);
* other systems that are not linear (three equations, or three unknowns):
  substitution one unknown at a time, an equation left without unknowns
  checked (:func:`.substitution.by_substitution_in_turn`);
* failing those, an equation with a common factor (``2x = 2\\lambda x``)
  splits the system into a case for each factor, each solved as a system
  of its own (:mod:`.cases`; the systems of Lagrange multipliers).
"""

from __future__ import annotations

from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.ir.nodes import Eq, Expr, Sym
from incal.solvers.system.cases import by_cases
from incal.solvers.system.common import items_of, linear
from incal.solvers.system.homogeneous import by_factoring
from incal.solvers.system.linear import by_elimination, by_rows
from incal.solvers.system.powers import by_eliminating_powers
from incal.solvers.system.single import by_each_equation
from incal.solvers.system.substitution import by_substitution, by_substitution_in_turn


def solve_system(
    goal: Expr, unknowns: tuple[Sym, ...], ctx: Context, *, depth: int = 0
) -> Derivation | None:
    """Steps from ``goal`` to its real solutions in ``unknowns``, or ``None``;
    ``depth`` counts the cases this system is inside (:mod:`.cases`)."""
    found = _by_its_method(goal, unknowns, ctx)
    if found is not None:
        return found
    return by_cases(goal, unknowns, ctx, solve_system, _plain, depth)


def _plain(goal: Expr, unknowns: tuple[Sym, ...], ctx: Context, **_: object) -> Derivation | None:
    return _by_its_method(goal, unknowns, ctx)


def _by_its_method(goal: Expr, unknowns: tuple[Sym, ...], ctx: Context) -> Derivation | None:
    items = items_of(goal)
    if len(items) < 2 or not all(isinstance(i, Eq) for i in items):
        return None
    if len(unknowns) == 1:
        found = by_each_equation(goal, unknowns, ctx)
        if found is not None:
            return found
    rows = [linear(i, unknowns) for i in items]
    if all(r is not None for r in rows):
        if (
            len(items) == 2
            and len(unknowns) == 2
            and not any(r is not None and r.is_zero() for r in rows)
        ):
            return by_substitution(goal, unknowns, ctx, linear_only=True) or by_elimination(
                goal, unknowns, ctx
            )
        return by_rows(goal, unknowns, ctx)
    if len(items) == 2 and len(unknowns) == 2:
        return (
            by_substitution(goal, unknowns, ctx)
            or by_eliminating_powers(goal, unknowns, ctx)
            or by_factoring(goal, unknowns, ctx)
        )
    return by_substitution_in_turn(goal, unknowns, ctx)
