r"""A polynomial in one expression of the unknown, solved through a new
unknown: ``\ln^2 x - 3\ln x + 2 = 0`` and ``2\sin^2 x - \sin x - 1 = 0``
are quadratics in ``t = \ln x`` and ``t = \sin x``.

The polynomial in ``t`` is solved by the usual methods and each of its
steps is shown with the expression in place of ``t`` (the verifier checks
such a step "in terms of one expression"); then each equation ``t(x) = a``
is solved for ``x`` on its own.
"""

from __future__ import annotations

from dataclasses import replace

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Msg, Param, Step
from incal.ir.nodes import EMPTY_SET, Apply, Eq, Expr, In, Pow, Sym
from incal.ir.subst import substitute
from incal.solvers.equation.common import Steps, sides
from incal.solvers.equation.conditions import Solver
from incal.solvers.equation.polynomial import solve_each
from incal.solvers.integral.common import power
from incal.verify.relations import finite_values

NAMES = ("t", "u", "w")
"""Names for the new unknown (the first that is not the unknown itself)."""


def polynomial_in(goal: Eq, x: Sym, t: Expr, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for ``goal``, a polynomial equation of degree 2 or more in the
    expression ``t`` (which holds every ``x`` of ``goal``), or ``None``."""
    name = next(n for n in NAMES if n != x.name)
    t_sym = Sym(name)
    in_t = substitute(goal, {t: t_sym})
    assert isinstance(in_t, Eq)
    if not in_t.free_of(x):
        return None
    found = sides(in_t, t_sym)
    if found is None or poly.degree(poly.sub(*found)) < 2:
        return None
    inner = solve(in_t, t_sym, ctx)
    if inner is None or finite_values(inner.result, t_sym) is None:
        return None
    back: dict[Expr, Expr] = {t_sym: t, In(t_sym, EMPTY_SET): In(x, EMPTY_SET)}
    s = Steps(goal)
    steps = [put_back(st, back) for st in inner.steps]
    s.current = substitute(inner.result, back)
    if steps and steps[-1].rule_id == "eq.solve_each":
        s.current = steps.pop().before  # each equation is solved for x at once below
    s.steps.extend(steps)
    if s.current == In(x, EMPTY_SET):
        return s.derivation()
    if not solve_each(s, x, ctx, solve):
        return None
    return s.derivation()


def put_back(st: Step, back: dict[Expr, Expr]) -> Step:
    """``st`` with the expression in place of the new unknown."""

    def msg(m: Msg) -> Msg:
        return Msg(m.key, tuple((k, _put(v, back)) for k, v in m.params))

    return replace(
        st,
        before=_in(st.before, back),
        after=_in(st.after, back),
        title=msg(st.title),
        explanation=None if st.explanation is None else msg(st.explanation),
        bindings=tuple((k, _in(v, back)) for k, v in st.bindings),
        conditions_added=tuple(_in(c, back) for c in st.conditions_added),
        children=tuple(put_back(c, back) for c in st.children),
    )


def _put(v: Param, back: dict[Expr, Expr]) -> Param:
    return _in(v, back) if isinstance(v, Expr) else v


def _in(e: Expr, back: dict[Expr, Expr]) -> Expr:
    """``e`` with the expression put back, its powers printed as
    ``\\sin^2 x`` rather than ``(\\sin x)^2``."""
    return _function_powers(substitute(e, back))


def _function_powers(e: Expr) -> Expr:
    kids = e.children()
    if kids:
        new = tuple(_function_powers(k) for k in kids)
        if any(a is not b for a, b in zip(new, kids, strict=True)):  # == ignores hints
            e = e.rebuild(new)
    if isinstance(e, Pow) and isinstance(e.base, Apply) and "fn_power" not in e.hints():
        return power(e.base, e.exp)
    return e
