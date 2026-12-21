r"""A system in one unknown (ADR-0017 §6): each equation is solved on its
own by the equation methods, and the solutions of the system are the
values common to all of them."""

from __future__ import annotations

from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.ir.build import sub
from incal.ir.nodes import EMPTY_SET, REALS, Eq, Expr, In, Or, Sym
from incal.ir.normal import rational_value
from incal.solvers.system.common import SystemSteps, items_of, solve_item
from incal.verify.signs import number_sign


def by_each_equation(goal: Expr, unknowns: tuple[Sym, ...], ctx: Context) -> Derivation | None:
    """Solve each equation, then keep the values common to all."""
    if len(unknowns) != 1:
        return None
    (u,) = unknowns
    s = SystemSteps(goal)
    for i in range(len(items_of(goal))):
        if not solve_item(s, 0, i, u, ctx):
            return None
    found: list[list[Expr]] = []
    for item in items_of(s.current):
        if isinstance(item, In) and item.set == EMPTY_SET:
            s.go(In(u, EMPTY_SET), "sys.no_solution", "sys-no-solution", {"u": u})
            return s.derivation()
        if isinstance(item, In) and item.set == REALS:
            continue
        values = _values(item, u)
        if values is None:
            return None
        found.append(values)
    if not found:
        s.go(In(u, REALS), "sys.common", "sys-common", {"u": u})
        return s.derivation()
    common: list[Expr] = []
    for v in found[0]:
        inside = [_member(v, others) for others in found[1:]]
        if any(m is None for m in inside):
            return None
        if all(inside):
            common.append(v)
    eqs = [Eq(u, v) for v in common]
    result: Expr = In(u, EMPTY_SET) if not eqs else eqs[0] if len(eqs) == 1 else Or(tuple(eqs))
    if result != s.current:
        s.go(result, "sys.common", "sys-common", {"u": u})
    return s.derivation()


def _values(item: Expr, u: Sym) -> list[Expr] | None:
    """The values of ``u = a`` or of an ``or`` of such equations."""
    parts = item.items if isinstance(item, Or) else (item,)
    out: list[Expr] = []
    for part in parts:
        if not (isinstance(part, Eq) and part.lhs == u and not part.rhs.free_symbols()):
            return None
        out.append(part.rhs)
    return out


def _member(v: Expr, values: list[Expr]) -> bool | None:
    """Is ``v`` one of ``values`` (``None`` when a comparison is not decided)?"""
    for w in values:
        same = _equal(v, w)
        if same is None:
            return None
        if same:
            return True
    return False


def _equal(a: Expr, b: Expr) -> bool | None:
    if a == b:
        return True
    qa, qb = rational_value(a), rational_value(b)
    if qa is not None and qb is not None:
        return qa == qb
    sign = number_sign(sub(a, b))
    return None if sign is None else False
