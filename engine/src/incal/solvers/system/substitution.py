r"""Two equations in two unknowns by substitution (ADR-0017 §6).

One equation gives one unknown, ``u``: it is solved on its own when it
has no other unknown, used as it is when it reads ``u = E`` already, or
else solved for ``u`` when ``u`` appears linearly with a number as its
coefficient (``x + y = 5`` gives ``x = 5 - y``; ``y - x^2 = 1`` gives
``y = x^2 + 1``). Then:

1. ``u`` is replaced by its value in the other equation, which is left
   with the other unknown ``w`` alone;
2. that equation is solved by the equation methods (their steps inside);
3. several values of ``w`` split the system into cases, one for each;
4. each value of ``w`` is put back into ``u = E`` and worked out.

A case where the equation in ``w`` has no solution is dropped; when every
value of ``w`` works, ``w`` is free and the answer is ``u = E`` with
``w \in \mathbb{R}``.
"""

from __future__ import annotations

from collections.abc import Sequence

from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param
from incal.ir.build import num
from incal.ir.nodes import REALS, Eq, Expr, In, Or, Sym
from incal.ir.subst import substitute
from incal.solvers.equation.common import Steps
from incal.solvers.system.common import (
    SystemSteps,
    cases_of,
    from_cases,
    in_order,
    inserted,
    is_empty,
    is_solved_for,
    is_value,
    items_of,
    linear,
    no_solution,
    point_key,
    simplified,
    solve_item,
    solved_for,
    used,
)

Choice = tuple[int, Sym]
"""The equation that gives an unknown, and the unknown."""


def by_substitution(
    goal: Expr, unknowns: tuple[Sym, ...], ctx: Context, linear_only: bool = False
) -> Derivation | None:
    """Steps from two equations in two unknowns to their solutions, or
    ``None``. With ``linear_only`` (a linear system) substitution is used
    only when it is the quick way: an equation in one unknown, one written
    ``u = E`` already, or an unknown with the coefficient ``1`` or ``-1``;
    otherwise elimination is the better method."""
    items = items_of(goal)
    if len(items) != 2 or len(unknowns) != 2:
        return None
    for i, u in _choices(items, unknowns, linear_only):
        s = SystemSteps(goal)
        if finish(s, i, u, unknowns, ctx):
            return s.derivation()
    return None


def _choices(items: Sequence[Expr], unknowns: tuple[Sym, ...], linear_only: bool) -> list[Choice]:
    """The ways to start, best first: an equation in one unknown, then one
    written ``u = E`` (the shortest ``E`` first), then an unknown that is
    easy to get on its own (the coefficient ``±1``, in a linear equation
    first)."""
    single: list[Choice] = []
    written: list[tuple[int, int, int, Sym]] = []  # the simplest value first
    ranked: list[tuple[tuple[int, int, int, int], Choice]] = []
    for i, item in enumerate(items):
        row = linear(item, unknowns)
        if row is not None:  # the unknowns with a coefficient that is not 0
            present = tuple(u for u, c in zip(unknowns, row.coefs, strict=True) if c)
        else:
            present = used(item, unknowns)
        if len(present) == 1:
            single.append((i, present[0]))
            continue
        for k, u in enumerate(unknowns):
            if u not in present:
                continue
            if is_solved_for(item, u):
                written.append((sum(1 for _ in item.rhs.walk()), i, k, u))
                continue
            found = solved_for(item, u, unknowns)
            if found is None:
                continue
            a = found[1]
            if linear_only and abs(a) != 1:
                continue
            is_linear = linear(item, unknowns) is not None
            ranked.append(((0 if is_linear else 1, 0 if abs(a) == 1 else 1, i, k), (i, u)))
    ranked.sort(key=lambda r: r[0])
    written.sort(key=lambda w: w[:3])
    return [*single, *((i, u) for _, i, _, u in written), *(c for _, c in ranked)]


def finish(s: Steps, i: int, u: Sym, unknowns: tuple[Sym, ...], ctx: Context) -> bool:
    """From two equations, with equation ``i`` giving ``u``, to the
    solutions; ``False`` when a step is out of reach (the steps are then
    unusable)."""
    j = 1 - i
    (w,) = (v for v in unknowns if v != u)
    if not _isolate(s, i, u, unknowns, ctx):
        return False
    if _all_empty(s, i):
        s.go(no_solution(unknowns), "sys.no_solution", "sys-no-solution", {"u": u})
        return True
    _split(s, i, u)
    if not _put_in(s, i, j, u, unknowns):
        return False
    for case in range(len(cases_of(s.current))):
        item = cases_of(s.current)[case][j]
        if is_value(item, w, unknowns):
            continue
        if used(item, unknowns) != (w,) or not solve_item(s, case, j, w, ctx):
            return False
    if not _drop_empty(s, j, w, unknowns):
        return True
    _split(s, j, w)
    if not _put_in(s, j, i, w, unknowns):
        return False
    _order(s, unknowns)
    return True


def _isolate(s: Steps, i: int, u: Sym, unknowns: tuple[Sym, ...], ctx: Context) -> bool:
    """Bring equation ``i`` to ``u = E`` (or the values of ``u``)."""
    item = items_of(s.current)[i]
    if is_solved_for(item, u):
        return True
    if used(item, unknowns) == (u,):
        return solve_item(s, 0, i, u, ctx)
    found = solved_for(item, u, unknowns)
    if found is None:
        return False
    solved, a = found
    items = items_of(s.current)
    items[i] = solved
    key = "sys-solve-for-one" if abs(a) == 1 else "sys-solve-for"
    s.go(from_cases([items]), "sys.solve_for", key, {"equation": item, "u": u, "c": num(a)})
    return True


def _all_empty(s: Steps, i: int) -> bool:
    return all(is_empty(c[i]) for c in cases_of(s.current))


def _split(s: Steps, i: int, u: Sym) -> None:
    """One case for each value of ``u`` in item ``i``."""
    cases = cases_of(s.current)
    if not any(isinstance(c[i], Or) for c in cases):
        return
    new: list[list[Expr]] = []
    for c in cases:
        item = c[i]
        values = item.items if isinstance(item, Or) else (item,)
        new.extend([*c[:i], v, *c[i + 1 :]] for v in values)
    s.go(from_cases(new), "sys.cases", "sys-cases", {"u": u, "n": len(new)})


def _put_in(s: Steps, i: int, j: int, u: Sym, unknowns: tuple[Sym, ...]) -> bool:
    """Replace ``u`` in item ``j`` by its value from item ``i``, in every
    case. When that gives item ``j`` a value (``y = 2 + 1``: back
    substitution), the values are then worked out."""
    original = cases_of(s.current)
    cases = cases_of(s.current)
    changed: list[int] = []
    for n, c in enumerate(cases):
        solved = c[i]
        if isinstance(solved, In) and solved.set == REALS:
            continue  # u is free: the other unknown is given in terms of it
        if not is_solved_for(solved, u):
            return False
        if u in c[j].free_symbols():
            c[j] = substitute(c[j], {u: inserted(solved.rhs)})
            changed.append(n)
    if not changed:
        return True
    first = original[changed[0]]
    back = all(_has_value(cases[n][j], unknowns) for n in changed)
    params: dict[str, Param] = {"u": u, "equation": first[j]}
    given = first[i]
    if len(cases) == 1 and isinstance(given, Eq):
        params |= {"value": given.rhs, "solved": given}
        key = "sys-back-substitute" if back else "sys-substitute"
    else:
        key = "sys-back-substitute-cases" if back else "sys-substitute-cases"
    rule = "sys.back_substitute" if back else "sys.substitute"
    s.go(from_cases(cases), rule, key, params)
    return not back or _work_out(s, j, changed, unknowns)


def _has_value(item: Expr, unknowns: tuple[Sym, ...]) -> bool:
    """``u = a`` with a number ``a``."""
    return isinstance(item, Eq) and item.lhs in unknowns and not used(item.rhs, unknowns)


def _work_out(s: Steps, j: int, changed: Sequence[int], unknowns: tuple[Sym, ...]) -> bool:
    """Work out the values of item ``j`` in the cases changed."""
    worked = cases_of(s.current)
    for n in changed:
        item = worked[n][j]
        if not isinstance(item, Eq) or used(item.rhs, unknowns):
            continue
        value = simplified(item.rhs)
        if value is None:
            return False
        worked[n][j] = Eq(item.lhs, value)
    if worked != cases_of(s.current):
        s.go(from_cases(worked), "sys.simplify", "sys-simplify", level=Level.MINOR)
    return True


def _drop_empty(s: Steps, j: int, w: Sym, unknowns: tuple[Sym, ...]) -> bool:
    """Drop the cases where the equation in ``w`` has no solution; ``False``
    when none is left (the last step then says so)."""
    cases = cases_of(s.current)
    kept = [c for c in cases if not is_empty(c[j])]
    if not kept:
        s.go(no_solution(unknowns), "sys.no_solution", "sys-no-solution", {"u": w})
        return False
    if len(kept) < len(cases):
        s.go(from_cases(kept), "sys.drop_cases", "sys-drop-cases", {"u": w})
    return True


def _order(s: Steps, unknowns: tuple[Sym, ...]) -> None:
    """The items of each case in the unknowns' order, and the cases sorted
    by their values (the first unknown first)."""
    cases = cases_of(s.current)
    ordered = [in_order(c, unknowns) for c in cases]
    if any(o is None for o in ordered):
        return
    new = [o for o in ordered if o is not None]
    keys = [k for k in (point_key(c) for c in new) if k is not None]
    if len(keys) == len(new):
        new = [c for _, c in sorted(zip(keys, new, strict=True), key=lambda kc: kc[0])]
    if new != cases:
        s.go(from_cases(new), "sys.order", "sys-order", level=Level.MINOR)
