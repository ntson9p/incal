r"""Two equations in two unknowns by substitution (ADR-0017 §6).

One equation gives one unknown, ``u``: it is solved on its own when it
has no other unknown, used as it is when it reads ``u = E`` already, or
else solved for ``u`` when ``u`` appears linearly with a number as its
coefficient (``x + y = 5`` gives ``x = 5 - y``; ``y - x^2 = 1`` gives
``y = x^2 + 1``). Failing those, an equation ``c w^k u = d`` with
``d ≠ 0`` (``xy = 4``) is solved for ``u`` by dividing by ``c w^k``, which
cannot be 0 there: ``w = 0`` would give ``0 = d``. Then:

1. ``u`` is replaced by its value in the other equation, which is left
   with the other unknown ``w`` alone;
2. that equation is solved by the equation methods (their steps inside);
3. several values of ``w`` split the system into cases, one for each;
4. each value of ``w`` is put back into ``u = E`` and worked out.

After a number is put in, a fraction that becomes a number is worked out
(``\\frac{1}{\\frac{1}{3}} + \\frac{1}{y} = 5`` gives ``3 + \\frac{1}{y} = 5``).
:func:`by_substitution_in_turn` does the same for three or more equations,
an unknown at a time.

A case where the equation in ``w`` has no solution is dropped; when every
value of ``w`` works, ``w`` is free and the answer is ``u = E`` with
``w \in \mathbb{R}``.
"""

from __future__ import annotations

from collections.abc import Sequence
from typing import Literal

from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param
from incal.ir.build import num
from incal.ir.nodes import REALS, Eq, Expr, In, Or, Sym
from incal.ir.normal import rational_value
from incal.solvers.equation.common import Steps
from incal.solvers.system.common import (
    SystemSteps,
    cases_of,
    fractions_worked_out,
    from_cases,
    in_order,
    is_empty,
    is_solved_for,
    is_value,
    items_of,
    linear,
    listed,
    no_solution,
    point_key,
    simplified,
    solve_item,
    solved_by_dividing,
    solved_for,
    substituted,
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
                if not linear_only and solved_by_dividing(item, u, unknowns) is not None:
                    ranked.append(((2, 1, i, k), (i, u)))  # y = \frac{4}{x}: after the others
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
    if not _isolate(s, i, u, unknowns, ctx):
        return False
    return finish_isolated(s, i, u, unknowns, ctx)


def finish_isolated(s: Steps, i: int, u: Sym, unknowns: tuple[Sym, ...], ctx: Context) -> bool:
    """:func:`finish` once equation ``i`` gives ``u``: ``u = E``, or the
    values of ``u`` (``x = y \\text{ or } x = 2y``), in every case."""
    j = 1 - i
    (w,) = (v for v in unknowns if v != u)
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
    items = items_of(s.current)
    if found is None:
        divided = solved_by_dividing(item, u, unknowns)
        if divided is None:
            return False
        items[i], c, w, reads = divided
        params: dict[str, Param] = {"equation": item, "u": u, "c": c, "w": w, "zero": reads}
        s.go(from_cases([items]), "sys.solve_for", "sys-solve-for-divide", params)
        return True
    solved, a = found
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
            c[j] = substituted(c[j], u, solved.rhs)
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
    if back:
        return _work_out(s, [(n, j) for n in changed], unknowns)
    _work_out_fractions(s, original, [(n, j) for n in changed], u)
    return True


def _has_value(item: Expr, unknowns: tuple[Sym, ...]) -> bool:
    """``u = a`` with a number ``a``."""
    return isinstance(item, Eq) and item.lhs in unknowns and not used(item.rhs, unknowns)


def _work_out(s: Steps, places: Sequence[tuple[int, int]], unknowns: tuple[Sym, ...]) -> bool:
    """Work out the values at ``places`` (case, item), in one step."""
    worked = cases_of(s.current)
    for n, j in places:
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


def _work_out_fractions(
    s: Steps, before: list[list[Expr]], places: Sequence[tuple[int, int]], u: Sym
) -> None:
    """Work out the fractions that a number put in place of ``u`` made
    numbers (``\\frac{1}{\\frac{1}{3}}`` is ``3``), in one step."""
    worked = cases_of(s.current)
    for n, j in places:
        worked[n][j] = fractions_worked_out(before[n][j], worked[n][j], u)
    if worked != cases_of(s.current):
        s.go(from_cases(worked), "sys.simplify", "sys-simplify", level=Level.MINOR)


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


# -- three or more equations or unknowns --------------------------------------------------------
def by_substitution_in_turn(
    goal: Expr, unknowns: tuple[Sym, ...], ctx: Context
) -> Derivation | None:
    """Steps from a system that is not two equations in two unknowns, and
    not linear, to its solutions, or ``None``: one unknown at a time.

    An equation gives an unknown ``u`` as for two equations (one in ``u``
    alone first, in every case; else, while there is one case, one written
    ``u = E`` or solved for ``u``); its values split the system into cases;
    ``u`` is replaced by its value in the equations not used yet. An
    equation left without unknowns is checked: it holds (and is dropped),
    or its case has no solution. When every unknown has been given, the
    values are put back, from the last unknown found to the first; an
    unknown that no equation gives is free."""
    if len(items_of(goal)) < 2:
        return None
    s = SystemSteps(goal)
    pending = list(range(len(items_of(goal))))
    left = list(unknowns)
    done: list[Choice] = []
    while left and pending:
        choice = _next_choice(s, pending, left)
        if choice is None:
            return None
        i, u = choice
        if not _isolate_each(s, i, u, unknowns, ctx):
            return None
        if not _drop_empty(s, i, u, unknowns):
            return s.derivation()
        _split(s, i, u)
        values = [(n, i) for n, c in enumerate(cases_of(s.current)) if _has_value(c[i], unknowns)]
        if not _work_out(s, values, unknowns):  # z = 2 + 3 from earlier substitutions
            return None
        pending.remove(i)
        left.remove(u)
        done.append((i, u))
        targets = [j for j in pending if _uses(s, j, u)]
        if targets and not _substitute_into(s, i, targets, u, unknowns, back=False):
            return None
        checked = _check_numbers(s, pending, unknowns)
        if checked is None:
            return None
        if checked is False:
            return s.derivation()
        for r in checked:  # the items dropped, last first
            pending = [j - (j > r) for j in pending if j != r]
            done = [(j - (j > r), v) for j, v in done]
    if pending:
        return None
    for k in range(len(done) - 1, -1, -1):
        i, u = done[k]
        targets = [j for j, _ in done[:k] if _uses(s, j, u)]
        if targets and not _substitute_into(s, i, targets, u, unknowns, back=True):
            return None
    if left:
        cases = cases_of(s.current)
        free = [In(v, REALS) for v in left]
        key = "sys-free" if len(left) == 1 else "sys-free-several"
        s.go(from_cases([[*c, *free] for c in cases]), "sys.free", key, {"free": listed(left)})
    _order(s, unknowns)
    return s.derivation()


def _uses(s: Steps, j: int, u: Sym) -> bool:
    return any(u in c[j].free_symbols() for c in cases_of(s.current))


def _next_choice(s: Steps, pending: Sequence[int], left: Sequence[Sym]) -> Choice | None:
    """The equation to use next and the unknown it gives: one in a single
    unknown (in every case) first; with one case, then the choices of two
    equations (:func:`_choices`)."""
    cases = cases_of(s.current)
    remaining = tuple(left)
    for i in pending:
        present = {u for c in cases for u in used(c[i], remaining)}
        if len(present) == 1:
            return i, present.pop()
    if len(cases) != 1:
        return None
    chosen = _choices([cases[0][i] for i in pending], remaining, linear_only=False)
    if not chosen:
        return None
    k, u = chosen[0]
    return pending[k], u


def _isolate_each(s: Steps, i: int, u: Sym, unknowns: tuple[Sym, ...], ctx: Context) -> bool:
    """Bring item ``i`` to ``u = E`` or to the values of ``u`` in every case;
    with several cases, only an equation in ``u`` alone is solved."""
    if len(cases_of(s.current)) == 1:
        return _isolate(s, i, u, unknowns, ctx)
    for case in range(len(cases_of(s.current))):
        item = cases_of(s.current)[case][i]
        if is_solved_for(item, u) or is_value(item, u, unknowns):
            continue
        if used(item, unknowns) != (u,) or not solve_item(s, case, i, u, ctx):
            return False
    return True


def _substitute_into(
    s: Steps, i: int, targets: Sequence[int], u: Sym, unknowns: tuple[Sym, ...], *, back: bool
) -> bool:
    """Replace ``u`` by its value from item ``i`` in the ``targets``, in
    every case, in one step; going ``back``, the values are then worked
    out."""
    original = cases_of(s.current)
    cases = cases_of(s.current)
    places: list[tuple[int, int]] = []
    for n, c in enumerate(cases):
        solved = c[i]
        if isinstance(solved, In) and solved.set == REALS:
            continue  # u is free in this case
        if not is_solved_for(solved, u):
            return False
        for j in targets:
            if u in c[j].free_symbols():
                c[j] = substituted(c[j], u, solved.rhs)
                places.append((n, j))
    if not places:
        return True
    one = len(cases) == 1
    changed = sorted({j for _, j in places})
    params: dict[str, Param] = {"u": u}
    given = original[0][i]
    if one and isinstance(given, Eq):
        params |= {"value": given.rhs, "solved": given}
    if len(changed) == 1:
        n0 = next(n for n, j in places if j == changed[0])
        params["equation"] = original[n0][changed[0]]
    if back:
        valued = all(_has_value(cases[n][j], unknowns) for n, j in places)
        single = len(changed) == 1 and valued
        if one:
            key = "sys-back-substitute" if single else "sys-back-substitute-all"
        else:
            key = "sys-back-substitute-cases" if single else "sys-back-substitute-all-cases"
        s.go(from_cases(cases), "sys.back_substitute", key, params)
        return _work_out(
            s, [p for p in places if _has_value(cases[p[0]][p[1]], unknowns)], unknowns
        )
    if len(changed) == 1:
        alone = all(len(used(cases[n][j], unknowns)) == 1 for n, j in places)
        key = "sys-substitute" if alone else "sys-substitute-in"
    else:
        key = "sys-substitute-others"
    s.go(from_cases(cases), "sys.substitute", key if one else key + "-cases", params)
    return True


def _check_numbers(
    s: Steps, pending: Sequence[int], unknowns: tuple[Sym, ...]
) -> list[int] | Literal[False] | None:
    """Check the items left without an unknown: the cases where one is
    false are dropped (``False`` when none is left, the step saying the
    system has no solution), then the items, which hold, are dropped. The
    indices dropped, last first; ``None`` when an item is without unknowns
    in some cases only, or its truth is not read exactly."""
    cases = cases_of(s.current)
    numbers = [j for j in pending if not any(used(c[j], unknowns) for c in cases)]
    if any(j not in numbers and any(not used(c[j], unknowns) for c in cases) for j in pending):
        return None
    if not numbers:
        return []
    truths = [[_holds(c[j]) for j in numbers] for c in cases]
    if any(t is None for row in truths for t in row):
        return None
    kept = [c for c, row in zip(cases, truths, strict=True) if all(row)]
    first = cases[0][numbers[0]]
    if not kept:
        key = "sys-check-none" if len(cases) == 1 and len(numbers) == 1 else "sys-check-none-cases"
        s.go(no_solution(unknowns), "sys.no_solution", key, {"equation": first})
        return False
    if len(kept) < len(cases):
        s.go(from_cases(kept), "sys.drop_cases", "sys-check-drop-cases")
    one = len(kept) == 1 and len(numbers) == 1
    item = kept[0][numbers[0]]
    params: dict[str, Param] = {}
    if one and isinstance(item, Eq):
        lv, rv = rational_value(item.lhs), rational_value(item.rhs)
        assert lv is not None and rv is not None
        params = {"equation": item, "result": Eq(num(lv), num(rv))}
    dropped = [[x for k, x in enumerate(c) if k not in numbers] for c in kept]
    s.go(from_cases(dropped), "sys.check", "sys-check" if one else "sys-check-cases", params)
    return sorted(numbers, reverse=True)


def _holds(item: Expr) -> bool | None:
    """Whether an equation between two rational numbers holds."""
    if not isinstance(item, Eq):
        return None
    lv, rv = rational_value(item.lhs), rational_value(item.rhs)
    if lv is None or rv is None:
        return None
    return lv == rv
