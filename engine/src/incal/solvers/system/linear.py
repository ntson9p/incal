r"""Linear systems by elimination (ADR-0017 §6, the teacher's pick).

Two equations in two unknowns without an easy unknown to substitute: the
equations are multiplied by small whole numbers so that the terms in one
unknown are opposite (or equal), and adding (or subtracting) them leaves
an equation in the other unknown. Its value goes back into the first
equation.

Three or more equations, or unknowns: Gaussian elimination on the rows,
whole numbers throughout. For each unknown in turn, an equation where it
has the simplest coefficient (``1`` or ``-1`` if there is one) goes on
top, and the unknown is removed from every equation below it
(``R_3 \to R_3 - 2R_1``). An equation that becomes ``0 = 0`` is dropped;
one that becomes ``0 = c`` with ``c \ne 0`` shows there is no solution.
Then back substitution from the last equation up. Unknowns that start no
equation are free: the others are given in terms of them.

Before eliminating, the equations are written with the unknowns lined up
on the left and whole-number coefficients.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction

from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param
from incal.ir.build import num
from incal.ir.nodes import REALS, Add, Eq, Expr, In, Int, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.equation.common import Steps
from incal.solvers.system.common import (
    Row,
    SystemSteps,
    inserted,
    is_value,
    items_of,
    linear,
    listed,
    no_solution,
    row_equation,
    solve_item,
    solved_for,
    solved_from_row,
    system,
    used,
)


def by_elimination(goal: Expr, unknowns: tuple[Sym, ...], ctx: Context) -> Derivation | None:
    """Two linear equations in two unknowns: eliminate one unknown by adding
    or subtracting multiples of the equations."""
    s = SystemSteps(goal)
    rows = _prepare(s, unknowns)
    if rows is None or len(rows) != 2 or any(r.is_zero() for r in rows):
        return None
    first, second = rows
    k = _column(first, second)
    if k is None:
        return None
    u = unknowns[k]
    a, b = first.coefs[k], second.coefs[k]
    g = math.lcm(abs(a.numerator), abs(b.numerator))
    m1, m2 = Fraction(g) / abs(a), Fraction(g) / abs(b)
    opposite = (a > 0) != (b > 0)
    combined = second.scaled(m2).plus(first.scaled(m1 if opposite else -m1))
    # subtract the other way round when that makes the first coefficient positive
    reverse = not opposite and next((c < 0 for c in combined.coefs if c != 0), False)
    if reverse:
        combined = combined.scaled(Fraction(-1))
    result = row_equation(combined, unknowns)
    items = items_of(s.current)
    key, params = elimination_text(
        items,
        (row_equation(first.scaled(m1), unknowns), row_equation(second.scaled(m2), unknowns)),
        multipliers=(m1, m2),
        opposite=opposite,
        u=u,
        result=result,
        reverse=reverse,
    )
    s.go(system([items[0], result]), "sys.eliminate", key, params)
    if combined.is_zero():
        if combined.const != 0:
            s.go(
                no_solution(unknowns),
                "sys.contradiction",
                "sys-contradiction",
                {"i": 2, "equation": result},
            )
            return s.derivation()
        s.go(items[0], "sys.drop_identity", "sys-drop-identity", {"i": 2})
        return _one_left(s, first, unknowns)
    (w,) = used(result, unknowns)
    if not solve_item(s, 0, 1, w, ctx):
        return None
    solved = items_of(s.current)[1]
    if not isinstance(solved, Eq):
        return None
    top = items_of(s.current)[0]
    after = substitute(top, {w: inserted(solved.rhs)})
    s.go(
        system([after, solved]),
        "sys.back_substitute",
        "sys-back-substitute",
        {"u": w, "equation": top, "solved": solved},
    )
    (v,) = used(after, unknowns)
    if not solve_item(s, 0, 0, v, ctx):
        return None
    _order(s, unknowns)
    return s.derivation()


def elimination_text(
    items: Sequence[Expr],
    scaled: tuple[Expr, Expr],
    *,
    multipliers: tuple[Fraction, Fraction],
    opposite: bool,
    u: Sym,
    result: Expr,
    reason: bool = True,
    reverse: bool = False,
) -> tuple[str, dict[str, Param]]:
    """The message of an elimination step: the second equation times
    ``m2``, plus (``opposite``) or minus the first times ``m1``, gives
    ``result`` (with ``reverse``, the second is subtracted from the first).
    ``reason`` says why elimination (no coefficient ``±1``)."""
    if reverse:
        items, scaled = (items[1], items[0]), (scaled[1], scaled[0])
        multipliers = (multipliers[1], multipliers[0])
    m1, m2 = multipliers
    params: dict[str, Param] = {"u": u, "result": result}
    verb = "add" if opposite else "subtract"
    prefix = "sys-eliminate" if reason else "sys-eliminate-powers"
    if m1 == 1 and m2 == 1:
        return f"sys-eliminate-{verb}", params | {"first": items[0], "second": items[1]}
    if m1 == 1 or m2 == 1:
        first_scaled = m2 == 1
        params |= {
            "scaled": items[0] if first_scaled else items[1],
            "k": num(m1 if first_scaled else m2),
            "new": scaled[0] if first_scaled else scaled[1],
            "other": items[1] if first_scaled else items[0],
        }
        return f"{prefix}-scale-one-{verb}{'' if first_scaled else '-second'}", params
    params |= {
        "first": items[0],
        "second": items[1],
        "a": num(m1),
        "b": num(m2),
        "scaled1": scaled[0],
        "scaled2": scaled[1],
    }
    return f"{prefix}-scale-{verb}", params


def _column(first: Row, second: Row) -> int | None:
    """The unknown to eliminate, among those in both equations: the
    smallest common multiple of its two coefficients, opposite signs
    (adding) before equal ones, then the first unknown."""

    def cost(k: int) -> tuple[int, int, int]:
        a, b = first.coefs[k], second.coefs[k]
        return (math.lcm(abs(a.numerator), abs(b.numerator)), 0 if (a > 0) != (b > 0) else 1, k)

    both = [k for k in range(len(first.coefs)) if first.coefs[k] and second.coefs[k]]
    return min(both, key=cost) if both else None


def _one_left(s: Steps, row: Row, unknowns: tuple[Sym, ...]) -> Derivation:
    """A single equation left: solve it for its first unknown; the others
    are free."""
    k = next(i for i, c in enumerate(row.coefs) if c != 0)
    u = unknowns[k]
    item = s.current
    solved = solved_from_row(row, u, unknowns)
    if solved != item:
        key = "sys-solve-for-one" if abs(row.coefs[k]) == 1 else "sys-solve-for"
        s.go(solved, "sys.solve_for", key, {"equation": item, "u": u, "c": num(row.coefs[k])})
    _free(s, unknowns)
    return s.derivation()


def by_rows(goal: Expr, unknowns: tuple[Sym, ...], ctx: Context) -> Derivation | None:
    """Gaussian elimination on the rows, then back substitution."""
    s = SystemSteps(goal)
    prepared = _prepare(s, unknowns)
    if prepared is None:
        return None
    kept = _drop_trivial(s, prepared, unknowns)
    if kept is None:
        return s.derivation()
    rows: list[Row] = kept
    pivots: list[int] = []
    r = 0
    for col in range(len(unknowns)):
        if r >= len(rows):
            break
        candidates = [j for j in range(r, len(rows)) if rows[j].coefs[col] != 0]
        if not candidates:
            continue
        ones = [j for j in candidates if abs(rows[j].coefs[col]) == 1]
        pick = ones[0] if ones else min(candidates, key=lambda j: (abs(rows[j].coefs[col]), j))
        if pick != r:
            rows[r], rows[pick] = rows[pick], rows[r]
            s.go(
                _equations(rows, unknowns),
                "sys.swap",
                "sys-swap",
                {"i": r + 1, "j": pick + 1, "u": unknowns[col]},
                level=Level.MINOR,
            )
        j = r + 1
        while j < len(rows):
            if rows[j].coefs[col] == 0:
                j += 1
                continue
            found = _eliminate(s, rows, r, j, col, unknowns=unknowns)
            if found is None:  # no solution: the last step says so
                return s.derivation()
            rows, dropped = found
            if not dropped:
                j += 1
        pivots.append(col)
        r += 1
    return _back_substitution(s, pivots, unknowns, ctx)


def _prepare(s: Steps, unknowns: tuple[Sym, ...]) -> list[Row] | None:
    """Every equation as ``a x + b y = c`` with whole numbers: first the
    unknowns lined up on the left (an equation lined up already, such as
    ``0.2x + 0.3y = 1.3``, stays as it is written), then each equation with
    fractions or decimals multiplied by the least common denominator."""
    items = items_of(s.current)
    read = [linear(i, unknowns) for i in items]
    if any(r is None for r in read):
        return None
    rows = [r for r in read if r is not None]
    shown = [
        i
        if i == row_equation(r, unknowns) or (not r.is_whole() and _lined_up(i, unknowns))
        else row_equation(r, unknowns)
        for i, r in zip(items, rows, strict=True)
    ]
    if shown != items:
        s.go(system(shown), "sys.standard_form", "sys-standard-form", level=Level.MINOR)
    for i, row in enumerate(rows):
        if row.is_whole():
            continue
        m = row.denominators()
        rows[i] = row.scaled(Fraction(m))
        before = shown[i]
        shown[i] = row_equation(rows[i], unknowns)
        s.go(
            system(shown),
            "sys.whole_numbers",
            "sys-whole-numbers",
            {"equation": before, "c": num(m)},
            level=Level.MINOR,
        )
    return rows


def _lined_up(e: Expr, unknowns: tuple[Sym, ...]) -> bool:
    """``a x + b y = c``: on the left one term for each unknown, in order,
    each a number times the unknown; on the right a number."""
    if not isinstance(e, Eq) or e.rhs.free_symbols() or rational_value(e.rhs) is None:
        return False
    terms = e.lhs.terms if isinstance(e.lhs, Add) else (e.lhs,)
    last = -1
    for t in terms:
        present = used(t, unknowns)
        if len(present) != 1:
            return False
        k = unknowns.index(present[0])
        row = linear(Eq(t, Int(0)), unknowns)
        if k <= last or row is None or row.const != 0 or not row.coefs[k]:
            return False
        last = k
    return True


def _drop_trivial(s: Steps, rows: list[Row], unknowns: tuple[Sym, ...]) -> list[Row] | None:
    """Drop equations ``0 = 0``; ``None`` after a step to no solution when one
    reads ``0 = c``."""
    j = 0
    while j < len(rows):
        if rows[j].is_zero():
            if rows[j].const != 0:
                equation = row_equation(rows[j], unknowns)
                s.go(
                    no_solution(unknowns),
                    "sys.contradiction",
                    "sys-contradiction",
                    {"i": j + 1, "equation": equation},
                )
                return None
            if len(rows) == 1:
                return rows
            del rows[j]
            s.go(_equations(rows, unknowns), "sys.drop_identity", "sys-drop-identity", {"i": j + 1})
            continue
        j += 1
    return rows


def _eliminate(
    s: Steps, rows: list[Row], r: int, j: int, col: int, *, unknowns: tuple[Sym, ...]
) -> tuple[list[Row], bool] | None:
    """``R_j \\to m R_j - k R_r`` with the smallest whole numbers that remove
    the unknown of column ``col`` from row ``j``; then a common factor is
    divided out, or the row dropped (``0 = 0``; the flag says so). ``None``
    after a step to no solution (``0 = c``)."""
    p, a = rows[r].coefs[col], rows[j].coefs[col]
    g = math.gcd(p.numerator, a.numerator)
    m, k = Fraction(p.numerator // g), Fraction(a.numerator // g)
    if m < 0:
        m, k = -m, -k
    rows = list(rows)
    rows[j] = rows[j].scaled(m).plus(rows[r].scaled(-k))
    verb = "subtract" if k > 0 else "add"
    key = f"sys-row-{'scale-' if m != 1 else ''}{verb}{'-one' if abs(k) == 1 else ''}"
    params: dict[str, Param] = {
        "i": r + 1,
        "j": j + 1,
        "u": unknowns[col],
        "k": num(abs(k)),
        "p": num(m),
    }
    s.go(_equations(rows, unknowns), "sys.eliminate_row", key, params)
    if rows[j].is_zero():
        if rows[j].const != 0:
            equation = row_equation(rows[j], unknowns)
            s.go(
                no_solution(unknowns),
                "sys.contradiction",
                "sys-contradiction",
                {"i": j + 1, "equation": equation},
            )
            return None
        del rows[j]
        s.go(_equations(rows, unknowns), "sys.drop_identity", "sys-drop-identity", {"i": j + 1})
        return rows, True
    factor = rows[j].common_factor()
    if factor > 1:
        # a negative first coefficient becomes positive at the same time
        lead = next(c for c in rows[j].coefs if c != 0)
        d = Fraction(-factor if lead < 0 else factor)
        rows[j] = rows[j].scaled(1 / d)
        s.go(
            _equations(rows, unknowns),
            "sys.divide_row",
            "sys-divide-row",
            {"i": j + 1, "g": num(factor), "d": num(d)},
            level=Level.MINOR,
        )
    return rows, False


def _back_substitution(
    s: Steps, pivots: list[int], unknowns: tuple[Sym, ...], ctx: Context
) -> Derivation | None:
    """From the last equation up: solve it for its first unknown, then put
    that value into the equations above."""
    for r in range(len(pivots) - 1, -1, -1):
        u = unknowns[pivots[r]]
        item = items_of(s.current)[r]
        if not is_value(item, u, unknowns):
            if used(item, unknowns) == (u,):
                if not solve_item(s, 0, r, u, ctx):
                    return None
            else:
                found = solved_for(item, u, unknowns)
                if found is None:
                    return None
                solved, c = found
                items = items_of(s.current)
                items[r] = solved
                key = "sys-solve-for-one" if abs(c) == 1 else "sys-solve-for"
                s.go(system(items), "sys.solve_for", key, {"equation": item, "u": u, "c": num(c)})
        items = items_of(s.current)
        solved_item = items[r]
        if not isinstance(solved_item, Eq):
            return None
        above = [q for q in range(r) if u in items[q].free_symbols()]
        if not above:
            continue
        before = list(items)
        for q in above:
            items[q] = substitute(items[q], {u: inserted(solved_item.rhs)})
        params: dict[str, Param] = {"u": u, "solved": solved_item}
        if len(above) == 1:
            params["equation"] = before[above[0]]
            s.go(system(items), "sys.back_substitute", "sys-back-substitute", params)
        else:
            s.go(system(items), "sys.back_substitute", "sys-back-substitute-all", params)
    _free(s, unknowns)
    return s.derivation()


def _free(s: Steps, unknowns: tuple[Sym, ...]) -> None:
    """Add ``u \\in \\mathbb{R}`` for each unknown no equation gives."""
    items = items_of(s.current)
    given = {i.lhs for i in items if isinstance(i, Eq)}
    free = [u for u in unknowns if u not in given]
    if not free:
        return
    keyed: dict[Sym, Expr] = {
        i.lhs: i for i in items if isinstance(i, Eq) and isinstance(i.lhs, Sym)
    }
    ordered = [keyed[u] if u in keyed else In(u, REALS) for u in unknowns]
    key = "sys-free" if len(free) == 1 else "sys-free-several"
    s.go(system(ordered), "sys.free", key, {"free": listed(free)})


def _order(s: Steps, unknowns: tuple[Sym, ...]) -> None:
    items = items_of(s.current)
    keyed = {i.lhs: i for i in items if isinstance(i, Eq) and isinstance(i.lhs, Sym)}
    if len(keyed) != len(items):
        return
    ordered = [keyed[u] for u in unknowns if u in keyed]
    if ordered != items:
        s.go(system(ordered), "sys.order", "sys-order", level=Level.MINOR)


def _equations(rows: list[Row], unknowns: tuple[Sym, ...]) -> Expr:
    return system([row_equation(r, unknowns) for r in rows])
