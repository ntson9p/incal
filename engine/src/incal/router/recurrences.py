r"""Routing of recurrences (ADR-0019 §2–3, P5.7).

* ``auto`` and ``solve``: one or more recurrences, their first values and a
  condition on the index, in any order: ``a_{n+1} = 2a_n + 1,\ a_0 = 0``,
  ``a_{n+1} = a_n + b_n,\ b_{n+1} = a_n``, ``T(n) = 2T(n/2) + n,\ n \ge 2``. Kind
  ``recurrence``: the closed form.
* ``generating_function``: the same with one sequence, or its formula
  (``a_n = n^2``). Kind ``generating``: ``G(x) = \sum a_n x^n``.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Final

from incal.ir.build import sub
from incal.ir.nodes import (
    And,
    Apply,
    At,
    BigOperator,
    Bounds,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Ge,
    Gt,
    Integral,
    Le,
    Limit,
    Lt,
    Sum,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import CALL, elements
from incal.ir.subst import substitute
from incal.router.problem import Problem, RouteError
from incal.verify.evaluate import exact_value
from incal.verify.recurrences import Initial, Recurrence, shift

TASKS: Final = ("generating_function",)
MAX_SHIFT: Final = 12
"""The highest order of a recurrence."""
MAX_PLACE: Final = 60
"""The largest index of a first value."""
MAX_BASE: Final = 12

_CALCULUS: Final = (Derivative, At, Bounds, Integral, Limit, BigOperator, Claim)


def has_elements(expr: Expr) -> bool:
    """An element of a sequence, ``a_{n+1}``, stands in the input."""
    return bool(elements(expr))


def recurrence_problem(expr: Expr, task: str) -> Problem:
    """The recurrences in ``expr`` with their first values."""
    if task not in ("auto", "solve", *TASKS):
        raise RouteError(
            "route-recurrence-task",
            "a sequence takes the task auto or solve (its closed form) or generating_function",
        )
    sums = [e for _, e in expr.walk() if isinstance(e, _CALCULUS)]
    if task in TASKS:  # a_n = \sum_{k=1}^{n} \frac{1}{k} is a formula
        sums = [e for e in sums if not isinstance(e, Sum) or e.is_infinite or elements(e)]
    if sums:
        raise RouteError(
            "route-recurrence-calculus",
            "a_n inside a sum, a limit, a derivative or an integral is not supported yet",
        )
    if any(isinstance(n, Const) and n.kind is ConstKind.I for _, n in expr.walk()):
        raise RouteError(
            "route-recurrence-real", "recurrences with complex numbers are not supported yet"
        )
    n = _index(expr)
    relations: list[Eq] = []
    given: list[Initial] = []
    least: int | None = None
    positive = False
    for item in _items(expr):
        if isinstance(item, Apply) and item.args == (n,):  # "…, a_n": what is asked for
            continue
        if _is_positive(item, n):
            positive = True
            continue
        bound = _least(item, n)
        if bound is not None:
            least = bound if least is None else max(least, bound)
        elif isinstance(item, Eq) and elements(item):
            first = _first_value(item)
            if first is None:
                relations.append(item)
            else:
                given.append(first)
        else:
            raise _form()
    if not relations:
        raise _form()
    for eq in relations:
        if all(e.args[0].free_of(n) for e in elements(eq)):
            raise _form()
    names = tuple(dict.fromkeys(e.fn for eq in relations for e in elements(eq)))
    _check_values(names, given)
    if any(s.name in names for eq in relations for s in eq.free_symbols()):
        raise RouteError(
            "route-recurrence-letter", "a sequence and a number are written with the same letter"
        )
    base = _base(relations, n)
    explicit = all(len({e.args for e in elements(eq)}) == 1 for eq in relations)
    if explicit and task not in TASKS:
        raise RouteError(
            "route-recurrence-explicit",
            "this is not a recurrence: every element has the same index",
        )
    if len(relations) != len(names):
        raise RouteError("route-recurrence-count", "each sequence needs one recurrence of its own")
    call = any(CALL in e.hints() for eq in relations for e in elements(eq))
    start = _start(relations, n, given, least, base)
    rec = Recurrence(names, n, tuple(relations), tuple(given), start, base, call, positive)
    kind = "generating" if task in TASKS else "recurrence"
    if kind == "generating" and (len(names) > 1 or base > 1):
        raise RouteError(
            "route-generating-form", "a generating function belongs to one sequence a_0, a_1, …"
        )
    goal = relations[0]
    shown = expr if expr != goal else None
    return Problem(task, goal, n, kind=kind, shown=shown, recurrence=rec)


def _form() -> RouteError:
    return RouteError(
        "route-recurrence-form",
        "write a recurrence and its first values, for example a_{n+1}=2a_n+1, a_0=0",
    )


def _items(expr: Expr) -> tuple[Expr, ...]:
    listed = isinstance(expr, Tuple) and "bare" in expr.hints()
    if listed or (isinstance(expr, And) and "system" in expr.hints()):
        return expr.children()
    return (expr,)


def _index(expr: Expr) -> Sym:
    """The one letter in the indices."""
    letters = {s for e in elements(expr) for s in e.args[0].free_symbols()}
    if len(letters) != 1:
        raise RouteError(
            "route-recurrence-index",
            "the indices of a recurrence have one letter: a_{n+1}, a_n",
        )
    (n,) = letters
    return n


def _is_positive(item: Expr, n: Sym) -> bool:
    """``a_n > 0``, ``a_n \\ge 0``"""
    if isinstance(item, (Lt, Le)):
        item = (Gt if isinstance(item, Lt) else Ge)(item.rhs, item.lhs)
    if not isinstance(item, (Gt, Ge)) or rational_value(item.rhs) != 0:
        return False
    return isinstance(item.lhs, Apply) and elements(item.lhs) == (item.lhs,)


def _least(item: Expr, n: Sym) -> int | None:
    """``k`` for ``n \\ge k``, ``n > k - 1`` and the same the other way
    round."""
    if isinstance(item, (Le, Lt)):
        item = (Ge if isinstance(item, Le) else Gt)(item.rhs, item.lhs)
    if not isinstance(item, (Ge, Gt)) or item.lhs != n:
        return None
    q = rational_value(item.rhs)
    if q is None or abs(q) > MAX_PLACE:
        return None
    return -int(-q // 1) if isinstance(item, Ge) else int(q // 1) + 1


def _first_value(item: Eq) -> Initial | None:
    """``a_0 = 1`` or ``1 = a_0``."""
    for x, value in ((item.lhs, item.rhs), (item.rhs, item.lhs)):
        if isinstance(x, Apply) and elements(x) == (x,) and not elements(value):
            q = rational_value(x.args[0])
            if q is None:
                return None
            if q.denominator != 1 or abs(q) > MAX_PLACE:
                raise RouteError(
                    "route-recurrence-place",
                    f"the index of a first value is a whole number up to {MAX_PLACE}",
                )
            return Initial(x.fn, int(q), value)
    return None


def _check_values(names: tuple[str, ...], given: list[Initial]) -> None:
    if any(i.name not in names for i in given):
        raise _form()
    if len({(i.name, i.place) for i in given}) != len(given):
        raise RouteError("route-recurrence-twice", "a first value is given twice")


def _base(relations: list[Eq], n: Sym) -> int:
    """1 for the indices ``n + j``, or ``b`` for ``n`` and ``\\frac{n}{b}``."""
    found = [_line(e, n) for eq in relations for e in elements(eq)]
    if all(line is not None and line[0] == 1 and line[1].denominator == 1 for line in found):
        places = [int(line[1]) for line in found if line is not None]
        if max(places) - min(places) > MAX_SHIFT:
            raise RouteError(
                "route-recurrence-order", f"the order of a recurrence is at most {MAX_SHIFT}"
            )
        return 1
    slopes = {line[0] for line in found if line is not None and line[1] == 0} - {Fraction(1)}
    if None not in found and len(relations) == 1 and len(slopes) == 1:
        (slope,) = slopes
        b = 1 / slope
        if (
            b.denominator == 1
            and 2 <= b <= MAX_BASE
            and all(line and not line[1] for line in found)
        ):
            return int(b)
    raise RouteError(
        "route-recurrence-shift",
        "the indices are n plus a whole number, or n and n/b, as in T(n)=2T(n/2)+n",
    )


def _line(e: Apply, n: Sym) -> tuple[Fraction, Fraction] | None:
    """``(\\alpha, \\beta)`` for the index ``\\alpha n + \\beta``."""
    values = [exact_value(e.args[0], {n: Fraction(k)}) for k in (0, 1, 2, 5)]
    if any(v is None for v in values):
        return None
    a, b, c, d = (v for v in values if v is not None)
    slope = b - a
    if c - b != slope or d - c != 3 * slope:
        return None
    return slope, a


def _start(relations: list[Eq], n: Sym, given: list[Initial], least: int | None, base: int) -> int:
    """The smallest index that the relations speak about: from the condition
    on ``n``, else the first of the given values, else the first one from which
    on the relations have values."""
    if base > 1:
        places = [i.place for i in given]
        if any(p < 1 for p in places) or len(places) > 1:
            raise RouteError("route-recurrence-power", "T(n)=2T(n/2)+n takes one first value, T(1)")
        return places[0] if places else 1
    lowest = min(shift(e, n) for eq in relations for e in elements(eq))
    if least is not None:
        if any(i.place < least + lowest for i in given):
            raise RouteError(
                "route-recurrence-range", "a first value stands before the recurrence begins"
            )
        return least + lowest
    if given:
        return min(i.place for i in given)
    return next((s for s in range(4) if _has_values(relations, n, s - lowest)), 0)


def _has_values(relations: list[Eq], n: Sym, first: int) -> bool:
    """Every coefficient has a value, not 0, at ``n = first``: ``a_{n+1} = n
    a_n`` is solved from ``n = 1`` on."""
    for eq in relations:
        found = elements(eq)
        for k in range(first, first + 3):
            values = [_at(eq, found, n, k, j) for j in range(-1, len(found))]
            if any(v is None for v in values) or any(v == values[0] for v in values[1:]):
                return False
    return True


def _at(eq: Eq, found: tuple[Apply, ...], n: Sym, k: int, raised: int) -> Fraction | None:
    """The difference of the sides at ``n = k`` for some elements, one of them
    raised by 1; 0 stands for a value that is not rational."""
    names: dict[Expr, Expr] = {e: Sym(f"v#{i}") for i, e in enumerate(found)}
    env = {Sym(f"v#{i}"): Fraction(7 + 3 * i + int(i == raised)) for i in range(len(found))}
    env[n] = Fraction(k)
    return exact_value(substitute(sub(eq.lhs, eq.rhs), names), env)


__all__ = ["TASKS", "has_elements", "recurrence_problem"]
