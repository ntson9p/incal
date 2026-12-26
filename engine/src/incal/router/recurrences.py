r"""Routing of recurrences (ADR-0019 §2–3, P5.7).

* ``auto`` and ``solve``: one or more recurrences, their first values and a
  condition on the index, in any order: ``a_{n+1} = 2a_n + 1,\ a_0 = 0``,
  ``a_{n+1} = a_n + b_n,\ b_{n+1} = a_n``, ``T(n) = 2T(n/2) + n,\ n \ge 2``. Kind
  ``recurrence``: the closed form. Conditions on other letters (``a \ne b``) go along with it.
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
from incal.ir.sequences import CALL, element, elements, is_element
from incal.ir.subst import substitute
from incal.ir.transforms import BRACKETS
from incal.router import conditions
from incal.router.problem import Problem, RouteError
from incal.verify.evaluate import exact_value
from incal.verify.given import RELATIONS, inside, never_together, signs, with_signs
from incal.verify.recurrences import Initial, Recurrence, shift

TASKS: Final = ("generating_function",)
BY_TRANSFORM: Final = ("z_transform",)
"""Tasks that name a method for a recurrence"""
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
    if task not in ("auto", "solve", *TASKS, *BY_TRANSFORM):
        raise RouteError(
            "route-recurrence-task",
            "a sequence takes the task auto or solve (its closed form), generating_function or "
            "z_transform",
        )
    expr = _as_elements(expr)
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
    items, known = _with_known_letters(_items(expr), n)
    relations: list[Eq] = []
    given: list[Initial] = []
    least: int | None = None
    positive = False
    for item in items:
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
    if task not in TASKS and (task in BY_TRANSFORM or _in_brackets(relations)):
        relations = _with_inputs(relations, n)
    names = tuple(dict.fromkeys(e.fn for eq in relations for e in elements(eq)))
    names, inputs = _unknown_first(relations, names) if task not in TASKS else (names, ())
    _check_values(names, given)
    if any(s.name in (*names, *inputs) for eq in relations for s in eq.free_symbols()):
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
    square = any(BRACKETS in e.hints() for eq in relations for e in elements(eq))
    rec = Recurrence(
        names, n, tuple(relations), tuple(given), start, base, call, positive, square, inputs
    )
    kind = "generating" if task in TASKS else "recurrence"
    if kind == "generating" and known:
        raise _form()
    if kind == "generating" and (len(names) > 1 or base > 1):
        raise RouteError(
            "route-generating-form", "a generating function belongs to one sequence a_0, a_1, …"
        )
    goal = relations[0]
    shown = expr if expr != goal else None
    return Problem(task, goal, n, kind=kind, shown=shown, given=known, recurrence=rec)


def _with_known_letters(items: tuple[Expr, ...], n: Sym) -> tuple[list[Expr], tuple[Expr, ...]]:
    """The items without the conditions on other letters, and these conditions: ``a \\ne b``.
    Letters with a known sign are positive or negative letters."""
    written = conditions.for_each_letter(items)  # r, c > 0

    def is_condition(c: Expr) -> bool:
        parts = c.items if isinstance(c, And) else (c,)
        return all(isinstance(p, RELATIONS) for p in parts) and c.free_of(n) and not elements(c)

    said = [c for c in written if is_condition(c)]
    if not said:
        return list(items), ()
    given = conditions.read(said)
    if given is None:
        raise _form()
    given = inside(given)
    if never_together(given):
        raise RouteError("route-conditions-never", "the conditions do not hold together")
    known = signs(given)
    rest = [with_signs(c, known) for c in written if c not in said]
    return rest, tuple(with_signs(c, known) for c in given)


def is_recurrence(expr: Expr) -> bool:
    """An equation with two elements of one sequence: ``y[n+1] = 2y[n]``"""
    for item in _items(_as_elements(expr)):
        if isinstance(item, Eq):
            found = elements(item)
            if any(a.fn == b.fn and a.args != b.args for a in found for b in found):
                return True
    return False


def is_definition(expr: Expr) -> bool:
    """``y[n] = x[n] + x[n-1]``: one element of ``y`` alone, so ``y`` is what stands on the
    right, and nothing follows from earlier elements"""
    items = _items(_as_elements(expr))
    if len(items) != 1 or not isinstance(items[0], Eq):
        return False
    y, body = items[0].lhs, items[0].rhs
    return (
        is_element(y)
        and isinstance(y, Apply)
        and isinstance(y.args[0], Sym)
        and all(x.fn != y.fn for x in elements(body))
    )


def by_transform(rec: Recurrence) -> bool:
    """Only the Z transform solves it: an input ``x[n]``, or steps and impulses"""
    return bool(rec.inputs) or any(
        isinstance(e, Apply) and e.fn in ("step", "impulse")
        for eq in rec.equations
        for _, e in eq.walk()
    )


def _as_elements(e: Expr) -> Expr:
    """``y[0]`` and ``y(0)`` in a problem with ``y[n]`` are elements too."""
    names = {x.fn for x in elements(e)} | {
        x.fn
        for _, x in e.walk()
        if isinstance(x, Apply) and not x.is_known and BRACKETS in x.hints()
    }

    def read(x: Expr) -> Expr:
        kids = x.children()
        new = tuple(read(c) for c in kids)
        if any(a is not b for a, b in zip(new, kids, strict=True)):  # equal, but other hints
            x = x.rebuild(new)
        if isinstance(x, Apply) and x.fn in names and len(x.args) == 1 and not is_element(x):
            return element(x.fn, x.args[0], call=True, square=BRACKETS in x.hints())
        return x

    return read(e) if names else e


def _in_brackets(relations: list[Eq]) -> bool:
    return any(BRACKETS in e.hints() for eq in relations for e in elements(eq))


def _with_inputs(relations: list[Eq], n: Sym) -> list[Eq]:
    r"""``y[n] - y[n-1] = u[n]`` for ``y[n] - y[n-1] = x[n],\ x[n] = u[n]``"""
    formulas = {
        eq.lhs.fn: eq.rhs
        for eq in relations
        if isinstance(eq.lhs, Apply) and eq.lhs.args == (n,) and not elements(eq.rhs)
    }
    rest = [eq for eq in relations if not (isinstance(eq.lhs, Apply) and eq.lhs.fn in formulas)]
    if not formulas or len(rest) != 1:
        return relations
    put: dict[Expr, Expr] = {
        e: substitute(formulas[e.fn], {n: e.args[0]}) for e in elements(rest[0]) if e.fn in formulas
    }
    return [Eq(substitute(rest[0].lhs, put), substitute(rest[0].rhs, put))]


def _unknown_first(
    relations: list[Eq], names: tuple[str, ...]
) -> tuple[tuple[str, ...], tuple[str, ...]]:
    """``y`` and the input ``x`` of ``y[n] - y[n-1] = x[n]``: one equation gives one
    sequence, the first one with two different indices."""
    if len(relations) != 1 or len(names) == 1:
        return names, ()
    found = elements(relations[0])
    for name in names:
        if len({e.args for e in found if e.fn == name}) > 1:
            return (name,), tuple(x for x in names if x != name)
    return names, ()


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


__all__ = [
    "BY_TRANSFORM",
    "TASKS",
    "by_transform",
    "has_elements",
    "is_recurrence",
    "recurrence_problem",
]
