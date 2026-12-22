r"""Solved inequalities and their interval notation (ADR-0017 §4).

An inequality's answer is ``x \in S``, ``S`` an interval, a finite set, a
union of them, ``\mathbb{R}`` or ``\varnothing``; its alternate form is the
inequality itself (``-2 < x \le 3``, ``x < -2 \text{ or } x \ge 1``).
:func:`set_form` turns a solved inequality into interval notation, its
pieces from left to right (:mod:`.sets`), and :func:`inequality_form`
turns it back.
"""

from __future__ import annotations

from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Eq,
    Expr,
    FiniteSet,
    Ge,
    Gt,
    In,
    Interval,
    Le,
    Lt,
    NamedSet,
    Ne,
    Or,
    SetKind,
    Sym,
    Union,
)
from incal.solvers.inequality import sets
from incal.solvers.inequality.sets import INF, NEG_INF


def is_number(e: Expr) -> bool:
    """A finite number: no symbols, not ``±∞``."""
    return not e.free_symbols() and e not in (INF, NEG_INF)


def is_set_answer(e: Expr, x: Sym) -> bool:
    """``x \\in S`` with ``S`` built from intervals and finite sets of
    numbers, ``\\mathbb{R}`` or ``\\varnothing``."""
    return isinstance(e, In) and e.element == x and _is_number_set(e.set)


def _is_number_set(s: Expr) -> bool:
    if isinstance(s, NamedSet):
        return s.kind is SetKind.REALS
    if isinstance(s, FiniteSet):
        return all(is_number(v) for v in s.items)
    if isinstance(s, Interval):
        return all(not v.free_symbols() for v in (s.lo, s.hi))
    if isinstance(s, Union):
        return all(isinstance(i, (Interval, FiniteSet)) and _is_number_set(i) for i in s.items)
    return False


def set_form(s: Expr, x: Sym) -> Expr | None:
    """``s`` (``x < a``, ``a \\le x < b``, ``x = a``, ``x \\ne a``, ``and`` and
    ``or`` of these, ``x \\in S``) in interval notation, the pieces from
    left to right; ``None`` for any other statement, or when two ends
    cannot be ordered."""
    found = statement_set(s, x)
    return None if found is None else sets.to_answer(found, x)


def statement_set(s: Expr, x: Sym) -> sets.RealSet | None:
    """The numbers ``x`` for which the solved statement ``s`` holds."""
    if isinstance(s, In) and s.element == x:
        return sets.from_set(s.set)
    if isinstance(s, (And, Or)):
        parts = [statement_set(i, x) for i in s.items]
        known = [p for p in parts if p is not None]
        if len(known) < len(parts):
            return None
        return sets.intersect(known) if isinstance(s, And) else sets.unite(known)
    if not isinstance(s, (Eq, Ne, Lt, Le, Gt, Ge)):
        return None
    if s.rhs == x and s.lhs != x:
        s = _MIRRORED[type(s)](s.rhs, s.lhs)
    if s.lhs != x or not is_number(s.rhs):
        return None
    if sets.interval(s.rhs, s.rhs, True, True) is None:
        return None  # not a real number that can be placed
    if isinstance(s, Eq):
        return sets.point(s.rhs)
    if isinstance(s, Ne):
        return sets.without(s.rhs)
    upper = isinstance(s, (Lt, Le))
    return sets.ray(s.rhs, upper, closed=isinstance(s, (Le, Ge)))


_MIRRORED: dict[type, type] = {Eq: Eq, Ne: Ne, Lt: Gt, Gt: Lt, Le: Ge, Ge: Le}


def inequality_form(answer: Expr, x: Sym) -> Expr | None:
    """The inequality an answer ``x \\in S`` stands for (``2 < x \\le 3``,
    ``x < -2 \\text{ or } x \\ge 1``, ``x = 0 \\text{ or } x \\ge 1``);
    ``None`` for ``\\mathbb{R}`` and ``\\varnothing``, which have none."""
    if isinstance(answer, In) and answer.element == x and isinstance(answer.set, Interval):
        return _interval_statement(answer.set, x)  # also with parameters (ADR-0017 §8)
    if not is_set_answer(answer, x):
        return None
    assert isinstance(answer, In)
    s = answer.set
    if s in (REALS, EMPTY_SET):
        return None
    items = s.items if isinstance(s, Union) else (s,)
    parts: list[Expr] = []
    for item in items:
        if isinstance(item, FiniteSet):
            parts.extend(Eq(x, v) for v in item.items)
        else:
            assert isinstance(item, Interval)
            parts.append(_interval_statement(item, x))
    return parts[0] if len(parts) == 1 else Or(tuple(parts))


def _interval_statement(i: Interval, x: Sym) -> Expr:
    low = None if i.lo == NEG_INF else (Lt(i.lo, x) if i.left_open else Le(i.lo, x))
    high = None if i.hi == INF else (Lt(x, i.hi) if i.right_open else Le(x, i.hi))
    if low is not None and high is not None:
        return And((low, high))
    if low is not None:
        return Gt(x, i.lo) if i.left_open else Ge(x, i.lo)
    if high is not None:
        return high
    return In(x, REALS)


__all__ = [
    "INF",
    "NEG_INF",
    "inequality_form",
    "is_number",
    "is_set_answer",
    "set_form",
    "statement_set",
]
