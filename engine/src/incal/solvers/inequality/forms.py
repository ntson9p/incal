r"""Solved inequalities and their interval notation (ADR-0017 §4).

An inequality's answer is ``x \in S``, ``S`` an interval, a finite set, a
union of them, ``\mathbb{R}`` or ``\varnothing``; its alternate form is the
inequality itself (``-2 < x \le 3``, ``x < -2 \text{ or } x \ge 1``).
:func:`set_form` turns a solved inequality into interval notation and
:func:`inequality_form` turns it back. Both keep the pieces in the order
given; the solvers list them from left to right.
"""

from __future__ import annotations

from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Const,
    ConstKind,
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
    Or,
    SetKind,
    Sym,
    Union,
)

INF = Const(ConstKind.INF)
NEG_INF = Const(ConstKind.NEG_INF)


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
    """``s`` (``x < a``, ``a \\le x < b``, ``x = a``, an ``or`` of these, an
    ``and`` of ``x \\ne a``, ``x \\in \\mathbb{R}``, ``x \\in
    \\varnothing``) in interval notation, or ``None`` for any other
    statement."""
    if is_set_answer(s, x):
        return s
    pieces = _pieces(s, x)
    if pieces is None:
        return None
    if not pieces:
        return In(x, EMPTY_SET)
    whole = pieces[0] if len(pieces) == 1 else Union(tuple(pieces))
    if whole == Interval(NEG_INF, INF, True, True):
        return In(x, REALS)
    return In(x, whole)


def _pieces(s: Expr, x: Sym) -> list[Expr] | None:
    if isinstance(s, Or):
        out: list[Expr] = []
        for item in s.items:
            found = _pieces(item, x)
            if found is None:
                return None
            out.extend(found)
        return out
    if isinstance(s, In) and s.element == x and s.set == EMPTY_SET:
        return []
    piece = _piece(s, x)
    return None if piece is None else [piece]


def _piece(s: Expr, x: Sym) -> Expr | None:
    """One interval or finite set."""
    if isinstance(s, Eq) and s.lhs == x and is_number(s.rhs):
        return FiniteSet((s.rhs,))
    bound = _bound(s, x)
    if bound is not None:
        side, end, is_open = bound
        if side == "upper":
            return Interval(NEG_INF, end, True, is_open)
        return Interval(end, INF, is_open, True)
    if isinstance(s, And) and len(s.items) == 2:
        first, second = (_bound(i, x) for i in s.items)
        if first is None or second is None or first[0] == second[0]:
            return None
        lower, upper = (first, second) if first[0] == "lower" else (second, first)
        return Interval(lower[1], upper[1], lower[2], upper[2])
    return None


def _bound(s: Expr, x: Sym) -> tuple[str, Expr, bool] | None:
    """``("upper", a, open)`` for ``x < a`` (``x \\le a``, ``a > x``, …),
    ``("lower", a, open)`` for ``x > a`` and the like."""
    if not isinstance(s, (Lt, Le, Gt, Ge)):
        return None
    is_open = isinstance(s, (Lt, Gt))
    if s.lhs == x and is_number(s.rhs):
        return ("upper" if isinstance(s, (Lt, Le)) else "lower"), s.rhs, is_open
    if s.rhs == x and is_number(s.lhs):
        return ("lower" if isinstance(s, (Lt, Le)) else "upper"), s.lhs, is_open
    return None


def inequality_form(answer: Expr, x: Sym) -> Expr | None:
    """The inequality an answer ``x \\in S`` stands for (``2 < x \\le 3``,
    ``x < -2 \\text{ or } x \\ge 1``, ``x = 0 \\text{ or } x \\ge 1``);
    ``None`` for ``\\mathbb{R}`` and ``\\varnothing``, which have none."""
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


__all__ = ["INF", "NEG_INF", "inequality_form", "is_number", "is_set_answer", "set_form"]
