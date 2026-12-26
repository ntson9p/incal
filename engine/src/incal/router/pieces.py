r"""Functions that are given in pieces without ``cases``:
``f(t) = t,\ 0 \le t < 1,\ f(t) = 1,\ t \ge 1`` (ADR-0021 §3)."""

from __future__ import annotations

from collections.abc import Collection
from typing import Final

from incal.ir.nodes import Add, And, Apply, Eq, Expr, Ge, Gt, Le, Lt, Piecewise, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters

_RELATIONS: Final = (Lt, Le, Gt, Ge)


def joined_pieces(items: Collection[Expr], names: Collection[str]) -> list[Expr]:
    """The items with ``f(t) = \\begin{cases}…\\end{cases}`` for such a function; ``names`` are
    the functions that can be defined."""
    out: list[Expr] = []
    places: dict[str, int] = {}
    rest = list(items)
    while rest:
        item = rest.pop(0)
        head = _defined(item, names)
        if head is None or not rest or not _is_range(rest[0], head.args[0]):
            out.append(item)
            continue
        assert isinstance(item, Eq)
        where = rest[0]
        first = head.fn not in places
        more = any(_defined(x, (head.fn,)) == head for x in rest[1:])
        if first and not more and is_everywhere(where, head.args[0]):
            out.append(item)  # f(t) = \sin t, t > 0
            continue
        rest.pop(0)
        if first:
            places[head.fn] = len(out)
            out.append(Eq(head, Piecewise(((item.rhs, where),))))
            continue
        before = out[places[head.fn]]
        assert isinstance(before, Eq)
        assert isinstance(before.rhs, Piecewise)
        out[places[head.fn]] = Eq(head, Piecewise((*before.rhs.pieces, (item.rhs, where))))
    return out


def _defined(item: Expr, names: Collection[str]) -> Apply | None:
    """``f(t)`` in ``f(t) = …``"""
    if not isinstance(item, Eq) or not isinstance(item.lhs, Apply) or item.lhs.fn not in names:
        return None
    head = item.lhs
    is_own = any(isinstance(n, Apply) and n.fn == head.fn for _, n in item.rhs.walk())
    return head if len(head.args) == 1 and isinstance(head.args[0], Sym) and not is_own else None


def _is_range(item: Expr, t: Expr) -> bool:
    """``0 \\le t < 1``, ``t \\ge 1``"""
    parts = item.items if isinstance(item, And) else (item,)
    return all(
        isinstance(p, _RELATIONS) and t in (p.lhs, p.rhs) and t in free_letters(p) for p in parts
    )


def is_everywhere(item: Expr, t: Expr) -> bool:
    """``t > 0``, ``t \\ge 0``: all that a transform needs"""
    if isinstance(item, (Gt, Ge)):
        return item.lhs == t and rational_value(item.rhs) == 0
    if isinstance(item, (Lt, Le)):
        return item.rhs == t and rational_value(item.lhs) == 0
    return False


def period_of(item: Eq, t: Sym) -> Expr | None:
    """``2`` for ``f(t + 2) = f(t)``."""
    a, b = item.lhs, item.rhs
    if not (isinstance(a, Apply) and isinstance(b, Apply) and a.fn == b.fn):
        return None
    for one, other in ((a, b), (b, a)):
        whole, plain = one.args[0], other.args[0]
        if isinstance(plain, Sym) and isinstance(whole, Add) and len(whole.terms) == 2:
            rest = [u for u in whole.terms if u != plain]
            if len(rest) == 1 and plain not in free_letters(rest[0]):
                return rest[0]
    return None


__all__ = ["is_everywhere", "joined_pieces", "period_of"]
