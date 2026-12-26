"""Substitution: replace sub-trees by other trees.

Used to evaluate at a point (``x → 2``) and to view dependent variables as
symbols (``y(x) → y``). Replacement is outermost first, so a key that is a
larger tree wins over a smaller key inside it. A node that binds a replaced
symbol (``\\frac{d}{dx}``, ``|_{x=a}``, ``\\int … dx``, ``\\lim_{x→a}``,
``\\sum_{n=1}^{…}``, ``\\mathcal{L}``) keeps the symbol inside: only its free occurrences
change.
"""

from __future__ import annotations

from collections.abc import Mapping

from incal.ir.nodes import (
    At,
    BigOperator,
    Bounds,
    Derivative,
    Expr,
    Integral,
    Limit,
    Sym,
    Transform,
)


def substitute(expr: Expr, mapping: Mapping[Expr, Expr]) -> Expr:
    """``expr`` with every occurrence of a key replaced by its value."""
    if not mapping:
        return expr
    return _sub(expr, mapping)


def _sub(e: Expr, mapping: Mapping[Expr, Expr]) -> Expr:
    new = mapping.get(e)
    if new is not None:
        return new
    bound = _bound_variable(e)
    if bound is not None and bound in mapping:
        return _sub_free_parts(e, bound, mapping)
    kids = e.children()
    if not kids:
        return e
    new_kids = tuple(_sub(k, mapping) for k in kids)
    return e if new_kids == kids else e.rebuild(new_kids)


def free_letters(e: Expr) -> set[Sym]:
    """The letters of ``e`` that no sum, product, limit, transform or definite
    integral in it binds."""
    if isinstance(e, Sym):
        return {e}
    if isinstance(e, Transform):
        return (free_letters(e.expr) - {e.var}) | free_letters(e.target)
    inner = {s for c in e.children() for s in free_letters(c)}
    binds = isinstance(e, (BigOperator, Limit)) or (isinstance(e, Integral) and e.lower is not None)
    return inner - {e.var} if binds else inner  # type: ignore[attr-defined]


def _bound_variable(e: Expr) -> Sym | None:
    if isinstance(e, (Derivative, At, Bounds, Integral, Limit, BigOperator, Transform)):
        var = e.var
        return var if isinstance(var, Sym) else None
    return None


def _sub_free_parts(e: Expr, bound: Sym, mapping: Mapping[Expr, Expr]) -> Expr:
    """Inside a binder only the parts outside its scope change: the point of
    ``At`` and of ``Limit``, the bounds of a definite integral, sum or
    product, the target of a transform. A binder's children start with the expression and the
    variable."""
    inner = {k: v for k, v in mapping.items() if k != bound and not k.contains(bound)}
    if isinstance(e, At):
        return At(_sub(e.expr, inner), e.var, _sub(e.point, mapping), e.meta)
    kids = e.children()
    new_kids = tuple(
        k if i == 1 else (_sub(k, inner) if i == 0 else _sub(k, mapping))
        for i, k in enumerate(kids)
    )
    return e if new_kids == kids else e.rebuild(new_kids)


__all__ = ["substitute"]
