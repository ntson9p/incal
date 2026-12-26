r"""Expressions that are linear in transforms like ``Y(s)``."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field

from incal.algebra.terms import expand
from incal.ir.nodes import Add, Apply, Derivative, Expr, Frac, Mul, Neg, Sym
from incal.solvers.laplace.common import (
    ONE,
    ZERO,
    facing,
    minus,
    neat,
    product,
    quotient,
    terms_of,
    tidy,
    total,
)


@dataclass
class Linear:
    """``\\sum c_i Y_i(s) + r``"""

    parts: list[tuple[Expr, Expr]] = field(default_factory=list)
    rest: list[Expr] = field(default_factory=list)

    def add(self, unit: Expr, c: Expr) -> None:
        for i, (u, d) in enumerate(self.parts):
            if u == unit:
                self.parts[i] = (u, total(d, c))
                return
        self.parts.append((unit, c))

    def of(self, unit: Expr) -> Expr:
        return next((c for u, c in self.parts if u == unit), ZERO)


def linear(e: Expr, is_unit: Callable[[Expr], bool]) -> Linear | None:
    """``e`` as a linear expression in the units; ``None`` when it is not linear."""
    out = Linear()
    return out if _read(e, ONE, is_unit, out) else None


def _has(e: Expr, is_unit: Callable[[Expr], bool]) -> bool:
    return any(is_unit(n) for _, n in e.walk())


def _read(e: Expr, c: Expr, is_unit: Callable[[Expr], bool], out: Linear) -> bool:
    if is_unit(e):
        out.add(e, c)
        return True
    if not _has(e, is_unit):
        out.rest += [x for x in terms_of(_multiplied(c, e)) if x != ZERO]
        return True
    if isinstance(e, Neg):
        return _read(e.arg, minus(c), is_unit, out)
    if isinstance(e, Add):
        return all([_read(x, c, is_unit, out) for x in e.terms])
    if isinstance(e, Frac) and not _has(e.den, is_unit):
        return _read(e.num, quotient(c, e.den), is_unit, out)
    if isinstance(e, Mul):
        inner = [x for x in e.factors if _has(x, is_unit)]
        if len(inner) != 1:
            return False
        outer = [x for x in e.factors if x is not inner[0]]
        return _read(inner[0], product(c, *outer), is_unit, out)
    return False


def _multiplied(c: Expr, e: Expr) -> Expr:
    """``-3y(0)`` for ``3`` and ``-y(0)``"""
    if c == ONE:
        return e
    return total(*(tidy(product(c, x)) for x in terms_of(e)))


def collected(e: Expr, s: Sym, is_unit: Callable[[Expr], bool]) -> Expr:
    """``(s^2+3s+2)Y(s) - sy(0) - y'(0) - 3y(0)``"""
    found = linear(e, is_unit)
    if found is None:
        return e
    parts = [product(coefficient(c, s), u) for u, c in found.parts]
    return total(*parts, *found.rest)


def coefficient(c: Expr, s: Sym) -> Expr:
    """``s^2 + 3s + 2``"""
    if isinstance(c, (Add, Neg)):
        short = facing(tidy(expand(c)), s)
        return short if not _is_nested(short) else facing(neat(c), s)
    return tidy(c)


def _is_nested(e: Expr) -> bool:
    return any(isinstance(n, Add) and p for p, n in e.walk())


def is_transform_name(names: dict[str, str]) -> Callable[[Expr], bool]:
    """Is this ``Y(s)`` for one of these names?"""
    return lambda e: isinstance(e, Apply) and e.fn in names


def is_transform_slope(names: dict[str, str], s: Sym) -> Callable[[Expr], bool]:
    """Is this ``Y(s)`` or one of its derivatives?"""

    def check(e: Expr) -> bool:
        if isinstance(e, Derivative):
            e = e.expr
        return isinstance(e, Apply) and e.fn in names and e.args == (s,)

    return check


__all__ = [
    "Linear",
    "coefficient",
    "collected",
    "is_transform_name",
    "is_transform_slope",
    "linear",
]
