r"""Laplace and Mellin transforms written as their integrals, for the tasks ``laplace`` and
``mellin``: ``\int_0^\infty e^{-st}f(t)\,dt`` and ``\int_0^\infty x^{s-1}f(x)\,dx``. Without the
task they stay integrals."""

from __future__ import annotations

from dataclasses import replace
from typing import Final

from incal.algebra.simplify import simplified
from incal.ir.nodes import (
    Add,
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Integral,
    Mul,
    Neg,
    Pow,
    Sym,
    Transform,
    Tuple,
)
from incal.ir.subst import free_letters, substitute

_ONE: Final = Int(1)
_E: Final = Const(ConstKind.E)
_INF: Final = Const(ConstKind.INF)


def with_kernel(e: Expr, task: str) -> Expr | None:
    """``e`` with the transform for the integral at its start; ``None`` without one"""
    if isinstance(e, Tuple) and "bare" in e.hints() and e.items:
        first = with_kernel(e.items[0], task)
        return None if first is None else replace(e, items=(first, *e.items[1:]))
    if not isinstance(e, Integral) or e.lower != Int(0) or e.upper != _INF:
        return None
    f, below = (e.expr.num, e.expr.den) if isinstance(e.expr, Frac) else (e.expr, _ONE)
    factors = list(f.factors) if isinstance(f, Mul) else [f]
    for i, x in enumerate(factors):
        found = _kernel(x, e.var, task)
        if found is None:
            continue
        s, more = found
        rest = [*factors[:i], *([] if more == _ONE else [more]), *factors[i + 1 :]]
        g: Expr = Mul(tuple(rest)) if len(rest) > 1 else rest[0] if rest else _ONE
        g = g if below == _ONE else Frac(g, below)
        return None if s in free_letters(g) else Transform(task, g, e.var, s)
    return None


def _kernel(e: Expr, x: Sym, task: str) -> tuple[Sym, Expr] | None:
    """``s`` and what is left: ``x^2`` for ``x^{s+1}``, ``e^{-2t}`` for ``e^{-(s+2)t}``"""
    if not isinstance(e, Pow):
        return None
    if task == "mellin" and e.base == x:
        rate = e.exp
    elif task == "laplace" and e.base == _E:
        rate = simplified(Neg(substitute(e.exp, {x: _ONE})))
        if simplified(Add((e.exp, Mul((rate, x))))) != Int(0):
            return None
    else:
        return None
    for s in sorted(
        free_letters(rate) - {x}, key=lambda v: (v.name not in ("s", "p", "z"), v.name)
    ):
        rest = simplified(Add((rate, Neg(s))))
        if s in free_letters(rest):
            continue
        if task == "mellin":
            rest = simplified(Add((rest, _ONE)))
            return s, _ONE if rest == Int(0) else x if rest == _ONE else Pow(x, rest)
        return s, _ONE if rest == Int(0) else Pow(_E, simplified(Neg(Mul((rest, x)))))
    return None


__all__ = ["with_kernel"]
