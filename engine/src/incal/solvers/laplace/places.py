r"""Where a transform has no value."""

from __future__ import annotations

from collections.abc import Iterator

from incal.algebra import poly
from incal.ir.build import num
from incal.ir.nodes import Expr, Frac, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.integral.common import as_poly


def zeros_below(e: Expr, s: Sym) -> list[Expr]:
    """The rational zeros of the denominators in ``e``."""
    out: list[Expr] = []
    for below in _denominators(e):
        p = as_poly(below, s)
        if p is None or poly.degree(p) < 1:
            continue
        for r in poly.rational_roots(p) or ():
            if num(r) not in out:
                out.append(num(r))
    return out


def _denominators(e: Expr) -> Iterator[Expr]:
    for _, n in e.walk():
        if isinstance(n, Frac):
            yield n.den
        elif isinstance(n, Pow):
            q = rational_value(n.exp)
            if q is not None and q < 0:
                yield n.base


__all__ = ["zeros_below"]
