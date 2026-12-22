r"""The steps of a function's range (ADR-0018 §4, P4.9c-4).

A teacher's order: the domain, ``f'``, the critical points and the sign
chart of ``f'`` (as for monotonicity); the values of ``f`` at the points of
the domain that cut the chart or end it; the limits at the open ends of
the cells (``±∞``, or a point the domain leaves out); on each cell, where
``f`` is continuous and strictly monotonic, the open interval between the
limits at its ends; the range, the union of these intervals and the
values taken. :mod:`incal.pipeline_analysis` builds them;
:mod:`incal.verify.image` checks each.
"""

from __future__ import annotations

from incal.core.steps import Param, Step
from incal.ir.nodes import Apply, Eq, Expr, In, Sym, Tuple
from incal.solvers.analysis.chart import bare
from incal.solvers.analysis.common import fact
from incal.verify.analysis import Definition
from incal.verify.chart import listed


def _items(items: list[Expr]) -> Expr:
    return items[0] if len(items) == 1 else Tuple(tuple(items))


def values_step(
    d: Definition, points: list[Expr], values: list[Expr], children: tuple[Step, ...]
) -> Step:
    """``f(c) = v`` at the points of the domain that cut the sign chart or
    end it, worked out by ``children``."""
    stated: list[Expr] = [Eq(Apply(d.name, (c,)), v) for c, v in zip(points, values, strict=True)]
    params: dict[str, Param] = {"f": Sym(d.name), "values": bare(stated)}
    return fact(
        "fn.range-values",
        "fn-range-values",
        listed(points, d.x),
        _items(stated),
        params,
        children=children,
    )


def images_step(d: Definition, before: Expr, images: list[Expr]) -> Step:
    """``f((a, b)) = (L, R)`` on each cell of the sign chart."""
    params: dict[str, Param] = {"f": Sym(d.name), "images": bare(images)}
    return fact("fn.range-images", "fn-range-images", before, _items(images), params)


def range_step(d: Definition, before: Expr, answer: In) -> Step:
    """The range: the union of the images and the values taken."""
    params: dict[str, Param] = {"f": Sym(d.name), "answer": answer}
    return fact("fn.range", "fn-range", before, answer, params)


def constant_step(d: Definition, answer: In) -> Step:
    """The range of ``f(x) = c``: the one value ``c``."""
    params: dict[str, Param] = {"f": Sym(d.name), "value": d.body, "answer": answer}
    return fact("fn.range-constant", "fn-range-constant", d.equation, answer, params)


__all__ = ["constant_step", "images_step", "range_step", "values_step"]
