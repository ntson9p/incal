r"""The steps of a maximum or minimum in one variable (ADR-0018 §5, P4.9d),
by the closed-interval method (Stewart §4.1, extended to open and
unbounded intervals).

A teacher's order: the domain, ``f'`` and the critical points (as for
local extrema); the values of ``f`` at the critical points and at the
ends of the domain that belong to it, the only places where ``f`` can
take a largest or smallest value; the limits at the ends that do not
belong to it (``±∞``, or a point the domain leaves out), which ``f``
approaches without reaching; then the largest (smallest) of these. When a
limit is larger than every value, there is no maximum.
:mod:`incal.pipeline_analysis` builds them; :mod:`incal.verify.optimize`
checks the answer.
"""

from __future__ import annotations

from incal.core.steps import Param, Step
from incal.ir.nodes import Apply, Claim, Eq, Expr, Sym, Tuple
from incal.solvers.analysis.chart import bare
from incal.solvers.analysis.common import fact
from incal.verify.analysis import Definition
from incal.verify.chart import listed


def _items(items: list[Expr]) -> Expr:
    return items[0] if len(items) == 1 else Tuple(tuple(items))


def candidates_step(
    d: Definition, points: list[Expr], values: list[Expr], children: tuple[Step, ...]
) -> Step:
    """``f(c) = v`` at the critical points and the ends that belong to the
    domain, worked out by ``children``."""
    stated: list[Expr] = [Eq(Apply(d.name, (c,)), v) for c, v in zip(points, values, strict=True)]
    params: dict[str, Param] = {"f": Sym(d.name), "values": bare(stated)}
    return fact(
        "opt.candidates",
        "opt-candidates",
        listed(points, d.x),
        _items(stated),
        params,
        children=children,
    )


def extreme_step(
    d: Definition, before: list[Expr], claim: Claim, key: str, params: dict[str, Param]
) -> Step:
    """The largest (smallest) of the values and limits, or none: the claim."""
    rule = "opt.maximum" if claim.kind == "maximum" else "opt.minimum"
    full: dict[str, Param] = {"f": Sym(d.name), "answer": claim, **params}
    return fact(rule, key, _items(before), claim, full)


__all__ = ["candidates_step", "extreme_step"]
