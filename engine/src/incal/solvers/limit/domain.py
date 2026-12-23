r"""Limits of functions that have no real value near the point.

``\lim_{x\to 0^-} \sqrt{x}`` and ``\lim_{n\to\infty} \ln(-n)`` do not exist:
a limit is about the values next to the point, and there are none. An engine
that works with complex numbers answers ``0`` and ``\infty``.

A two-sided limit is refused only when **both** sides have no values:
``\lim_{x\to 0} \sqrt{x}`` is taken on the side where the root is real.
"""

from __future__ import annotations

from dataclasses import dataclass

from incal.ir.nodes import Expr, Limit, Neg
from incal.solvers.integral.common import depends
from incal.solvers.limit.analysis import Approach, approach_of, positivity
from incal.verify.real_values import Undefined, is_complex, needs


@dataclass(frozen=True, slots=True)
class NoValues:
    """What has no real value near the point. ``key`` names the message that
    says where; ``below`` is another part, when ``what`` has values on that
    side: ``\\ln(-x)`` and ``\\sqrt{x}`` at 0."""

    what: Undefined
    key: str
    below: Undefined | None = None


def undefined_near(goal: Limit) -> NoValues | None:
    """The part of the body that has no real value on the way to the point,
    or ``None`` when none was found."""
    if is_complex(goal):
        return None
    at = approach_of(goal)
    if at is not None:
        what = _undefined(goal.expr, at)
        where = "far" if at.infinite else "near"
        side = "above" if at.direction > 0 else "below"
        return None if what is None else NoValues(what, f"undefined-{where}-{side}")
    sides = [_undefined(goal.expr, Approach(goal.var, goal.point, d)) for d in (1, -1)]
    above, below = sides
    if above is None or below is None:
        return None
    if above.part != below.part:
        return NoValues(above, "undefined-near-sides", below)
    return NoValues(above, "undefined-near")


def _undefined(e: Expr, at: Approach) -> Undefined | None:
    """The first part of ``e`` whose need fails next to the point."""
    positive = positivity(at)

    def search(n: Expr) -> Undefined | None:
        for child in n.children():
            found = search(child)
            if found is not None:
                return found
        for need in needs(n):
            if (
                need.kind in ("positive", "not negative")
                and depends(need.expr, at.var)
                and positive(Neg(need.expr))
            ):
                return Undefined(n, need.expr, need.reason)
        return None

    return search(e)


__all__ = ["NoValues", "undefined_near"]
