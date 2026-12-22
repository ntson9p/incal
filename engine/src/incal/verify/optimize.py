r"""Maxima and minima (ADR-0018 §4 and §5, P4.9d), certified from the
verifier's own facts, never from the steps that state them.

One variable. On each cell of the verifier's sign chart of ``f'``
(:func:`incal.verify.image.images`), ``f`` is continuous and strictly
monotonic, so its values there form an open interval: ``f`` does not take
its largest value inside a cell. The largest value, if there is one, is
the largest of the values at the points that cut the chart or end the
domain, provided no limit at an open end of a cell is larger; the points
where ``f`` takes it are exactly those points with that value. A claim
``\text{maximum: } f(c_1) = v, …`` must list exactly them;
``\text{no maximum}`` holds when the largest of all these numbers (``+∞``
included) is a limit that no value reaches.

A periodic function on ℝ (no interval) is checked on one period
``[0, P]``, given a verified fact that ``P`` is a period of ``f`` (the
period certificate: ``f(x + P) ≡ f(x)`` and a domain that the shift
maps to itself, :func:`period_fact_key`): ``f`` takes on ℝ exactly the
values it takes on ``[0, P]``, and its largest value at the points
``c + Pk`` for the points ``c`` of ``[0, P)`` where it takes it there. A
claimed family ``c + Pk`` must have the step ``P`` and stands for its
member in ``[0, P)``.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import num, sub
from incal.ir.nodes import Apply, Claim, Eq, Expr, Int
from incal.ir.subst import substitute
from incal.present.text import to_text
from incal.verify.analysis import DPS, Definition, Facts
from incal.verify.chart import Numbers, family_index, members, value_of
from incal.verify.image import Order, Value, end_value, images, one_period

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]

_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)


def _worst(*statuses: VStatus) -> VStatus:
    return min(statuses, key=_ORDER.index)


def _unknown(reason: str) -> Verification:
    return Verification(VStatus.UNKNOWN, reason)


def _failed(reason: str) -> Verification:
    return Verification(VStatus.FAILED, reason)


# -- a period ------------------------------------------------------------------------------
def representative(c: Expr, period: Expr, n: Numbers) -> Expr | None:
    """The member of ``c`` in ``[0, P)``: ``c`` itself, or the one member of
    a family ``a + Pk`` (its step must be ``±P``); ``None`` otherwise."""
    k = family_index(c)
    if k is None:
        return c
    first, second = substitute(c, {k: Int(0)}), substitute(c, {k: Int(1)})
    a, b = value_of(first), value_of(second)
    if a is None or b is None:
        return None
    with mpmath.workdps(DPS):
        gap = b - a
    step = sub(second, first) if gap > 0 else sub(first, second)
    if n.sign(step, period) != 0:
        return None
    inside = members(n, c, Int(0), period)
    if inside is None or len(inside) > 1:
        return None
    if inside:
        return inside[0]
    with mpmath.workdps(DPS):
        j = int(mpmath.nint(-a / gap))
    for i in (j - 1, j, j + 1):
        if n.sign(substitute(c, {k: num(i)}), Int(0)) == 0:
            return Int(0)
    return None


# -- one variable ----------------------------------------------------------------------------
def _best(found: list[Value], sign: int, order: Order) -> Value:
    best = found[0]
    for v in found[1:]:
        if sign * order.cmp(v, best) > 0:
            best = v
    return best


def extreme_check(c: Claim, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """``\\text{maximum: } f(c) = v, …`` (or ``minimum``), or ``\\text{no
    maximum}``: the largest (smallest) value of ``f``, at exactly the points
    listed, or none."""
    sign = 1 if c.kind == "maximum" else -1
    word = c.kind
    if len(d.variables) != 1:
        return _unknown(f"a {word} in several variables")
    periodic = one_period(d, facts)
    on = d if periodic is None else periodic[0]
    found = images(on, compare, facts)
    if isinstance(found, Verification):
        return found
    n = Numbers(compare)
    order = Order(n)
    numbers = [v for im in found.images for v in (im.lo, im.hi)] + [v for _, v in found.points]
    if not numbers:
        return _unknown("f takes no value")
    best = _best(numbers, sign, order)
    attained = [p for p, v in found.points if order.cmp(v, best) == 0]
    if periodic is not None:
        period = periodic[1]
        # f(P) = f(0), and the shift keeps the domain: P is the family of 0
        attained = [p for p in attained if n.sign(p, period) != 0]
    status = _worst(found.status, VStatus.NUMERIC if order.numeric or n.numeric else VStatus.PASSED)
    where = "" if periodic is None else f" (on one period, [0, {to_text(periodic[1])}])"
    if not c.items:
        if attained:
            return _failed(f"f has a {word}, at x = {to_text(attained[0])}")
        return Verification(status, f"no {word}: the values approach {best.num} only{where}")
    if not attained:
        return _failed(f"f has no {word}")
    claimed: list[Expr] = []
    for item in c.items:
        if not (
            isinstance(item, Eq)
            and isinstance(item.lhs, Apply)
            and item.lhs.fn == d.name
            and len(item.lhs.args) == 1
        ):
            return _failed(f"a {word} is written f(c) = v")
        value = end_value(item.rhs)
        if value is None or order.cmp(value, best) != 0:
            return _failed(f"{to_text(item.rhs)} is not the {word} value")
        point = item.lhs.args[0]
        if periodic is not None:
            if family_index(point) is None:
                return _failed("the points of a periodic function on ℝ are families")
            found_point = representative(point, periodic[1], n)
            if found_point is None:
                return _failed(
                    f"{to_text(point)} is not a family with the step {to_text(periodic[1])}"
                )
            point = found_point
        elif family_index(point) is not None:
            return _failed("a family of points on an interval")
        claimed.append(point)
    if not _same_points(claimed, attained, n):
        return _failed(f"the {word} is taken at {len(attained)} point(s), not those listed")
    status = _worst(status, VStatus.NUMERIC if order.numeric or n.numeric else VStatus.PASSED)
    return Verification(
        status, f"the {word} {best.num} at {len(attained)} point(s){where}; {found.method}"
    )


def _same_points(a: list[Expr], b: list[Expr], n: Numbers) -> bool:
    """The same points, each once."""
    if len(a) != len(b):
        return False
    used: list[int] = []
    for p in a:
        match = [i for i, q in enumerate(b) if i not in used and n.sign(p, q) == 0]
        if not match:
            return False
        used.append(match[0])
    return True


OPTIMIZE_CLAIMS: Final[dict[str, Callable[[Claim, Definition, Compare, Facts], Verification]]] = {
    "maximum": extreme_check,
    "minimum": extreme_check,
}
"""The certificates of the claims of :mod:`incal.verify.optimize`."""

__all__ = [
    "OPTIMIZE_CLAIMS",
    "extreme_check",
    "representative",
]
