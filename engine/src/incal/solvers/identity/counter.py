r"""A counterexample to an equation that is not an identity (ADR-0018 §7).

The candidates are the familiar angles in a fixed order (``0``, then the
multiples of ``\frac{\pi}{12}`` that a student knows first), then a few
whole numbers. At each, both sides must be defined and their values
different; the values are exact (in ``\mathbb{Q}(\sqrt{2}, \sqrt{3})``)
at the angles, and the first point where both values are rational wins
(else the first where they are exact; else a whole number, where the
values, such as ``\sin 1``, are told apart by interval arithmetic).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Final

from incal.algebra.values import evaluate
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import VStatus
from incal.ir.build import mul, num
from incal.ir.nodes import Claim, Const, ConstKind, Eq, Expr, Frac, Int, Ne, Neg, Sym
from incal.ir.subst import substitute
from incal.verify.trig import Surd4, counterexample_check, exact_value

ANGLES: Final = tuple(
    Fraction(n, d)
    for n, d in (
        (0, 1),
        (1, 2),
        (1, 4),
        (1, 6),
        (1, 3),
        (1, 1),
        (3, 4),
        (2, 3),
        (5, 6),
        (-1, 4),
        (-1, 6),
        (-1, 3),
        (-1, 2),
        (3, 2),
        (1, 12),
        (5, 12),
    )
)
"""The angles tried, as multiples of π, in order."""
NUMBERS: Final = (1, 2, -1, 3)
"""The whole numbers tried after the angles."""


def _angle(r: Fraction) -> Expr:
    if r == 0:
        return Int(0)
    pi = Const(ConstKind.PI)
    top = pi if abs(r.numerator) == 1 else mul(Int(abs(r.numerator)), pi)
    shown: Expr = top if r.denominator == 1 else Frac(top, Int(r.denominator))
    return Neg(shown) if r < 0 else shown


def _evaluated(e: Expr, ctx: Context) -> Expr:
    """``e`` with its exact values worked out (itself when there are none)."""
    found = best(evaluate, e, ctx)
    return e if found is None else found.result


def _shown(e: Expr, x: Sym, at: Expr, value: Surd4, ctx: Context) -> Expr | None:
    """The value of ``e`` at ``x = at`` written simply (it must be ``value``)."""
    q = value.rational()
    if q is not None:
        return num(q)
    written = _evaluated(substitute(e, {x: at}), ctx)
    try:
        check = exact_value(written, x, None)
    except ValueError:
        return None
    if check is None or not (check - value).is_zero():
        return None
    return written


def counterexample(lhs: Expr, rhs: Expr, x: Sym, ctx: Context) -> Expr | None:
    """``\\text{counterexample: } x = x_0,\\ a \\ne b``, checked, or ``None``."""
    exact: list[Expr] = []
    for r in ANGLES:
        try:
            values = [exact_value(e, x, r) for e in (lhs, rhs)]
        except ValueError:
            continue
        a, b = values
        if a is None or b is None or (a - b).is_zero():
            continue
        at = _angle(r)
        left, right = _shown(lhs, x, at, a, ctx), _shown(rhs, x, at, b, ctx)
        if left is None or right is None:
            continue
        claim = Claim("counterexample", (Eq(x, at), Ne(left, right)))
        if a.rational() is not None and b.rational() is not None:
            return claim
        exact.append(claim)
    if exact:
        return exact[0]
    for n in NUMBERS:
        at = Int(n)
        left, right = (_evaluated(substitute(e, {x: at}), ctx) for e in (lhs, rhs))
        if left == right:
            continue
        claim = Claim("counterexample", (Eq(x, at), Ne(left, right)))
        if counterexample_check(claim, lhs, rhs, x).status is VStatus.NUMERIC:
            return claim
    return None


__all__ = ["ANGLES", "counterexample"]
