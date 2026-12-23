r"""Limits that do not exist because the body oscillates (docs/06 §3,
Phase 3 work package P3.6).

``h(t) \sin u`` (or ``\cos u``) where ``u → ±∞`` as ``t → p`` and ``h``
has a nonzero limit, finite or infinite: along two sequences of points
``t_k → p`` (``k = 1, 2, 3, …``) where ``\sin u`` is fixed (``1`` and
``-1``; ``1`` and ``0`` when ``h → ±∞``) the body tends to two different
values, so it has no limit. The sequences come from solving ``u = c + 2πk``
for ``t`` (``u`` linear in ``t``, or ``\frac{c}{a t + b}``); the step
names them in its bindings, and the verifier checks them
(:func:`incal.verify.limits.witnessed_no_limit`).

Different one-sided limits at a finite point are found by the solver
(:mod:`.solver`), which solves both one-sided limits.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from incal.algebra.terms import normalize
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Limit,
    Mul,
    Neg,
    Sym,
)
from incal.solvers.integral.common import FULL, as_poly, depends, rational
from incal.solvers.limit.analysis import INF, NEG_INF, Approach, analyze, approach_of
from incal.verify.limits import NO_LIMIT, WITNESS_INDEX, infinity_sign

OSCILLATION_COST = 0.5

PI = Const(ConstKind.PI)
K = WITNESS_INDEX


@dataclass(frozen=True)
class _Target:
    """``u = σ(base + 2πk)``, where ``g(u)`` is ``value``."""

    base: Expr
    value: int


# For sin: σ·(π/2 + 2πk) gives σ·1; σ·(3π/2 + 2πk) gives -σ; σ·(π + 2πk) gives 0.
# For cos (even): 2πk gives 1, π + 2πk gives -1, π/2 + 2πk gives 0.
def _targets(fn: str, sigma: int) -> tuple[_Target, _Target, _Target]:
    """``(one, minus, zero)``: where ``g`` is ``±1`` with opposite signs, and
    where it is 0."""
    if fn == "sin":
        return (
            _Target(Frac(PI, Int(2)), sigma),
            _Target(Frac(Mul((Int(3), PI)), Int(2)), -sigma),
            _Target(PI, 0),
        )
    return (_Target(Int(0), 1), _Target(PI, -1), _Target(Frac(PI, Int(2)), 0))


def oscillation(goal: Limit) -> Derivation | None:
    """The limit does not exist: ``h \\sin u`` or ``h \\cos u`` with
    ``u → ±∞`` and ``h`` tending to a nonzero number or to ``±∞``. Not for
    a sequence: the witnesses are real numbers, and ``\\cos(\\pi n!)``
    has the limit 1 over the whole numbers."""
    f, t = goal.expr, goal.var
    if t.domain is Domain.INTEGER:
        return None
    at = approach_of(goal)
    if at is None:  # two-sided at a finite point: sequences from the right
        at = Approach(t, goal.point, 1)
    parts = _split(f, t, at)
    if parts is None:
        return None
    g, h = parts
    u = g.args[0]
    u_fact = analyze(u, at)
    if u_fact is None or not u_fact.infinite:
        return None
    sigma = u_fact.infinite
    limit_h = _limit_of(h, at)
    if limit_h is None or rational(limit_h) == 0:
        return None
    one, minus, zero = _targets(g.fn, sigma)
    second = zero if infinity_sign(limit_h) else minus
    sequences: list[Expr] = []
    values: list[Expr] = []
    for target in (one, second):
        point = _solved(u, t, _target(target, sigma))
        if point is None:
            return None
        sequences.append(point)
        values.append(_times(limit_h, target.value))
    params: dict[str, Param] = {
        "t": t,
        "p": goal.point,
        "u": u,
        "u_limit": INF if sigma > 0 else NEG_INF,
        "g": g,
        "first": Eq(t, sequences[0]),
        "second": Eq(t, sequences[1]),
        "a": values[0],
        "b": values[1],
        "k": K,
    }
    message = "lim-oscillates" if h == Int(1) else "lim-oscillates-product"
    if h != Int(1):
        params["h"] = h
    step = Step(
        rule_id="lim.oscillates",
        kind=StepKind.REWRITE,
        level=Level.MAJOR,
        title=Msg.of(f"{message}.title", params),
        explanation=Msg.of(message, params),
        before=goal,
        after=NO_LIMIT,
        focus_before=((),),
        focus_after=((),),
        bindings=(("a_k", sequences[0]), ("b_k", sequences[1])),
        cost=OSCILLATION_COST,
    )
    return Derivation(goal, NO_LIMIT, (step,), step.cost)


def _split(f: Expr, t: Sym, at: Approach) -> tuple[Apply, Expr] | None:
    """``f = h · g(u)`` with one factor ``g`` a sine or a cosine of an
    argument that tends to ``±∞``: ``(g, h)``."""
    sign = 1
    if isinstance(f, Neg):
        sign, f = -1, f.arg
    top, bottom = (f.num, f.den) if isinstance(f, Frac) else (f, Int(1))
    factors = list(top.factors) if isinstance(top, Mul) else [top]
    found = [
        i
        for i, x in enumerate(factors)
        if isinstance(x, Apply) and x.fn in ("sin", "cos") and depends(x, t)
    ]
    if len(found) != 1:
        return None
    (i,) = found
    g = factors[i]
    assert isinstance(g, Apply)
    rest = factors[:i] + factors[i + 1 :]
    if any(g in [n for _, n in x.walk()] for x in [*rest, bottom]):
        return None
    h: Expr = Int(1) if not rest else (rest[0] if len(rest) == 1 else Mul(tuple(rest)))
    if bottom != Int(1):
        h = Frac(h, bottom)
    if sign < 0:
        h = Neg(h)
    return g, h


def _limit_of(h: Expr, at: Approach) -> Expr | None:
    """The limit of ``h`` (``h`` itself when it is constant)."""
    if not depends(h, at.var):
        return h
    fact = analyze(h, at)
    return None if fact is None else fact.value


def _target(target: _Target, sigma: int) -> Expr:
    """``σ(base + 2πk)``."""
    turns = Mul((Int(2), PI, K))
    whole: Expr = turns if target.base == Int(0) else Add((target.base, turns))
    return whole if sigma > 0 else Neg(whole)


def _solved(u: Expr, t: Sym, value: Expr) -> Expr | None:
    """``t`` with ``u(t) = value``, for ``u = a t + b`` or ``u = \\frac{c}{a t
    + b}`` (``a, b, c`` rational)."""
    p = as_poly(u, t)
    if p is not None and len(p) == 2:
        b, a = p
        return _tidy(Frac(_minus(value, b), num(a)))
    if isinstance(u, Frac) and not depends(u.num, t):
        c = rational(u.num)
        q = as_poly(u.den, t)
        if c is None or c == 0 or q is None or len(q) != 2:
            return None
        b, a = q
        return _tidy(Frac(_minus(Frac(num(c), value), b), num(a)))
    return None


def _minus(e: Expr, b: Fraction) -> Expr:
    return e if b == 0 else Add((e, num(-b)))


def _tidy(e: Expr) -> Expr:
    return normalize(e, FULL)


def _times(value: Expr, g: int) -> Expr:
    if g == 0:
        return Int(0)
    sign = infinity_sign(value)
    if sign:
        return INF if sign * g > 0 else NEG_INF
    return _tidy(value if g == 1 else Neg(value))


__all__ = ["oscillation"]
