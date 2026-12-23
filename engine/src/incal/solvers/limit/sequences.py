r"""Limits of sequences, and limits by the size of the parts (docs/06 §3,
Phase 5 work package P5.2d).

``\lim_{n\to\infty} a_n`` over the whole numbers ``n``. Most of these limits
are those of a function of a real variable, and the other modules find them
(``n!`` and ``n^n`` have their own orders of growth in :mod:`.analysis`).
Here are the methods for what only sequences have, and two for limits that
no other method finds:

* **a sign that alternates**: ``(-1)^n b_n`` tends to 0 when ``b_n`` does
  (``-|b_n| \le a_n \le |b_n|``) and has no limit otherwise;
* **a pattern that repeats**: ``\sin\frac{n\pi}{2}`` has no limit, because two
  of its subsequences have different limits;
* **a sine or a cosine of whole numbers**, ``\sin n``: its values come close
  to every number between ``-1`` and ``1`` again and again;
* **the highest power out of each sum**: ``\frac{\sqrt[6]{n}(\sqrt[3]{n}-1)}
  {\sqrt n+1} = \frac{1-\frac{1}{\sqrt[3]{n}}}{1+\frac{1}{\sqrt n}}``;
* **an ``n``-th root** of factorials by the quotient of neighbours:
  ``\frac{\sqrt[n]{n!}}{n} \to \frac{1}{e}``;
* **the limits of the factors**, each with its own solution:
  ``\frac{\sqrt[n]{n}}{\ln n}``, where ``\sqrt[n]{n} \to 1``.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import replace
from fractions import Fraction
from typing import Final

from incal.algebra.factorials import has_combinatorial
from incal.algebra.simplify import COMBINE
from incal.algebra.terms import normalize
from incal.core.steps import Derivation, Param
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Int,
    Limit,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.solvers.integral.common import rewrite_step, subproblem
from incal.solvers.series.terms import neighbour_quotient, number_expr, size_of, with_signs
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.convergence import Value, sequence_limit
from incal.verify.evaluate import mp_value
from incal.verify.growth import on_class, period
from incal.verify.limits import NO_LIMIT, infinity_sign, is_no_limit

Solve = Callable[[Limit], Derivation | None]
INF: Final = Const(ConstKind.INF)
NEG_INF: Final = Const(ConstKind.NEG_INF)
_UNDECIDED: Final = (UndecidedError, UnsupportedError)
COST: Final = 1.0
MAX_CLASSES: Final = 12


def is_sequence(goal: Limit) -> bool:
    """``\\lim_{n\\to\\infty}`` over the whole numbers."""
    return goal.var.domain is Domain.INTEGER and infinity_sign(goal.point) > 0


def first_methods(goal: Limit, solve: Solve) -> Derivation | None:
    """A sequence with a sign that alternates, a pattern that repeats or an
    ``n``-th root of a factorial: tried before everything else. ``solve``
    finds the limits they lead to."""
    if not is_sequence(goal):
        return None
    for method in (_written_signs, _alternating, _classes, _root_by_ratio):
        found = method(goal, solve)
        if found is not None:
            return found
    return None


def last_methods(goal: Limit, solve: Solve) -> Derivation | None:
    """What is left when nothing else finds the limit."""
    found = _dense(goal) if is_sequence(goal) else None
    return found or factor_limits(goal, solve) or _limits_of_terms(goal, solve)


def _one_step(
    rule: str,
    goal: Limit,
    value: Expr,
    params: Mapping[str, Param],
    children: tuple[Derivation, ...] = (),
) -> Derivation:
    message = "lim-" + rule.split(".", 1)[1].replace("_", "-")
    known: dict[str, Param] = {"f": goal.expr, "t": goal.var, "value": value, **params}
    parts = tuple(subproblem(d.start, d) for d in children)
    step = replace(rewrite_step(rule, message, goal, value, known, cost=COST), children=parts)
    return Derivation(goal, value, (step,), COST + sum(d.cost for d in children))


# -- signs -------------------------------------------------------------------------------
def _written_signs(goal: Limit, solve: Solve) -> Derivation | None:
    """``\\cos(n\\pi)`` as ``(-1)^n``, and ``\\sin(n\\pi)`` as 0."""
    body = with_signs(goal.expr, goal.var)
    if body == goal.expr:
        return None
    new = Limit(body, goal.var, goal.point, goal.side)
    rest = solve(new)
    if rest is None:
        return None
    params = {"f": goal.expr, "g": body, "t": goal.var}
    first = rewrite_step("lim.write_signs", "lim-write-signs", goal, new, params, cost=COST)
    return Derivation(goal, new, (first,), COST).then(rest)


def _has_sign(e: Expr, n: Sym) -> bool:
    return any(
        isinstance(x, Pow) and not x.exp.free_of(n) and (rational_value(x.base) or 0) < 0
        for _, x in e.walk()
    )


def _alternating(goal: Limit, solve: Solve) -> Derivation | None:
    n = goal.var
    if not _has_sign(goal.expr, n):
        return None
    size = size_of(goal.expr, n)
    if _has_sign(size, n):
        return None
    inner = solve(Limit(size, n, goal.point, goal.side))
    if inner is None or is_no_limit(inner.result):
        return None
    params: dict[str, Param] = {"b": size, "c": inner.result}
    try:
        whole = sequence_limit(goal.expr, n)
    except _UNDECIDED:
        return None
    if rational_value(inner.result) == 0:
        return _one_step("lim.alternating_zero", goal, Int(0), params, (inner,))
    if whole is not None:
        return None
    params["minus"] = neg(inner.result) if inner.result != INF else NEG_INF
    return _one_step("lim.alternating_none", goal, NO_LIMIT, params, (inner,))


def _classes(goal: Limit, solve: Solve) -> Derivation | None:
    """Two subsequences ``n = Pk + j`` with different limits."""
    del solve
    n = goal.var
    try:
        size = period(goal.expr, n)
        if not 1 < size <= MAX_CLASSES or sequence_limit(goal.expr, n) is not None:
            return None
        found: list[tuple[int, Value]] = []
        for j in range(size):
            value = sequence_limit(on_class(goal.expr, n, size, j), n)
            if value is not None and all(value != v for _, v in found):
                found.append((j, value))
    except _UNDECIDED:
        return None
    if len(found) < 2:
        return None
    k = Sym("k" if n.name != "k" else "m", Domain.INTEGER)
    places = [add(mul(Int(size), k), Int(j)) if j else mul(Int(size), k) for j, _ in found[:2]]
    values = [_value_expr(v) for _, v in found[:2]]
    if values[0] is None or values[1] is None:
        return None
    params: dict[str, Param] = {
        "first": places[0],
        "second": places[1],
        "a": values[0],
        "b": values[1],
    }
    return _one_step("lim.subsequences", goal, NO_LIMIT, params)


def _value_expr(v: Value) -> Expr | None:
    if v is None:
        return None
    if v[0]:
        return INF if v[0] > 0 else NEG_INF
    return number_expr(v[1])


def _dense(goal: Limit) -> Derivation | None:
    """``\\sin n`` and ``n\\cos 2n``: no limit."""
    n = goal.var
    waves = [x for _, x in goal.expr.walk() if isinstance(x, Apply) and x.fn in ("sin", "cos")]
    waves = [x for x in waves if not x.free_of(n)]
    try:
        if not waves or sequence_limit(goal.expr, n) is not None:
            return None
    except _UNDECIDED:
        return None
    return _one_step("lim.dense_values", goal, NO_LIMIT, {"g": waves[0]})


# -- powers ------------------------------------------------------------------------------
def highest_powers(goal: Limit) -> Derivation | None:
    """The highest power of the variable out of each sum, when these powers
    cancel: ``\\frac{\\sqrt n - 1}{\\sqrt n + 1} = \\frac{1 -
    \\frac{1}{\\sqrt n}}{1 + \\frac{1}{\\sqrt n}}``."""
    t = goal.var
    if infinity_sign(goal.point) <= 0 or not any(
        isinstance(x, Add) and not x.free_of(t) for _, x in goal.expr.walk()
    ):
        return None
    taken = _taken(goal.expr, t)
    if taken is None or taken[0] != 0 or taken[1] == goal.expr:
        return None
    new = Limit(taken[1], t, goal.point, goal.side)
    params: dict[str, Param] = {"t": t, "f": goal.expr, "g": taken[1]}
    step = rewrite_step("lim.take_powers", "lim-take-powers", goal, new, params, cost=COST)
    return Derivation(goal, new, (step,), COST)


def _taken(e: Expr, t: Sym) -> tuple[Fraction, Expr] | None:
    """``(d, g)`` with ``e = t^d g`` for ``t > 0``, where ``d`` is the largest
    degree of the terms of ``e``."""
    if e.free_of(t):
        return Fraction(0), e
    if e == t:
        return Fraction(1), Int(1)
    if isinstance(e, Neg):
        inner = _taken(e.arg, t)
        return None if inner is None else (inner[0], neg(inner[1]))
    if isinstance(e, (Pow, Root)):
        base, r = _exponent(e)
        inner = None if r is None else _taken(base, t)
        if inner is None or r is None:
            return None
        return inner[0] * r, _powered(inner[1], r)
    if isinstance(e, Frac):
        top, below = _taken(e.num, t), _taken(e.den, t)
        if top is None or below is None:
            return None
        rest = top[1] if below[1] == Int(1) else Frac(top[1], below[1])
        return top[0] - below[0], rest
    if isinstance(e, Mul):
        parts = [_taken(f, t) for f in e.factors]
        known = [p for p in parts if p is not None]
        if len(known) < len(parts):
            return None
        kept = [g for _, g in known if g != Int(1)]
        return sum((d for d, _ in known), Fraction(0)), mul(*kept) if kept else Int(1)
    if isinstance(e, Add):
        return _taken_from_sum(e, t)
    return None


def _taken_from_sum(e: Add, t: Sym) -> tuple[Fraction, Expr] | None:
    parts = [_taken(s, t) for s in e.terms]
    known = [p for p in parts if p is not None]
    if len(known) < len(parts):
        return None
    highest = max(d for d, _ in known)
    return highest, add(*(_over(g, highest - d, t) for d, g in known))


def _exponent(e: Pow | Root) -> tuple[Expr, Fraction | None]:
    if isinstance(e, Pow):
        return e.base, rational_value(e.exp)
    k = rational_value(e.index)
    return e.radicand, (1 / k if k is not None and k > 0 else None)


def _powered(e: Expr, k: Fraction) -> Expr:
    if k == 1 or e == Int(1):
        return e
    if k < 0:
        return Frac(Int(1), _powered(e, -k))
    if k.numerator == 1:
        return Root(e, num(Fraction(k.denominator)))
    return Pow(e, num(k))


def _over(c: Expr, k: Fraction, t: Sym) -> Expr:
    """``\\frac{c}{t^k}``."""
    if k == 0:
        return c
    if isinstance(c, Neg):
        return Neg(_over(c.arg, k, t))
    if isinstance(c, Frac) and c.den.free_of(t):
        return Frac(c.num, mul(c.den, _powered(t, k)))
    return Frac(c, _powered(t, k))


# -- roots -------------------------------------------------------------------------------
def _root_by_ratio(goal: Limit, solve: Solve) -> Derivation | None:
    """``\\sqrt[n]{a_n}`` has the limit of ``\\frac{a_{n+1}}{a_n}``, for
    positive ``a_n``: ``\\frac{\\sqrt[n]{n!}}{n} = \\sqrt[n]{\\frac{n!}{n^n}}``."""
    n = goal.var
    if not has_combinatorial(goal.expr):
        return None
    a = _to_the_n(goal.expr, n)
    if a is None:
        return None
    quotient = neighbour_quotient(a, n)
    inner = solve(Limit(quotient, n, goal.point, goal.side))
    if inner is None or is_no_limit(inner.result):
        return None
    params: dict[str, Param] = {"a": a, "q": quotient}
    return _one_step("lim.root_ratio", goal, inner.result, params, (inner,))


def _to_the_n(e: Expr, n: Sym) -> Expr | None:
    """``e^n`` for a product of ``n``-th roots and other factors."""
    if isinstance(e, Mul):
        parts = [_to_the_n(f, n) for f in e.factors]
        known = [p for p in parts if p is not None]
        return mul(*known) if len(known) == len(parts) else None
    if isinstance(e, Frac):
        top, below = _to_the_n(e.num, n), _to_the_n(e.den, n)
        return None if top is None or below is None else Frac(top, below)
    if isinstance(e, Root) and e.index == n:
        return e.radicand
    if isinstance(e, Pow) and e.exp == Frac(Int(1), n):
        return e.base
    return None if has_combinatorial(e) else (e if e == Int(1) else Pow(e, n))


# -- factors -----------------------------------------------------------------------------
def factor_limits(goal: Limit, solve: Solve) -> Derivation | None:
    """One factor with a finite limit that is not 0, and the rest."""
    t = goal.var
    if not infinity_sign(goal.point):
        return None
    f = goal.expr
    sign = 1
    if isinstance(f, Neg):
        sign, f = -1, f.arg
    top, bottom = (f.num, f.den) if isinstance(f, Frac) else (f, Int(1))
    ups = list(top.factors) if isinstance(top, Mul) else [top]
    downs = list(bottom.factors) if isinstance(bottom, Mul) else [bottom]
    moving = [(e, side) for side, es in ((1, ups), (-1, downs)) for e in es if not e.free_of(t)]
    if len(moving) < 2:
        return _constant_factor(goal, moving, solve) if moving else None
    for e, side in moving:
        own = solve(Limit(e, t, goal.point, goal.side))
        if own is None or is_no_limit(own.result) or infinity_sign(own.result):
            continue
        if rational_value(own.result) == 0:
            continue
        left = [x for x in ups if side < 0 or x is not e]
        right = [x for x in downs if side > 0 or x is not e]
        rest = mul(*left) if left else Int(1)
        if right and right != [Int(1)]:
            rest = Frac(rest, mul(*right))
        inner = solve(Limit(rest, t, goal.point, goal.side))
        if inner is None or is_no_limit(inner.result):
            return None
        value = _combined(own.result, inner.result, side, sign)
        if value is None:
            return None
        params = {"u": e, "v": rest, "a": own.result, "b": inner.result}
        return _one_step("lim.factor_limits", goal, value, params, (own, inner))
    return None


def _limits_of_terms(goal: Limit, solve: Solve) -> Derivation | None:
    """``\\sqrt[n]{n} - 1``: a sum whose terms have finite limits that need
    steps of their own."""
    f, t = goal.expr, goal.var
    if not isinstance(f, Add) or not infinity_sign(goal.point):
        return None
    found: list[Derivation] = []
    values: list[Expr] = []
    for term in f.terms:
        if term.free_of(t):
            values.append(term)
            continue
        size = term.arg if isinstance(term, Neg) else term
        own = solve(Limit(size, t, goal.point, goal.side))
        if own is None or is_no_limit(own.result) or infinity_sign(own.result):
            return None
        found.append(own)
        values.append(neg(own.result) if size is not term else own.result)
    value = normalize(add(*values), COMBINE)
    return _one_step("lim.sum_of_limits", goal, value, {}, tuple(found))


def _constant_factor(
    goal: Limit, moving: list[tuple[Expr, int]], solve: Solve
) -> Derivation | None:
    """``\\frac{1}{\\sqrt[n]{n}}``: only one factor depends on the variable."""
    ((g, side),) = moving
    if g == goal.expr:
        return None
    own = solve(Limit(g, goal.var, goal.point, goal.side))
    if own is None or is_no_limit(own.result):
        return None
    if infinity_sign(own.result):
        if side > 0:
            return None  # a multiple of a growing factor is one of the facts
        value: Expr = Int(0)
    elif rational_value(own.result) == 0 and side < 0:
        return None
    else:
        value = normalize(_with_factor(goal.expr, g, own.result), COMBINE)
    return _one_step("lim.one_factor", goal, value, {"u": g, "a": own.result}, (own,))


def _with_factor(f: Expr, g: Expr, by: Expr) -> Expr:
    """``f`` with its factor ``g`` replaced."""
    if f is g:
        return by
    if isinstance(f, (Neg, Mul, Frac)):
        return f.rebuild(tuple(_with_factor(c, g, by) for c in f.children()))
    return f


def _combined(a: Expr, b: Expr, side: int, sign: int) -> Expr | None:
    """``a b`` or ``\\frac{b}{a}``."""
    v = mp_value(a, {})
    if v is None or v.imag or not v.real:
        return None
    if infinity_sign(b):
        up = infinity_sign(b) * sign * (1 if v.real > 0 else -1)
        return INF if up > 0 else NEG_INF
    whole = mul(a, b) if side > 0 else Frac(b, a)
    return normalize(whole if sign > 0 else neg(whole), COMBINE)


__all__ = ["factor_limits", "first_methods", "highest_powers", "is_sequence", "last_methods"]
