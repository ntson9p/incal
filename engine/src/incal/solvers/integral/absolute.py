"""Definite integrals of absolute values (docs/06 §2.2).

``|g|`` is ``g`` where ``g ≥ 0`` and ``-g`` where ``g ≤ 0``. To integrate it
from ``a`` to ``b`` we find the zeros of ``g`` strictly between the bounds,
split the integral at those where ``g`` changes sign (``int.abs_split``) and
on each part replace ``|g|`` by ``g`` or ``-g`` (``int.abs_sign``). Each part
is then an ordinary definite integral, solved by the definite-integral
solver as a sub-problem, and the values are added (``int.add_parts``). Only
innermost absolute values are removed at a time; nested ones are removed
when the parts are solved.

All zeros must be located exactly (:mod:`.zeros`: polynomials, ``\\sin``
and ``\\cos`` of linear arguments, products of these, …); otherwise the
method does not apply. Between two consecutive zeros ``g`` has no zero, so
its sign there is its sign at the midpoint. The bounds must be numbers.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass, replace
from itertools import pairwise

import mpmath

from incal.algebra.terms import expand
from incal.algebra.values import evaluate
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import Derivation, Level, Msg, Step, StepKind
from incal.ir.build import add
from incal.ir.nodes import (
    Apply,
    At,
    Bounds,
    Eq,
    Expr,
    Ge,
    Int,
    Integral,
    Le,
    Meta,
    Neg,
    Sym,
    Tuple,
)
from incal.ir.subst import substitute
from incal.solvers.integral.common import as_poly, depends, rewrite_step, subproblem, tidy
from incal.solvers.integral.zeros import DIGITS, compare, number, sign_at, zeros_on

Solve = Callable[[Integral], Derivation]
"""The definite-integral solver, used for each part."""

BARE = Meta(hints=("bare",))


@dataclass(frozen=True)
class _Piece:
    lower: Expr
    upper: Expr
    signs: tuple[int, ...]
    """The sign (+1 or -1) of each absolute value's argument on the part."""


def split_absolute(goal: Integral, ctx: Context, solve: Solve) -> Derivation | None:
    """Steps for a definite integral with absolute values in the integrand
    (see the module docstring), or ``None`` when the method does not apply
    or a part cannot be solved completely."""
    assert goal.lower is not None and goal.upper is not None
    f, x, a, b = goal.expr, goal.var, goal.lower, goal.upper
    nodes = _innermost(f, x)
    if not nodes or a.free_symbols() or b.free_symbols():
        return None
    order = compare(a, b)
    if not order:  # equal bounds (the integral is 0) or not comparable
        return None
    lo, hi = (a, b) if order < 0 else (b, a)
    found = zeros_on([n.args[0] for n in nodes], x, lo, hi)
    if found is None:
        return None
    cuts = [a, *(found if order < 0 else found[::-1]), b]
    pieces = _pieces(nodes, x, cuts)
    if pieces is None:
        return None
    if len(pieces) == 1:
        return _solve_piece(f, x, pieces[0], nodes, solve)
    return _split(goal, nodes, pieces, ctx, solve)


# -- the parts ---------------------------------------------------------------------------------
def _innermost(f: Expr, x: Sym) -> list[Apply]:
    """The absolute values in ``f`` whose argument depends on ``x`` and has no
    absolute value of its own, without repeats, in order of appearance."""
    found = [
        n
        for _, n in f.walk()
        if isinstance(n, Apply)
        and n.fn == "abs"
        and len(n.args) == 1
        and depends(n.args[0], x)
        and not _has_abs(n.args[0], x)
    ]
    return list(dict.fromkeys(found))


def _has_abs(e: Expr, x: Sym) -> bool:
    return any(isinstance(n, Apply) and n.fn == "abs" and depends(n, x) for _, n in e.walk())


def _pieces(nodes: list[Apply], x: Sym, cuts: list[Expr]) -> list[_Piece] | None:
    """The parts between consecutive cuts with the sign of every argument
    there; neighbours with the same signs are merged (a zero where no sign
    changes, such as the double zero of ``(x - 1)^2``, needs no split)."""
    out: list[_Piece] = []
    for p, q in pairwise(cuts):
        pv, qv = number(p), number(q)
        if pv is None or qv is None:
            return None
        with mpmath.workdps(DIGITS):
            middle = (pv + qv) / 2
        signs: list[int] = []
        for node in nodes:
            s = sign_at(node.args[0], x, middle)
            if s is None:
                return None
            signs.append(s)
        piece = _Piece(p, q, tuple(signs))
        if out and out[-1].signs == piece.signs:
            out[-1] = replace(out[-1], upper=q)
        else:
            out.append(piece)
    return out


def _split(
    goal: Integral, nodes: list[Apply], pieces: list[_Piece], ctx: Context, solve: Solve
) -> Derivation | None:
    """``\\int_a^b = \\int_a^{c_1} + … + \\int_{c_k}^b``, each part solved as
    a sub-problem, then the values added."""
    f, x = goal.expr, goal.var
    parts: list[Derivation] = []
    for piece in pieces:
        d = _solve_piece(f, x, piece, nodes, solve)
        if d is None:
            return None
        parts.append(d)
    whole = add(*(d.start for d in parts))
    points = [p.lower for p in pieces[1:]]
    args = [n.args[0] for n in nodes]
    split = rewrite_step(
        "int.abs_split",
        "int-abs-split" if len(args) == 1 else "int-abs-split-several",
        goal,
        whole,
        {
            "g": args[0] if len(args) == 1 else Tuple(tuple(args), BARE),
            "points": _listed([Eq(x, p) for p in points]),
            "x": x,
        },
        cost=0.5,
    )
    steps: list[Step] = [split]
    cost = split.cost
    current = whole
    for i, d in enumerate(parts):
        assert isinstance(d.start, Integral)
        part = replace(subproblem(d.start, d), level=Level.MAJOR)
        steps.append(part.lifted(current, (i,)))
        current = current.replace_at((i,), d.result)
        cost += d.cost
    done = Derivation(goal, current, tuple(steps), cost)
    from incal.solvers.integral.improper import divergent_sum  # noqa: PLC0415 - cycle

    diverging = divergent_sum(current, [d.result for d in parts])
    if diverging is not None:
        return done.then(diverging)  # an improper part diverges
    total = best(evaluate, current, ctx)
    if total is None or not total.steps:
        return done
    inner = total.steps
    if len(inner) == 1 and inner[0].kind is StepKind.GROUP:
        inner = inner[0].children  # one group is enough
    adding = Step(
        rule_id="int.add_parts",
        kind=StepKind.GROUP,
        level=Level.MAJOR,
        title=Msg.of("int-add-parts.title"),
        explanation=Msg.of("int-add-parts"),
        before=total.start,
        after=total.result,
        children=inner,
        cost=total.cost,
    )
    return done.then(Derivation(total.start, total.result, (adding,), total.cost))


def _solve_piece(
    f: Expr, x: Sym, piece: _Piece, nodes: list[Apply], solve: Solve
) -> Derivation | None:
    """On one part: replace each absolute value by ``g`` or ``-g``, then solve
    the ordinary definite integral that is left."""
    start = Integral(f, x, piece.lower, piece.upper)
    lo, hi = piece.lower, piece.upper
    if (compare(lo, hi) or 0) > 0:
        lo, hi = hi, lo
    current = start
    steps: list[Step] = []
    for node, sign in zip(nodes, piece.signs, strict=True):
        if not current.expr.contains(node):
            continue
        g = node.args[0]
        value = g if sign > 0 else _negated(g, x)
        after = Integral(tidy(substitute(current.expr, {node: value})), x, piece.lower, piece.upper)
        steps.append(
            rewrite_step(
                "int.abs_sign",
                "int-abs-sign",
                current,
                after,
                {
                    "x": x,
                    "a": lo,
                    "b": hi,
                    "sign": Ge(g, Int(0)) if sign > 0 else Le(g, Int(0)),
                    "formula": Eq(node, value),
                },
                cost=0.3,
            )
        )
        current = after
    rest = solve(current)
    if not _finished(rest.result):
        return None
    cost = sum(s.cost for s in steps) + rest.cost
    return Derivation(start, rest.result, (*steps, *rest.steps), cost)


def _negated(g: Expr, x: Sym) -> Expr:
    """``-g``, multiplied out for a polynomial (``1 - x^2``, not ``-(x^2 - 1)``)."""
    if as_poly(g, x) is not None:
        return expand(Neg(g))
    return tidy(Neg(g))


def _finished(e: Expr) -> bool:
    return not any(isinstance(n, (Integral, Bounds, At)) for _, n in e.walk())


def _listed(items: Sequence[Expr]) -> Expr:
    return items[0] if len(items) == 1 else Tuple(tuple(items), BARE)


__all__ = ["split_absolute"]
