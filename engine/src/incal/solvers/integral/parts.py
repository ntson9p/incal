"""Integration by parts (docs/06 §2.3): ``\\int u\\,dv = uv - \\int v\\,du``.

``u`` is chosen by the LIATE order (logarithms, inverse trigonometric
functions, algebraic, trigonometric, exponential): the factor that comes
first becomes ``u``, the rest ``dv``. A lone logarithm or inverse function
is integrated as ``u`` with ``dv = dx``. Repeated integration by parts
(``x^2 e^x``) happens by itself: the new integral is solved by the same
search.

Two choices outside LIATE lead to special functions (:mod:`.special`):
``dv = x^{-n}\\,dx`` for ``\\frac{e^x}{x^n}`` (and sines, cosines), down to
``\\operatorname{Ei}``, and ``dv = x e^{cx^2}\\,dx`` for ``x^n e^{cx^2}``, down to
``\\operatorname{erf}`` or ``\\operatorname{erfi}``.

**Cyclic integrals** (``e^{ax}\\sin bx``): integrating by parts twice brings
back a multiple ``k`` of the original integral ``I``, so
``I = A - B + kI`` and ``I = \\frac{A - B}{1 - k}``.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction

from incal.algebra.terms import Exponent, Term, normalize, read_sum, write_sum
from incal.core.steps import Derivation, Level, Step
from incal.ir.build import E, add, mul, num, sub
from incal.ir.nodes import Apply, Derivative, Expr, Frac, Integral, Neg, Sym
from incal.solvers.integral.common import (
    FULL,
    TIDY,
    as_poly,
    bracketed,
    depends,
    derivative,
    goal_step,
    linear_parts,
    rational,
    rewrite_step,
    subproblem,
    tidy,
)
from incal.solvers.integral.search import Method, Search, tidied

PARTS_COST = 2.5
CYCLIC_COST = 4.0

_LOG = frozenset({"ln", "log"})
_INVERSE = frozenset(
    {
        "arcsin",
        "arccos",
        "arctan",
        "arccot",
        "arcsec",
        "arccsc",
        "arsinh",
        "arcosh",
        "artanh",
        "arcoth",
        "arsech",
        "arcsch",
    }
)
_TRIG = frozenset({"sin", "cos", "sinh", "cosh"})

LOG, INV, ALG, TRIG, EXP, OTHER = range(6)
"""The LIATE classes, in order."""


def liate(base: Expr, exp: object, x: Sym) -> int:
    """The LIATE class of the factor ``base^exp``."""
    whole = isinstance(exp, Fraction) and exp.denominator == 1 and exp > 0
    if isinstance(base, Apply) and whole:
        if base.fn in _LOG:
            return LOG
        if base.fn in _INVERSE:
            return INV
        if base.fn in _TRIG and exp == 1:
            return TRIG
        if base.fn == "exp":
            return EXP
    if base == E or (isinstance(exp, Expr) and depends(exp, x) and not depends(base, x)):
        return EXP
    if whole and as_poly(base, x) is not None:
        return ALG
    return OTHER


@dataclass(frozen=True)
class _Split:
    u: Expr
    dv: Expr
    kind: int


def _splits(f: Expr, x: Sym, kinds: tuple[int, ...] = (LOG, INV, ALG)) -> list[_Split]:
    """Choices of ``u`` (of the given LIATE classes) and ``dv`` for ``f``,
    best first."""
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return []
    t = terms[0]
    moving = [
        (b, e) for b, e in t.factors if depends(b, x) or (isinstance(e, Expr) and depends(e, x))
    ]
    fixed = [(b, e) for b, e in t.factors if (b, e) not in moving]
    classes = [liate(b, e, x) for b, e in moving]
    out: list[_Split] = []
    if len(moving) == 1:
        if classes[0] in (LOG, INV):
            out.append(_Split(f, write_sum([Term(Fraction(1))]), classes[0]))
        return out
    order = sorted(range(len(moving)), key=lambda i: (classes[i], i))
    for i in order[:2]:
        if classes[i] not in kinds:
            continue
        u = write_sum([Term(Fraction(1), (moving[i],))], TIDY)
        rest = [m for j, m in enumerate(moving) if j != i]
        dv = write_sum([Term(t.coef, (*fixed, *rest))], TIDY)
        out.append(_Split(u, dv, classes[i]))
    return out


def _moving_exponent(e: object, x: Sym) -> bool:
    return isinstance(e, Expr) and depends(e, x)


def _special_splits(f: Expr, x: Sym) -> list[_Split]:
    """Choices LIATE misses, for integrands whose antiderivative needs a
    special function (:mod:`.special`):

    * a reciprocal power ``(ax + b)^{-n}`` (``n ≥ 2``) times an exponential,
      sine or cosine: ``dv = (ax + b)^{-n}\\,dx`` lowers the power until
      ``\\int \\frac{e^x}{x}\\,dx = \\operatorname{Ei}(x)`` is left
      (``u = e^x``);
    * ``x^n e^{cx^2 + k}`` (``n ≥ 2``): ``dv = x e^{cx^2 + k}\\,dx``, whose
      integral is elementary, and ``u = x^{n-1}``; this lowers the power by
      2 until ``\\int e^{cx^2 + k}\\,dx`` (an error function) is left.
    """
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return []
    t = terms[0]
    moving = [(b, e) for b, e in t.factors if depends(b, x) or _moving_exponent(e, x)]
    fixed = [(b, e) for b, e in t.factors if (b, e) not in moving]
    if len(moving) != 2:
        return []
    out: list[_Split] = []
    for (b, e), other in (moving, moving[::-1]):
        if not isinstance(e, Fraction) or e.denominator != 1 or linear_parts(b, x) is None:
            continue
        kind = liate(*other, x)
        u: tuple[Expr, Exponent]
        dv: list[tuple[Expr, Exponent]]
        if e <= -2 and kind in (EXP, TRIG):
            u, dv = other, [(b, e)]
        elif e >= 2 and b == x and kind == EXP and _gaussian_exponent(other, x):
            u, dv = (b, e - 1), [(b, Fraction(1)), other]
        else:
            continue
        out.append(
            _Split(
                write_sum([Term(Fraction(1), (u,))], TIDY),
                write_sum([Term(t.coef, (*fixed, *dv))], TIDY),
                kind,
            )
        )
    return out


def _gaussian_exponent(factor: tuple[Expr, object], x: Sym) -> bool:
    """``e^{cx^2 + k}``: the exponent is quadratic without a linear term."""
    base, exp = factor
    if base != E or not isinstance(exp, Expr):
        return False
    p = as_poly(exp, x)
    return p is not None and len(p) == 3 and p[1] == 0


@dataclass(frozen=True)
class _Once:
    """``\\int f\\,dx = uv - \\int r\\,dx``, with its step."""

    step: Step
    uv: Expr
    r: Expr


def _once(node: Integral, split: _Split, search: Search) -> _Once | None:
    x = node.var
    v_node = Integral(split.dv, x)
    v_d = search.easy(v_node)
    if v_d is None:
        return None
    du_d = derivative(split.u, x)
    if du_d is None:
        return None
    v, du = v_d.result, du_d.result
    uv = tidy(mul(split.u, v))
    r = tidy(mul(v, du))
    after = sub(uv, Integral(r, x)) if rational(r) != 0 else uv
    children = [subproblem(Derivative(split.u, x), du_d)]
    if v_d.steps:
        children.append(subproblem(v_node, v_d))
    step = goal_step(
        "int.parts",
        "int-parts",
        node,
        after,
        tuple(children),
        {"u": split.u, "dv": bracketed(split.dv), "du": bracketed(du), "v": v, "x": x},
        cost=PARTS_COST + v_d.cost,
    )
    return _Once(step, uv, r)


def parts(node: Integral, search: Search) -> Iterator[Derivation]:
    """Integration by parts with each good choice of ``u``."""
    for split in (*_splits(node.expr, node.var), *_special_splits(node.expr, node.var)):
        once = _once(node, split, search)
        if once is None:
            continue
        head = Derivation(node, once.step.after, (once.step,), once.step.cost)
        rest = search.everything(once.step.after)
        if rest is None:
            continue
        yield tidied(head.then(rest), search.ctx)


def cyclic(node: Integral, search: Search) -> Iterator[Derivation]:
    """``e^{ax}\\sin bx`` and friends: parts twice, then solve for ``I``.
    A hyperbolic sine or cosine can take the exponential's part
    (``\\cosh x\\cos x``): ``u`` is then the sine or cosine both times."""
    x, f = node.var, node.expr
    splits = _cyclic_splits(f, x)
    if not splits:
        return
    first = _once(node, splits[0], search)
    if first is None or rational(first.r) == 0:
        return
    inner_node = Integral(first.r, x)
    inner_splits = _cyclic_splits(first.r, x)
    if not inner_splits:
        return
    second = _once(inner_node, inner_splits[0], search)
    if second is None or rational(second.r) == 0:
        return
    k = normalize(Frac(second.r, f), FULL)
    if depends(k, x) or rational(k) == 1:
        return
    yield _solve_for_integral(node, first, second, k, search)


def _cyclic_splits(f: Expr, x: Sym) -> list[_Split]:
    """The splits for the cyclic method: ``u`` the trigonometric factor of
    an exponential times a sine or cosine, or the sine or cosine of a
    hyperbolic times a circular function."""
    splits = _splits(f, x, (TRIG,))
    factors = _factors(f)
    if any(liate(b, e, x) == EXP for b, e in factors):
        return splits
    names = [b.fn for b, e in factors if isinstance(b, Apply) and e == 1]
    if len(factors) != 2 or len(names) != 2:
        return []
    circular = [n for n in names if n in ("sin", "cos")]
    if len(circular) != 1 or not set(names) - set(circular) <= {"sinh", "cosh"}:
        return []
    return [s for s in splits if isinstance(s.u, Apply) and s.u.fn in ("sin", "cos")]


def _factors(f: Expr) -> list[tuple[Expr, object]]:
    terms = read_sum(f, TIDY)
    return list(terms[0].factors) if len(terms) == 1 else []


def _solve_for_integral(
    node: Integral, first: _Once, second: _Once, k: Expr, search: Search
) -> Derivation:
    """``I = A - (B - kI)`` → ``I = \\frac{A - B}{1 - k}``."""
    s1 = first.step
    s2 = second.step.lifted(s1.after, _integral_path(s1.after))
    rest = tidy(sub(first.uv, second.uv))
    with_i = add(rest, Neg(node) if rational(k) == -1 else mul(k, node))
    collect = rewrite_step(
        "int.parts_collect",
        "int-parts-collect",
        s2.after,
        with_i,
        {"k": k, "integral": node},
        cost=0.3,
        level=Level.MINOR,
    )
    factor = tidy(sub(num(1), k))
    solved = tidy(Frac(rest, factor))
    solve_step = rewrite_step(
        "int.parts_cyclic",
        "int-parts-cyclic",
        with_i,
        solved,
        {"k": k, "integral": node, "factor": factor},
        cost=0.5,
    )
    steps = (s1, s2, collect, solve_step)
    cost = CYCLIC_COST + s1.cost + s2.cost
    return tidied(Derivation(node, solved, steps, cost), search.ctx)


def _integral_path(e: Expr) -> tuple[int, ...]:
    for path, n in e.walk():
        if isinstance(n, Integral):
            return path
    raise ValueError("no integral")


METHODS = [
    Method("int.parts", PARTS_COST, parts),
    Method("int.parts_cyclic", CYCLIC_COST, cyclic),
]

__all__ = ["METHODS", "liate"]
