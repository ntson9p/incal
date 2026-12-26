r"""How a function that comes from the inverse transform is written: like terms together, one
bracket for each step function, one line for fractions with the same denominator, and no sum
that begins with a minus when another order avoids it."""

from __future__ import annotations

from collections.abc import Callable
from math import lcm

from incal.algebra.terms import expand
from incal.ir.build import num
from incal.ir.nodes import SWITCHES, Add, Apply, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.laplace.common import (
    ONE,
    minus,
    product,
    quotient,
    root,
    rooted,
    terms_of,
    tidy,
    total,
)
from incal.solvers.odes.common import shortest


def factors_of(e: Expr) -> tuple[Expr, ...]:
    if not isinstance(e, Mul):
        return (e,)
    return tuple(y for x in e.factors for y in factors_of(x))


def is_jump(e: Expr) -> bool:
    return isinstance(e, Apply) and e.fn in SWITCHES


def short_part(v: Expr) -> Expr:
    """One part of the answer; the step function stays next to the bracket."""
    if isinstance(v, Neg):
        return minus(short_part(v.arg))
    jumps = [x for x in factors_of(v) if is_jump(x)]
    if jumps:
        rest = product(*(x for x in factors_of(v) if x not in jumps))
        waves = any(isinstance(n, (Apply, Pow)) for _, n in rest.walk())
        return product(short_sum(rest) if waves else tidy(rest), *jumps)
    return short_sum(v)


def short_sum(v: Expr) -> Expr:
    """``\\frac{t}{2} - \\frac{1}{4}`` for ``\\frac{1}{4}(2t - 1)``"""
    if isinstance(v, Neg):
        return minus(short_sum(v.arg))
    top, below = (v.num, v.den) if isinstance(v, Frac) else (v, ONE)
    parts = factors_of(top)
    sums = [x for x in parts if isinstance(x, Add)]
    if len(sums) == 1 and (len(parts) > 1 or _has_inner(sums[0])):
        c = quotient(product(*(x for x in parts if x is not sums[0])), below)
        return total(*(rooted(tidy(product(c, x))) for x in sums[0].terms))
    return rooted(tidy(v))


def _has_inner(e: Add) -> bool:
    return any(isinstance(n, Frac) for x in e.terms for _, n in x.walk())


def whole_answer(v: Expr, t: Sym) -> Expr:
    """The whole answer, with one bracket for each step function."""
    groups: list[tuple[tuple[Expr, ...], list[Expr]]] = []
    for x in terms_of(total(*(short_part(y) for y in terms_of(v)))):
        sign = isinstance(x, Neg)
        y = x.arg if isinstance(x, Neg) else x
        jumps = tuple(z for z in factors_of(y) if is_jump(z))
        rest = product(*(z for z in factors_of(y) if z not in jumps))
        rest = minus(rest) if sign else rest
        for key, parts in groups:
            if key == jumps:
                parts.append(rest)
                break
        else:
            groups.append((jumps, [rest]))
    out: list[Expr] = []
    for jumps, parts in groups:
        body = one_line(_collected(total(*parts)), t)
        if not jumps:
            out.append(minus(body.arg) if isinstance(body, Neg) else body)
        elif body == ONE:
            out.append(product(*jumps))
        else:
            sign = isinstance(body, Neg)
            body = body.arg if isinstance(body, Neg) else body
            whole = product(*jumps) if body == ONE else product(body, *jumps)
            out.append(minus(whole) if sign else whole)
    return total(*out)


def time_last(e: Expr, t: Sym) -> Expr:
    """``\\omega\\zeta t`` for ``\\omega t\\zeta``"""
    children = e.children()
    if children:
        e = e.rebuild(tuple(time_last(c, t) for c in children))
    if isinstance(e, Mul) and t in e.factors:
        at = e.factors.index(t)
        last = max((i for i, x in enumerate(e.factors) if isinstance(x, Sym)), default=at)
        if last > at:
            rest = [x for i, x in enumerate(e.factors) if i != at]
            return Mul((*rest[:last], t, *rest[last:]))
    return e


def into_roots(e: Expr, is_positive: Callable[[Expr], bool]) -> Expr:
    """``\\frac{1}{\\sqrt{km}}`` for ``\\frac{1}{m}\\sqrt{\\frac{m}{k}}`` and ``m > 0``"""
    children = e.children()
    if children:
        e = e.rebuild(tuple(into_roots(c, is_positive) for c in children))
    if not isinstance(e, Frac):
        return e
    top, below = list(factors_of(e.num)), list(factors_of(e.den))
    for side, other in ((top, below), (below, top)):
        for i, r in enumerate(side):
            if not (isinstance(r, Root) and r.index == Int(2) and isinstance(r.radicand, Frac)):
                continue
            q = r.radicand
            # \\sqrt{a/m} \\cdot m = \\sqrt{am}, and \\sqrt{m/k}/m = 1/\\sqrt{km}
            for x in factors_of(q.den):
                if x in side and is_positive(x):
                    side.remove(x)
                    side[side.index(r)] = tidy(root(product(q, x, x)))
                    return quotient(product(*top), product(*below))
            for x in factors_of(q.num):
                if x in other and is_positive(x):
                    other.remove(x)
                    del side[i]
                    other.append(tidy(root(quotient(product(x, x), q))))
                    return quotient(product(*top), product(*below))
    return e


def _collected(v: Expr) -> Expr:
    """Like terms together, when this is shorter."""
    if not isinstance(v, Add):
        return v
    try:
        other = tidy(expand(v))
    except ValueError:
        return v
    return shortest(v, other)


# -- fractions and signs ---------------------------------------------------------------
def _apart(x: Expr) -> tuple[Expr, int, Expr]:
    """``(top, n, rest)`` for ``\\frac{top}{n \\cdot rest}``"""
    if isinstance(x, Neg):
        top, n, rest = _apart(x.arg)
        return minus(top), n, rest
    if not isinstance(x, Frac):
        return x, 1, ONE
    n = 1
    others: list[Expr] = []
    for y in factors_of(x.den):
        if isinstance(y, Int) and y.value > 0:
            n *= y.value
        else:
            others.append(y)
    return x.num, n, product(*others)


def one_line(v: Expr, t: Sym) -> Expr:
    """``\\frac{1 - \\cos 2t}{4}`` for ``\\frac{1}{4} - \\frac{\\cos 2t}{4}``: only when the
    denominators are the same, but for numbers."""
    terms = terms_of(v)
    if len(terms) < 2:
        return _signed(v, t)
    parts = [_apart(x) for x in terms]
    first = parts[0][2]
    same: list[tuple[Expr, int]] = []
    for top, n, rest in parts:
        if rest == first:
            same.append((top, n))
        elif rest != ONE and tidy(expand(total(rest, first))) == Int(0):
            same.append((minus(top), n))
        else:
            return _signed(v, t)
    size = lcm(*(n for _, n in same))
    if (size == 1 and first == ONE) or size != max(n for _, n in same):
        return _signed(v, t)
    if first == ONE and any(n == 1 for _, n in same):
        return _signed(v, t)
    tops = [_times(size // n, top) for top, n in same]
    whole = _signed(total(*tops), t)
    sign = isinstance(whole, Neg)
    whole = whole.arg if isinstance(whole, Neg) else whole
    below = first if size == 1 else product(Int(size), first)
    front, turned = first_positive(first)
    if turned:
        sign, below = not sign, front if size == 1 else product(Int(size), front)
    out = quotient(whole, below)
    return minus(out) if sign else out


def _times(n: int, e: Expr) -> Expr:
    if n == 1:
        return e
    if isinstance(e, Add) and any(isinstance(x, (Apply, Pow)) for _, x in e.walk()):
        return total(*(_times(n, x) for x in e.terms))
    if isinstance(e, Add):
        return product(Int(n), e)
    return tidy(product(Int(n), e))


def _signed(v: Expr, t: Sym) -> Expr:
    """No minus in front that can be avoided."""
    sign = isinstance(v, Neg)
    v = v.arg if isinstance(v, Neg) else v
    if isinstance(v, Frac) and isinstance(v.num, Add):
        top = _forward(_turned(v.num) if sign else v.num, t)
        if isinstance(top, Neg):
            return Neg(quotient(top.arg, v.den))
        return quotient(top, v.den)
    if isinstance(v, Add):
        v = _turned(v) if sign else v
        return _forward(v, t)
    return minus(v) if sign else v


def _turned(v: Add) -> Add:
    return Add(tuple(minus(x) for x in v.terms))


def _forward(v: Add, t: Sym) -> Expr:
    """``-(t - 2)`` for ``-t + 2``, ``2 - 2\\cos t`` for ``-2\\cos t + 2``"""
    if not isinstance(v.terms[0], Neg):
        return v
    if all(isinstance(x, Neg) for x in v.terms) or _is_polynomial(v, t):
        return Neg(_turned(v))
    at = next(i for i, x in enumerate(v.terms) if not isinstance(x, Neg))
    return Add((v.terms[at], *v.terms[:at], *v.terms[at + 1 :]))


def first_positive(e: Expr) -> tuple[Expr, bool]:
    """``a - b`` and a sign for ``-a + b``"""
    if isinstance(e, Neg):
        return e.arg, True
    if isinstance(e, Add) and isinstance(e.terms[0], Neg):
        return _turned(e), True
    return e, False


def _is_polynomial(v: Expr, t: Sym) -> bool:
    return not v.free_of(t) and not any(
        isinstance(n, Apply) or (isinstance(n, Pow) and not n.exp.free_of(t)) for _, n in v.walk()
    )


def surd_below(e: Expr) -> Expr:
    """``\\frac{1}{\\sqrt 2}`` for ``\\frac{\\sqrt 2}{2}``"""
    if isinstance(e, Neg):
        return minus(surd_below(e.arg))
    if isinstance(e, Frac) and isinstance(e.num, Root) and e.num.index == Int(2):
        m = rational_value(e.num.radicand)
        if m is not None and m == rational_value(e.den):
            return quotient(ONE, root(num(m)))
    return e


__all__ = [
    "factors_of",
    "first_positive",
    "into_roots",
    "is_jump",
    "one_line",
    "short_part",
    "short_sum",
    "surd_below",
    "time_last",
    "whole_answer",
]
