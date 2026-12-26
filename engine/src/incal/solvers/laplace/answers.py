r"""An inverse transform in the form that an answer has: one bracket for each step function,
``\sin(\sqrt{\frac{k}{m}}\,t)`` with short roots, the powers of ``t`` last."""

from __future__ import annotations

from fractions import Fraction
from math import lcm, prod

from incal.algebra.simplify import tidy
from incal.algebra.terms import expand
from incal.ir.nodes import Add, Expr, Frac, Int, Neg, Pow
from incal.solvers.laplace.common import (
    ONE,
    E,
    Found,
    Work,
    facing,
    factors_of,
    minus,
    product,
    quotient,
    step,
    total,
)
from incal.solvers.laplace.forms import into_roots, short_surds, time_last, whole_answer
from incal.solvers.laplace.forward import transform
from incal.solvers.laplace.inverse import invert
from incal.solvers.odes.common import shortest


def in_short(w: Work, value: Expr) -> Expr:
    """The form that an answer has."""
    value = whole_answer(into_roots(value, w.is_positive_now), w.t)
    return time_last(short_surds(value), w.t)


def image_of(w: Work, f: Expr) -> Found:
    """``\\mathcal{L}\\{f\\}`` with its steps, written as an answer."""
    found = transform(w, f)
    value = _over_same(w, found.value)
    if value != found.value and found.steps and found.steps[-1].rule_id == "laplace.simplify":
        last = found.steps[-1]
        found = Found(found.start, last.before, found.steps[:-1])
    return found.then(value, lambda a, b: step("simplify", a, b, {}))


def _over_same(w: Work, e: Expr) -> Expr:
    """``\\frac{1 + e^{-\\pi s}}{s^2 + 1}`` for ``\\frac{1}{s^2+1} + \\frac{e^{-\\pi s}}{s^2+1}``,
    also when a number stands before one of the denominators"""
    if not isinstance(e, Add):
        return e
    groups: list[tuple[Expr, list[tuple[Expr, int]]]] = []
    for x in e.terms:
        inner = x.arg if isinstance(x, Neg) else x
        below = inner.den if isinstance(inner, Frac) else ONE
        top = inner.num if isinstance(inner, Frac) else inner
        top = minus(top) if isinstance(x, Neg) else top
        k = prod(f.value for f in factors_of(below) if isinstance(f, Int))
        below = product(*(f for f in factors_of(below) if not isinstance(f, Int)))
        for low, tops in groups:
            if low == below:
                tops.append((top, k))
                break
        else:
            groups.append((below, [(top, k)]))
    if len(groups) == len(e.terms):
        return e
    out: list[Expr] = []
    for below, parts in groups:
        k = lcm(*(k for _, k in parts))
        if len(parts) == 1 or below == ONE:
            out += [quotient(top, product(Int(k), below)) for top, k in parts]
            continue
        above = [tidy(product(Int(k // own), top)) for top, own in parts]
        top = total(*sorted(above, key=_delay))
        flat = not any(isinstance(n, Pow) and n.base == E for _, n in top.walk())
        top = shortest(tidy(top), tidy(expand(top))) if flat else top
        out.append(quotient(top, product(Int(k), below) if k > 1 else below))
    return facing(total(*out), w.s)


def _delay(e: Expr) -> tuple[Fraction, bool]:
    """Terms with ``e^{-as}`` stand last, ``e^{-2as}`` after ``e^{-as}``."""
    late = Fraction(0)
    for _, n in e.walk():
        if isinstance(n, Pow) and n.base == E:
            u = n.exp.arg if isinstance(n.exp, Neg) else n.exp
            parts = (
                [*factors_of(u.num), *factors_of(u.den)] if isinstance(u, Frac) else factors_of(u)
            )
            q = Fraction(prod(f.value for f in parts if isinstance(f, Int)))
            late += q or 1
    return late, isinstance(e, Neg)


def answer_of(w: Work, f: Expr) -> Found:
    """``\\mathcal{L}^{-1}\\{F\\}`` with its steps, written as an answer."""
    found = invert(w, f)
    value = in_short(w, found.value)
    if value != found.value and found.steps and found.steps[-1].rule_id == "laplace.simplify":
        last = found.steps[-1]
        found = Found(found.start, last.before, found.steps[:-1])
    return found.then(value, lambda a, b: step("simplify", a, b, {}))


__all__ = ["answer_of", "image_of", "in_short"]
