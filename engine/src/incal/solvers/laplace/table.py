r"""The table of Laplace transforms, with the general rule for each use of it.

==================  =============================
``1``               ``\frac{1}{s}``
``t^n``             ``\frac{n!}{s^{n+1}}``
``t^p``, p > -1     ``\frac{\Gamma(p+1)}{s^{p+1}}``
``e^{at}``          ``\frac{1}{s-a}``
``\sin at``         ``\frac{a}{s^2+a^2}``
``\cos at``         ``\frac{s}{s^2+a^2}``
``\sinh at``        ``\frac{a}{s^2-a^2}``
``\cosh at``        ``\frac{s}{s^2-a^2}``
``u(t-a)``          ``\frac{e^{-as}}{s}``
``\delta(t-a)``     ``e^{-as}``
==================  =============================
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from math import factorial
from typing import Final

from incal.core.steps import Param
from incal.ir.build import num
from incal.ir.nodes import Apply, Expr, Gt, Int, Pow, Sym
from incal.ir.transforms import impulse
from incal.ir.transforms import step as unit_step
from incal.solvers.laplace.common import (
    ONE,
    PI,
    ZERO,
    Found,
    Work,
    exponential,
    fraction,
    gamma_value,
    is_before_zero,
    less,
    minus,
    power,
    product,
    quotient,
    root,
    square,
    step,
    tidy,
    total,
    whole,
)
from incal.verify.constants import UnsupportedError
from incal.verify.transform_terms import Term

WAVES: Final = ("sin", "cos", "sinh", "cosh")


@dataclass(frozen=True)
class Entry:
    """One use of the table: the value, the general rule and its letters."""

    value: Expr
    rule: tuple[Expr, Expr] | None = None
    where: tuple[Sym, Expr] | None = None
    key: str = "table"


def wave_image(fn: str, a: Expr, s: Expr) -> Expr:
    """``\\frac{a}{s^2+a^2}`` and the other three"""
    below = square(a) if fn in ("sin", "cos") else minus(square(a))
    top = a if fn in ("sin", "sinh") else s
    return quotient(top, tidy(total(power(s, Int(2)), below)))


def power_image(p: Expr, s: Expr) -> Expr:
    """``\\frac{\\Gamma(p+1)}{s^{p+1}}``"""
    q = fraction(p)
    n = whole(p)
    more = tidy(total(p, ONE)) if q is None else num(q + 1)
    if n is not None and n >= 0:
        return quotient(Int(factorial(n)), power(s, Int(n + 1)))
    if q is not None and q.denominator == 2:
        c, _ = gamma_value(q + 1)
        if q == Fraction(-1, 2):
            return root(quotient(PI, s))
        top = product(num(c.numerator), root(PI))
        return quotient(top, product(Int(c.denominator), power(s, more)))
    return quotient(Apply("Gamma", (more,)), power(s, more))


def _general(w: Work, special: Expr, choices: str) -> tuple[Sym, bool]:
    """A letter for the general rule, and whether it stands for something else here."""
    if isinstance(special, Sym):
        return special, False
    return w.new_letter(choices), True


def entry(w: Work, f: Expr) -> Entry | None:
    """The row of the table for ``f``, with nothing in front of it."""
    t, s = w.t, w.s
    if f == ONE:
        return Entry(quotient(ONE, s), key="table-one")
    if isinstance(f, Apply) and f.fn in WAVES:
        k, b = _line(w, f.args[0])
        if b == ZERO and k != ZERO:
            a, other = _general(w, k, "a b c k")
            rule = (Apply(f.fn, (product(a, t),)), wave_image(f.fn, a, s))
            return Entry(wave_image(f.fn, k, s), rule, (a, k) if other else None)
        return None
    if isinstance(f, Apply) and f.fn == "step":
        k, b = _line(w, f.args[0])
        if k != ONE:
            return None
        place = tidy(minus(b))
        if is_before_zero(w, place):
            return None
        w.need_place(place)
        a, other = _general(w, place, "a c b")
        shifted = Apply("step", (less(t, a),), f.meta)
        rule = (shifted, quotient(exponential(minus(a), s), s))
        if place == ZERO:
            return Entry(quotient(ONE, s), key="table-step-zero")
        value = quotient(exponential(minus(place), s), s)
        return Entry(value, rule, (a, place) if other else None)
    if isinstance(f, Apply) and f.fn == "impulse" and len(f.args) == 1:
        k, b = _line(w, f.args[0])
        if k != ONE:
            return None
        place = tidy(minus(b))
        if is_before_zero(w, place):
            return None
        if place == ZERO:
            return Entry(ONE, key="table-impulse-zero")
        w.need_place(place)
        a, other = _general(w, place, "a c b")
        rule = (impulse(less(t, a)), exponential(minus(a), s))
        return Entry(exponential(minus(place), s), rule, (a, place) if other else None)
    return _by_term(w, f)


def _by_term(w: Work, f: Expr) -> Entry | None:
    """``t^n`` and ``e^{at}``"""
    t, s = w.t, w.s
    one = single(w, f)
    if one is None or one.c != ONE or one.wave or one.start is not None:
        return None
    if one.p == ZERO:
        a, other = _general(w, one.rate, "a b c k")
        rule = (exponential(a, t), quotient(ONE, less(s, a)))
        return Entry(quotient(ONE, less(s, one.rate)), rule, (a, one.rate) if other else None)
    if one.rate != ZERO:
        return None
    n = whole(one.p)
    q = fraction(one.p)
    if q is not None and q <= -1:
        return None
    if n is not None:
        a, other = _general(w, one.p, "n m k")
        below = power(s, total(a, ONE))
        rule = (power(t, a), quotient(Apply("factorial", (a,)), below))
        return Entry(power_image(one.p, s), rule, (a, one.p))
    a, other = _general(w, one.p, "p q r")
    if q is None:
        w.needs.append(Gt(one.p, Int(-1)))
    rule = (Pow(t, a), quotient(Apply("Gamma", (total(a, ONE),)), Pow(s, total(a, ONE))))
    return Entry(power_image(one.p, s), rule, (a, one.p) if other else None, "table-gamma")


def single(w: Work, f: Expr) -> Term | None:
    """``f`` as one term, tidied."""
    from incal.solvers.laplace.common import joined  # noqa: PLC0415 - next to its use

    try:
        parts = w.reader().read(f)
    except UnsupportedError:
        return None
    if parts.spikes:
        return None
    terms = joined(parts)
    return terms[0] if len(terms) == 1 else None


def _line(w: Work, u: Expr) -> tuple[Expr, Expr]:
    try:
        k, b = w.reader().line(u)
    except UnsupportedError:
        return ZERO, ONE
    return tidy(k), tidy(b)


def from_table(w: Work, f: Expr) -> Found | None:
    """The transform of ``f`` by one row of the table."""
    e = entry(w, f)
    if e is None:
        return None
    goal = w.forward(f)
    params: dict[str, Param] = {"f": f}
    if e.rule is not None:
        params |= {"rule": _rule(w, e.rule)}
    key = e.key
    if e.where is not None:
        params |= {"a": e.where[0], "value": e.where[1]}
        key += "-with"
    return Found(goal, e.value, (step(key, goal, e.value, params),))


def _rule(w: Work, rule: tuple[Expr, Expr]) -> Expr:
    from incal.ir.nodes import Eq  # noqa: PLC0415 - next to its use

    return Eq(w.forward(rule[0]), rule[1])


def params_of(e: Entry) -> Mapping[str, Param]:  # pragma: no cover - for debugging
    return {"value": e.value}


__all__ = [
    "Entry",
    "entry",
    "from_table",
    "power_image",
    "single",
    "unit_step",
    "wave_image",
]
