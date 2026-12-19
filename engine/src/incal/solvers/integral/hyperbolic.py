"""Hyperbolic functions written with exponentials (docs/06 §2.6).

``int.hyperbolic_exp`` uses the definitions
``\\sinh u = \\frac{e^u - e^{-u}}{2}`` and ``\\cosh u = \\frac{e^u + e^{-u}}{2}``
and multiplies out, when that makes the integrand simpler:

* next to an exponential ``e^{v}``, the powers of ``e`` combine
  (``e^x \\sinh x = \\frac{e^{2x} - 1}{2}``; integration by parts would go in a
  circle here, because ``\\int e^x\\sinh x\\,dx`` comes back with factor 1);
* with a logarithm in the argument, ``e^{\\ln w} = w`` leaves powers
  (``\\sinh(\\ln x) = \\frac{x - x^{-1}}{2}`` for ``x > 0``, where
  ``\\sinh(\\ln x)`` is defined).

Both are identities wherever the integrand is defined.
"""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction

from incal.algebra.terms import normalize, read_sum
from incal.core.steps import Derivation, Param
from incal.ir.build import E, add, mul, num
from incal.ir.nodes import Apply, Eq, Expr, Frac, Int, Integral, Neg, Pow, Sym
from incal.solvers.integral.common import (
    EXPANDED,
    TIDY,
    depends,
    linear_parts,
    power,
    tidy,
)
from incal.solvers.integral.rewrite import rewritten
from incal.solvers.integral.search import Method, Search

COST = 0.6
MAX_POWER = 3
"""Products of more hyperbolic factors are not multiplied out."""

_SIGNS = {"sinh": -1, "cosh": 1}
"""``\\sinh u = \\frac{e^u - e^{-u}}{2}``, ``\\cosh u = \\frac{e^u + e^{-u}}{2}``."""


def definition(fn: str, u: Expr) -> Eq:
    """``\\sinh u = \\frac{e^u - e^{-u}}{2}`` or the cosine twin."""
    up, down = Pow(E, u), Pow(E, tidy(Neg(u)))
    top = add(up, Neg(down)) if _SIGNS[fn] < 0 else add(up, down)
    return Eq(Apply(fn, (u,)), Frac(top, Int(2)))


def _has_log(e: Expr) -> bool:
    return any(isinstance(n, Apply) and n.fn == "ln" for _, n in e.walk())


def _exponential(base: Expr, exp: object, x: Sym) -> bool:
    """``e^{v}`` (or ``\\exp v``) with ``v`` depending on ``x``."""
    if base == E and isinstance(exp, Expr):
        return depends(exp, x)
    return isinstance(base, Apply) and base.fn == "exp" and depends(base, x)


def exponential_form(f: Expr, x: Sym) -> tuple[Expr, Eq, bool] | None:
    """``f`` with its hyperbolic sines and cosines written with exponentials
    and multiplied out; the definition used and whether a logarithm was in an
    argument. ``None`` when that does not help (see the module notes)."""
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return None
    t = terms[0]
    hyperbolic: list[tuple[str, Expr, int]] = []
    others: list[Expr] = []
    exponential = False
    for base, exp in t.factors:
        if isinstance(base, Apply) and base.fn in _SIGNS and len(base.args) == 1:
            if not (isinstance(exp, Fraction) and exp.denominator == 1 and exp > 0):
                return None
            hyperbolic.append((base.fn, base.args[0], int(exp)))
            continue
        exponential = exponential or _exponential(base, exp, x)
        if exp == 1:
            others.append(base)
        else:
            others.append(power(base, num(exp) if isinstance(exp, Fraction) else exp))
    if not hyperbolic or sum(n for _, _, n in hyperbolic) > MAX_POWER:
        return None
    log = all(_has_log(u) for _, u, _ in hyperbolic)
    linear = all(linear_parts(u, x) is not None for _, u, _ in hyperbolic)
    if not (log or (exponential and linear)):
        return None
    products: list[tuple[Fraction, list[Expr]]] = [(t.coef, others)]
    for fn, u, n in hyperbolic:
        up, down = Pow(E, u), Pow(E, tidy(Neg(u)))
        for _ in range(n):
            products = [
                (c / 2 * sign, [*fs, factor])
                for c, fs in products
                for sign, factor in ((1, up), (_SIGNS[fn], down))
            ]
    parts = [tidy(mul(num(c), *fs)) for c, fs in products]
    g = normalize(add(*parts), EXPANDED)
    fn, u, _n = hyperbolic[0]
    return g, definition(fn, u), log


def _hyperbolic_exp(node: Integral, search: Search) -> Iterator[Derivation]:
    found = exponential_form(node.expr, node.var)
    if found is None:
        return
    g, identity, log = found
    message = "int-hyperbolic-exp-log" if log else "int-hyperbolic-exp"
    params: dict[str, Param] = {"identity": identity}
    d = rewritten(node, g, "int.hyperbolic_exp", message, params, search, COST)
    if d is not None:
        yield d


METHODS = [Method("int.hyperbolic_exp", COST, _hyperbolic_exp)]

__all__ = ["METHODS", "definition", "exponential_form"]
