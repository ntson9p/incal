r"""Functions of ``x`` in the answers of inverse transforms: their slopes, also for functions
without a formula, and like terms put together."""

from __future__ import annotations

from incal.ir.nodes import Add, Apply, At, Derivative, Expr, Frac, Int, Mul, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.integral.common import derivative
from incal.solvers.mellin.common import (
    ONE,
    ZERO,
    exponent,
    factors,
    minus,
    neat,
    product,
    quotient,
    tidy,
    total,
)
from incal.solvers.odes.common import terms_of


def slope(h: Expr, x: Sym) -> Expr | None:
    """``h'(x)`` for sums and products with ``f(u)``, ``f'(x)`` and ``f'(u)``"""
    if h.free_of(x):
        return ZERO
    if not any(isinstance(n, (Derivative, At)) or _is_name(n) for _, n in h.walk()):
        found = derivative(h, x)
        return None if found is None else found.result
    if isinstance(h, (Neg, Add)):
        parts = [slope(t, x) for t in h.children()]
        known = [p for p in parts if p is not None]
        if len(known) != len(parts):
            return None
        return minus(known[0]) if isinstance(h, Neg) else total(*known)
    if isinstance(h, Frac):
        if h.den.free_of(x):
            above = slope(h.num, x)
            return None if above is None else quotient(above, h.den)
        return slope(product(h.num, Pow(h.den, Int(-1))), x) if _is_power(h.den, x) else None
    if isinstance(h, Mul):
        out = []
        for i, f in enumerate(h.factors):
            d = slope(f, x)
            if d is None:
                return None
            out.append(product(*h.factors[:i], d, *h.factors[i + 1 :]))
        return total(*out)
    if isinstance(h, Derivative) and h.var == x and _is_name(h.expr):
        return Derivative(h.expr, x, h.order + 1)
    inner = h.point if isinstance(h, At) else h.args[0] if isinstance(h, Apply) else None
    if inner is None:
        return None
    d = slope(inner, x)
    if d is None:
        return None
    if isinstance(h, At) and isinstance(h.expr, Derivative) and _is_name(h.expr.expr):
        return product(d, At(Derivative(h.expr.expr, h.var, h.expr.order + 1), h.var, h.point))
    if isinstance(h, Apply) and len(h.args) == 1:
        first = Derivative(Apply(h.fn, (x,), h.meta), x)
        return first if inner == x else product(d, At(first, x, inner))
    return None


def _is_name(e: Expr) -> bool:
    return isinstance(e, Apply) and not e.is_known


def _is_power(e: Expr, x: Sym) -> bool:
    return exponent(e, x) is not None


def gathered(e: Expr, x: Sym) -> Expr:
    """``(x^2+x+1)e^{-x}`` for ``x^2e^{-x} - xe^{-x} + 2xe^{-x} + e^{-x}``"""
    groups: dict[Expr, dict[int, list[Expr]]] = {}
    terms = terms_of(e)
    for t in terms:
        n, front, rest = _parted(t, x)
        groups.setdefault(rest, {}).setdefault(n, []).append(front)
    if len(groups) == len(terms) or all(
        rest == ONE for rest, by in groups.items() if sum(map(len, by.values())) > 1
    ):
        return e
    out = []
    for rest, by in groups.items():
        line = [
            product(c, x if n == 1 else Pow(x, Int(n)) if n else ONE)
            for n in sorted(by, reverse=True)
            if (c := neat(total(*by[n]))) != ZERO
        ]
        if line:
            out.append(product(total(*line), rest))
    return tidy(total(*out))


def _parted(t: Expr, x: Sym) -> tuple[int, Expr, Expr]:
    """``n``, ``c`` and ``g`` for ``cx^n g(x)``"""
    n = 0
    front: list[Expr] = []
    below: list[Expr] = []
    rest: list[Expr] = []
    under_rest: list[Expr] = []
    for f, under in factors(t):
        k = None if f.free_of(x) else rational_value(exponent(f, x) or ZERO)
        if f.free_of(x):
            (below if under else front).append(f)
        elif k and k.denominator == 1 and not under and k > 0:
            n += int(k)
        else:
            (under_rest if under else rest).append(f)
    return (
        n,
        quotient(product(*front), product(*below)),
        quotient(product(*rest), product(*under_rest)),
    )


__all__ = ["gathered", "slope"]
