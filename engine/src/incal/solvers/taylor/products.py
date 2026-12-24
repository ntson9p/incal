r"""Taylor polynomials from the known expansions of the parts:
``\frac{x}{e^x - 1}``, ``\tan x`` to a high degree, ``e^x \sin x``.

Every function in ``f`` is written with as many terms as the degree needs; then
they are put into one another, multiplied and divided, and only the powers up to
``(x-a)^n`` are kept.
"""

from __future__ import annotations

from typing import Final

from incal.algebra import poly
from incal.algebra.simplify import tidy
from incal.core.steps import Derivation, Param
from incal.ir.build import add, mul, num
from incal.ir.nodes import Apply, Eq, Expr, Frac, Int, Meta, Mul, Neg, Pow, Sym, Tuple
from incal.ir.subst import substitute
from incal.solvers.limit.series import (
    QUOTIENTS,
    Expansions,
    NoExpansionError,
    PrecisionLostError,
    printed,
)
from incal.solvers.sums.common import Chain
from incal.solvers.taylor.derivatives import polynomial_call, statement
from incal.solvers.taylor.general import ONE
from incal.solvers.taylor.rewrite import constant
from incal.solvers.taylor.series import Setting
from incal.solvers.taylor.sums import monomial_of
from incal.solvers.taylor.table import E, ascending

_BARE: Final = Meta(hints=("bare",))
MORE: Final = (1, 2, 3, 6, 12)
"""How many terms more than the degree are tried."""
MANY: Final = 10**6


def by_expansions(s: Setting, n: int) -> Derivation | None:
    """The steps from ``f`` to ``T_n(x)``; ``None`` when a part has no
    expansion with rational coefficients."""
    t = s.letter
    g = s.centred()
    ratios: dict[Expr, Expr] = {}
    powers: dict[Expr, Expr] = {}
    based = _with_e(g, t, powers)
    plain = _with_quotients(based, t, ratios)
    front, inner = _constant_out(plain, t)
    ex = None
    for more in MORE:
        ex = Expansions(t, Int(0), None, n + more)
        try:
            found = ex.expand(inner)
        except NoExpansionError:
            return None
        except PrecisionLostError:
            continue
        if found.v < 0:
            return None
        if found.o > n:
            break
    else:
        return None
    if not ex.shown:
        return None
    place: dict[Expr, Expr] = {t: s.power}
    chain = Chain(s.f)
    if not s.at_zero:
        whole = Eq(s.x, add(s.a, s.power))
        params: dict[str, Param] = {"x": s.x, "power": s.power, "whole": whole}
        chain.go(substitute(g, place), "taylor.center", "taylor-center", params)
    if powers:
        said = substitute(_listed([Eq(a, b) for a, b in powers.items()]), place)
        after = substitute(based, place)
        chain.go(after, "taylor.exponential", "taylor-exponential", {"identity": said})
    if ratios:
        said = substitute(_listed([Eq(a, b) for a, b in ratios.items()]), place)
        after = substitute(plain, place)
        chain.go(after, "taylor.quotient", "taylor-quotient", {"identity": said})
    if front != ONE:
        said = substitute(Eq(plain, _in_front(front, inner)), place)
        after = substitute(_in_front(front, inner), place)
        chain.go(after, "taylor.constant", "taylor-constant", {"identity": said})
    known = [Eq(e.expr, printed(e.series, t, Int(0), MANY)) for e in ex.shown]
    listed = substitute(_listed(known), place)
    call = polynomial_call(s, n)
    if front == ONE:
        kept = tuple(found.coef(k) for k in range(n + 1))
        result = Eq(call, substitute(ascending(poly.trim(kept), t, sorted_=True), place))
    else:
        terms = []
        for k in range(n + 1):
            c = found.coef(k)
            term = monomial_of(constant(mul(num(abs(c)), front)), k, s.power)
            if c:
                terms.append(Neg(term) if c < 0 else term)
        result = Eq(call, add(*terms) if terms else Int(0))
    said_n: dict[str, Param] = {"n": Int(n), "power": s.power, "call": call}
    steps = (
        *chain.steps,
        statement("taylor.expansions", "taylor-expansions", chain.current, listed, said_n),
        statement("taylor.combine", "taylor-combine", listed, result, said_n),
    )
    return Derivation(s.f, result, steps, float(len(steps)))


def _constant_out(e: Expr, t: Sym) -> tuple[Expr, Expr]:
    """``e`` and ``e^{\\cos t - 1}`` for ``e^{\\cos t}``: the exponent has to
    begin with 0."""
    if isinstance(e, Mul):
        parts = [_constant_out(f, t) for f in e.factors]
        fronts = [f for f, _ in parts if f != ONE]
        return (tidy(mul(*fronts)) if fronts else ONE), mul(*(g for _, g in parts))
    if not (isinstance(e, Pow) and e.base == E) or e.exp.free_of(t):
        return ONE, e
    for more in MORE:
        try:
            found = Expansions(t, Int(0), None, more).expand(e.exp)
        except NoExpansionError:
            return ONE, e
        except PrecisionLostError:
            continue
        if found.o < 1:
            continue
        c = found.coef(0)
        if not c or found.v < 0:
            return ONE, e
        return tidy(Pow(E, num(c))), Pow(E, add(e.exp, num(-c) if c < 0 else Neg(num(c))))
    return ONE, e


def _in_front(front: Expr, inner: Expr) -> Expr:
    return mul(front, *(inner.factors if isinstance(inner, Mul) else (inner,)))


def _with_e(e: Expr, t: Sym, seen: dict[Expr, Expr]) -> Expr:
    """``(1+t)^{1/t}`` as ``e^{\\frac{\\ln(1+t)}{t}}``."""
    kids = e.children()
    new = tuple(_with_e(c, t, seen) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if not isinstance(out, Pow) or out.exp.free_of(t) or out.base == E:
        return out
    log = Apply("ln", (out.base,))
    k = out.exp
    whole = (
        Frac(mul(k.num, log) if k.num != ONE else log, k.den)
        if isinstance(k, Frac)
        else mul(k, log)
    )
    seen[out] = Pow(E, whole)
    return seen[out]


def _with_quotients(e: Expr, t: Sym, seen: dict[Expr, Expr]) -> Expr:
    """``\\tan u`` as ``\\frac{\\sin u}{\\cos u}``."""
    kids = e.children()
    new = tuple(_with_quotients(c, t, seen) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if not isinstance(out, Apply) or out.fn not in QUOTIENTS or out.free_of(t):
        return out
    top, below = QUOTIENTS[out.fn]
    seen[out] = Frac(ONE if top is None else Apply(top, out.args), Apply(below, out.args))
    return seen[out]


def _listed(items: list[Eq]) -> Expr:
    return items[0] if len(items) == 1 else Tuple(tuple(items), _BARE)


__all__ = ["by_expansions"]
