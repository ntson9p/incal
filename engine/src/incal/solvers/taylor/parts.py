r"""Taylor polynomials of long sums and products from those of their parts:
``\frac{5-3x}{(3x+2)^2}\cosh x`` at 3, ``\frac{\ln(3-x)}{1-x}`` at -1.

The derivatives of the whole function would fill pages, those of the parts are
short. Every part is a function of its own (``g``, ``h``) with its own steps;
then the polynomials are added, or multiplied without the higher powers.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace
from typing import Final

from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import add, mul
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Int, Meta, Mul, Neg, Pow, Tuple
from incal.ir.normal import rational_value
from incal.solvers.taylor.derivatives import polynomial_call, statement
from incal.solvers.taylor.general import ONE
from incal.solvers.taylor.rewrite import constant
from incal.solvers.taylor.series import Setting
from incal.solvers.taylor.sums import monomial_of
from incal.verify.polynomial import read_polynomial
from incal.verify.taylor import degree_bound

NAMES: Final = "ghuvwpqr"
"""The names of the parts, the first ones that are free."""
MAX_PARTS: Final = 4
_BARE: Final = Meta(hints=("bare",))

type Solve = Callable[[Setting, int], Derivation | None]
"""Finds the polynomial of a part."""


def by_parts(s: Setting, n: int, solve: Solve) -> Derivation | None:
    """The steps from ``f`` to ``T_n(x)``; ``None`` when ``f`` is no sum or
    product, or a part has no polynomial."""
    whole = isinstance(s.f, Add)
    for parts in _splits(s):
        if not 2 <= len(parts) <= MAX_PARTS:
            continue
        found = _expanded(s, n, parts, solve)
        if found is not None:
            return _put_together(s, n, found, whole=whole)
    return None


def _splits(s: Setting) -> list[list[Expr]]:
    """The parts, first with all rational factors in one."""
    f = s.f
    if isinstance(f, Add):
        plain = [t for t in f.terms if degree_bound(t, s.x) is not None]
        rest = [t for t in f.terms if degree_bound(t, s.x) is None]
        return [[*([add(*plain)] if plain else []), *rest]]
    top, below = _factors(f)
    rational = [e for e in top if _is_rational(e, s)], [e for e in below if _is_rational(e, s)]
    others = [e for e in top if not _is_rational(e, s)]
    others += [Frac(ONE, e) for e in below if not _is_rational(e, s)]
    one = _quotient(*rational)
    apart = [_quotient(rational[0], []) if rational[0] else ONE]
    apart += [Frac(ONE, e) for e in rational[1]]
    return [[e for e in split if e != ONE] for split in ([one, *others], [*apart, *others])]


def _factors(e: Expr) -> tuple[list[Expr], list[Expr]]:
    """What is multiplied above and below the line."""
    if isinstance(e, Neg):
        top, below = _factors(e.arg)
        return [Int(-1), *top], below
    if isinstance(e, Mul):
        found = [_factors(f) for f in e.factors]
        return [x for t, _ in found for x in t], [x for _, b in found for x in b]
    if isinstance(e, Frac):
        above, under = _factors(e.num), _factors(e.den)
        return above[0] + under[1], above[1] + under[0]
    return [e], []


def _is_rational(e: Expr, s: Setting) -> bool:
    whole = isinstance(e, Pow) and isinstance(e.exp, Int)
    return degree_bound(e.base if isinstance(e, Pow) and whole else e, s.x) is not None


def _quotient(top: list[Expr], below: list[Expr]) -> Expr:
    above = [e for e in top if e != ONE]
    front = mul(*above) if above else ONE
    if front == ONE and not below:
        return ONE
    return Frac(front, mul(*below)) if below else front


type _Part = tuple[Expr, tuple[Expr, ...], Step]
"""The part, its coefficients, and the step that finds them."""


def _expanded(s: Setting, n: int, parts: list[Expr], solve: Solve) -> list[_Part] | None:
    taken = (*s.outer, s.name, s.x.name)
    free = [c for c in NAMES if c not in taken]
    if len(free) < len(parts):
        return None
    names = free[: len(parts)]
    out: list[_Part] = []
    for name, part in zip(names, parts, strict=True):
        own = replace(s, f=part, name=name, outer=(*taken, *names))
        d = solve(own, n)
        if d is None or not isinstance(d.result, Eq):
            return None
        coefficients = coefficients_of(d.result.rhs, s.power, n)
        if coefficients is None:
            return None
        out.append((part, coefficients, _part_step(own, n, d, d.result.rhs)))
    return out


def _part_step(s: Setting, n: int, d: Derivation, polynomial: Expr) -> Step:
    """``g(x) = \\ldots + O((x-a)^{n+1})``."""
    params: dict[str, Param] = {"call": s.call, "part": s.f, "n": Int(n), "at": Eq(s.x, s.a)}
    return Step(
        rule_id="taylor.part",
        kind=StepKind.SUBPROBLEM,
        level=Level.MAJOR,
        title=Msg.of("taylor-part.title", params),
        explanation=Msg.of("taylor-part", params),
        before=Eq(s.call, s.f),
        after=Eq(s.call, _with_order(s, n, polynomial)),
        children=d.steps,
    )


def _with_order(s: Setting, n: int, polynomial: Expr) -> Expr:
    read = read_polynomial(s.f, s.x)
    if read is not None and len(read) <= n + 1:
        return polynomial  # it is the whole function
    terms = polynomial.terms if isinstance(polynomial, Add) else (polynomial,)
    if polynomial in (Int(0), s.power):
        terms = (polynomial,)
    return add(*(t for t in terms if t != Int(0)), Apply("O", (Pow(s.power, Int(n + 1)),)))


def _put_together(s: Setting, n: int, found: list[_Part], *, whole: bool) -> Derivation:
    steps = tuple(step for _, _, step in found)
    listed = Tuple(
        tuple(Eq(part, step.after.rhs) for part, _, step in found if isinstance(step.after, Eq)),
        _BARE,
    )
    call = polynomial_call(s, n)
    params: dict[str, Param] = {"n": Int(n), "power": s.power, "call": call}
    total = found[0][1]
    for _, c, _ in found[1:]:
        total = _sum(total, c) if whole else _product(total, c)
    terms = [monomial_of(c, k, s.power) for k, c in enumerate(total) if rational_value(c) != 0]
    result = Eq(call, add(*terms) if terms else Int(0))
    key = "taylor-combine-sum" if whole else "taylor-combine-product"
    done = (
        statement("taylor.parts", "taylor-parts", s.f, listed, params, children=steps),
        statement("taylor.combine", key, listed, result, params),
    )
    return Derivation(s.f, result, done, float(len(done) + len(steps)))


def _sum(a: tuple[Expr, ...], b: tuple[Expr, ...]) -> tuple[Expr, ...]:
    return tuple(constant(add(u, v)) for u, v in zip(a, b, strict=True))


def _product(a: tuple[Expr, ...], b: tuple[Expr, ...]) -> tuple[Expr, ...]:
    out = []
    for k in range(len(a)):
        terms = [
            mul(a[i], b[k - i])
            for i in range(k + 1)
            if rational_value(a[i]) != 0 and rational_value(b[k - i]) != 0
        ]
        out.append(constant(add(*terms)) if terms else Int(0))
    return tuple(out)


# -- reading a polynomial --------------------------------------------------------------------------
def coefficients_of(e: Expr, power: Expr, n: int) -> tuple[Expr, ...] | None:
    """The coefficients of a polynomial that is written in powers of
    ``x - a``, ``None`` when it is written in another way."""
    out: list[Expr] = [Int(0)] * (n + 1)
    for term in e.terms if isinstance(e, Add) and e != power else (e,):
        read = _monomial(term, power)
        if read is None or read[1] > n or out[read[1]] != Int(0):
            return None
        out[read[1]] = constant(read[0])
    return tuple(out)


def _monomial(e: Expr, power: Expr) -> tuple[Expr, int] | None:
    """The number and the exponent of ``c (x-a)^k``."""
    if e == power:
        return ONE, 1
    if all(n != power for _, n in e.walk()):
        return e, 0
    if isinstance(e, Neg):
        inner = _monomial(e.arg, power)
        return None if inner is None else (Neg(inner[0]), inner[1])
    if isinstance(e, Pow) and e.base == power and isinstance(e.exp, Int):
        return ONE, e.exp.value
    if isinstance(e, Frac):
        above = _monomial(e.num, power)
        return None if above is None else (Frac(above[0], e.den), above[1])
    if isinstance(e, Mul):
        found = [_monomial(f, power) for f in e.factors]
        known = [f for f in found if f is not None]
        if len(known) < len(found):
            return None
        return mul(*(c for c, _ in known)), sum(k for _, k in known)
    return None


__all__ = ["by_parts", "coefficients_of"]
