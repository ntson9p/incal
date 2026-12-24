r"""Taylor polynomials and Taylor series (ADR-0019 §5, P5.5): which way is
taken, and the last steps to the answer.

* **Series** (no degree given): :func:`incal.solvers.taylor.series.find_series`
  finds the general term. Then come the numbers ``x`` for which the series
  converges to the function (:func:`_where`), and the first terms.
* **Functions that are polynomials**: the series ends.
* **Polynomials** of a given degree, or of degree 5 for a function without a
  simple general term: from the derivatives when these stay short
  (:mod:`incal.solvers.taylor.derivatives`), else the first terms of the series,
  for a quotient of polynomials by long division
  (:mod:`incal.solvers.taylor.division`),
  else from the known expansions of the parts
  (:mod:`incal.solvers.taylor.products`), else from the polynomials of the parts
  (:mod:`incal.solvers.taylor.parts`).
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Final, Literal

from incal.algebra import poly
from incal.core.steps import Derivation, Param, Step, VStatus
from incal.ir.build import add
from incal.ir.nodes import (
    REALS,
    Claim,
    Eq,
    Expr,
    In,
    Int,
    Meta,
    Ne,
    Root,
    Sum,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.solvers.taylor.derivatives import (
    MAX_ROWS,
    by_derivatives,
    polynomial_call,
    statement,
    table_of,
)
from incal.solvers.taylor.division import by_division
from incal.solvers.taylor.parts import by_parts
from incal.solvers.taylor.products import by_expansions
from incal.solvers.taylor.series import Series, Setting, find_series, finite_series, first_terms
from incal.solvers.taylor.sums import Reach, monomial_of
from incal.verify import series_functions
from incal.verify.defined import gaps, natural_set
from incal.verify.polynomial import read_polynomial
from incal.verify.power_series import converges_at, is_true, zeros_of
from incal.verify.real_values import undefined_part

FALLBACK: Final = 5
"""The degree of the polynomial for a function without a general term."""
SHORT: Final = 14
"""The derivatives are used before the series when none has more nodes."""
MORE_ROWS: Final = 10
"""So many derivatives are listed when there is no other way."""
_PARTS: Final = Meta(hints=("parts",))
_BARE: Final = Meta(hints=("bare",))

type Kind = Literal["series", "finite", "polynomial"]


@dataclass(frozen=True)
class Taylor:
    """A solution: its steps and what they establish."""

    d: Derivation
    kind: Kind
    where: Expr | None = None
    """The numbers ``x`` for which the series is the function."""
    holes: tuple[Expr, ...] = ()
    """The numbers of this set at which the function has no value."""
    degree: int | None = None
    fallback: bool = False
    """No general term was found, so the answer is a polynomial."""


def solve_taylor(s: Setting, degree: int | None) -> Taylor | None:
    """The steps to the Taylor series, or to ``T_n`` when a degree is given."""
    if degree is not None:
        return solve_polynomial(s, degree)
    whole = solve_series(s)
    if whole is not None:
        return whole
    polynomial = solve_polynomial(s, FALLBACK)
    return None if polynomial is None else replace(polynomial, fallback=True)


def solve_series(s: Setting) -> Taylor | None:
    """The steps to the Taylor series with its general term, or to the sum
    that ends."""
    found = finite_series(s)
    if found is not None:
        ended = _finite(s, found)
        if ended is not None:
            return ended
    series = find_series(s) if found is None else None
    return None if series is None else complete(s, series)


# -- series ----------------------------------------------------------------------------------------
def complete(s: Setting, found: Series) -> Taylor | None:
    """The steps after the series: where it holds, and the first terms.
    ``None`` when the function has no value in some part of this set."""
    x = s.x
    series = found.d.result
    where, steps = _where(s, found)
    holes = holes_of(s.f, x, where)
    given = conditions_for(s.f, x, where, holes)
    if given is None:
        return None
    shown = first_terms(found.total, s.power)
    claim = valid(where, holes, s, given)
    answer = Tuple((Claim("expansion", (s.f, series, shown)), claim), _PARTS)
    last = statement("taylor.result", "taylor-result", Eq(s.f, series), answer, {"f": s.f})
    whole = (*found.d.steps, *steps, last)
    d = Derivation(s.f, answer, whole, found.d.cost + len(steps) + 1)
    return Taylor(d, "series", where, holes)


def _where(s: Setting, found: Series) -> tuple[Expr, list[Step]]:
    """The set of the numbers ``x`` for which the series is the function."""
    x, reach = s.x, found.reach
    here = reach.statement(x, s.a)
    if reach.radius is None:
        return here, []
    listed = found.conditions
    params: dict[str, Param] = {
        "x": x,
        "conditions": listed[0] if len(listed) == 1 else Tuple(listed, _BARE),
        "set": here,
    }
    key = "taylor-where" if len(listed) == 1 else "taylor-where-several"
    if found.way == "integrated":
        key += "-integrated"
    before = Eq(s.f, found.d.result)
    steps = [statement("taylor.where", key, before, here, params)]
    wider, ends = with_ends(s, found.d.result, reach)
    if ends:
        after = wider.statement(x, s.a)
        at = [Eq(x, v) for v in ends]
        params = {"x": x, "ends": at[0] if len(at) == 1 else Tuple(tuple(at), _BARE)}
        params["set"] = after
        key = "taylor-ends" if len(at) == 1 else "taylor-both-ends"
        steps.append(statement("taylor.ends", key, before, after, params))
        here = after
    return here, steps


def with_ends(s: Setting, series: Expr, reach: Reach) -> tuple[Reach, list[Expr]]:
    """The ends at which the series still converges: its sum there is the
    function, if this is continuous at the end (Abel's theorem)."""
    assert reach.radius is not None
    lower, upper = reach.ends(s.a)
    low = reach.low or _holds_at(s, series, lower)
    high = reach.high or _holds_at(s, series, upper)
    ends = ((lower, low, reach.low), (upper, high, reach.high))
    new = [v for v, is_in, was in ends if is_in and not was]
    return replace(reach, low=low, high=high), new


def _holds_at(s: Setting, series: Expr, v: Expr) -> bool:
    sums = [n for _, n in series.walk() if isinstance(n, Sum)]
    if not all(converges_at(n, s.x, v) is True for n in sums):
        return False
    here: dict[Expr, Expr] = {s.x: v}
    if undefined_part(series_functions.at_number(s.f, here)) is not None:
        return False
    found = series_functions.check_at(s.f, series, [here])
    return found.status in (VStatus.PASSED, VStatus.NUMERIC)


def holes_of(f: Expr, x: Sym, where: Expr) -> tuple[Expr, ...]:
    """The numbers of the set for which ``f`` has no value: 0 for
    ``\\frac{\\sin x}{x}``."""
    out: dict[Expr, None] = {}
    for e in series_functions.critical(f, x):
        for v in zeros_of(e, x) or ():
            if is_true(where, x, v) is True and undefined_part(
                series_functions.at_number(f, {x: v})
            ):
                out[v] = None
    return tuple(out)


def conditions_for(
    f: Expr, x: Sym, where: Expr, holes: tuple[Expr, ...]
) -> tuple[Expr, ...] | None:
    """What has to be not 0 for ``f`` to have a value everywhere in the set,
    such as ``\\sin x``; ``None`` when this is not enough."""
    left = gaps(f, x, where, holes)
    if any(g.is_known or g.need.kind != "not zero" for g in left):
        return None
    return tuple(g.need.expr for g in left)


def valid(where: Expr, holes: tuple[Expr, ...], s: Setting, given: tuple[Expr, ...] = ()) -> Claim:
    """``for all x``, ``for -1 < x \\le 1`` or ``for \\sin x \\ne 0``."""
    away = (*(Ne(s.x, v) for v in holes), *(Ne(e, Int(0)) for e in given))
    if where == In(s.x, REALS):
        return Claim("valid_for", away) if away else Claim("valid_everywhere", (s.x,))
    return Claim("valid_for", (where, *away))


# -- functions that are polynomials ----------------------------------------------------------------
def _finite(s: Setting, found: Series) -> Taylor | None:
    """The answer for a function whose series ends."""
    natural = natural_set(s.f, s.x)
    if natural is None:
        return None
    everywhere, holes, given = natural
    p = found.d.result
    claim = valid(everywhere, holes, s, given)
    answer = Tuple((Eq(s.call if p == s.f else s.f, p), claim), _PARTS)
    steps, key = found.d.steps, "taylor-ends-here"
    before: Expr = Eq(s.f, p)
    params: dict[str, Param] = {"f": s.f, "at": Eq(s.x, s.a), "power": s.power}
    own = read_polynomial(s.f, s.x)
    if own is not None and p == s.f and not s.at_zero:
        last = statement("taylor.finite", "taylor-own-series-at", Eq(s.call, s.f), answer, params)
        return Taylor(Derivation(s.f, answer, (last,), 1.0), "finite", everywhere, holes)
    if own is not None and s.at_zero and len(steps) < 2:
        steps, key = (), "taylor-own-series"
        before = Eq(s.call, s.f)
    elif own is not None and not s.at_zero and 0 < poly.degree(own) <= MAX_ROWS:
        n = poly.degree(own)
        rows = table_of(s, n)
        if rows is not None:
            d = by_derivatives(s, n, rows)
            steps, before, key = d.steps, d.result, "taylor-ends-here-derivatives"
            params |= {"n": Int(n), "call": polynomial_call(s, n)}
    last = statement("taylor.finite", key, before, answer, params)
    return Taylor(
        Derivation(s.f, answer, (*steps, last), found.d.cost + 1), "finite", everywhere, holes
    )


# -- polynomials of a given degree -----------------------------------------------------------------
def solve_polynomial(s: Setting, n: int) -> Taylor | None:
    """``T_n(x)``."""
    rows = table_of(s, n) if n <= MAX_ROWS else None
    size = max((r.size for r in rows[1:]), default=0) if rows else None
    if size is not None and rows is not None and size <= SHORT:
        return Taylor(by_derivatives(s, n, rows), "polynomial", degree=n)
    series = finite_series(s) or find_series(s)
    if series is not None:
        # with roots in the general term, dividing is shorter and exact
        rooted = any(isinstance(e, Root) for _, e in series.d.result.walk())
        divided = by_division(s, n) if rooted else None
        return Taylor(divided or _cut(s, series, n), "polynomial", degree=n)
    if rows is None or (size is not None and size > LONG):
        product = by_division(s, n) or by_expansions(s, n) or by_parts(s, n, _part)
        if product is not None:
            return Taylor(product, "polynomial", degree=n)
    if rows is None and n <= MORE_ROWS:
        rows = table_of(s, n)
    return None if rows is None else Taylor(by_derivatives(s, n, rows), "polynomial", degree=n)


def _part(s: Setting, n: int) -> Derivation | None:
    """The polynomial of a part of the function."""
    found = solve_polynomial(s, n)
    return None if found is None else found.d


LONG: Final = 45
"""Derivatives with more nodes are not shown when there is another way."""


def _cut(s: Setting, found: Series, n: int) -> Derivation:
    """The terms of the series up to ``(x-a)^n``."""
    terms = []
    for k in range(n + 1):
        c = found.total.coefficient(k)
        if rational_value(c) != 0:
            terms.append(monomial_of(c, k, s.power))
    call = polynomial_call(s, n)
    result = Eq(call, add(*terms) if terms else Int(0))
    params: dict[str, Param] = {"n": Int(n), "power": s.power, "call": call}
    steps = found.d.steps
    if found.way == "pattern":
        steps = steps[:-1]  # where the series converges does not matter here
    last = statement("taylor.cut", "taylor-cut", Eq(s.f, found.d.result), result, params)
    return Derivation(s.f, result, (*steps, last), found.d.cost + 1)


__all__ = [
    "Taylor",
    "complete",
    "conditions_for",
    "holes_of",
    "solve_polynomial",
    "solve_series",
    "solve_taylor",
    "valid",
    "with_ends",
]
