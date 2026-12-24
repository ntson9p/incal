r"""Sums with one formula for even and one for odd ``n`` (P5.7).

``\sum_{k=0}^{n} (-1)^k \binom{n}{k}^2`` satisfies ``(n+2) S_{n+2} = -4(n+1) S_n``. This connects
values two places apart only, so there are two sequences: ``T_m = S_{2m}`` with ``(m+1)
T_{m+1} = -2(2m+1) T_m`` and ``T_0 = 1``, and the values for odd ``n``, which are all 0
because ``S_1 = 0``.
"""

from __future__ import annotations

from dataclasses import replace

from incal.algebra import mpoly
from incal.algebra.zeilberger import N
from incal.core.rules import Context
from incal.core.steps import Param, Step
from incal.ir.build import add, mul
from incal.ir.nodes import Domain, Eq, Expr, Int, Sum, Sym, Tuple
from incal.ir.normal import rational_value
from incal.ir.sequences import element
from incal.ir.subst import substitute
from incal.solvers.analysis.common import fact
from incal.solvers.sums.readable import readable
from incal.solvers.sums.recurrence import BARE, Found, problem_step, solution
from incal.verify.recurrences import Initial, Recurrence
from incal.verify.telescoping import closed_form_holds, times


def even_and_odd(found: Found, ctx: Context) -> tuple[Tuple, tuple[Step, ...]] | None:
    """``S_{2m} = …, S_{2m+1} = …`` with the step to it."""
    r = found.relation
    cs = r.certificate.coefficients
    if len(cs) != 3 or cs[1] or r.rest or len(found.question.letters) > N + 1 or found.start > 1:
        return None
    used = {x.name for x in found.question.letters}
    m = Sym(next(x for x in "mijl" if x not in used), Domain.INTEGER)
    (whole,) = found.recurrence.equations
    values: list[Expr] = []
    inside: list[Step] = []
    for given in sorted(found.recurrence.initial, key=lambda i: i.place % 2):
        made = _part(found, whole, given, m, ctx)
        if made is None:
            return None
        value, steps = made
        values.append(value)
        inside += steps
    after = Tuple(tuple(values), BARE)
    params: dict[str, Param] = {"n": found.question.n, "sum": found.whole}
    before = problem_step(found.recurrence)
    return after, (fact("zeil.apart", "zeil-apart", before, after, params, children=tuple(inside)),)


def _part(
    found: Found, whole: Eq, given: Initial, m: Sym, ctx: Context
) -> tuple[Eq, tuple[Step, ...]] | None:
    """The formula for ``n = 2m`` or ``n = 2m + 1``."""
    q, (name,) = found.question, found.recurrence.names
    odd = given.place % 2
    place = add(mul(Int(2), m), Int(1)) if odd else mul(Int(2), m)
    here = element(name, place)
    params: dict[str, Param] = {"n": q.n, "place": Eq(q.n, place), "first": _said(found, given)}
    if rational_value(given.value) == 0:
        zero = Eq(here, Int(0))
        return zero, (fact("zeil.part-zero", "zeil-part-zero", whole, zero, params),)
    other = next(x for x in "TABDE" if x not in {name, *(s.name for s in q.letters)})
    c2, _, c0 = reversed(found.relation.certificate.coefficients)
    letters = (q.letters[0], m)
    at = mpoly.plus(mpoly.scaled(mpoly.letter(N, 2), 2), mpoly.constant(odd, 2))
    (a, top), (b, low) = (mpoly.primitive(mpoly.composed(c, N, at)) for c in (c2, c0))
    top = mpoly.scaled(top, (b / a).denominator)
    low = mpoly.scaled(low, (b / a).numerator)
    eq = Eq(
        times(letters, top, element(other, add(m, Int(1)))),
        times(letters, mpoly.scaled(low, -1), element(other, m)),
    )
    start = given.place // 2
    rec = Recurrence((other,), m, (eq,), (Initial(other, start, given.value),), start)
    solved = solution(rec, ctx)
    if solved is None:
        return None
    formula, steps, _ = solved
    own = substitute(q.sum, {q.n: place})
    nice = readable(formula, m)
    if not isinstance(own, Sum) or not closed_form_holds(own, m, nice, ()):
        return None
    problem = problem_step(rec)
    params["new"] = Eq(element(other, m), here)
    result = Eq(element(other, m), nice)
    made = (
        fact("zeil.part", "zeil-part", whole, problem, params),
        fact("zeil.part-solve", "zeil-part-solve", problem, result, params, children=steps),
    )
    return Eq(here, nice), tuple(replace(x, bindings=((other, here),)) for x in made)


def _said(found: Found, given: Initial) -> Eq:
    (name,) = found.recurrence.names
    return Eq(element(name, Int(given.place)), given.value)


__all__ = ["even_and_odd"]
