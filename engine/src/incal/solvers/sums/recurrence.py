r"""Sums by a recurrence (P5.7): Zeilberger's algorithm.

``\sum_{k=0}^{n} \binom{2k}{k}\binom{2n-2k}{n-k}`` has terms that change with ``n``, and no
term of it is a difference of neighbours. But a combination of ``F(n+1, k)`` and
``F(n, k)`` is one: ``F(n+1, k) - 4F(n, k) = G(n, k+1) - G(n, k)``. Adding this up over
``k`` leaves ``S_{n+1} = 4S_n``, and with ``S_0 = 1`` the methods for recurrences find
``S_n = 4^n``.

The recurrence comes from :mod:`incal.algebra.zeilberger`, and is proven by
:mod:`incal.verify.telescoping`. When it has no closed form that we find, the
recurrence itself with the first values is what we know about the sum
(:func:`recurrence_steps`).
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import pairwise
from math import gcd, lcm
from typing import Final

from incal.algebra import poly
from incal.algebra.closed_form import closed_form
from incal.algebra.factorials import shifted
from incal.algebra.hypergeometric import Term, added, expression, product_of, rational, together
from incal.algebra.zeilberger import K, N, Relation, is_rational_in_letters
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import Apply, Eq, Expr, Frac, Ge, Int, Meta, Mul, Neg, Pow, Sum, Sym, Tuple
from incal.ir.sequences import element, elements
from incal.ir.subst import substitute
from incal.solvers.analysis.common import fact
from incal.solvers.integral.common import split_constant
from incal.solvers.sums.common import MAX_LATE, Failures
from incal.solvers.sums.common import conditions as sum_conditions
from incal.solvers.sums.forms import size
from incal.solvers.sums.readable import readable
from incal.verify.evaluate import exact_value
from incal.verify.recurrences import Initial, Recurrence
from incal.verify.telescoping import (
    Question,
    closed_form_holds,
    determined_from,
    equation,
    has_values,
    least_value_of,
    least_values,
    moving_letters,
    question,
    relation_of,
    times,
    value_at,
)


@dataclass(frozen=True)
class Found:
    """A sum as a sequence, its recurrence and the steps to it."""

    whole: Expr
    """``S_n``"""
    question: Question
    relation: Relation
    recurrence: Recurrence
    """With so many first values that all others follow."""
    steps: tuple[Step, ...]
    stated: tuple[Expr, ...] = ()
    """What the recurrence needs of other letters: ``m \\ge 1``."""

    @property
    def start(self) -> int:
        """The recurrence gives all values from this ``n`` on."""
        return self.recurrence.start

    @property
    def front(self) -> Expr:
        """The coefficient of the last element."""
        last = self.relation.certificate.coefficients[-1]
        return closed_form(rational(self.question.letters, last, ()))


_WITHOUT_FORMULA: Final = Failures()


def sum_by_recurrence(op: Sum, ctx: Context) -> Derivation | None:
    """The closed form by a recurrence, in one step with the parts in it.
    ``\\sum c F`` has one only when ``\\sum F`` has."""
    split = split_constant(op.expr, op.var)
    keys = [(op, ctx)] + ([] if split is None else [(replace(op, expr=split[1]), ctx)])
    if any(key in _WITHOUT_FORMULA for key in keys):
        return None
    d = _sum_by_recurrence(op, ctx)
    if d is None:
        _WITHOUT_FORMULA.add(keys[0])
    return d


def _sum_by_recurrence(op: Sum, ctx: Context) -> Derivation | None:
    found = recurrence_steps(op)
    if found is None:
        return None
    made = _no_order(found) or _solved(found, ctx) or _guessed(found, ctx)
    if made is None:
        return None
    steps, value, conditions = made
    n = found.recurrence.n
    nice = _shorter(value, n)
    if nice != value and _holds(found, nice, conditions) is not None:
        before, after = Eq(found.whole, value), Eq(found.whole, nice)
        new = _has_binomial(nice) and not _has_binomial(value)
        key = "zeil-write-binomial" if new else "zeil-write"
        steps = (*steps, fact("zeil.write", key, before, after, level=Level.MINOR))
        value = nice
    needed = _holds(found, value, conditions)
    if needed is None:
        return None
    whole = replace(
        fact(
            "sum.recurrence",
            "sum-recurrence",
            op,
            value,
            {"n": n, "sum": found.whole},
            children=(*found.steps, *steps),
        ),
        conditions_added=needed,
    )
    return Derivation(op, value, (whole,), 1.0)


def _holds(found: Found, f: Expr, conditions: tuple[Expr, ...]) -> tuple[Expr, ...] | None:
    """The conditions under which ``f`` is the sum. Those of the methods for
    recurrences (``x + 1 \\neq 1``) are often not needed, and ``2^{n-1}`` is
    ``\\sum \\binom{n}{2k}`` only from ``n = 1`` on."""
    op, n = found.question.sum, found.recurrence.n
    usual = sum_conditions(op)
    later = (*(c for c in usual if not (isinstance(c, Ge) and c.lhs == n)), Ge(n, Int(found.start)))
    others = [x for x, low in least_values(op, n, usual).items() if not low]
    from_one = tuple(Ge(x, Int(1)) for x in others)
    ways = [(), conditions, from_one, (*from_one, *conditions)]
    if found.stated:
        ways = [(*found.stated, *conditions)]
    for stated in dict.fromkeys((usual, later)):
        for more in dict.fromkeys(ways):
            if closed_form_holds(op, n, f, (*stated, *more)):
                return (*stated, *more)
    return None


def _shorter(e: Expr, n: Sym) -> Expr:
    """``e`` as a textbook writes it, when that is not longer."""
    nice = readable(e, n)
    return nice if size(nice) <= size(e) else _numbers_first(e)


def _numbers_first(e: Expr) -> Expr:
    """``m\\binom{m+n}{n}`` for ``\\binom{m+n}{n} m``"""
    if not isinstance(e, Mul):
        return e

    def rank(x: Expr) -> int:
        return 0 if x.free_symbols() == () else 2 if _has_binomial(x) else 1

    return mul(*sorted(e.factors, key=rank))


def _has_binomial(e: Expr) -> bool:
    return any(isinstance(x, Apply) and x.fn == "binomial" for _, x in e.walk())


type _Made = tuple[tuple[Step, ...], Expr, tuple[Expr, ...]]
"""The steps to a closed form, the closed form, and its conditions."""


def _no_order(found: Found) -> _Made | None:
    """``c(n) S_n = h(n)``: the terms themselves are differences."""
    if found.recurrence.initial:
        return None
    (eq,) = found.recurrence.equations
    n = found.recurrence.n
    value = readable(Frac(eq.rhs, _front(found)), n)
    if _holds(found, value, ()) is None:
        return None
    after = Eq(found.whole, value)
    if eq == after:
        return (), value, ()
    params: dict[str, Param] = {"sum": found.whole}
    return (fact("zeil.divide-out", "zeil-divide-out", eq, after, params),), value, ()


def _front(found: Found) -> Expr:
    (c,) = found.relation.certificate.coefficients
    return times(found.question.letters, c, Int(1))


def _solved(found: Found, ctx: Context) -> _Made | None:
    """The recurrence solved by the methods for recurrences."""
    solved = solution(found.recurrence, ctx)
    if solved is None:
        return None
    formula, steps, conditions = solved
    rec = found.recurrence
    if not _is_simpler(formula, found.question.sum, rec.n):
        return None
    if _holds(found, formula, conditions) is None:
        # \\frac{m!}{(m-n)!n!} has no value for m < n, but \\binom{m}{n} has
        formula, conditions = readable(formula, rec.n), ()
        if _holds(found, formula, ()) is None:
            return None
    problem = problem_step(rec)
    solve = fact(
        "zeil.solve",
        "zeil-solve",
        problem,
        Eq(found.whole, formula),
        {"n": rec.n, "sum": found.whole},
        children=steps,
    )
    return (solve,), formula, conditions


def solution(
    rec: Recurrence, ctx: Context
) -> tuple[Expr, tuple[Step, ...], tuple[Expr, ...]] | None:
    """The formula without a sum in it, the steps and the conditions."""
    from incal.solvers.recurrences.common import Names, RecurrenceError  # noqa: PLC0415 - cycle
    from incal.solvers.recurrences.solver import solve_recurrence  # noqa: PLC0415

    try:
        solved = solve_recurrence(rec, Names.of(rec), ctx)
    except RecurrenceError:
        return None
    if solved is None or solved.constants:
        return None
    return solved.formulas[rec.names[0]], solved.steps, solved.conditions


def _is_simpler(value: Expr, op: Sum, n: Sym) -> bool:
    r"""No sum is left, or a shorter one whose terms do not change with ``n``:
    ``\sum_{k=1}^{n} \frac{1}{k}``."""
    left = [x.expr for _, x in value.walk() if isinstance(x, Sum)]
    shorter = all(t.free_of(n) and size(t) < size(op.expr) for t in left)
    return not left or (shorter and size(value) <= size(op))


def problem_step(rec: Recurrence) -> Expr:
    """The recurrence and its first values, one after the other."""
    given = [Eq(rec.element(i.name, Int(i.place)), i.value) for i in rec.initial]
    return Tuple((*rec.equations, *given), BARE)


BARE: Final = Meta(hints=("bare",))


# -- a simpler recurrence from the first values ----------------------------------------------------
MANY: Final = 14
"""So many values are looked at."""
MAX_DEGREE: Final = 4


def _guessed(found: Found, ctx: Context) -> _Made | None:
    r"""``S_{n+1} = -3S_n`` when the first values say so. The recurrence that is proven
    then shows that this holds for all of them."""
    q, rec = found.question, found.recurrence
    if len(q.letters) > N + 1:
        return None
    values = [exact_value(q.sum, {q.n: Fraction(rec.start + i)}) for i in range(MANY)]
    known = [v for v in values if v]
    if len(known) < MANY:
        return None
    ratio = _fraction_through(rec.start, [b / a for a, b in pairwise(known)])
    if ratio is None:
        return None
    top, below = (closed_form(_polynomial(p, q.n)) for p in ratio)
    (name,) = rec.names
    after, before = element(name, shifted(q.n, 1)), found.whole
    eq = Eq(_front_of(below, after), _front_of(top, before))
    simple = replace(rec, equations=(eq,), initial=rec.initial[:1])
    if simple.equations == rec.equations:
        return None
    solved = solution(simple, ctx)
    if solved is None:
        return None
    formula, steps, conditions = solved
    if conditions or _holds(found, formula, ()) is None:
        return None
    (whole,) = rec.equations
    shown = Tuple(tuple(num(v) for v in known[:SHOWN]), BARE)
    problem = problem_step(simple)
    params: dict[str, Param] = {"values": shown, "simple": eq, "sum": before, "n": q.n}
    put: dict[Expr, Expr] = {x: substitute(formula, {q.n: x.args[0]}) for x in elements(whole)}
    return (
        (
            fact("zeil.guess", "zeil-guess", problem_step(rec), problem, params),
            fact(
                "zeil.simple",
                "zeil-simple",
                problem,
                Eq(before, formula),
                params,
                children=steps,
            ),
            fact("zeil.proof", "zeil-proof", whole, substitute(whole, put), params),
        ),
        formula,
        (),
    )


SHOWN: Final = 4


def _front_of(c: Expr, x: Expr) -> Expr:
    if isinstance(c, Neg):
        return neg(_front_of(c.arg, x))
    return x if c == Int(1) else mul(*(c.factors if isinstance(c, Mul) else (c,)), x)


def _polynomial(p: poly.Poly, n: Sym) -> Expr:
    terms = [mul(num(c), Pow(n, Int(d))) if d else num(c) for d, c in enumerate(p) if c]
    return add(*terms) if len(terms) > 1 else terms[0]


def _fraction_through(first: int, values: list[Fraction]) -> tuple[poly.Poly, poly.Poly] | None:
    """The simplest quotient of polynomials with these values at ``first``,
    ``first + 1``, …, when more values than it has coefficients fit."""
    for total in range(2 * MAX_DEGREE + 1):
        for low in range(total // 2 + 1):
            for d in dict.fromkeys((total - low, low)):
                e = total - d
                rows = [
                    [x**i for i in range(d + 1)] + [-v * x**i for i in range(e + 1)]
                    for v, x in ((v, Fraction(first + j)) for j, v in enumerate(values))
                ]
                if len(rows) < total + 2 + SPARE:
                    return None
                found = _null_vector(rows)
                if found is None:
                    continue
                top, below = poly.trim(found[: d + 1]), poly.trim(found[d + 1 :])
                if top and below:
                    return _whole(top, below)
    return None


SPARE: Final = 3


def _whole(top: poly.Poly, below: poly.Poly) -> tuple[poly.Poly, poly.Poly]:
    """With whole coefficients without a common factor."""
    both = (*top, *below)
    c = Fraction(lcm(*(v.denominator for v in both)))
    c /= gcd(*(int(v * c) for v in both))
    c *= 1 if below[-1] > 0 else -1
    return tuple(v * c for v in top), tuple(v * c for v in below)


def _null_vector(rows: list[list[Fraction]]) -> list[Fraction] | None:
    """The one vector that all rows are orthogonal to, up to a factor."""
    rows = [list(r) for r in rows]
    size = len(rows[0])
    pivots: list[int] = []
    for col in range(size):
        at = len(pivots)
        i = next((i for i in range(at, len(rows)) if rows[i][col]), None)
        if i is None:
            continue
        rows[at], rows[i] = rows[i], rows[at]
        lead = rows[at][col]
        rows[at] = [v / lead for v in rows[at]]
        for j, row in enumerate(rows):
            if j != at and row[col]:
                rows[j] = [a - row[col] * b for a, b in zip(row, rows[at], strict=True)]
        pivots.append(col)
    free = [c for c in range(size) if c not in pivots]
    if len(free) != 1:
        return None
    out = [Fraction(0)] * size
    out[free[0]] = Fraction(1)
    for i, col in enumerate(pivots):
        out[col] = -rows[i][free[0]]
    return out


# -- the steps to the recurrence -------------------------------------------------------------------
def recurrence_steps(op: Sum) -> Found | None:
    """The recurrence of a sum whose terms contain the letter of its upper
    bound."""
    for n in moving_letters(op):
        if op.expr.free_of(n):
            continue
        q = _question(op, n)
        if q is None or (len(q.letters) > N + 1 and not is_rational_in_letters(q.term)):
            continue  # \\binom{k}{m} is 0 for k < m, which its factorials do not say
        r = relation_of(q)
        if r is not None:
            return _steps(q, r)
    return None


def _question(op: Sum, n: Sym) -> Question | None:
    r"""``\sum_{k=0}^{n} \binom{2n-1}{k}`` as a sequence from ``n = 1`` on, where
    ``(2n-1)!`` has a value."""
    usual = sum_conditions(op)
    first = least_value_of(n, usual, 0)
    for i in range(first, first + MAX_LATE):
        q = question(op, n, usual if i == first else (*usual, Ge(n, Int(i))))
        if q is not None:
            return q
    return None


def _steps(q: Question, r: Relation) -> Found | None:
    k, n = q.letters[K], q.n
    s, f, g = _names(q)
    here = Apply(f, (n, k))
    whole = element(s, n)
    start = determined_from(q, r)
    if start is None:
        return None
    named = Eq(whole, Sum(here, k, q.sum.lower, q.sum.upper, q.sum.meta))
    said: dict[str, Param] = {"index": k, "n": n, "term": here, "sum": whole}
    name = fact("zeil.name", "zeil-name", q.sum, named, {**said, "value": q.sum.expr})
    zero = not r.certificate.top
    identity = _identity(q, r, f, g)
    factor = _factor(q, r)
    meaning = _front_of(factor, here)
    definition = Eq(Apply(g, (n, k)), meaning)
    key = "zeil-certificate" if r.certificate.order else "zeil-certificate-terms"
    certificate = fact(
        "zeil.certificate",
        "zeil-certificate-multiple" if zero else key,
        named,
        identity,
        {**said, "definition": definition},
        children=(_divided(q, r, identity, factor, said),),
    )
    rest = [closed_form(expression(t)) for t in r.rest]
    ways = [equation(q, r, s, readable(add(*rest), n, start))] if rest else []
    ways.append(equation(q, r, s))
    least = least_values(q.sum, n, sum_conditions(q.sum))
    from_one = tuple(Ge(x, Int(1)) for x, low in least.items() if not low)
    relation, stated = next(
        ((w, c) for c in dict.fromkeys(((), from_one)) for w in ways if has_values(q, r, w, c)),
        (None, ()),
    )
    if relation is None:
        return None
    key = "zeil-add-up-multiple" if zero else "zeil-add-up"
    add_up = fact("zeil.add-up", key, identity, relation, said)
    given = tuple(
        Initial(s, i, closed_form(value_at(q, i)))
        for i in range(start, start + r.certificate.order)
    )
    rec = Recurrence((s,), n, (relation,), given, start)
    names = (f, q.sum.expr), (g, meaning)
    known = names[:1] if zero else names
    steps = [replace(name, bindings=names[:1]), replace(certificate, bindings=known), add_up]
    if given:
        values = [Eq(element(s, Int(i.place)), i.value) for i in given]
        key = "zeil-values" if len(values) > 1 else "zeil-value"
        shown = values[0] if len(values) == 1 else Tuple(tuple(values), BARE)
        steps.append(fact("zeil.values", key, q.sum, shown, said))
    return Found(whole, q, r, rec, tuple(steps), stated)


def _names(q: Question) -> tuple[str, str, str]:
    """Letters for the sum, its terms and ``G`` that the sum does not use."""
    used = {x.name for x in q.letters}
    s, f, g = (
        next(w for w in wanted.split() if w not in used)
        for wanted in ("S T A B D E", "F f H h P p", "G g R r Q q")
    )
    return s, f, g


def _identity(q: Question, r: Relation, f: str, g: str) -> Eq:
    """``c_1 F(n+1, k) + c_0 F(n, k) = G(n, k+1) - G(n, k)``"""
    k, n = q.letters[K], q.n
    terms = [
        times(q.letters, c, Apply(f, (shifted(n, j), k)))
        for j, c in reversed(list(enumerate(r.certificate.coefficients)))
        if c
    ]
    if not r.certificate.top:  # the terms for n + 1 are multiples of those for n
        return Eq(add(*terms), Int(0))
    return Eq(add(*terms), sub(Apply(g, (n, shifted(k, 1))), Apply(g, (n, k))))


def _factor(q: Question, r: Relation) -> Expr:
    """The rational function ``R`` with ``G(n, k) = R(n, k) F(n, k)``."""
    return _quotient(q, r.certificate.right)


def _quotient(q: Question, t: Term) -> Expr:
    """``\\frac{t}{F(n, k)}``, when it is a rational function."""
    f = q.term
    inverse = Term(
        f.letters,
        product_of([u for u, e in f.below for _ in range(e)], f.size),
        tuple((u, -e) for u, e in f.factorials),
        (),
        tuple((b, tuple(-x for x in u)) for b, u in f.powers),
    )
    found = added([together(t, inverse)])
    if not found:
        return Int(0)
    (one,) = found
    top = rational(q.letters, one.top, one.below)
    return closed_form(Frac(top, rational(q.letters, f.top, ())))


def _divided(q: Question, r: Relation, identity: Eq, factor: Expr, said: dict[str, Param]) -> Step:
    """The identity divided by ``F(n, k)``: an equation of rational functions."""
    c = r.certificate
    left = [_quotient(q, q.term.moved(N, j).times(p)) for j, p in enumerate(c.coefficients) if p]
    taken = factor.arg if isinstance(factor, Neg) else neg(factor)
    right = add(_quotient(q, c.right.moved(K, 1)), taken) if c.top else Int(0)
    return fact(
        "zeil.divide",
        "zeil-divide",
        identity,
        Eq(add(*reversed(left)), right),
        said,
        level=Level.MINOR,
    )


__all__ = [
    "BARE",
    "Found",
    "problem_step",
    "recurrence_steps",
    "solution",
    "sum_by_recurrence",
]
