r"""Several sequences at once (P5.7): ``a_{n+1} = a_n + 2b_n``, ``b_{n+1} = 2a_n +
b_n``.

An equation without the other sequence is solved first. Else the first equation
gives ``b_n`` from ``a_n`` and ``a_{n+1}``, and the second one then is a recurrence of
the second order for ``a_n`` alone.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, replace

from incal.algebra.factorials import shifted
from incal.core.rules import Context
from incal.core.steps import Step
from incal.ir.build import neg, num
from incal.ir.nodes import Eq, Expr, Frac, Int, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.recurrences.common import (
    Names,
    Solution,
    Solve,
    fact,
    flat,
    formula,
    inner_problem,
    linear_parts,
    listed,
    moved,
    positive_first,
    problem_of,
    shortest,
    times,
    whole_answer,
    worked,
)
from incal.solvers.recurrences.linear import collected
from incal.verify.recurrences import Initial, Recurrence


@dataclass(frozen=True)
class _Row:
    """``a_{n+1} = p a_n + q b_n + g``"""

    name: str
    slopes: Mapping[str, Expr]
    rest: Expr

    def right(self, rec: Recurrence, low: int) -> Expr:
        here = shifted(rec.n, low)
        terms = [
            times(moved(c, rec.n, low), rec.element(name, here))
            for name, c in self.slopes.items()
            if c != Int(0)
        ]
        return flat(*terms, moved(self.rest, rec.n, low))


def solve_several(rec: Recurrence, names: Names, ctx: Context, solve: Solve) -> Solution | None:
    """Steps to the closed form of each sequence, or ``None``."""
    if len(rec.names) != len(rec.equations):
        return None
    read = _rows(rec)
    if read is None:
        return None
    rows, low = read
    if not rec.initial and "C" not in names.used:
        names.numbered = 0
    shown = [Eq(rec.element(r.name, shifted(rec.n, low + 1)), r.right(rec, low)) for r in rows]
    steps: list[Step] = []
    if tuple(shown) != rec.equations:
        steps.append(
            fact("rec.standard", "rec-solved-system", listed(rec.equations), listed(shown))
        )
        rec = replace(rec, equations=tuple(shown))
    if any(all(c == Int(0) for name, c in r.slopes.items() if name != r.name) for r in rows):
        found = _one_by_one(rec, rows, low, names, ctx, solve)
        return None if found is None else found.after(steps)
    if len(rows) > 2:
        return None
    if any(rational_value(c) is None for r in rows for c in r.slopes.values()):
        return None
    given = {i.name for i in rec.initial}
    order = (0, 1) if rec.names[0] in given or not given else (1, 0)
    found = _eliminated(rec, rows[order[0]], rows[order[1]], low, names, ctx, solve)
    return None if found is None else found.after(steps)


def _rows(rec: Recurrence) -> tuple[list[_Row], int] | None:
    """Each equation solved for its next element, in the order of the
    sequences."""
    lows = []
    out: dict[str, _Row] = {}
    for eq in rec.equations:
        parts = linear_parts(rec, eq)
        if parts is None:
            return None
        found, rest = parts
        kept = {place: c for place, c in found.items() if c != Int(0)}
        high = max(j for _, j in kept)
        tops = [place for place in kept if place[1] == high]
        if len(tops) != 1 or any(j != high - 1 for name, j in kept if (name, j) != tops[0]):
            return None
        top = kept.pop(tops[0])
        lows.append(high - 1)
        slopes = {name: Int(0) for name in rec.names} | {
            name: moved(worked(_over(neg(c), top)), rec.n, 1 - high)
            for (name, _), c in kept.items()
        }
        rest = moved(worked(_over(neg(rest), top)), rec.n, 1 - high)
        out[tops[0][0]] = _Row(tops[0][0], slopes, rest)
    if len(out) != len(rec.names) or len(set(lows)) != 1:
        return None
    return [out[name] for name in rec.names], lows[0]


def _over(a: Expr, b: Expr) -> Expr:
    return a if b == Int(1) else Frac(a, b)


def _one_by_one(  # noqa: PLR0917 - the parts of the method
    rec: Recurrence, rows: list[_Row], low: int, names: Names, ctx: Context, solve: Solve
) -> Solution | None:
    """First the sequence that stands alone, then those that need only known
    ones."""
    done = Solution({}, ())
    here, top = shifted(rec.n, low), shifted(rec.n, low + 1)
    left = list(rows)
    while left:
        ready = [r for r in left if _needs(r) <= set(done.formulas)]
        if not ready:
            return None
        r = ready[0]
        left.remove(r)
        eq = Eq(rec.element(r.name, top), r.right(rec, low))
        steps = []
        if _needs(r):
            put: dict[Expr, Expr] = {
                rec.element(name, here): moved(done.formulas[name], rec.n, low)
                for name in _needs(r)
            }
            next_ = Eq(rec.element(r.name, top), flat(*_terms(r, rec, low, put)))
            used = [
                formula(rec, name, done.formulas[name]) for name in rec.names if name in _needs(r)
            ]
            steps.append(fact("rec.put-other", "rec-put-other", eq, next_, {"known": listed(used)}))
            eq = next_
        solved = _solved(rec, [eq], r.name, names, ctx, solve)
        if solved is None:
            return None
        found, step = solved
        done = Solution(
            {**done.formulas, **found.formulas},
            (*done.steps, *steps, step),
            (*done.constants, *found.constants),
            (*done.conditions, *found.conditions),
        )
    return replace(done, formulas={name: done.formulas[name] for name in rec.names})


def _needs(r: _Row) -> set[str]:
    return {name for name, c in r.slopes.items() if name != r.name and c != Int(0)}


def _terms(b: _Row, rec: Recurrence, low: int, put: Mapping[Expr, Expr]) -> list[Expr]:
    here = shifted(rec.n, low)
    own = rec.element(b.name, here)
    rest = [moved(b.rest, rec.n, low)]
    for name, c in b.slopes.items():
        if name != b.name and c != Int(0):
            rest.append(times(moved(c, rec.n, low), put[rec.element(name, here)]))
    forcing = worked(flat(*rest))
    slope = moved(b.slopes[b.name], rec.n, low)
    return [forcing] if slope == Int(0) else [times(slope, own), forcing]


def _solved(  # noqa: PLR0917 - the parts of the problem
    rec: Recurrence, eqs: list[Eq], name: str, names: Names, ctx: Context, solve: Solve
) -> tuple[Solution, Step] | None:
    """One sequence solved with its own first value."""
    inner = inner_problem(rec, eqs, [i for i in rec.initial if i.name == name])
    found = solve(inner, names, ctx)
    if found is None:
        return None
    said = formula(rec, name, found.formulas[name])
    return found, fact("rec.inner", "rec-inner", problem_of(inner), said, children=found.steps)


def _eliminated(  # noqa: PLR0917 - the parts of the method
    rec: Recurrence, a: _Row, b: _Row, low: int, names: Names, ctx: Context, solve: Solve
) -> Solution | None:
    """``b_n`` from the first equation, put into the second one."""
    n = rec.n
    p, q = (rational_value(a.slopes[x.name]) for x in (a, b))
    r, s = (rational_value(b.slopes[x.name]) for x in (a, b))
    assert p is not None and q is not None and r is not None and s is not None
    if not q:
        return None

    def at(name: str, j: int) -> Expr:
        return rec.element(name, shifted(n, j))

    def b_from(this: Expr, next_: Expr, rest: Expr) -> Expr:
        """``b_n = \\frac{a_{n+1} - p a_n - g}{q}``"""
        tops = [next_, times(num(-p), this), worked(neg(rest))]
        if q < 0:
            tops = [times(num(p), this), neg(next_), worked(rest)]
        top = flat(*(t for t in tops if t != Int(0)))
        return top if abs(q) == 1 else Frac(top, num(abs(q)))

    own = rec.equations[rec.names.index(a.name)]
    express = Eq(at(b.name, 0), b_from(at(a.name, 0), at(a.name, 1), a.rest))
    # a_{n+2} = (p + s) a_{n+1} + (q r - p s) a_n + g(n+1) - s g(n) + q h(n)
    forcing = worked(flat(moved(a.rest, n, 1), times(num(-s), a.rest), times(num(q), b.rest)))
    terms = [(p + s, at(a.name, 1)), (q * r - p * s, at(a.name, 0))]
    right = flat(*(times(num(c), e) for c, e in terms if c), forcing)
    second = Eq(at(a.name, 2), right)
    given = [i for i in rec.initial if i.name == a.name]
    others = [i for i in rec.initial if i.name == b.name]
    for one in given[:1]:
        for two in others[:1]:
            if one.place == two.place:
                here: dict[Expr, Expr] = {n: Int(one.place)}
                value = flat(
                    times(num(p), one.value), times(num(q), two.value), substitute(a.rest, here)
                )
                given.append(Initial(a.name, one.place + 1, worked(value)))
    if len(others) > len(given) - 1 and others:
        return None
    inner = inner_problem(rec, [second], given)
    solved = solve(inner, names, ctx)
    if solved is None:
        return None
    first = solved.formulas[a.name]
    back = b_from(first, moved_all(first, n), a.rest)
    second_formula = _tidied(back, n, plain=not solved.constants)
    params = {"other": rec.element(b.name, n), "one": rec.element(a.name, n)}
    steps = (
        fact("rec.express", "rec-express", own, express, params),
        fact(
            "rec.eliminate",
            "rec-eliminate" if inner.initial else "rec-eliminate-general",
            listed(rec.equations),
            problem_of(inner),
            params,
        ),
        fact(
            "rec.inner",
            "rec-inner",
            problem_of(inner),
            formula(rec, a.name, first),
            children=solved.steps,
        ),
        fact(
            "rec.other",
            "rec-other",
            express,
            formula(rec, b.name, second_formula),
            {"known": formula(rec, a.name, first)},
        ),
    )
    formulas = {a.name: first, b.name: second_formula}
    ordered = {name: formulas[name] for name in rec.names}
    done = fact("rec.both", "rec-both", problem_of(rec), whole_answer(rec, ordered))
    return Solution(ordered, (*steps, done), solved.constants, solved.conditions)


def moved_all(e: Expr, n: Sym) -> Expr:
    return substitute(e, {n: shifted(n, 1)})


def _tidied(e: Expr, n: Sym, *, plain: bool) -> Expr:
    """``b_n`` worked out, in the way ``a_n`` is written."""
    found = collected(e, n)
    if found is not None:
        return found
    return shortest(e) if plain else positive_first(worked(e))


__all__ = ["solve_several"]
