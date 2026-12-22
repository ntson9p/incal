r"""Helpers of the system methods (ADR-0017 §6): reading an equation as
linear in the unknowns, writing equations and solved unknowns back, and
the steps the methods share (solving an equation in one unknown inside the
system, substituting a solved unknown, splitting into cases, working out
the values). Exact and deterministic; a helper may refuse (``None`` or
``False``) but never guesses."""

from __future__ import annotations

import math
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import TypeGuard

import mpmath

from incal.algebra.terms import expand, read_sum
from incal.core.rules import Context
from incal.core.steps import Level, Msg, Param, Step, StepKind
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    And,
    Apply,
    Eq,
    Expr,
    Frac,
    In,
    Int,
    Meta,
    Mul,
    Neg,
    Or,
    Root,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.equation import solve_equation
from incal.solvers.equation.common import Steps, is_polynomial, one_fraction
from incal.solvers.integral.common import (
    EXPANDED,
    PAREN,
    as_poly,
    constant_coefficients,
    poly_expr,
)
from incal.verify.evaluate import mp_value
from incal.verify.signs import number_sign

SYSTEM = Meta(hints=("system",))
"""Printed as ``\\begin{cases} … \\end{cases}``."""

BARE = Meta(hints=("bare",))
"""A list of unknowns printed without brackets: ``y, z``."""


Path = tuple[int, ...]


# -- statements -------------------------------------------------------------------------
def system(items: Sequence[Expr]) -> Expr:
    """The items as a system (a single item is itself)."""
    if len(items) == 1:
        return items[0]
    return And(tuple(items), SYSTEM)


def items_of(s: Expr) -> list[Expr]:
    """The equations of a system (a single statement is its own list)."""
    return list(s.items) if isinstance(s, And) else [s]


def cases_of(s: Expr) -> list[list[Expr]]:
    """The cases of an ``or`` of systems, each a list of items."""
    alternatives = s.items if isinstance(s, Or) else (s,)
    return [items_of(a) for a in alternatives]


def from_cases(cases: Sequence[Sequence[Expr]]) -> Expr:
    """One case as a system; several as an ``or`` of them (each written
    inline: ``(x = 3 \\text{ and } y = 2) \\text{ or } …``)."""
    if len(cases) == 1:
        return system(cases[0])
    alternatives = tuple(c[0] if len(c) == 1 else And(tuple(c)) for c in cases)
    return Or(alternatives)


def used(e: Expr, unknowns: Sequence[Sym]) -> tuple[Sym, ...]:
    """The unknowns that appear in ``e``, in the unknowns' order."""
    free = set(e.free_symbols())
    return tuple(u for u in unknowns if u in free)


def no_solution(unknowns: Sequence[Sym]) -> Expr:
    """``(x, y) \\in \\varnothing``."""
    element = unknowns[0] if len(unknowns) == 1 else Tuple(tuple(unknowns))
    return In(element, EMPTY_SET)


class SystemSteps(Steps):
    """The steps of a system method: each step highlights the equations it
    changes (focus is shown only; the verifier checks the whole statement)."""

    def go(
        self,
        new: Expr,
        rule_id: str,
        message: str,
        params: Mapping[str, Param] | None = None,
        level: Level = Level.MAJOR,
    ) -> None:
        before = self.current
        super().go(new, rule_id, message, params, level)
        paths = changed_items(before, new)
        if paths:
            self.steps[-1] = replace(self.steps[-1], focus_before=paths, focus_after=paths)


def _layout(e: Expr) -> list[tuple[Path, Expr]] | None:
    """The equations of a system with their paths: ``(i,)`` in one system,
    ``(case, i)`` in a list of cases."""
    if isinstance(e, And) and "system" in e.hints():
        return [((i,), t) for i, t in enumerate(e.items)]
    if isinstance(e, Or):
        out: list[tuple[Path, Expr]] = []
        for n, c in enumerate(e.items):
            if isinstance(c, And):
                out.extend(((n, i), t) for i, t in enumerate(c.items))
            else:
                out.append(((n,), c))
        return out
    return None


def changed_items(before: Expr, after: Expr) -> tuple[Path, ...]:
    """The paths of the equations a step changes, when it keeps the layout
    (as many cases, as many equations in each) and changes some of them
    but not all."""
    a, b = _layout(before), _layout(after)
    if a is None or b is None or [p for p, _ in a] != [p for p, _ in b]:
        return ()
    paths = tuple(p for (p, x), (_, y) in zip(a, b, strict=True) if x != y)
    return paths if len(paths) < len(a) else ()


def is_solved_for(e: Expr, u: Sym) -> TypeGuard[Eq]:
    """``u = E`` with ``E`` free of ``u``."""
    return isinstance(e, Eq) and e.lhs == u and e.rhs.free_of(u)


def solved_unknown(e: Expr, unknowns: Sequence[Sym]) -> Sym | None:
    """The unknown ``u`` of an item ``u = E`` (``E`` free of ``u``)."""
    if isinstance(e, Eq) and isinstance(e.lhs, Sym) and e.lhs in unknowns and e.rhs.free_of(e.lhs):
        return e.lhs
    return None


def is_value(e: Expr, u: Sym, unknowns: Sequence[Sym]) -> bool:
    """``u = a`` with ``a`` free of every unknown, or ``u \\in \\mathbb{R}``."""
    if isinstance(e, In):
        return e.element == u and e.set == REALS
    return is_solved_for(e, u) and not used(e.rhs, unknowns)


# -- linear equations -------------------------------------------------------------------------
@dataclass(frozen=True)
class Row:
    """``a_1 u_1 + … + a_n u_n = c`` with rational numbers."""

    coefs: tuple[Fraction, ...]
    const: Fraction

    def is_zero(self) -> bool:
        return not any(self.coefs)

    def scaled(self, k: Fraction) -> Row:
        return Row(tuple(k * a for a in self.coefs), k * self.const)

    def plus(self, other: Row) -> Row:
        return Row(
            tuple(a + b for a, b in zip(self.coefs, other.coefs, strict=True)),
            self.const + other.const,
        )

    def is_whole(self) -> bool:
        return all(a.denominator == 1 for a in (*self.coefs, self.const))

    def common_factor(self) -> int:
        """The greatest common divisor of the (whole) numbers of the row."""
        g = 0
        for a in (*self.coefs, self.const):
            g = math.gcd(g, a.numerator)
        return g

    def denominators(self) -> int:
        """The least common multiple of the denominators."""
        m = 1
        for a in (*self.coefs, self.const):
            m = math.lcm(m, a.denominator)
        return m


def linear(e: Expr, unknowns: Sequence[Sym]) -> Row | None:
    """``e`` as a linear equation with rational coefficients, or ``None``.
    Both sides must be written as polynomials in every unknown (so
    ``\\frac{x}{x} = 1`` is not read as ``1 = 1``) and have no other
    symbol."""
    if not isinstance(e, Eq):
        return None
    if any(s not in unknowns for s in e.free_symbols()):
        return None
    for side in (e.lhs, e.rhs):
        if not all(is_polynomial(side, u) for u in unknowns):
            return None
    index = {u: i for i, u in enumerate(unknowns)}
    coefs = [Fraction(0)] * len(unknowns)
    const = Fraction(0)
    for t in read_sum(expand(sub(e.lhs, e.rhs)), EXPANDED):
        if not t.factors:
            const -= t.coef
            continue
        if len(t.factors) != 1:
            return None
        base, exp = t.factors[0]
        if not isinstance(base, Sym) or base not in index or exp != 1:
            return None
        coefs[index[base]] += t.coef
    return Row(tuple(coefs), const)


def _monomial(c: Fraction, u: Expr) -> Expr:
    """``c u`` written as a term: ``u``, ``-u``, ``3u``, ``\\frac{u}{2}``,
    ``-\\frac{3u}{2}``."""
    magnitude = abs(c)
    if magnitude == 1:
        body: Expr = u
    elif magnitude.denominator == 1:
        body = Mul((Int(magnitude.numerator), u))
    else:
        top = u if magnitude.numerator == 1 else Mul((Int(magnitude.numerator), u))
        body = Frac(top, Int(magnitude.denominator))
    return Neg(body) if c < 0 else body


def linear_expr(terms: Sequence[tuple[Fraction, Sym]], const: Fraction) -> Expr:
    """``a u + b v + c``: the terms in order, then the number; the number
    comes first when the first term is negative and the number positive
    (``5 - y``, not ``-y + 5``)."""
    parts = [_monomial(c, u) for c, u in terms if c != 0]
    if const != 0:
        if parts and isinstance(parts[0], Neg) and const > 0:
            parts.insert(0, num(const))
        else:
            parts.append(num(const))
    return add(*parts) if parts else Int(0)


def row_equation(row: Row, unknowns: Sequence[Sym]) -> Eq:
    """``2x - y + 3z = 5``: the unknowns on the left in order, the number on
    the right."""
    terms = [_monomial(c, u) for c, u in zip(row.coefs, unknowns, strict=True) if c != 0]
    return Eq(add(*terms) if terms else Int(0), num(row.const))


def solved_from_row(row: Row, u: Sym, unknowns: Sequence[Sym]) -> Eq:
    """The row solved for ``u`` (its coefficient is not 0)."""
    k = unknowns.index(u)
    a = row.coefs[k]
    others = [
        (-c / a, w) for i, (c, w) in enumerate(zip(row.coefs, unknowns, strict=True)) if i != k
    ]
    return Eq(u, linear_expr(others, row.const / a))


def solved_for(e: Expr, u: Sym, unknowns: Sequence[Sym]) -> tuple[Eq, Fraction] | None:
    """``e`` solved for ``u`` when ``u`` appears in it linearly with a number
    as its coefficient (``x + y = 5``, ``y - x^2 = 1``, ``x + \\frac{1}{y} =
    3``): the solved equation and the coefficient. The rest is written as a
    polynomial when it is one in the other unknown."""
    row = linear(e, unknowns)
    if row is not None:
        a = row.coefs[unknowns.index(u)]
        return (solved_from_row(row, u, unknowns), a) if a != 0 else None
    if not isinstance(e, Eq):
        return None
    present = used(e, unknowns)
    if u not in present or len(present) < 2:
        return None
    if not all(is_polynomial(side, u) for side in (e.lhs, e.rhs)):
        return None
    coefficients = constant_coefficients(sub(e.lhs, e.rhs), u)
    if coefficients is None or len(coefficients) != 2:
        return None
    coef = rational_value(coefficients[1])
    if not coef:
        return None
    rest = coefficients[0]
    others = used(rest, unknowns)
    if len(others) == 1 and all(is_polynomial(side, others[0]) for side in (e.lhs, e.rhs)):
        p = as_poly(rest, others[0])
        if p is not None:
            return Eq(u, lead_positive(poly_expr(tuple(-c / coef for c in p), others[0]))), coef
    return Eq(u, lead_positive(expand(mul(num(-1 / coef), rest)))), coef


def solved_by_dividing(e: Expr, u: Sym, unknowns: Sequence[Sym]) -> tuple[Eq, Expr, Sym, Eq] | None:
    """``e`` solved for ``u`` when ``u`` appears in it linearly with the
    coefficient ``c w^k``, a nonzero number times a power of another
    unknown ``w``, and ``e`` is false where ``w = 0`` (``xy = 4`` reads
    ``0 = 4``): the solved equation (``y = \\frac{4}{x}``), the coefficient,
    ``w``, and what ``e`` reads at ``w = 0``. Dividing by the coefficient
    then loses no solution."""
    if not isinstance(e, Eq) or u not in used(e, unknowns):
        return None
    if not all(is_polynomial(side, u) for side in (e.lhs, e.rhs)):
        return None
    coefficients = constant_coefficients(sub(e.lhs, e.rhs), u)
    if coefficients is None or len(coefficients) != 2:
        return None
    rest, coef = coefficients
    terms = read_sum(expand(coef), EXPANDED)
    if len(terms) != 1 or len(terms[0].factors) != 1:
        return None
    w, k = terms[0].factors[0]
    if not (isinstance(w, Sym) and w in unknowns and w != u):
        return None
    if not (isinstance(k, Fraction) and k.denominator == 1 and k >= 1):
        return None
    zero: dict[Expr, Expr] = {w: Int(0)}
    if not rational_value(expand(substitute(rest, zero))):
        return None  # where w = 0 the equation could hold
    reads = Eq(expand(substitute(e.lhs, zero)), expand(substitute(e.rhs, zero)))
    if terms[0].coef < 0:  # 1 = \lambda x: x = \frac{1}{\lambda}, not \frac{-1}{-\lambda}
        coef, rest = expand(neg(coef)), neg(rest)
    value = lead_positive(expand(neg(rest)))
    q = rational_value(value)
    if q is not None and q < 0:  # -\\frac{1}{2\\lambda}, not \\frac{-1}{2\\lambda}
        return Eq(u, Neg(Frac(num(-q), coef))), coef, w, reads
    return Eq(u, Frac(value, coef)), coef, w, reads


# -- shared steps -------------------------------------------------------------------------------
def solve_item(s: Steps, case: int, i: int, u: Sym, ctx: Context) -> bool:
    """Solve item ``i`` of a case, an equation in ``u`` alone, by the
    equation methods: one step with their steps inside. ``False`` when they
    cannot, or reach a form the system steps do not read (a family with an
    integer ``k``)."""
    cases = cases_of(s.current)
    item = cases[case][i]
    if not isinstance(item, Eq):
        return False
    if is_solved_for(item, u):
        return True
    d = solve_equation(item, u, replace(ctx, variable=u))
    if d is None or not d.steps:
        return False
    if not set(d.result.free_symbols()) <= set(item.free_symbols()):
        return False  # a new letter: a family with an integer k
    cases[case] = [*cases[case][:i], d.result, *cases[case][i + 1 :]]
    after = from_cases(cases)
    whole = len(cases) == 1 and len(cases[0]) == 1
    if whole:
        focus: tuple[tuple[int, ...], ...] = ((),)
    elif len(cases) == 1:
        focus = ((i,),)
    else:
        focus = ((case, i),)
    s.steps.append(
        Step(
            rule_id="sys.solve_equation",
            kind=StepKind.GROUP,
            level=Level.MAJOR,
            title=Msg.of("sys-solve-equation.title", {"equation": item}),
            explanation=Msg.of("sys-solve-equation", {"equation": item, "u": u}),
            before=s.current,
            after=after,
            focus_before=focus,
            focus_after=focus,
            children=d.steps,
            cost=float(len(d.steps)),
        )
    )
    s.current = after
    return True


def inserted(value: Expr) -> Expr:
    """A value put in place of an unknown, in brackets when it is a sum."""
    if isinstance(value, Add):
        return Add(value.terms, PAREN)
    return value


def substituted(item: Expr, u: Sym, value: Expr) -> Expr:
    """``item`` with ``u`` replaced by ``value``, in brackets when it is a
    sum inside a side; a side that is ``u`` alone becomes ``value`` itself
    (``x = y`` gives ``x = \\sqrt{2} - 1``, not ``x = (\\sqrt{2} - 1)``)."""
    if isinstance(item, Eq) and u in (item.lhs, item.rhs):
        lhs = value if item.lhs == u else substituted(item.lhs, u, value)
        rhs = value if item.rhs == u else substituted(item.rhs, u, value)
        return Eq(lhs, rhs)
    return substitute(item, {u: inserted(value)})


def fractions_worked_out(before: Expr, after: Expr, u: Sym) -> Expr:
    """``after`` (``before`` with a number put in place of ``u``) with each
    fraction that had ``u`` and is now a rational number worked out:
    ``\\frac{1}{\\frac{1}{3}} + \\frac{1}{y} = 5`` gives ``3 + \\frac{1}{y} = 5``."""
    if before == u or before.free_of(u):
        return after
    if isinstance(after, Frac) and not after.free_symbols():
        value = rational_value(after)
        if value is not None:
            return num(value)
    kids, new = before.children(), after.children()
    if type(before) is not type(after) or len(kids) != len(new):
        return after
    worked = tuple(fractions_worked_out(b, a, u) for b, a in zip(kids, new, strict=True))
    return after if worked == new else after.rebuild(worked)


def simplified(value: Expr) -> Expr | None:
    """A number worked out (``5 - 2`` is ``3``), or ``None`` when a part of
    it is undefined or cannot be decided. With parameters (ADR-0017 §8) the
    value is defined where the conditions stated by the steps hold, which
    the verifier checks."""
    if value.free_symbols():
        return one_fraction(expand(value))
    if not defined(value):
        return None
    out = one_fraction(expand(value))
    return out if defined(out) else None


def lead_positive(e: Expr) -> Expr:
    """``3 - x^2`` rather than ``-x^2 + 3``: a sum that starts with a minus
    sign and ends with a positive number starts with the number."""
    if isinstance(e, Add) and isinstance(e.terms[0], Neg):
        last = rational_value(e.terms[-1])
        if last is not None and last > 0:
            return add(e.terms[-1], *e.terms[:-1])
    return e


def defined(e: Expr) -> bool:
    """Every denominator of the number ``e`` is nonzero, every even root
    has a radicand that is not negative and every logarithm a positive
    argument (``False`` when a sign cannot be decided)."""
    for _, n in e.walk():
        check: tuple[str, Expr] | None = None
        if isinstance(n, Frac):
            check = ("ne", n.den)
        elif isinstance(n, Root):
            index = rational_value(n.index)
            if index is None or index.denominator != 1:
                return False
            if index.numerator % 2 == 0:
                check = ("ge", n.radicand)
        elif isinstance(n, Apply) and n.fn in ("ln", "log"):
            check = ("gt", n.args[-1])
        if check is None:
            continue
        kind, part = check
        q = rational_value(part)
        if q is not None:
            sign = (q > 0) - (q < 0)
        else:
            found = number_sign(part)
            if found is None:
                return False
            sign = found[0]
        if (
            (kind == "ne" and sign == 0)
            or (kind == "ge" and sign < 0)
            or (kind == "gt" and sign <= 0)
        ):
            return False
    return True


def listed(free: Sequence[Sym]) -> Expr:
    """The free unknowns as a parameter: ``y`` or ``y, z``."""
    return free[0] if len(free) == 1 else Tuple(tuple(free), BARE)


def in_order(case: Sequence[Expr], unknowns: Sequence[Sym]) -> list[Expr] | None:
    """A solved case with its items in the unknowns' order."""
    keyed: dict[Sym, Expr] = {}
    for item in case:
        u = item.element if isinstance(item, In) else solved_unknown(item, unknowns)
        if not isinstance(u, Sym) or u in keyed:
            return None
        keyed[u] = item
    return [keyed[u] for u in unknowns if u in keyed]


def point_key(case: Sequence[Expr]) -> tuple[float, ...] | None:
    """The values of a solved case as numbers, to sort the solutions by (a
    free unknown counts as 0); ``None`` when one cannot be evaluated."""
    key: list[float] = []
    for item in case:
        if isinstance(item, In):
            key.append(0.0)
            continue
        if not isinstance(item, Eq) or item.rhs.free_symbols():
            return None
        with mpmath.workdps(30):
            v = mp_value(item.rhs, {})
        if v is None or abs(mpmath.im(v)) > 1e-20:
            return None
        key.append(float(mpmath.re(v)))
    return tuple(key)


def no_unknowns(e: Expr, unknowns: Sequence[Sym]) -> bool:
    return not used(e, unknowns)


def is_empty(e: Expr) -> bool:
    return isinstance(e, In) and e.set == EMPTY_SET


__all__ = [
    "BARE",
    "SYSTEM",
    "Row",
    "cases_of",
    "defined",
    "from_cases",
    "in_order",
    "inserted",
    "is_empty",
    "is_solved_for",
    "is_value",
    "items_of",
    "linear",
    "linear_expr",
    "listed",
    "no_solution",
    "no_unknowns",
    "row_equation",
    "simplified",
    "solve_item",
    "solved_for",
    "solved_from_row",
    "solved_unknown",
    "substituted",
    "system",
    "used",
]
