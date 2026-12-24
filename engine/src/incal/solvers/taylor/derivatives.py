r"""Taylor polynomials from the derivatives at the centre:
``T_n(x) = f(a) + f'(a)(x-a) + \frac{f''(a)}{2!}(x-a)^2 + \cdots``.

:func:`table_of` finds the derivatives one after the other, with the steps of
the derivative solver, and their values at the centre. :func:`by_derivatives`
puts them into the formula.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from itertools import pairwise
from math import factorial
from typing import Final

from incal.algebra.simplify import tidy
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import add, mul
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Meta,
    Mul,
    Neg,
    Pow,
    Sym,
    Table,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.analysis.chart import one_fraction
from incal.solvers.derivative.solver import solve_derivative
from incal.solvers.taylor.rewrite import constant
from incal.solvers.taylor.series import Setting
from incal.solvers.taylor.sums import monomial_of
from incal.verify.real_values import undefined_part

LARGE: Final = 150
_PLAIN: Final = Meta(hints=("plain",))
MAX_ROWS: Final = 6
"""The highest degree for which the derivatives are listed."""


@dataclass(frozen=True)
class Row:
    """One derivative: ``f''(x) = -\\sin x`` and ``f''(0) = 0``."""

    order: int
    body: Expr
    placed: Expr
    """The derivative with ``a`` for ``x``."""
    value: Expr
    steps: tuple[Step, ...] = ()

    @property
    def size(self) -> int:
        return sum(1 for _ in self.body.walk())


def table_of(s: Setting, n: int, most: int = LARGE) -> list[Row] | None:
    """``f(x), f'(x), \\ldots, f^{(n)}(x)`` with their values at ``a``; ``None``
    when a derivative is not found, has no value there, or has more than
    ``most`` nodes."""
    rows: list[Row] = []
    body = s.f
    steps: tuple[Step, ...] = ()
    for k in range(n + 1):
        if k:
            goal = Derivative(body, s.x)
            found = solve_derivative(goal, replace(s.ctx, variable=s.x))
            if found is None:
                return None
            body, steps = _tidied(goal, found, s.x)
        placed = substitute(body, {s.x: s.a})
        if undefined_part(placed) is not None:
            return None
        value = constant(placed)
        row = Row(k, body, placed, value, steps)
        if (k and row.size > most) or value.free_symbols():
            return None
        rows.append(row)
    return rows


def _tidied(goal: Derivative, found: Derivation, x: Sym) -> tuple[Expr, tuple[Step, ...]]:
    """The derivative, as one fraction or with one fraction for its rational
    terms when that is shorter."""
    forms = [found.result]
    if isinstance(found.result, Add):
        terms = found.result.terms
        rational = [t for t in terms if _is_rational(t, x)]
        rest = [t for t in terms if not _is_rational(t, x)]
        if rest and len(rational) > 1:
            both = add(*rational)
            forms.append(add(tidy(one_fraction(both, x) or both), *rest))
    one = one_fraction(found.result, x)
    if one is not None:
        forms.append(tidy(one))
    whole = min(forms, key=_long)
    if whole == found.result:
        return found.result, found.steps
    step = Step(
        rule_id="taylor.one_fraction",
        kind=StepKind.REWRITE,
        level=Level.MINOR,
        title=Msg.of("taylor-one-fraction.title"),
        explanation=Msg.of("taylor-one-fraction"),
        before=found.result,
        after=whole,
        focus_before=((),),
        focus_after=((),),
    )
    return whole, (*found.steps, step)


def _is_rational(e: Expr, x: Sym) -> bool:
    return all(
        n.free_of(x) or isinstance(n, (Sym, Neg, Add, Mul, Frac)) or _is_power(n)
        for _, n in e.walk()
    )


def _is_power(e: Expr) -> bool:
    return isinstance(e, Pow) and isinstance(e.exp, Int)


def _long(e: Expr) -> tuple[int, int]:
    """The nodes of ``e``, and then those of its largest term."""
    sizes = [sum(1 for _ in t.walk()) for t in (e.terms if isinstance(e, Add) else (e,))]
    return sum(sizes), max(sizes)


# -- the steps -------------------------------------------------------------------------------------
def statement(
    rule_id: str,
    message: str,
    before: Expr,
    after: Expr,
    params: dict[str, Param] | None = None,
    *,
    children: tuple[Step, ...] = (),
    level: Level = Level.MAJOR,
) -> Step:
    """A step with a statement about ``f``, its derivatives or ``T_n``."""
    return Step(
        rule_id=rule_id,
        kind=StepKind.INFO,
        level=level,
        title=Msg.of(f"{message}.title", params),
        explanation=Msg.of(message, params),
        before=before,
        after=after,
        children=children,
        cost=1.0,
    )


def table_step(s: Setting, rows: list[Row]) -> Step:
    """The table of the derivatives and their values."""
    body = tuple((Eq(s.order(r.order), r.body), Eq(s.order_at(r.order), r.value)) for r in rows)
    children = tuple(_derivative_step(s, before, r) for before, r in pairwise(rows))
    params: dict[str, Param] = {"x": s.x, "a": s.a, "at": Eq(s.x, s.a)}
    return statement(
        "taylor.derivatives",
        "taylor-derivatives",
        Eq(s.call, s.f),
        Table(body[0], body[1:], _PLAIN) if body[1:] else body[0][1],
        params,
        children=children,
    )


def _derivative_step(s: Setting, before: Row, r: Row) -> Step:
    """``f''(x) = \\frac{d}{dx}(\\cos x) = -\\sin x``."""
    params: dict[str, Param] = {
        "call": s.order(r.order),
        "from": s.order(before.order),
        "result": r.body,
    }
    first = Step(
        rule_id="taylor.derivative",
        kind=StepKind.SUBPROBLEM,
        level=Level.MAJOR,
        title=Msg.of("taylor-next-derivative.title", params),
        explanation=Msg.of("taylor-next-derivative", params),
        before=Derivative(before.body, s.x),
        after=r.body,
        children=r.steps,
    )
    return first


def polynomial_call(s: Setting, n: int) -> Expr:
    """``T_3(x)``."""
    return Apply(f"T_{n}", (s.x,))


def formula(s: Setting, n: int) -> Expr:
    """``f(a) + f'(a)(x-a) + \\frac{f''(a)}{2!}(x-a)^2 + \\cdots``."""
    return add(*(_formula_term(s.order_at(k), k, s.power) for k in range(n + 1)))


def _formula_term(value: Expr, k: int, power: Expr) -> Expr:
    """``\\frac{v}{k!} p^k`` as it is written before it is worked out."""
    if isinstance(value, Neg):
        return Neg(_formula_term(value.arg, k, power))
    if not k:
        return value
    if k == 1:  # x\\ln 2, not \\ln(2)x
        return mul(value, power) if isinstance(value, At) else monomial_of(value, 1, power)
    below: Expr = Apply("factorial", (Int(k),))
    q, above = rational_value(value), value
    if q is not None and q.denominator != 1:
        above, below = Int(q.numerator), mul(Int(q.denominator), below)
    elif isinstance(value, Frac):
        above, below = value.num, mul(value.den, below)
    return mul(Frac(above, below), Pow(power, Int(k)))


def by_derivatives(s: Setting, n: int, rows: list[Row]) -> Derivation:
    """The steps from ``f`` to ``T_n(x) = \\ldots``."""
    call = polynomial_call(s, n)
    start = Eq(s.call, s.f)
    params: dict[str, Param] = {
        "n": Int(n),
        "f": s.f,
        "name": Sym(s.name),
        "at": Eq(s.x, s.a),
        "a": s.a,
    }
    shape = Eq(call, formula(s, n))
    steps = [
        statement("taylor.formula", "taylor-formula", start, shape, params),
        table_step(s, rows),
    ]
    terms = [_formula_term(r.value, r.order, s.power) for r in rows if rational_value(r.value) != 0]
    placed = Eq(call, add(*terms) if terms else Int(0))
    steps.append(statement("taylor.put_in", "taylor-put-in", shape, placed, {"call": call}))
    result = Eq(call, polynomial(s, rows))
    if result != placed:
        level = Level.MAJOR
        steps.append(
            statement("taylor.coefficients", "taylor-coefficients", placed, result, level=level)
        )
    return Derivation(start, result, tuple(steps), float(len(steps)))


def polynomial(s: Setting, rows: list[Row]) -> Expr:
    """``1 + x + \\frac{x^2}{2}``."""
    terms = [
        monomial_of(constant(Frac(r.value, Int(factorial(r.order)))), r.order, s.power)
        for r in rows
        if rational_value(r.value) != 0
    ]
    return add(*terms) if terms else Int(0)


__all__ = [
    "LARGE",
    "MAX_ROWS",
    "Row",
    "by_derivatives",
    "formula",
    "polynomial",
    "polynomial_call",
    "statement",
    "table_of",
    "table_step",
]
