r"""Exact equations, ``M\,dx + N\,dy = 0`` with ``M_y = N_x`` (ADR-0020 §6): then ``M =
F_x`` and ``N = F_y`` for a function ``F``, and the solutions are ``F(x, y) = C``. Some
other equations become exact with a factor that has only ``x`` or only ``y`` in it."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass

from incal.algebra.terms import expand
from incal.core.steps import Step
from incal.ir.nodes import Apply, Derivative, Eq, Expr, Frac, Integral, Meta, Neg, Sym
from incal.ir.subst import substitute
from incal.solvers.integral.common import derivative
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    Question,
    Solution,
    linear_in,
    minus,
    neat,
    product,
    quotient,
    same,
    size,
    terms_of,
    total,
)
from incal.solvers.odes.reading import constants_where, slope_of
from incal.solvers.odes.relation import Right, Stage, exponential, solve_relation
from incal.solvers.odes.separable import finished
from incal.solvers.odes.separate import separate

PARTIAL = Meta(hints=("partial",))
PRIME = Meta(hints=("prime",))


@dataclass(frozen=True)
class _Form:
    """``M + N y' = 0``"""

    m: Expr
    n: Expr

    def statement(self, q: Question) -> Eq:
        return q.eq(total(self.m, product(self.n, q.slope)), ZERO)


def written_exactly(q: Question) -> bool:
    """The equation is given as ``M + N y' = 0``, and it is exact: ``(2x+y)\\,dx +
    (x+2y)\\,dy = 0``."""
    s = slope_of(q)
    if s is None or ZERO not in (q.equation.lhs, q.equation.rhs):
        return False
    return not s.n.free_of(q.y) and _is_exact(q, _Form(s.m, s.n)) is not None


def exact(q: Question) -> Iterator[Solution]:
    """``F(x, y) = C`` for an exact equation."""
    form = _form(q)
    if form is not None and _is_exact(q, form) is not None:
        yield from _solved(q, form, _on_one_side(q, form), ())


def with_factor(q: Question) -> Iterator[Solution]:
    """An equation that is exact after a factor in ``x`` or in ``y``."""
    form = _form(q)
    if form is None or _is_exact(q, form) is not None:
        return
    for factor in _factors(q, form):
        yield from _with_factor(q, form, factor, _on_one_side(q, form))


def _form(q: Question) -> _Form | None:
    s = slope_of(q)
    if s is None or (s.m.free_of(q.y) and s.n.free_of(q.y)):
        return None
    if isinstance(s.g, Frac) and not s.g.den.free_of(q.y):  # y' = \\frac{x - y}{x + y}
        return _Form(neat(minus(s.g.num)), s.g.den)
    if isinstance(s.g, Neg) and isinstance(s.g.arg, Frac) and not s.g.arg.den.free_of(q.y):
        return _Form(s.g.arg.num, s.g.arg.den)
    return _Form(s.m, s.n)


def _on_one_side(q: Question, form: _Form) -> list[Step]:
    steps: list[Step] = []
    given = q.equation
    if form.statement(q) != q.ode.equations[0]:
        gap = total(given.lhs, minus(given.rhs))
        moved = same(gap, total(form.m, product(form.n, q.slope)))
        key = "exact-form" if moved else "exact-form-times"
        params = {"factor": form.n}
        steps.append(q.fact("exact-form", q.ode.equations[0], form.statement(q), params, key=key))
    return steps


def _slope(e: Expr, v: Sym) -> Expr | None:
    if e.free_of(v):
        return ZERO
    found = derivative(e, v)
    return None if found is None else neat(found.result)


def _is_exact(q: Question, form: _Form) -> Expr | None:
    """``M_y`` when it is ``N_x``."""
    by_y, by_x = _slope(form.m, q.y), _slope(form.n, q.x)
    if by_y is None or by_x is None or not same(by_y, by_x):
        return None
    return by_y if size(by_y) <= size(by_x) else by_x


# -- an integrating factor -------------------------------------------------------------------------
@dataclass(frozen=True)
class _Factor:
    """``\\mu`` in one variable, with the quotient whose integral is ``\\ln\\mu``."""

    v: Sym
    quotient: Expr
    of: Expr
    """How the quotient is made: ``\\frac{M_y - N_x}{N}``."""


def _factors(q: Question, form: _Form) -> Iterator[_Factor]:
    by_y, by_x = _slope(form.m, q.y), _slope(form.n, q.x)
    if by_y is None or by_x is None:
        return
    for v, other, gap, den in (
        (q.x, q.y, total(by_y, minus(by_x)), form.n),
        (q.y, q.x, total(by_x, minus(by_y)), form.m),
    ):
        ratio = _without(quotient(neat(gap), den), v, other)
        if ratio is not None:
            yield _Factor(v, ratio, quotient(neat(gap), den))


def _without(e: Expr, v: Sym, other: Sym) -> Expr | None:
    """``e`` when only ``v`` is in it."""
    e = neat(e)
    if e.free_of(other):
        return e
    pair = separate(e, v, other)
    if pair is not None and pair[1].free_of(other):
        return neat(product(*pair))
    return None


def _with_factor(
    q: Question, form: _Form, factor: _Factor, steps: list[Step]
) -> Iterator[Solution]:
    integral = q.antiderivative(factor.quotient, factor.v)
    if integral is None:
        return
    exponent, inner = integral
    mu = q.names.new("mu nu")
    value = exponential(exponent)
    before = steps[-1].after if steps else q.ode.equations[0]
    params = {
        "mu": mu,
        "v": factor.v,
        "of": factor.of,
        "ratio": factor.quotient,
        "integral": Integral(factor.quotient, factor.v),
    }
    key = "exact-factor-x" if factor.v == q.x else "exact-factor-y"
    said = Eq(mu, value)
    steps.append(q.fact("exact-factor", before, said, params, inner, key=key))
    new = _Form(_times(value, form.m), _times(value, form.n))
    if _is_exact(q, new) is None:
        return
    steps.append(q.fact("exact-multiply", before, new.statement(q), {"mu": mu}))
    yield from _solved(q, new, steps, _lost_with(q, value))


def _times(factor: Expr, e: Expr) -> Expr:
    """Term by term: ``3x^2 y + xy^2`` for ``x(3xy + y^2)``."""
    parts = total(*(neat(product(factor, t)) for t in terms_of(expand(e))))
    whole = neat(product(factor, e))
    return parts if size(parts) <= 2 * size(whole) else whole


def _written_out(e: Expr) -> Expr:
    """``x^3 y + \frac{x^2 y^2}{2}`` for ``y(x^3 + \frac{x^2 y}{2})``."""
    out = expand(e)
    return out if size(out) <= 2 * size(e) else e


def _lost_with(q: Question, factor: Expr) -> tuple[Eq, ...]:
    """Solutions ``y = c`` on which the factor has no value: ``y = 0`` for
    ``\\frac{1}{y^2}``."""
    if factor.free_of(q.y):
        return ()
    below = factor.den if isinstance(factor, Frac) else ONE
    return () if below.free_of(q.y) else constants_where(q, below)


# -- the function F --------------------------------------------------------------------------------
def _solved(
    q: Question, form: _Form, steps: list[Step], lost: tuple[Eq, ...]
) -> Iterator[Solution]:
    names = q.names
    before = steps[-1].after if steps else q.ode.equations[0]
    both = _is_exact(q, form)
    assert both is not None
    test = Eq(Derivative(form.m, q.y, 1, PARTIAL), Derivative(form.n, q.x, 1, PARTIAL))
    steps = [*steps, q.fact("exact-test", before, test, {"m": form.m, "n": form.n, "both": both})]
    f, g = names.new("F G H"), names.new("g h k").name
    ways = ((q.x, q.y, form.m, form.n), (q.y, q.x, form.n, form.m))
    for v, other, one, two in ways:
        found = _potential(q, v, other, one, two, f, g, test)
        if found is not None:
            value, own = found
            yield from _answers(q, value, f, [*steps, *own], lost)
            return


def _potential(  # noqa: PLR0917 - the parts of the method
    q: Question, v: Sym, other: Sym, one: Expr, two: Expr, f: Sym, g: str, before: Expr
) -> tuple[Expr, tuple[Step, ...]] | None:
    """``F`` from ``F_v`` = ``one``, and then from ``F_other`` = ``two``."""
    found = q.antiderivative(one, v)
    if found is None:
        return None
    value, inner = _written_out(found[0]), found[1]
    rest = Apply(g, (other,))
    whole = Eq(f, total(value, rest))
    names = {"v": v, "w": other, "f": f, "g": rest, "one": one, "two": two}
    first = q.fact("exact-integrate", before, whole, names, inner)
    slope = _slope(value, other)
    if slope is None:
        return None
    gap = neat(total(two, minus(slope)))
    if not gap.free_of(v):
        gap = _without(gap, other, v) or gap
    if not gap.free_of(v):
        return None
    prime = Derivative(rest, other, 1, PRIME)
    open_ = Eq(total(slope, prime), two)
    second = q.fact("exact-compare", whole, open_, names)
    known = Eq(prime, gap)
    third = q.fact("exact-rest", open_, known, names)
    last = q.antiderivative(gap, other)
    if last is None:
        return None
    done = Eq(rest, last[0])
    fourth = q.fact("exact-integrate-rest", known, done, names, last[1])
    potential = total(value, last[0])
    fifth = q.fact("exact-function", done, Eq(f, potential), names)
    return potential, (first, second, third, fourth, fifth)


def _answers(
    q: Question, value: Expr, f: Sym, steps: list[Step], lost: tuple[Eq, ...]
) -> Iterator[Solution]:
    """``F = C``, solved for ``y`` when that is simple."""
    c = q.names.constant()
    relation = q.eq(value, c)
    steps = [*steps, q.fact("exact-relation", steps[-1].after, relation, {"f": f, "c": c})]
    line = linear_in(value, q.y)
    if line is not None and line[0].free_of(q.y):
        a, b = line
        formula = q.eq(q.y, neat(quotient(total(c, minus(b)), a)))
        last = q.fact("solve", relation, formula, {"c": c}, key="solve-y")
        yield finished(q, [*steps, last], (formula,), lost, (), (c,))
        return
    turned = linear_in(value, q.x)
    if turned is not None and turned[0].free_of(q.x):
        a, b = turned
        way = spread_over(c, b, a)
        if size(way) <= size(value):
            formula = q.eq(q.x, way)
            last = q.fact("solve", relation, formula, {"c": c}, key="solve-x")
            yield finished(q, [*steps, last], (formula,), _not_in(q, value, lost), (), (c,))
    apart = _apart(q, value)
    if apart is not None:
        g, rest = apart
        start = Stage(g, Right(c, neat(minus(rest))))
        moved = q.eq(g, start.right.expr)
        step = q.fact("solve", relation, moved, {"c": c}, key="solve-move")
        for out in solve_relation(q, start, lost):
            if out.steps:
                all_steps = (*steps, step, *out.steps)
                yield finished(q, all_steps, out.parts, out.lost, out.conditions, (c,))
    yield finished(q, steps, (relation,), _not_in(q, value, lost), (), (c,))


def spread_over(c: Sym, b: Expr, a: Expr) -> Expr:
    """``\frac{C - b}{a}``, term by term."""
    one = neat(quotient(ONE, a))
    if isinstance(one, Neg):  # C takes the sign up
        one, b = one.arg, minus(b)
    return Right(c, total(*(neat(product(one, minus(t))) for t in terms_of(b))), one).expr


def _apart(q: Question, value: Expr) -> tuple[Expr, Expr] | None:
    """``F = g(y) + h(x)``"""
    terms = terms_of(value)
    with_y = [t for t in terms if not t.free_of(q.y)]
    if any(not t.free_of(q.x) for t in with_y):
        return None
    return total(*with_y), total(*(t for t in terms if t.free_of(q.y)))


def _not_in(q: Question, value: Expr, lost: tuple[Eq, ...]) -> tuple[Eq, ...]:
    """The solutions on which ``F`` is not constant."""
    out = []
    for eq in lost:
        at = neat(substitute(value, {q.y: eq.rhs}))
        if not at.free_of(q.x) or not _has_value(at):
            out.append(eq)
    return tuple(out)


def _has_value(e: Expr) -> bool:
    return not any(isinstance(n, Frac) and same(n.den, ZERO) for _, n in e.walk())


__all__ = ["exact", "with_factor", "written_exactly"]
