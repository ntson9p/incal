r"""Equations of a higher order that are solved step by step through lower orders (P5.11).

* ``y^{(n)} = f(x)`` is integrated ``n`` times.
* Without ``y`` (``xy'' = y'``): ``v = y'`` has an equation of a lower order.
* Without ``x`` (``yy'' = (y')^2``): ``y'`` is a function ``v(y)``, and by the chain rule
  ``y'' = v\frac{dv}{dy}``. The equation for ``v`` is of the first order.
* With terms that all have the same degree in ``y, y', y''`` (``xyy'' - x(y')^2 = yy'``):
  ``v = \frac{y'}{y}``, so ``y' = vy`` and ``y'' = (v' + v^2)y``, and ``y`` drops out.

The solutions ``v`` are put back, ``y' = v``, which is again an equation of the first
order."""

from __future__ import annotations

import math
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import batched, chain, islice
from itertools import product as choices
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Step, VStatus
from incal.ir.build import num, power
from incal.ir.nodes import (
    Add,
    Apply,
    Derivative,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Meta,
    Mul,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.integral.common import constant_coefficients, split_constant
from incal.solvers.odes.both_signs import by_cosh, by_exponential, by_power
from incal.solvers.odes.common import (
    ONE,
    PM,
    ZERO,
    Method,
    Names,
    Question,
    Solution,
    coefficient,
    either,
    equations,
    evaluated,
    factors_of,
    joined_roots,
    linear_in,
    minus,
    neat,
    over_one_line,
    product,
    quotient,
    same,
    terms_of,
    total,
)
from incal.solvers.odes.higher_form import linear_form
from incal.solvers.odes.reading import constants_where, is_whole
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_solutions import is_listed
from incal.verify.odes import branches, not_zero, solves
from incal.verify.positive import never_real, sign_where
from incal.verify.real_values import undefined_part

type Pair = Callable[[Question, Sequence[Eq], Sequence[Sym]], Solution | None]
BOTH: tuple[Pair, ...] = (by_cosh, by_exponential, by_power)
"""Forms of ``y' = \\pm g(y)`` that are solved for both signs at once."""
WAYS: Final = 2
"""Answers of the equations on the way that are tried."""


# -- y^(n) = f(x) ----------------------------------------------------------------------------------
def integrated(q: Question) -> Iterator[Solution]:
    """``y'' = x^2 + 1``: every integration brings one constant."""
    form = linear_form(q)
    if form is None or any(e != ZERO for e in form.a[:-1]):
        return
    x, n = q.x, q.order
    top = q.letter(n)
    f = form.g if form.a[-1] == ONE else neat(quotient(form.g, form.a[-1]))
    steps: list[Step] = []
    before: Expr = q.ode.equations[0]
    start = q.eq(top, f)
    if start != before:
        steps.append(q.fact("solve-slope", before, start, {"slope": q.said(top)}))
        before = start
    constants: list[Sym] = []
    for k in range(n - 1, -1, -1):
        found = q.antiderivative(f, x)
        if found is None:
            return
        f = found[0] if constant_coefficients(found[0], x) is None else expand(found[0])
        constants.append(q.names.constant())
        after = q.eq(q.letter(k), total(f, _of_constants(constants, x)))
        key = "integrate-once" if len(constants) == 1 else "integrate-again"
        said = {"c": constants[-1], "left": q.said(q.letter(k))}
        steps.append(q.fact("integrate-once", before, after, said, found[1], key=key))
        before = after
    if n > 2:
        whole = total(f, _of_constants(constants, x, plain=True))
        said = {"c": constants[0]}
        steps.append(q.fact("rename", before, q.eq(q.y, whole), said))
        before = steps[-1].after
    yield Solution((before,), tuple(steps), tuple(constants))


def _of_constants(constants: Sequence[Sym], x: Sym, *, plain: bool = False) -> Expr:
    """``\\frac{C_1x^2}{2} + C_2x + C_3``; ``C_1x^2 + …`` when it is ``plain``."""
    terms = []
    for i, c in enumerate(constants):
        k = len(constants) - 1 - i
        below = 1
        for j in range(2, k + 1):
            below *= j
        power = ONE if not k else x if k == 1 else Pow(x, Int(k))
        terms.append(quotient(product(c, power), ONE if plain else num(below)))
    return total(*terms)


# -- without y, without x --------------------------------------------------------------------------
@dataclass(frozen=True)
class Lowered:
    """The equation of a lower order for ``v = y^{(m)}``, after the step."""

    step: Step
    v: Sym
    m: int
    is_ratio: bool = False
    """``v = \\frac{y'}{y}``"""

    def named(self, q: Question) -> Expr:
        top = q.said(q.letter(self.m))
        return Frac(top, q.said(q.y)) if self.is_ratio else top

    def back(self, q: Question, found: Expr) -> Eq:
        """``y^{(m)} = v``, or ``y' = vy``"""
        rhs = product(found, q.said(q.y)) if self.is_ratio else q.said(joined_roots(found))
        return Eq(q.said(q.letter(self.m)), rhs)


def lowered(q: Question) -> Iterator[Lowered]:
    """The equation for a derivative of ``y``, when there is one of a lower order."""
    for way in (_without_function, _of_one_degree, _without_variable):
        found = way(q)
        if found is not None:
            yield found


def by_lower_order(solve: Method) -> Method:
    """The equations without ``y`` or without ``x``."""

    def method(q: Question) -> Iterator[Solution]:
        for one in lowered(q):
            yield from _through(q, solve, one)

    return method


def _without_function(q: Question) -> Lowered | None:
    """``v = y'`` for an equation without ``y``; ``v = y''`` when ``y'`` is missing too."""
    eq = q.equation
    gap = total(eq.lhs, minus(eq.rhs))
    there = [k for k in range(q.order + 1) if not gap.free_of(q.letter(k))]
    m = there[0]
    if m in {0, q.order}:
        return None
    v = q.names.new("v w z")
    name = q.ode.names[0]
    fresh = replace(q.ode, names=(v.name,), given=())
    put: dict[Expr, Expr] = {
        q.ode.derivative(name, k): fresh.derivative(v.name, k - m) for k in there
    }
    given = q.ode.equations[0]
    lower = Eq(substitute(given.lhs, put), substitute(given.rhs, put))
    if lower.contains(q.ode.function(name)):
        return None
    said = {"v": v, "slope": q.said(q.letter(m)), "next": q.said(q.letter(m + 1))}
    said["dv"] = fresh.derivative(v.name, 1)
    step = q.fact("lower", given, lower, said)
    named = Eq(fresh.function(v.name), q.said(q.letter(m)))
    return Lowered(replace(step, bindings=(("v", named),)), v, m)


def _without_variable(q: Question) -> Lowered | None:
    """``y' = v(y)`` for an equation of order 2 without ``x``."""
    eq = q.equation
    gap = total(eq.lhs, minus(eq.rhs))
    if q.order != 2 or not gap.free_of(q.x) or gap.free_of(q.y):
        return None
    if linear_in(gap, q.letter(2)) is None:
        return None
    v = q.names.new("v w z")
    function = Apply(v.name, (q.y,), Meta(hints=("dependent",)))
    rate = Derivative(function, q.y, 1)
    put: dict[Expr, Expr] = {q.slope: function, q.letter(2): product(function, rate)}
    lower = Eq(substitute(eq.lhs, put), substitute(eq.rhs, put))
    said = {"v": v, "slope": q.said(q.slope), "rate": rate, "second": q.said(q.letter(2))}
    step = q.fact("lower", q.ode.equations[0], lower, said, key="lower-in-function")
    named = Eq(function, q.said(q.slope))
    return Lowered(replace(step, bindings=(("v", named),)), v, 1)


def _of_one_degree(q: Question) -> Lowered | None:
    """``v = \\frac{y'}{y}`` for an equation of order 2 that is not linear and says the same of
    ``cy``. Without ``x`` in it the other way is shorter, unless ``v`` can be integrated at once:
    ``yy'' - (y')^2 = y^2`` says ``v' = 1``."""
    eq = q.equation
    gap = total(eq.lhs, minus(eq.rhs))
    letters = [q.letter(k) for k in range(3)]
    if q.order != 2 or gap.free_of(q.y) or linear_form(q) is not None:
        return None
    c = Sym("c#")
    larger = substitute(gap, {s: product(c, s) for s in letters})
    ratio = neat(quotient(larger, gap))
    if not any(same(ratio, e) for e in (c, *(Pow(c, Int(k)) for k in range(2, 5)))):
        return None
    v = q.names.new("v w z")
    fresh = replace(q.ode, names=(v.name,), given=())
    function, rate = fresh.function(v.name), fresh.derivative(v.name, 1)
    second = total(rate, Pow(function, Int(2)))
    put: dict[Expr, Expr] = {letters[0]: ONE, letters[1]: function, letters[2]: second}
    lhs, rhs = (expand(neat(substitute(e, put))) for e in (eq.lhs, eq.rhs))
    left = substitute(expand(total(lhs, minus(rhs))), {rate: ZERO})
    if gap.free_of(q.x) and not neat(left).free_of(function):
        return None
    slope, y = q.said(q.slope), q.said(q.y)
    said = {"v": v, "slope": slope, "ratio": Frac(slope, y), "second": q.said(letters[2])}
    said |= {"first_form": product(v, y), "second_form": Mul((second, y))}
    step = q.fact("lower", q.ode.equations[0], Eq(lhs, rhs), said, key="lower-ratio")
    return Lowered(replace(step, bindings=(("v", Eq(function, said["ratio"])),)), v, 1, True)


def _through(q: Question, solve: Method, one: Lowered) -> Iterator[Solution]:
    """The solutions ``v``, then the ones of ``y^{(m)} = v``."""
    first, v = one.step, one.v
    lower = first.after
    assert isinstance(lower, Eq)
    inner = q.about(q.ode.about(v.name, lower), q.names, q.plain)
    own = inner.ode.function(v.name)
    ways: Iterator[Solution] = islice(solve(inner), WAYS)
    gap = total(inner.equation.lhs, minus(inner.equation.rhs))
    if inner.order == 1 and linear_in(gap, inner.slope) is None:
        ways = (w for w in islice(solve(inner), 2 * WAYS) if is_whole(inner, w))  # both signs
    for found in ways:
        if any(eq.lhs != own for part in found.parts for eq in equations(part)):
            continue  # v is only known by a relation
        shown = either(found.parts)
        step = q.fact("inner", lower, shown, {"u": v}, found.steps)
        back = [_put_back(q, part, one) for part in found.parts]
        said = {"u": v, "psi": one.named(q)}
        steps: tuple[Step, ...] = (first, step, q.fact("back", shown, either(back), said))
        for key, way in (("square", _with_square), ("tangent", _with_tangent)):
            new = [e for part in back for e in way(q, part, found.constants) or (part,)]
            if new != back:
                named: dict[str, Expr | str | int] = {"c": found.constants[0]}
                if key == "tangent":
                    named["formula"] = _tangent_of_sum()
                before, back = either(back), new
                steps = (*steps, q.fact("rename", before, either(back), named, key=f"rename-{key}"))
        yield from _finished(q, solve, found, back, steps)


def _with_square(q: Question, part: Expr, constants: Sequence[Sym]) -> tuple[Expr, ...]:
    """``y' = \\frac{1}{2}((y + 1)^2 + C)`` for ``y' = \\frac{y^2}{2} + y + C``: only the sign
    of ``C`` says which integral comes then."""
    if not isinstance(part, Eq) or len(constants) != 1:
        return ()
    eq = q.read(part)
    assert isinstance(eq, Eq)
    (c,), parts = constants, constant_coefficients(eq.rhs, q.y)
    known = [rational_value(e) for e in (parts or ())[1:]]
    if parts is None or len(known) != 2 or None in known or known in ([0, 1], [0, -1]):
        return ()
    inside = linear_in(parts[0], c)
    if inside is None or any(rational_value(e) is None for e in inside):
        return ()
    shift = neat(quotient(parts[1], product(num(2), parts[2])))
    whole = total(Pow(total(q.y, shift), num(2)), c)
    return (Eq(part.lhs, q.said(neat(product(parts[2], whole)))),)


def _tangent_of_sum() -> Eq:
    a, b = Sym("a"), Sym("b")
    of_a, of_b = (Apply("tan", (s,)) for s in (a, b))
    whole = Frac(Add((of_a, of_b)), Add((ONE, Neg(Mul((of_a, of_b))))))
    return Eq(Apply("tan", (Add((a, b)),)), whole)


def _with_tangent(q: Question, part: Expr, constants: Sequence[Sym]) -> tuple[Expr, ...]:
    """``y' = \\frac{C - x}{1 + Cx}`` and ``y' = \\frac{1}{x}`` for ``y' = \\tan(C - \\arctan x)``:
    ``\\tan C`` is any number, or it has no value"""
    if not isinstance(part, Eq) or len(constants) != 1:
        return ()
    (c,), rhs = constants, q.read(part.rhs)
    if not isinstance(rhs, Apply) or rhs.fn != "tan" or len(terms_of(rhs.args[0])) != 2:
        return ()
    rest = [e for e in terms_of(rhs.args[0]) if e not in (c, Neg(c))]
    if len(rest) != 1:
        return ()
    arc = rest[0].arg if isinstance(rest[0], Neg) else rest[0]
    if not isinstance(arc, Apply) or arc.fn != "arctan" or not arc.free_of(c):
        return ()
    (w,) = arc.args
    if isinstance(rest[0], Neg):
        w = minus(w)
    whole = neat(quotient(total(c, w), total(ONE, minus(neat(product(c, w))))))
    above = neat(quotient(num(-1), w))
    return tuple(Eq(part.lhs, q.said(e)) for e in (whole, above))


def _put_back(q: Question, part: Expr, one: Lowered) -> Expr:
    """``y' = \\pm\\sqrt{y^2 + C_1}``"""
    values = [eq.rhs for eq in equations(part)]
    if len(values) == 1:
        return one.back(q, values[0])
    return Or(tuple(one.back(q, _over_power(v, q.y)) for v in values), PM)


def _over_power(e: Expr, y: Sym) -> Expr:
    """``\\frac{\\sqrt{1 + Cy^2}}{y}`` for ``\\sqrt{\\frac{1}{y^2} + C}``, which is this or its
    negative: with both signs in front the two say the same."""
    if isinstance(e, Neg):
        return minus(_over_power(e.arg, y))
    if isinstance(e, Mul):
        return product(*(_over_power(f, y) for f in e.factors))
    if not isinstance(e, Root) or e.index != num(2) or e.radicand.free_of(y):
        return e
    above, whole = (neat(part) for part in over_one_line(e.radicand))
    front, below = split_constant(whole, y) or (ONE, whole)
    m = 1 if below == y else rational_value(below.exp) if isinstance(below, Pow) else None
    if m is None or m <= 0 or m % 2 or (isinstance(below, Pow) and below.base != y):
        return e
    under = above if front == ONE else neat(quotient(above, front))
    return neat(quotient(joined_roots(Root(under, num(2))), power(y, num(Fraction(m) / 2))))


def _finished(
    q: Question, solve: Method, found: Solution, back: Sequence[Expr], steps: tuple[Step, ...]
) -> Iterator[Solution]:
    goals = [eq for part in back for eq in equations(part)]
    if len(found.constants) == 1 and len(goals) == 2:
        signs = _in_cases(q, found, goals, _by_sign, main=True)
        if signs is not None:
            pairs = _both_signs if len(signs[0]) == 2 else _all_pairs
            for one in pairs(q, found, signs[0], (*steps, signs[1])):
                where = dict.fromkeys((*signs[1].conditions_added, *one.conditions))
                yield replace(one, conditions=tuple(where))
    yield from _both_signs(q, found, goals, steps)
    ways = [collected(q, solve, found, goals, steps)]
    first = next(ways[0], None)
    delicate = first is None or any(_is_delicate(q, p, found.constants) for p in first.parts)
    if first is not None and delicate:
        zero = _in_cases(q, found, goals, _same_and_zero)
        others = (
            iter(()) if zero is None else collected(q, solve, found, zero[0], (*steps, zero[1]))
        )
        more = next(others, None)
        if more is not None and _says_more(q, first, more):
            yield more
    if first is not None:
        yield first
    if delicate:
        for values in (_same_and_zero, _by_sign):
            cases = _in_cases(q, found, goals, values)
            if cases is not None:
                new, step = cases
                ways.append(collected(q, solve, found, new, (*steps, step)))
                yield from islice(ways[-1], 1)
    yield from chain(*ways)


def _all_pairs(
    q: Question, found: Solution, goals: Sequence[Eq], steps: tuple[Step, ...]
) -> Iterator[Solution]:
    """``y' = \\pm\\sqrt{2e^y + C^2}``, ``y' = \\pm\\sqrt 2e^{y/2}`` and
    ``y' = \\pm\\sqrt{2e^y - C^2}``, each with both signs at once"""
    ways = []
    for pair in batched(goals, 2, strict=False):
        way = one_pair(q, pair, found.constants)
        if way is None:
            return
        ways.append(way)
    every = [p for way in ways for p in way.parts]
    parts = tuple(dict.fromkeys(every[::-1]))[::-1]  # y = 0 of each of them: once, at the end
    constants = tuple(dict.fromkeys((*found.constants, *(c for w in ways for c in w.constants))))
    last = q.fact("collect", either(goals), either(parts))
    where = tuple(dict.fromkeys(c for way in ways for c in way.conditions))
    yield Solution(parts, (*steps, *(s for way in ways for s in way.steps), last), constants, where)


def one_pair(
    q: Question,
    goals: Sequence[Eq],
    constants: tuple[Sym, ...] = (),
    ways: Sequence[Pair] = BOTH,
) -> Solution | None:
    """The solutions of ``y' = \\pm g(y)`` for both signs at once"""
    for way in ways:
        own = replace(q, names=_names_for(q, goals[0], constants))
        one = way(own, goals, constants)
        if one is not None:
            return one
    return None


def _both_signs(
    q: Question, found: Solution, goals: Sequence[Eq], steps: tuple[Step, ...]
) -> Iterator[Solution]:
    one = one_pair(q, goals, found.constants)
    if one is not None:
        constants = (*found.constants, *one.constants)
        yield replace(one, steps=(*steps, *one.steps), constants=constants)


def _says_more(q: Question, first: Solution, more: Solution) -> bool:
    """``y = \\pm\\sqrt{2x + C}`` for ``C_1 = 0`` is not in the first answer."""
    try:
        known = [b for p in first.parts for b in branches(q.ode, p)]
        others = [b for p in more.parts if p not in first.parts for b in branches(q.ode, p)]
        return any(not is_listed(q.ode, known, b, first.conditions) for b in others)
    except (UnsupportedError, ValueError):
        return False


def collected(
    q: Question,
    solve: Method,
    found: Solution,
    goals: Sequence[Eq],
    steps: tuple[Step, ...],
) -> Iterator[Solution]:
    """The solutions of all the equations of the first order, put together."""
    ways = []
    for eq in goals:
        own = replace(q.ode, equations=(eq,), orders=(_order_of(q, eq),), given=())
        fresh = replace(q, ode=own, names=_names_for(q, eq, found.constants))
        ways.append(tuple(islice(solve(fresh), WAYS)))
    for chosen in choices(*ways):
        parts: dict[Expr, None] = {}
        constants: dict[Sym, None] = {}
        conditions: dict[Expr, None] = dict.fromkeys(found.conditions)
        more: list[Step] = []
        for eq, one in zip(goals, chosen, strict=True):
            again = q.fact("again", eq, either(one.parts), {}, one.steps, conditions=one.conditions)
            more.append(again)
            parts |= dict.fromkeys(one.parts)
            constants |= dict.fromkeys((*_constants_in(eq, found.constants), *one.constants))
            conditions |= dict.fromkeys(one.conditions)
        right = [p for p in parts if _is_solution(q, p, tuple(conditions))]
        if not right:
            continue
        kept = _without_covered(q, right, tuple(constants))
        before = more[-1].after if len(goals) == 1 else either(goals)
        if len(right) < len(parts):
            out = either([p for p in parts if p not in right])
            more.append(
                q.fact(
                    "collect",
                    before,
                    either(kept),
                    {"wrong": out, "slope": q.said(q.slope)},
                    key="collect-only",
                )
            )
        elif len(goals) > 1:
            more.append(q.fact("collect", before, either(kept)))
        whole, last = kept, more[-1].after
        if not conditions:
            whole = tuple(_tidied(p, tuple(constants)) for p in kept)
            if whole != kept:
                more.append(q.fact("rename", last, either(whole), key="rename-all"))
        grouped = tuple(_grouped(p, tuple(constants)) for p in whole)
        if grouped != whole:
            more.append(q.fact("rename", more[-1].after, either(grouped), key="rename-grouped"))
            whole = grouped
        every = tuple(c for c in constants if any(not p.free_of(c) for p in whole))
        solution = Solution(whole, (*steps, *more), every)
        solution = _with_flat(q, solution)
        if conditions:  # the two signs of a root can have the same formula on both sides
            yield solution
        yield replace(solution, conditions=tuple(conditions))


def _with_flat(q: Question, found: Solution) -> Solution:
    """With ``y = 0`` for ``yy'' = 2(y')^2 + y^3``. The equation for ``v = y'`` has ``y`` in front
    of ``\\frac{dv}{dy}``, so it says nothing about this constant."""
    top = q.letter(q.order)
    line = linear_in(total(q.equation.lhs, minus(q.equation.rhs)), top)
    if line is None or line[0].free_of(q.y) or free_letters(line[0]) - {q.y}:
        return found
    flat = [eq for eq in constants_where(q, line[0]) if eq not in found.parts]
    try:
        known = [b for p in found.parts for b in branches(q.ode, p)]
        lost = tuple(
            eq for eq in flat for b in branches(q.ode, eq) if not is_listed(q.ode, known, b)
        )
    except UnsupportedError:
        return found
    if not lost:
        return found
    whole = (*found.parts, *lost)
    said = {"others": either(lost), "rate": q.said(top)}
    step = q.fact("together", either(found.parts), either(whole), said, key="together-flat")
    return replace(found, parts=whole, steps=(*found.steps, step))


def _without_covered(
    q: Question, parts: Sequence[Expr], constants: tuple[Sym, ...]
) -> tuple[Expr, ...]:
    """Without ``y = 0`` when ``y = C_1`` is there too."""
    every = [p for p in parts if isinstance(p, Eq) and p.lhs == q.said(q.y) and p.rhs in constants]
    if not every:
        return tuple(parts)
    flat = [
        p
        for p in parts
        if p != every[0]
        and all(eq.lhs == every[0].lhs and eq.rhs.free_of(q.x) for eq in equations(p))
    ]
    return tuple(p for p in parts if p not in flat)


def _is_solution(q: Question, part: Expr, conditions: tuple[Expr, ...]) -> bool:
    """Not for ``y = \\frac{1}{C_1}``, on which ``v = 0``, in ``2yy'' = 1 + (y')^2``."""
    key = (q.ode.equations, part, conditions)
    if key not in q.checked:
        try:
            found = [solves(q.ode, b, conditions).status for b in branches(q.ode, part)]
        except UnsupportedError:
            found = []
        q.checked[key] = VStatus.FAILED not in found
    return bool(q.checked[key])


# -- cases for a constant --------------------------------------------------------------------------
def _is_delicate(q: Question, part: Expr, constants: Sequence[Sym]) -> bool:
    """A constant in a denominator or under a root on its own: ``\\frac{x}{C_1}`` does not say
    what happens for ``C_1 = 0``, and ``\\sqrt{C_1}`` nothing for ``C_1 < 0``."""
    for _, n in part.walk():
        inside = n.den if isinstance(n, Frac) else n.radicand if isinstance(n, Root) else None
        if isinstance(n, Pow) and (rational_value(n.exp) or 1).denominator > 1:
            inside = n.base
        for f in () if inside is None else factors_of(inside):
            if not f.free_of(q.x) or not f.free_of(q.y):
                continue
            if any(not f.free_of(c) for c in constants):
                return True
    return False


def _same_and_zero(c: Sym) -> tuple[Expr, ...]:
    return c, ZERO


def _by_sign(c: Sym) -> tuple[Expr, ...]:
    square = Pow(c, Int(2))
    return square, ZERO, minus(square)


def _in_cases(
    q: Question,
    found: Solution,
    goals: Sequence[Eq],
    values: Callable[[Sym], tuple[Expr, ...]],
    *,
    main: bool = False,
) -> tuple[list[Eq], Step] | None:
    """``y' = y^2 + C_1^2``, ``y' = y^2`` and ``y' = y^2 - C_1^2`` for ``y' = y^2 + C_1``.
    ``main``: the step can say that a letter is positive."""
    if len(found.constants) != 1 or found.conditions:
        return None
    (c,) = found.constants
    every = [
        Eq(eq.lhs, rhs)
        for value in values(c)
        for eq in goals
        if not eq.free_of(c)
        and undefined_part(rhs := evaluated(neat(substitute(eq.rhs, {c: value})))) is None
    ]
    new, where = _real_ones(q, every, c, main)
    if not new:
        return None
    new += [eq for eq in goals if eq.free_of(c)]
    key = "constant-zero" if len(values(c)) == 2 else "constant-sign"
    if key == "constant-sign" and len(new) == len(goals):
        key = "constant-positive"
    step = q.fact("constant-cases", either(goals), either(new), {"c": c}, key=key, conditions=where)
    return new, replace(step, bindings=(("c", c),))


def _real_ones(
    q: Question, goals: Sequence[Eq], c: Sym, main: bool
) -> tuple[list[Eq], tuple[Expr, ...]]:
    """Without ``y' = \\sqrt{-2ke^y - C_1^2}``, which has no real value for ``k > 0``: the main
    case, when nothing says which sign ``k`` has."""
    nonzero = None if not_zero(q.ode) is None else q.y
    known = tuple(q.ode.conditions)
    kept = [eq for eq in goals if not never_real(q.read(eq.rhs), nonzero, known)]
    letters = {s for eq in kept for s in free_letters(q.read(eq.rhs)) - {q.x, q.y, c}}
    more = tuple(
        Gt(s, ZERO) for s in sorted(letters, key=lambda s: s.name) if not sign_where(s, known)
    )
    if main and more:
        real = [eq for eq in kept if not never_real(q.read(eq.rhs), nonzero, (*known, *more))]
        if 0 < len(real) < len(kept):
            return real, more
    return kept, ()


# -- the constants in a short form -----------------------------------------------------------------
def _tidied(part: Expr, constants: Sequence[Sym]) -> Expr:
    """``\\sqrt{C_1x + C_2}`` for ``\\sqrt{2C_1x + C_2}``: ``2C_1`` is any number too."""
    for c in constants:
        seen: list[Fraction] = []
        new = _without_factor(part, c, seen)
        if seen and seen[0] != 1 and len(set(seen)) == 1:
            part = new
    return part


def _grouped(part: Expr, constants: Sequence[Sym]) -> Expr:
    """``y = C_1(2x - 1) + C_2e^x`` for ``y = 2C_1x - C_1 + C_2e^x``"""
    if not isinstance(part, Eq) or not isinstance(part.rhs, Add):
        return part
    terms = list(part.rhs.terms)
    for c in constants:
        own = [(t, coefficient(t, c)) for t in terms if not t.free_of(c)]
        inside = [a for _, a in own if a is not None and all(a.free_of(s) for s in constants)]
        if len(own) < 2 or len(inside) < len(own):
            continue
        first = terms.index(own[0][0])
        rest = [t for t in terms if t.free_of(c)]
        terms = [*rest[:first], product(c, _plus_first(inside)), *rest[first:]]
    return Eq(part.lhs, Add(tuple(terms))) if len(terms) > 1 else Eq(part.lhs, terms[0])


def _plus_first(terms: Sequence[Expr]) -> Expr:
    """``1 - x`` for ``-x + 1``"""
    if isinstance(terms[0], Neg):
        terms = sorted(terms, key=lambda t: isinstance(t, Neg))
    return total(*terms)


def _without_factor(e: Expr, c: Sym, seen: list[Fraction]) -> Expr:
    """``e`` with ``C`` for every ``kC``; the factors ``k`` go to ``seen``."""
    if e.free_of(c):
        return e
    term = _factor_of(e, c)
    if term is not None:
        seen.append(term[0])
        if sum(n == c for _, n in term[1].walk()) > 1:
            seen.append(Fraction(1))  # -C\ln|y + C|: the other C keeps its sign
        return term[1]
    return e.rebuild(tuple(_without_factor(k, c, seen) for k in e.children()))


def _factor_of(e: Expr, c: Sym) -> tuple[Fraction, Expr] | None:
    """``(-2, Cx)`` for ``-2Cx``"""
    if e == c:
        return Fraction(1), c
    if isinstance(e, Neg):
        inner = _factor_of(e.arg, c)
        return None if inner is None else (-inner[0], inner[1])
    if isinstance(e, Mul) and c in e.factors:
        numbers = [rational_value(f) for f in e.factors]
        k = math.prod((v for v in numbers if v is not None), start=Fraction(1))
        return k, product(*(f for f, v in zip(e.factors, numbers, strict=True) if v is None))
    if isinstance(e, Frac) and (below := rational_value(e.den)):
        inner = _factor_of(e.num, c)
        return None if inner is None else (inner[0] / below, inner[1])
    return None


def _order_of(q: Question, eq: Eq) -> int:
    read = q.read(eq)
    return next(k for k in range(q.order, 0, -1) if read.contains(q.letter(k)))


def _constants_in(eq: Eq, constants: Sequence[Sym]) -> tuple[Sym, ...]:
    return tuple(c for c in constants if c in free_letters(eq))


def _names_for(q: Question, eq: Eq, constants: Sequence[Sym]) -> Names:
    """The letters in use for one of the cases: ``y = C_1`` for ``y' = 0``."""
    names = q.names.copy()
    names.used |= {c.name for c in _constants_in(eq, constants)}
    return names


__all__ = ["BOTH", "Lowered", "by_lower_order", "collected", "integrated", "lowered", "one_pair"]
