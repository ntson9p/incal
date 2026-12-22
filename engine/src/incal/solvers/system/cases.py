r"""Systems by cases (ADR-0017 §6, P4.9d-3): an equation with a common
factor, such as ``2x = 2\lambda x``, that is ``2x(1 - \lambda) = 0``, holds
exactly when one of its factors is 0, so the system splits into a case for
each factor (``x = 0`` or ``\lambda = 1``). Each case is a smaller system,
solved on its own by the methods of :mod:`.solver` (their steps inside a
step for the case), and the solutions of the system are those of the
cases together. This is how a teacher solves the systems of Lagrange
multipliers, ``\nabla f = \lambda \nabla g``.

1. While no equation has a common factor, an unknown is brought to
   ``u = E`` from an equation where it appears linearly with a number as
   its coefficient (the unknowns are taken from the last, so a multiplier
   ``\lambda`` goes first) and replaced by ``E`` in the other equations
   (``sys.solve_for``, ``sys.substitute``);
2. the equation with a common factor is written with 0 on the right and
   the factor taken out (``sys.factor_common``): a number times powers of
   unknowns times a polynomial, read exactly;
3. each factor set to 0 (``sys.zero_product``): an unknown alone
   (``x = 0``), a factor solved for its first unknown that appears
   linearly with a number as its coefficient (``\lambda = 1``), or
   ``Q = 0``;
4. one case for each factor (``sys.cases``), each solved as a system of
   its own (``sys.case``, the case's steps inside);
5. the solutions of the cases put together, each point once and in order
   (``sys.collect``), or no solution when no case has one.

The cases go at most :data:`MAX_DEPTH` deep (a case may split again). A
case that its methods cannot solve leaves the whole system to the caller.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from fractions import Fraction
from math import gcd, lcm
from typing import Final

from incal.algebra.terms import Term, read_sum, write_sum
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import mul, num, sub
from incal.ir.nodes import EMPTY_SET, Eq, Expr, In, Int, Or, Pow, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import EXPANDED
from incal.solvers.system.common import (
    SystemSteps,
    from_cases,
    in_order,
    inserted,
    is_solved_for,
    items_of,
    lead_positive,
    no_solution,
    point_key,
    solved_by_dividing,
    solved_for,
    substituted,
    used,
)

MAX_DEPTH: Final = 3
"""How many times a case may split again."""

Solve = Callable[..., Derivation | None]
""":func:`.solver.solve_system`, taking ``depth`` as a keyword."""


def by_cases(  # noqa: PLR0917 - the system, the methods and the depth
    goal: Expr,
    unknowns: tuple[Sym, ...],
    ctx: Context,
    solve: Solve,
    plain: Solve,
    depth: int = 0,
) -> Derivation | None:
    """Steps from ``goal`` to its solutions by splitting it into cases on an
    equation with a common factor, or ``None``. ``solve`` solves a case (and
    may split it again); ``plain`` is the methods without cases, tried
    again once an unknown has been replaced (``x^2 = 2y^2`` with ``x^2 +
    y^2 = 3`` once ``\\lambda`` is gone)."""
    if depth >= MAX_DEPTH or len(items_of(goal)) < 2:
        return None
    s = SystemSteps(goal)
    done: list[Expr] = []
    while True:
        split = _factorable(items_of(s.current), unknowns)
        if split is not None:
            break
        if len(done) >= len(unknowns) or not _eliminate_one(s, unknowns, done):
            return None
        found = plain(s.current, unknowns, ctx)
        if found is not None:
            s.steps.extend(found.steps)
            s.current = found.result
            return s.derivation()
    i, factored = split
    if any(t.factors for t in factored[2]):
        _factor(s, i, factored)  # a single term (0 = -2\\lambda y) is a product already
    parts = _zero_product(s, i, factored, unknowns)
    items = items_of(s.current)
    cases = [[*items[:i], p, *items[i + 1 :]] for p in parts]
    s.go(from_cases(cases), "sys.cases", "sys-cases-factors", {"n": len(cases)})
    for k, case in enumerate(cases):
        sub_goal = from_cases([case])
        found = solve(sub_goal, unknowns, ctx, depth=depth + 1)
        if found is None:
            return None
        if found.steps:
            s.steps.append(_case_step(s.current, k, parts[k], found))
            s.current = _replaced(s.current, k, found.result)
    _collect(s, unknowns)
    return s.derivation()


# -- a common factor ----------------------------------------------------------------------
Factored = tuple[Fraction, tuple[tuple[Sym, int], ...], list[Term]]
"""The number, the powers of unknowns and the other factor's terms."""


def _factorable(items: Sequence[Expr], unknowns: tuple[Sym, ...]) -> tuple[int, Factored] | None:
    """The first equation with a common factor that makes two factors with
    unknowns, read exactly."""
    for i, item in enumerate(items):
        if not isinstance(item, Eq):
            continue
        found = _common_factor(item, unknowns)
        if found is not None:
            return i, found
    return None


def _common_factor(e: Eq, unknowns: tuple[Sym, ...]) -> Factored | None:
    """The common factor of the terms of ``lhs - rhs``, when it and what is
    left make two or more factors with unknowns; a single term
    (``-2\\lambda y``) with two or more unknowns is such a product too."""
    terms = read_sum(sub(e.lhs, e.rhs), EXPANDED)
    if not terms:
        return None
    powers: list[dict[Sym, int]] = []
    for t in terms:
        found: dict[Sym, int] = {}
        for base, k in t.factors:
            if not (isinstance(base, Sym) and base in unknowns):
                return None
            if not (isinstance(k, Fraction) and k.denominator == 1 and k >= 1):
                return None
            found[base] = int(k)
        powers.append(found)
    common = tuple(
        (u, min(p.get(u, 0) for p in powers)) for u in unknowns if all(u in p for p in powers)
    )
    if not common:
        return None
    taken = dict(common)
    rest = [
        Term(
            t.coef,
            tuple((u, Fraction(k - taken.get(u, 0))) for u, k in p.items() if k > taken.get(u, 0)),
        )
        for t, p in zip(terms, powers, strict=True)
    ]
    if len(common) + (1 if any(r.factors for r in rest) else 0) < 2:
        return None
    content = _content([t.coef for t in rest])
    return content, common, [Term(t.coef / content, t.factors) for t in rest]


def _content(coefs: Sequence[Fraction]) -> Fraction:
    """The positive rational number that divides every coefficient to whole
    coprime numbers."""
    den = lcm(*(c.denominator for c in coefs))
    whole = [int(c * den) for c in coefs]
    return Fraction(gcd(*whole), den)


def _other(rest: list[Term]) -> Expr:
    return lead_positive(write_sum(rest, EXPANDED))


def _common(factored: Factored) -> list[Expr]:
    """The number (unless 1) and the powers of unknowns taken out."""
    content, common, _ = factored
    parts: list[Expr] = [] if content == 1 else [num(content)]
    parts.extend(u if k == 1 else Pow(u, Int(k)) for u, k in common)
    return parts


def _product(factored: Factored) -> Expr:
    parts = _common(factored)
    if any(t.factors for t in factored[2]):
        parts.append(_other(factored[2]))
    return parts[0] if len(parts) == 1 else mul(*parts)


def _factor(s: SystemSteps, i: int, factored: Factored) -> None:
    items = items_of(s.current)
    item = items[i]
    taken = _common(factored)
    factor = taken[0] if len(taken) == 1 else mul(*taken)
    result = Eq(_product(factored), Int(0))
    items[i] = result
    params: dict[str, Param] = {"equation": item, "factor": factor, "result": result}
    s.go(from_cases([items]), "sys.factor_common", "sys-factor-common", params)


def _zero_product(
    s: SystemSteps, i: int, factored: Factored, unknowns: tuple[Sym, ...]
) -> list[Expr]:
    """Item ``i`` replaced by its factors set to 0; the parts, in order."""
    _, common, rest = factored
    parts: list[Expr] = [Eq(u, Int(0)) for u, _ in common]
    if any(t.factors for t in rest):
        zero = Eq(_other(rest), Int(0))
        solved = next(
            (
                found[0]
                for u in unknowns
                if u in used(zero, unknowns)
                and (found := solved_for(zero, u, unknowns)) is not None
            ),
            None,
        )
        parts.append(solved if solved is not None else zero)
    distinct = list(dict.fromkeys(parts))
    items = items_of(s.current)
    before = items[i]
    items[i] = Or(tuple(distinct))
    params: dict[str, Param] = {"equation": before, "parts": items[i]}
    s.go(from_cases([items]), "sys.zero_product", "sys-zero-product-factors", params)
    return distinct


# -- one unknown out ----------------------------------------------------------------------
def _eliminate_one(s: SystemSteps, unknowns: tuple[Sym, ...], done: list[Expr]) -> bool:
    """Bring an unknown (the last ones first) to ``u = E`` from an equation
    where it appears linearly with a number as its coefficient, and replace
    it in the other equations; failing that, replace a power ``u^k = E``
    where ``u`` appears in the others only as ``u^k``; failing that, divide
    by a power of another unknown that cannot be 0 there (``\\lambda y = 1``
    gives ``\\lambda = \\frac{1}{y}``: ``y = 0`` would read ``0 = 1``).
    ``False`` when there is none. ``done`` holds what was replaced (the
    equation that gave it is not used again)."""
    return (
        _eliminate_linear(s, unknowns, done)
        or _eliminate_power(s, unknowns, done)
        or _eliminate_divided(s, unknowns, done)
    )


def _eliminate_linear(s: SystemSteps, unknowns: tuple[Sym, ...], done: list[Expr]) -> bool:
    items = items_of(s.current)
    for u in reversed(unknowns):
        if u in done:
            continue
        for i, item in enumerate(items):
            if _gives_done(item, done):
                continue
            if not any(u in used(other, unknowns) for j, other in enumerate(items) if j != i):
                continue
            solved = _solved(item, u, unknowns)
            if solved is None:
                continue
            equation, coef = solved
            if equation != item:
                items[i] = equation
                params: dict[str, Param] = {"equation": item, "u": u, "c": num(coef)}
                key = "sys-solve-for-one" if abs(coef) == 1 else "sys-solve-for"
                s.go(from_cases([items]), "sys.solve_for", key, params)
            _put_in_others(s, i, u, equation, unknowns)
            done.append(u)
            return True
    return False


def _put_in_others(s: SystemSteps, i: int, u: Sym, equation: Eq, unknowns: tuple[Sym, ...]) -> None:
    """``u = E`` (item ``i``) put into every other equation that has ``u``."""
    items = items_of(s.current)
    for j in range(len(items)):
        if j != i and u in used(items[j], unknowns):
            items[j] = substituted(items[j], u, equation.rhs)
    params: dict[str, Param] = {"u": u, "value": equation.rhs, "solved": equation}
    s.go(from_cases([items]), "sys.substitute", "sys-substitute-others", params)


def _eliminate_divided(s: SystemSteps, unknowns: tuple[Sym, ...], done: list[Expr]) -> bool:
    """An unknown (the first ones first: ``x`` rather than a multiplier
    ``\\lambda``) from ``c w^k u = d``, divided by ``c w^k``
    (:func:`incal.solvers.system.common.solved_by_dividing`), and put into
    the other equations."""
    items = items_of(s.current)
    for u in unknowns:
        if u in done:
            continue
        for i, item in enumerate(items):
            if _gives_done(item, done):
                continue
            if not any(u in used(other, unknowns) for j, other in enumerate(items) if j != i):
                continue
            divided = solved_by_dividing(item, u, unknowns)
            if divided is None:
                continue
            equation, c, w, reads = divided
            items[i] = equation
            params: dict[str, Param] = {"equation": item, "u": u, "c": c, "w": w, "zero": reads}
            s.go(from_cases([items]), "sys.solve_for", "sys-solve-for-divide", params)
            _put_in_others(s, i, u, equation, unknowns)
            done.append(u)
            return True
    return False


def _gives_done(item: Expr, done: list[Expr]) -> bool:
    """``item`` reads ``u = E`` for something already replaced."""
    return isinstance(item, Eq) and item.lhs in done


def _eliminate_power(s: SystemSteps, unknowns: tuple[Sym, ...], done: list[Expr]) -> bool:
    """``x^2 = 2y^2`` replaces ``x^2`` in the others when ``x`` appears there
    only as ``x^2`` (``x^2 + y^2 = 3`` becomes ``2y^2 + y^2 = 3``: the
    other equation minus this one)."""
    items = items_of(s.current)
    for u in reversed(unknowns):
        for i, item in enumerate(items):
            power = _power_given(item, u)
            if power is None or power in done or not isinstance(item, Eq):
                continue
            value = item.rhs if item.lhs == power else item.lhs
            others = [j for j in range(len(items)) if j != i and u in used(items[j], unknowns)]
            if not others or not all(_only_as(items[j], u, power) for j in others):
                continue
            for j in others:
                items[j] = substitute(items[j], {power: inserted(value)})
            params: dict[str, Param] = {"u": power, "value": value, "solved": item}
            s.go(from_cases([items]), "sys.substitute", "sys-substitute-others", params)
            done.append(power)
            return True
    return False


def _power_given(item: Expr, u: Sym) -> Pow | None:
    """``u^k`` when ``item`` reads ``u^k = E`` (either way round) with
    ``E`` free of ``u`` and ``k \\ge 2`` whole."""
    if not isinstance(item, Eq):
        return None
    for side, other in ((item.lhs, item.rhs), (item.rhs, item.lhs)):
        if isinstance(side, Pow) and side.base == u and other.free_of(u):
            k = rational_value(side.exp)
            if k is not None and k.denominator == 1 and k >= 2:
                return side
    return None


def _only_as(e: Expr, u: Sym, power: Pow) -> bool:
    """Every ``u`` in ``e`` is inside ``power``."""
    return substitute(e, {power: Int(0)}).free_of(u)


def _solved(item: Expr, u: Sym, unknowns: tuple[Sym, ...]) -> tuple[Eq, Fraction] | None:
    if is_solved_for(item, u):
        return item, Fraction(1)
    if isinstance(item, Eq) and item.rhs == u and item.lhs.free_of(u):
        return Eq(u, item.lhs), Fraction(1)
    return solved_for(item, u, unknowns)


# -- the cases --------------------------------------------------------------------------------
def _case_step(current: Expr, k: int, condition: Expr, found: Derivation) -> Step:
    """Case ``k`` solved: the whole statement with that case replaced by its
    solutions, the case's own steps inside (checked by them)."""
    params: dict[str, Param] = {"k": k + 1, "condition": condition}
    return Step(
        rule_id="sys.case",
        kind=StepKind.REWRITE,
        level=Level.MAJOR,
        title=Msg.of("sys-case.title", params),
        explanation=Msg.of("sys-case", params),
        before=current,
        after=_replaced(current, k, found.result),
        focus_before=((k,),),
        focus_after=((k,),),
        children=found.steps,
    )


def _replaced(current: Expr, k: int, result: Expr) -> Expr:
    assert isinstance(current, Or)
    alternatives = list(current.items)
    alternatives[k] = result
    return Or(tuple(alternatives))


def _points(e: Expr) -> list[list[Expr]]:
    """The cases of a statement whose alternatives may be ``or`` again; a
    case with no solution gives none."""
    if isinstance(e, In) and e.set == EMPTY_SET:
        return []
    if isinstance(e, Or):
        return [c for a in e.items for c in _points(a)]
    return [items_of(e)]


def _collect(s: SystemSteps, unknowns: tuple[Sym, ...]) -> None:
    """The solutions of the cases together, each once, in order."""
    found: list[list[Expr]] = []
    for c in _points(s.current):
        ordered = in_order(c, unknowns) or c
        if ordered not in found:
            found.append(ordered)
    if not found:
        s.go(no_solution(unknowns), "sys.collect", "sys-collect-none")
        return
    keys = [point_key(c) for c in found]
    if all(k is not None for k in keys):
        order = sorted(range(len(found)), key=lambda n: keys[n] or ())
        found = [found[n] for n in order]
    new = from_cases(found)
    if new != s.current:
        s.go(new, "sys.collect", "sys-collect")
