r"""Systems by cases (P4.9d-3, :mod:`incal.solvers.system.cases`): an
equation with a common factor splits the system into a case for each
factor, as in the systems of Lagrange multipliers.

What is right is not decided here by hand: the answers are SymPy's real
solutions (``solve`` over real symbols), and every step the verifier
passes must have the same solutions on both sides by SymPy.
"""

from __future__ import annotations

from typing import Any

import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import Step, VStatus
from incal.ir.nodes import EMPTY_SET, REALS, And, Eq, Expr, In, Or, Sym, Tuple
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.present.latex import to_latex
from incal.solvers.system import solve_system
from incal.solvers.system.cases import MAX_DEPTH, by_cases
from incal.verify import equivalent, verify_derivation
from incal.verify.evaluate import mp_value
from incal.verify.systems import _powers, same_system_solutions, system_points

LAMBDA = Sym("lambda")


def _sympy_cases(s: Expr) -> list[list[Any]]:
    """The cases of a statement as lists of SymPy equations (as
    ``test_systems``): ``u \\in \\mathbb{R}`` holds always, ``\\varnothing``
    never."""
    if isinstance(s, Or):
        return [c for item in s.items for c in _sympy_cases(item)]
    if isinstance(s, And):
        out: list[list[Any]] = [[]]
        for item in s.items:
            out = [a + b for a in out for b in _sympy_cases(item)]
        return out
    if isinstance(s, In) and s.set == REALS:
        return [[]]
    if isinstance(s, In) and s.set == EMPTY_SET:
        return []
    assert isinstance(s, Eq)
    return [[to_sympy(s.lhs) - to_sympy(s.rhs)]]


def sympy_points(s: Expr, unknowns: tuple[Sym, ...]) -> frozenset[Any]:
    """SymPy's real solutions of ``s`` as a set of points."""
    syms = [to_sympy(u) for u in unknowns]
    found: set[Any] = set()
    for case in _sympy_cases(s):
        if not case:
            found.add(tuple(syms))
            continue
        for sol in sympy.solve(case, syms, dict=True):
            point = tuple(sympy.nsimplify(sympy.simplify(sol.get(v, v))) for v in syms)
            if all(v.is_real for v in point if not v.free_symbols):
                found.add(point)
    return frozenset(found)


def _statement(source: str) -> Expr:
    e = parse_latex(source).expr
    return And(e.items) if isinstance(e, Tuple) else e


def _unknowns(names: str) -> tuple[Sym, ...]:
    return tuple(Sym(n) for n in names.split())


def _sympy_real_points(goal: Expr, unknowns: tuple[Sym, ...]) -> list[tuple[float, ...]]:
    syms = [to_sympy(u) for u in unknowns]
    items = goal.items if isinstance(goal, And) else (goal,)
    eqs = [to_sympy(e.lhs) - to_sympy(e.rhs) for e in items if isinstance(e, Eq)]
    out: list[tuple[float, ...]] = []
    for sol in sympy.solve(eqs, syms, dict=True):
        point = [sympy.nsimplify(sol.get(s, s)) for s in syms]
        assert all(not v.free_symbols for v in point), "SymPy finds infinitely many"
        if all(v.is_real for v in point):
            out.append(tuple(round(float(v), 9) for v in point))
    return sorted(out)


def _points(answer: Expr, unknowns: tuple[Sym, ...]) -> list[tuple[float, ...]]:
    found = system_points(answer, unknowns)
    assert found is not None, to_latex(answer)
    out = []
    for p in found:
        assert all(v is not None for v in p), "a free unknown"
        out.append(tuple(round(float(mp_value(v, {})), 9) for v in p if v is not None))
    return sorted(out)


def _walk(steps: tuple[Step, ...]) -> list[Step]:
    out: list[Step] = []
    for s in steps:
        out.append(s)
        out.extend(_walk(s.children))
    return out


# Lagrange systems (Stewart §14.8 and the like) and others with a common factor
SOLVED = [
    (r"2x=2\lambda x,\ 4y=2\lambda y,\ x^2+y^2=1", "x y lambda"),
    (r"yz=\lambda,\ xz=\lambda,\ xy=\lambda,\ x+y+z=3", "x y z lambda"),
    (r"2xy=2\lambda x,\ x^2=2\lambda y,\ x^2+y^2=3", "x y lambda"),
    (r"2x=\lambda y,\ 2y=\lambda x,\ xy=1", "x y lambda"),
    (r"y=2\lambda x,\ x=8\lambda y,\ x^2+4y^2=8", "x y lambda"),
    (r"y=2\lambda x,\ x=2\lambda y,\ x^2+y^2=8", "x y lambda"),
    (r"3x^2=2\lambda x,\ 3y^2=2\lambda y,\ x^2+y^2=1", "x y lambda"),
    (r"xy=2x,\ x^2+y^2=4", "x y"),  # (0, 2) from both cases, given once
    (r"x^2y=x^2,\ x^2+y^2=2", "x y"),  # x^2(y - 1): factors to different powers
]


@pytest.mark.parametrize(("source", "names"), SOLVED)
def test_the_cases_give_sympys_solutions(source: str, names: str) -> None:
    goal, unknowns = _statement(source), _unknowns(names)
    found = solve_system(goal, unknowns, Context(variable=unknowns[0]))
    assert found is not None
    verified = verify_derivation(found, None, unknowns=unknowns)
    statuses = {s.verification.status for s in _walk(verified.steps) if s.verification}
    assert statuses <= {VStatus.PASSED, VStatus.NUMERIC}, statuses
    assert _points(verified.result, unknowns) == _sympy_real_points(goal, unknowns)
    rules = [s.rule_id for s in _walk(verified.steps)]
    assert "sys.zero_product" in rules and "sys.cases" in rules


# an unknown out by dividing by another that cannot be 0 there (\lambda y = 1
# gives y = 1/\lambda), and a single term that is a product (0 = -2\lambda y)
DIVIDED = [
    (r"1=\lambda y,\ 1=\lambda x,\ xy=1", "x y lambda"),
    (r"1=2\lambda x,\ 0=-2\lambda y,\ x^2-y^2=1", "x y lambda"),
    (r"0=2\lambda x,\ 1=-2\lambda y,\ x^2-y^2=1", "x y lambda"),
    (r"0=2\lambda x,\ 1=2\lambda y,\ x^2+y^2=1", "x y lambda"),
]


@pytest.mark.parametrize(("source", "names"), DIVIDED)
def test_systems_by_dividing_and_single_terms(source: str, names: str) -> None:
    goal, unknowns = _statement(source), _unknowns(names)
    found = solve_system(goal, unknowns, Context(variable=unknowns[0]))
    assert found is not None
    verified = verify_derivation(found, None, unknowns=unknowns)
    statuses = {s.verification.status for s in _walk(verified.steps) if s.verification}
    assert statuses <= {VStatus.PASSED, VStatus.NUMERIC}, statuses
    assert _points(verified.result, unknowns) == _sympy_real_points(goal, unknowns)
    for s in _walk(found.steps):
        if s.rule_id.startswith("sys."):  # the equation steps inside carry conditions
            assert sympy_points(s.before, unknowns) == sympy_points(s.after, unknowns), s.rule_id


def test_a_negative_quotient_is_written_with_its_sign() -> None:
    goal, unknowns = _statement(r"1=-2\lambda y,\ x=y"), _unknowns("x y lambda")
    found = solve_system(goal, unknowns, Context(variable=unknowns[0]))
    assert found is not None
    shown = [to_latex(s.after) for s in _walk(found.steps)]
    assert not any("\\frac{-1}" in s for s in shown), shown


@pytest.mark.parametrize(("source", "names"), SOLVED[:4])
def test_every_step_has_the_same_solutions_by_sympy(source: str, names: str) -> None:
    goal, unknowns = _statement(source), _unknowns(names)
    found = solve_system(goal, unknowns, Context(variable=unknowns[0]))
    assert found is not None
    for s in _walk(found.steps):
        assert sympy_points(s.before, unknowns) == sympy_points(s.after, unknowns), s.rule_id


def test_the_steps_of_a_lagrange_system() -> None:
    goal, unknowns = (
        _statement(r"2x=2\lambda x,\ 4y=2\lambda y,\ x^2+y^2=1"),
        _unknowns("x y lambda"),
    )
    found = solve_system(goal, unknowns, Context(variable=unknowns[0]))
    assert found is not None
    top = [s.rule_id for s in found.steps]
    assert top == [
        "sys.factor_common",
        "sys.zero_product",
        "sys.cases",
        "sys.case",
        "sys.case",
        "sys.collect",
    ]
    factored = found.steps[0].after
    assert isinstance(factored, And)
    assert to_latex(factored.items[0]) == r"2x(1 - \lambda) = 0"
    assert to_latex(found.steps[1].after.items[0]) == r"x = 0 \text{ or } \lambda = 1"
    cases = [s for s in found.steps if s.rule_id == "sys.case"]
    assert all(s.children and s.focus_before == ((k,),) for k, s in enumerate(cases))
    assert [dict(s.explanation.params)["k"] for s in cases] == [1, 2]


def test_a_case_without_solutions_is_dropped() -> None:
    goal, unknowns = (
        _statement(r"y=2\lambda x,\ x=8\lambda y,\ x^2+4y^2=8"),
        _unknowns("x y lambda"),
    )
    found = solve_system(goal, unknowns, Context(variable=unknowns[0]))
    assert found is not None
    first = next(s for s in found.steps if s.rule_id == "sys.case")
    assert isinstance(first.after, Or)
    empty = first.after.items[0]
    assert isinstance(empty, In) and empty.set == EMPTY_SET
    assert "varnothing" not in to_latex(found.result)


def test_infinitely_many_solutions_are_left_to_other_methods() -> None:
    """``\\lambda = 1`` with every point of the circle (SymPy: a free
    unknown): no list of points is given."""
    goal, unknowns = (
        _statement(r"2x=2\lambda x,\ 2y=2\lambda y,\ x^2+y^2=1"),
        _unknowns("x y lambda"),
    )
    syms = [to_sympy(u) for u in unknowns]
    eqs = [to_sympy(e.lhs) - to_sympy(e.rhs) for e in goal.items if isinstance(e, Eq)]
    assert any(v.free_symbols for sol in sympy.solve(eqs, syms, dict=True) for v in sol.values())
    found = solve_system(goal, unknowns, Context(variable=unknowns[0]))
    if found is not None:
        points = system_points(found.result, unknowns)
        assert points is None or any(v is None for p in points for v in p)


def test_the_cases_go_only_so_deep() -> None:
    goal, unknowns = (
        _statement(r"2x=2\lambda x,\ 4y=2\lambda y,\ x^2+y^2=1"),
        _unknowns("x y lambda"),
    )
    ctx = Context(variable=unknowns[0])
    assert by_cases(goal, unknowns, ctx, solve_system, solve_system, depth=MAX_DEPTH) is None


def test_the_cases_are_deterministic() -> None:
    goal, unknowns = (
        _statement(r"yz=\lambda,\ xz=\lambda,\ xy=\lambda,\ x+y+z=3"),
        _unknowns("x y z lambda"),
    )
    ctx = Context(variable=unknowns[0])
    a, b = solve_system(goal, unknowns, ctx), solve_system(goal, unknowns, ctx)
    assert a is not None and b is not None
    assert a.result == b.result and [s.after for s in a.steps] == [s.after for s in b.steps]


# -- the zero product with a power for each factor ------------------------------------------
def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)


x, y = Sym("x"), Sym("y")


def _or(*items: str) -> Expr:
    return Or(tuple(_statement(i) for i in items))


@pytest.mark.parametrize(
    ("before", "first", "rest"),
    [
        (r"x^2y=x^2,\ x+y=3", ("x=0", "y=1"), "x+y=3"),
        (r"x^3-x^2y=0,\ x+y=3", ("x=0", "x=y"), "x+y=3"),
        (r"(x-y)^2(x+y)=0,\ x^2+y^2=2", ("x=y", "x=-y"), "x^2+y^2=2"),
    ],
)
def test_a_zero_product_with_powers_is_verified(
    before: str, first: tuple[str, ...], rest: str
) -> None:
    a, b = _statement(before), And((_or(*first), _statement(rest)))
    status = same_system_solutions(a, b, (x, y), _compare).status
    assert status in (VStatus.PASSED, VStatus.NUMERIC)
    assert sympy_points(a, (x, y)) == sympy_points(b, (x, y))


@pytest.mark.parametrize(
    ("before", "first", "rest"),
    [
        (r"x^2y=x^2,\ x+y=3", ("x=0", "y=2"), "x+y=3"),
        (r"x^2y=x^2,\ x+y=3", ("y=1",), "x+y=3"),
    ],
)
def test_a_wrong_zero_product_is_not_verified(
    before: str, first: tuple[str, ...], rest: str
) -> None:
    a = _statement(before)
    b = And(((_or(*first) if len(first) > 1 else _statement(first[0])), _statement(rest)))
    assert sympy_points(a, (x, y)) != sympy_points(b, (x, y))
    status = same_system_solutions(a, b, (x, y), _compare).status
    assert status not in (VStatus.PASSED, VStatus.NUMERIC)


def test_the_powers_tried() -> None:
    assert _powers(2, [1, 1]) == [(1, 1)]
    assert _powers(3, [1, 1]) == [(1, 2), (2, 1)]
    assert _powers(4, [1, 1])[0] == (2, 2)
    assert set(_powers(4, [1, 1])) == {(2, 2), (1, 3), (3, 1)}
    assert _powers(5, [2, 1]) == [(1, 3), (2, 1)]
    assert _powers(3, [2]) == []
