r"""Systems of equations (P4.7, ADR-0017 §6): the parser's environments,
printing, routing, SymPy's solutions, the solved forms, the certificates of
:mod:`incal.verify.systems` and the pipeline's answer check.

Which steps are right is not decided here by hand: both statements of a
step are handed to SymPy (``linsolve`` for linear systems, ``solve`` over
real symbols otherwise), and the verifier may only say "same solutions"
when SymPy's two sets of points are equal, and "different" when they
differ.
"""

from __future__ import annotations

import random
from fractions import Fraction
from typing import Any

import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import Verification, VStatus
from incal.ir.build import system_answer
from incal.ir.nodes import EMPTY_SET, REALS, And, Eq, Expr, In, Int, Or, Sym, Tuple
from incal.oracle import OracleError, solve_system, to_sympy
from incal.parse import ParseError, parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.router import RouteError, route
from incal.solvers.system import solve_system as solve_with_steps
from incal.verify import equivalent, verify_derivation
from incal.verify.check import worst_status
from incal.verify.systems import (
    cases_of,
    linear_row,
    same_system_solutions,
    system_points,
)

x, y, z = Sym("x"), Sym("y"), Sym("z")
XY = (x, y)
XYZ = (x, y, z)


def p(source: str) -> Expr:
    return parse_latex(source).expr


def statement(source: str) -> Expr:
    """A system written with commas, as an ``and``."""
    e = p(source)
    return And(e.items) if isinstance(e, Tuple) else e


def compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, None, where)


def check(a: Expr, b: Expr, unknowns: tuple[Sym, ...] = XY) -> VStatus:
    return same_system_solutions(a, b, unknowns, compare).status


# -- SymPy's sets of solutions -------------------------------------------------------------
def _sympy_cases(s: Expr) -> list[list[Any]]:
    """The cases of a statement as lists of SymPy equations (``and`` inside
    ``or``); ``u \\in \\mathbb{R}`` holds always, ``\\varnothing`` never."""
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


def _degree(d: Any, syms: list[Any]) -> int:
    try:
        return int(sympy.Poly(d, *syms).total_degree())
    except sympy.PolynomialError:
        return 99


def sympy_points(s: Expr, unknowns: tuple[Sym, ...]) -> frozenset[Any]:
    """SymPy's real solutions of ``s`` as a set of points (a linear system's
    solutions as ``linsolve`` writes them: the later unknowns free)."""
    syms = [sympy.Symbol(u.name, real=True) for u in unknowns]
    found: set[Any] = set()
    for case in _sympy_cases(s):
        if not case:
            found.add(tuple(syms))
            continue
        linear = all(_degree(d, syms) <= 1 for d in case)
        if linear:
            found.update(sympy.linsolve(case, syms))
            continue
        for sol in sympy.solve(case, syms, dict=True):
            point = tuple(sympy.simplify(sol.get(s_, s_)) for s_ in syms)
            if all(v.is_real for v in point if not v.free_symbols):
                found.add(point)
    return frozenset(tuple(sympy.nsimplify(v) for v in point) for point in found)


def assert_agrees(a: Expr, b: Expr, unknowns: tuple[Sym, ...] = XY) -> VStatus:
    """The verifier's verdict, which SymPy must not contradict."""
    status = check(a, b, unknowns)
    same = sympy_points(a, unknowns) == sympy_points(b, unknowns)
    if status in (VStatus.PASSED, VStatus.NUMERIC):
        assert same, f"verified, but SymPy's solutions differ: {to_latex(a)} | {to_latex(b)}"
    if status is VStatus.FAILED:
        assert not same, f"failed, but SymPy's solutions agree: {to_latex(a)} | {to_latex(b)}"
    return status


# -- parsing ---------------------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        "\\begin{cases} x + y = 5 \\\\ x - y = 1 \\end{cases}",
        "\\begin{dcases} x + y = 5 \\\\ x - y = 1 \\end{dcases}",
        "\\left\\{\\begin{array}{l} x+y=5 \\\\ x-y=1 \\end{array}\\right.",
        "\\left\\lbrace\\begin{array}{rcl} x + y & = & 5, \\\\[2pt] x - y & = & 1. \\end{array}"
        "\\right.",
        "\\{\\begin{array}{l} x+y=5 \\\\ x-y=1 \\end{array}",
        "\\begin{aligned} x + y &= 5 \\\\ x - y &= 1 \\\\ \\end{aligned}",
        "\\begin{align*} x+y&=5\\\\ x-y&=1\\end{align*}",
        "\\begin{gathered} x+y=5 \\\\ x-y=1 \\end{gathered}",
        "\\begin{cases} x + y = 5; \\\\ x - y = 1 \\end{cases}",
    ],
)
def test_systems_parse_as_an_and_of_their_lines(source: str) -> None:
    e = p(source)
    assert isinstance(e, And) and "system" in e.hints()
    assert e == And((p("x+y=5"), p("x-y=1")))


def test_a_comma_list_of_equations_parses_as_a_list() -> None:
    e = p("x+y=5, x-y=1")
    assert isinstance(e, Tuple) and e.items == (p("x+y=5"), p("x-y=1"))


def test_one_line_is_that_relation_and_a_line_keeps_its_bars() -> None:
    assert p("\\begin{cases} x = 1 \\end{cases}") == p("x=1")
    result = parse_latex("\\begin{cases} |x|y|z| = 1 \\\\ y = 2 \\end{cases}")
    assert [a.id for a in result.assumptions] == ["abs-bars"]


@pytest.mark.parametrize(
    ("source", "key"),
    [
        ("\\begin{cases} x^2 & x > 0 \\\\ -x & x \\le 0 \\end{cases}", "parse-system-cell"),
        ("\\begin{cases} x + y \\\\ x - y = 1 \\end{cases}", "parse-system-row"),
        ("\\begin{cases} x + y = 5 \\\\ x - y = 1 \\end{array}", "parse-system-form"),
        ("\\begin{cases} x + y = 5 \\\\ x - y = 1", "parse-system-form"),
        ("\\begin{cases} x + y = 5 \\\\ x - y = 1 \\end{cases} + 2", "parse-system-form"),
        ("\\begin{cases} \\begin{cases} x=1 \\end{cases} \\end{cases}", "parse-system-form"),
        ("\\begin{array} x = 1 \\end{array}", "parse-system-form"),
        ("\\begin{cases} \\\\ \\end{cases}", "parse-system-form"),
        ("\\begin{cases}" + " x = 1 \\\\" * 13 + " x = 1 \\end{cases}", "parse-system-form"),
        ("2+\\begin{cases} x = 1 \\\\ y = 2 \\end{cases}", "parse-unsupported"),
        ("x+y=5 \\\\ x-y=1", "parse-unsupported"),
    ],
)
def test_malformed_systems_are_named_errors(source: str, key: str) -> None:
    with pytest.raises(ParseError) as info:
        parse_latex(source)
    assert info.value.key == key, info.value.message


def test_a_system_in_an_expression_says_how_to_write_one() -> None:
    with pytest.raises(ParseError) as info:
        parse_latex("2+\\begin{cases} x = 1 \\\\ y = 2 \\end{cases}")
    assert "whole input" in info.value.message


# -- printing --------------------------------------------------------------------------------
def test_a_system_prints_as_cases_and_reads_back() -> None:
    e = p("\\begin{cases} x + y = 5 \\\\ x - y = 1 \\end{cases}")
    shown = to_latex(e)
    assert shown == "\\begin{cases} x + y = 5 \\\\ x - y = 1 \\end{cases}"
    assert p(shown) == e


def test_answers_print_with_and_or_and_the_empty_set() -> None:
    one = system_answer([(Int(3), Int(2))], XY)
    two = system_answer([(Int(2), Int(3)), (Int(3), Int(2))], XY)
    free = system_answer([(p("2-y"), None)], XY)
    assert to_latex(one) == "x = 3 \\text{ and } y = 2"
    assert to_latex(two) == "(x = 2 \\text{ and } y = 3) \\text{ or } (x = 3 \\text{ and } y = 2)"
    assert to_latex(system_answer([], XY)) == "(x, y) \\in \\varnothing"
    assert to_latex(free) == "x = 2 - y \\text{ and } y \\in \\mathbb{R}"


# -- routing ---------------------------------------------------------------------------------
def test_systems_route_to_solve_with_their_unknowns_in_order() -> None:
    for task in ("auto", "solve"):
        problem = route(p("\\begin{cases} y + z = 1 \\\\ x - y = 2 \\\\ z = 3 \\end{cases}"), task)
        assert (problem.kind, problem.task, problem.unknowns) == ("system", "solve", XYZ)
        assert isinstance(problem.goal, And) and "system" in problem.goal.hints()
    listed = route(p("x+y=5, x-y=1"))
    assert listed.kind == "system" and listed.goal == And((p("x+y=5"), p("x-y=1")))


def test_a_curve_and_a_point_keep_their_v1_tasks() -> None:
    point = route(p("y=x^2, x=1"), "differentiate")
    assert point.kind == "point"
    assert route(p("y=x^2, x=1"), "tangent_line").kind == "line"
    assert route(p("y=x^2, x=1")).kind == "system"  # was "unsupported" in v1


@pytest.mark.parametrize(
    ("source", "key"),
    [
        ("x+y>1, x-y=2", "route-system-inequality"),
        ("a+b+c+d+f+g+h=1, a=1", "route-system-size"),
        ("\\frac{d}{dx}x^2=y, y=1", "route-solve-calculus"),
        ("1=1, 2=2", "route-solve-no-unknown"),
    ],
)
def test_systems_that_are_not_supported_are_named(source: str, key: str) -> None:
    with pytest.raises(RouteError) as info:
        route(p(source), "solve")
    assert info.value.key == key


# -- SymPy -----------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "unknowns", "points"),
    [
        ("x+y=5, x-y=1", XY, 1),
        ("x+y=2, x+y=3", XY, 0),
        ("x+y+z=6, x-y+z=2, 2x+y-z=1", XYZ, 1),
        ("x+y=5, xy=6", XY, 2),
        ("y=x^2, y=2x+3", XY, 2),
        ("x^2+y^2=1, x+y=5", XY, 0),
    ],
)
def test_sympy_solves_systems_over_the_reals(
    source: str, unknowns: tuple[Sym, ...], points: int
) -> None:
    goal = statement(source)
    found = solve_system(goal, unknowns)
    solved = system_points(found, unknowns)
    assert solved is not None and len(solved) == points
    for point in solved:
        values = {
            to_sympy(u): to_sympy(v) for u, v in zip(unknowns, point, strict=True) if v is not None
        }
        for eq in goal.items if isinstance(goal, And) else (goal,):
            assert isinstance(eq, Eq)
            assert sympy.simplify((to_sympy(eq.lhs) - to_sympy(eq.rhs)).subs(values)) == 0


def test_sympy_writes_infinitely_many_solutions_in_the_free_unknowns() -> None:
    found = solve_system(statement("x+y+z=1, x-y=0"), XYZ)
    solved = system_points(found, XYZ)
    assert solved is not None and len(solved) == 1
    assert solved[0][2] is None and solved[0][0] is not None  # z is free
    assert to_latex(found).endswith("z \\in \\mathbb{R}")


def test_sympy_refuses_what_it_cannot_write() -> None:
    with pytest.raises(OracleError):
        solve_system(statement("y=e^x, y=x+2"), XY)  # LambertW
    with pytest.raises(OracleError):
        solve_system(statement("x+y>1, x=1"), XY)


# -- solved forms ----------------------------------------------------------------------------
def test_solved_forms_are_read_point_by_point() -> None:
    two = system_answer([(Int(2), Int(3)), (Int(3), Int(2))], XY)
    assert system_points(two, XY) == [(Int(2), Int(3)), (Int(3), Int(2))]
    assert system_points(system_answer([], XY), XY) == []
    free = system_answer([(p("2-y"), None)], XY)
    assert system_points(free, XY) == [(p("2-y"), None)]
    assert system_points(p("x=1"), XY) is None  # y is not stated
    assert system_points(And((p("x=y"), p("y=2"))), XY) is None  # y is not free
    assert system_points(And((p("x=1"), p("x=2"), p("y=3"))), XY) is None  # x twice


def test_cases_distribute_and_drop_what_always_or_never_holds() -> None:
    s = And((p("y=5-x"), Or((p("x=2"), p("x=3"))), In(z, REALS), p("0=0")))
    assert cases_of(s, XYZ) == [(p("y=5-x"), p("x=2")), (p("y=5-x"), p("x=3"))]
    assert cases_of(And((p("x=1"), p("0=5"))), XY) == []
    assert cases_of(In(Tuple(XY), EMPTY_SET), XY) == []


def test_linear_rows_are_read_exactly() -> None:
    assert linear_row(p("2x+3y=7"), XY) == (2, 3, 7)
    half = Fraction(1, 2)
    assert linear_row(p("\\frac{x}{2}-y=0.5"), XY) == (half, -1, half)
    assert linear_row(p("xy=6"), XY) is None
    assert linear_row(p("\\frac{1}{x}=y"), XY) is None
    assert linear_row(p("\\sqrt{2}x=y"), XY) is None  # not rational
    assert linear_row(p("(x+y)^2-x^2-2xy-y^2+x=1"), XY) is None  # degree bound 2


# -- certificates ----------------------------------------------------------------------------
RIGHT_STEPS = [
    # solving one equation for an unknown, then substituting
    ("x+y=5, x-y=1", "x=5-y, x-y=1"),
    ("x=5-y, x-y=1", "x=5-y, 5-y-y=1"),
    ("x=5-y, 5-2y=1", "x=5-y, y=2"),
    ("x=5-y, y=2", "x=5-2, y=2"),
    ("x=5-2, y=2", "x=3, y=2"),
    # elimination
    ("2x+3y=7, 3x-2y=4", "4x+6y=14, 9x-6y=12"),
    ("4x+6y=14, 9x-6y=12", "4x+6y=14, 13x=26"),
    ("x+y+z=6, x-y+z=2, 2x+y-z=1", "x+y+z=6, -2y=-4, -y-3z=-11"),
    # dependent and inconsistent
    ("x+y=2, 2x+2y=4", "x+y=2, 0=0"),
    ("x+y=2, 0=0", "x=2-y, y=y"),
    ("x+y=2, x+y=3", "x+y=2, 0=1"),
    # nonlinear: substitution, an equation in one unknown, cases
    ("x+y=5, xy=6", "y=5-x, xy=6"),
    ("y=5-x, xy=6", "y=5-x, x(5-x)=6"),
    ("y=5-x, x(5-x)=6", "y=5-x, x^2-5x+6=0"),
    ("x^2+y^2=13, x^2-y^2=5", "x^2+y^2=13, 2x^2=18"),
    ("y=x^2, y=2x+3", "y=x^2, x^2=2x+3"),
    ("\\frac{1}{x}+y=2, y=1", "\\frac{1}{x}+1=2, y=1"),
]

WRONG_STEPS = [
    ("x+y=5, x-y=1", "x=2, y=3"),
    ("x+y=5, x-y=1", "x+y=5, 2x=7"),
    ("x+y=5, x-y=1", "x=5+y, x-y=1"),
    ("x+y=2, 2x+2y=4", "x=1, y=1"),
    ("x+y=2, x+y=3", "x+y=2, x-y=3"),
    ("x+y=5, xy=6", "y=5-x, x(5+x)=6"),
    ("x^2+y^2=13, x^2-y^2=5", "x^2+y^2=13, 2x^2=17"),
    ("y=5-x, x^2-5x+6=0", "y=5-x, x^2-5x+4=0"),
]


@pytest.mark.parametrize(("before", "after"), RIGHT_STEPS)
def test_right_steps_have_a_certificate(before: str, after: str) -> None:
    a, b = statement(before), statement(after)
    unknowns = tuple(u for u in XYZ if not (a.free_of(u) and b.free_of(u)))
    assert assert_agrees(a, b, unknowns) in (VStatus.PASSED, VStatus.NUMERIC)


@pytest.mark.parametrize(("before", "after"), WRONG_STEPS)
def test_wrong_steps_are_not_verified(before: str, after: str) -> None:
    assert assert_agrees(statement(before), statement(after)) not in (
        VStatus.PASSED,
        VStatus.NUMERIC,
    )


def test_wrong_linear_steps_fail_with_a_point() -> None:
    v = same_system_solutions(statement("x+y=5, x-y=1"), statement("x=2, y=3"), XY, compare)
    assert v.status is VStatus.FAILED and "(x, y) = (3, 2)" in v.method


def test_solving_inside_a_system_and_distributing_the_cases() -> None:
    inner = And((p("y=5-x"), p("x^2-5x+6=0")))
    solved = And((p("y=5-x"), Or((p("x=2"), p("x=3")))))
    split = Or((And((p("y=5-x"), p("x=2"))), And((p("y=5-x"), p("x=3")))))
    answer = system_answer([(Int(2), Int(3)), (Int(3), Int(2))], XY)
    for a, b in ((inner, solved), (solved, split), (split, answer)):
        assert assert_agrees(a, b) is VStatus.PASSED
    wrong = system_answer([(Int(2), Int(3)), (Int(3), Int(3))], XY)
    assert assert_agrees(split, wrong) is not VStatus.PASSED


def test_a_case_without_a_real_solution_is_dropped() -> None:
    split = Or((And((p("y=x+1"), p("x=1"))), And((p("y=x+1"), p("x^2=-1")))))
    answer = system_answer([(Int(1), Int(2))], XY)
    assert assert_agrees(split, answer) is VStatus.PASSED


def test_no_solution_against_the_empty_answer() -> None:
    empty = system_answer([], XY)
    assert assert_agrees(statement("x+y=2, x+y=3"), empty) is VStatus.PASSED
    assert assert_agrees(statement("x+y=2, x-y=3"), empty) is VStatus.FAILED


def _random_system(rng: random.Random, n: int) -> list[list[int]]:
    return [[rng.randint(-4, 4) for _ in range(n + 1)] for _ in range(n)]


def _written(rows: list[list[int]], unknowns: tuple[Sym, ...]) -> Expr:
    eqs: list[Expr] = []
    for row in rows:
        terms = " + ".join(f"({a}){u.name}" for a, u in zip(row[:-1], unknowns, strict=True))
        eqs.append(p(f"{terms} = {row[-1]}"))
    return And(tuple(eqs))


@pytest.mark.parametrize("n", [2, 3])
def test_random_row_operations_agree_with_sympy(n: int) -> None:
    """Row operations (right) and changed entries (mostly wrong) on random
    integer systems: the verifier decides each exactly, as SymPy does."""
    unknowns = XYZ[:n]
    rng = random.Random(n)
    decided = 0
    for _ in range(25):
        rows = _random_system(rng, n)
        i, j = rng.sample(range(n), 2)
        c = rng.choice([-3, -2, -1, 1, 2, 3])
        combined = [list(r) for r in rows]
        combined[i] = [a + c * b for a, b in zip(rows[i], rows[j], strict=True)]
        changed = [list(r) for r in rows]
        k = rng.randrange(n + 1)
        changed[i][k] += rng.choice([-1, 1])
        for after in (combined, changed):
            status = assert_agrees(_written(rows, unknowns), _written(after, unknowns), unknowns)
            assert status in (VStatus.PASSED, VStatus.FAILED)
            decided += 1
    assert decided == 50


# -- the pipeline --------------------------------------------------------------------------
def test_linear_answers_are_checked_exactly() -> None:
    doc = solve("\\begin{cases} x + y = 5 \\\\ x - y = 1 \\end{cases}")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == "x = 3 \\text{ and } y = 2"
    assert [a["latex"] for a in doc["answer"]["alt_forms"]] == ["(x, y) = (3, 2)"]
    assert doc["verification"]["status"] == "passed"
    assert doc["problem"]["latex"] == "\\begin{cases} x + y = 5 \\\\ x - y = 1 \\end{cases}"


@pytest.mark.parametrize(
    ("source", "answer"),
    [
        ("x+y=2, 2x+2y=4", "x = 2 - y \\text{ and } y \\in \\mathbb{R}"),
        ("x+y=2, x+y=3", "(x, y) \\in \\varnothing"),
    ],
)
def test_dependent_and_inconsistent_systems(source: str, answer: str) -> None:
    doc = solve(source)
    assert doc["answer"] is not None and doc["answer"]["latex"] == answer
    assert doc["answer"]["alt_forms"] == []
    assert doc["verification"]["status"] == "passed"


def test_nonlinear_answers_list_their_points() -> None:
    doc = solve("x+y=5, xy=6")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == (
        "(x = 2 \\text{ and } y = 3) \\text{ or } (x = 3 \\text{ and } y = 2)"
    )
    alt = [a["latex"] for a in doc["answer"]["alt_forms"]]
    assert alt == ["(x, y) \\in \\left\\{(2, 3), (3, 2)\\right\\}"]
    assert doc["verification"]["status"] != "failed"


def test_a_system_with_an_inequality_is_unsolved_with_a_reason() -> None:
    doc = solve("x+y>1, x-y=2")
    assert doc["status"] == "unsolved" and doc["error_key"] == "route-system-inequality"


# -- the methods with steps (P4.7c) ----------------------------------------------------------
def _every_step(steps: list[Any]) -> list[Any]:
    out: list[Any] = []
    for st in steps:
        out.append(st)
        out.extend(_every_step(st.get("children", [])))
    return out


def solved_with_steps(source: str) -> tuple[dict[str, Any], Expr, tuple[Sym, ...]]:
    """The pipeline's document, after checking that every step verifies,
    and the engine's solved form, which must have SymPy's solutions."""
    doc = solve(source)
    assert doc["status"] == "full_steps", doc["verification"]
    assert doc["verification"]["status"] == "passed", doc["verification"]
    for st in _every_step(doc["steps"]):
        assert st["verification"]["status"] == "passed", (st["title_text"], st["verification"])
    problem = route(p(source))
    found = solve_with_steps(problem.goal, problem.unknowns, Context(variable=problem.unknowns[0]))
    assert found is not None
    unknowns = problem.unknowns
    assert sympy_points(found.result, unknowns) == sympy_points(problem.goal, unknowns)
    return doc, found.result, unknowns


def rules(doc: dict[str, Any]) -> list[str]:
    return [st["rule_id"] for st in doc["steps"]]


@pytest.mark.parametrize(
    ("source", "method"),
    [
        # two linear equations: substitution when an unknown has coefficient ±1
        ("x+y=5, x-y=1", "sys.substitute"),
        ("-x+y=3, 2x+3y=4", "sys.substitute"),
        ("y=2x+1, 3x-2y=-4", "sys.substitute"),
        ("3x=6, x+2y=4", "sys.substitute"),
        ("\\frac{x}{2}+\\frac{y}{3}=1, x-y=2", "sys.substitute"),
        # otherwise elimination
        ("2x+3y=12, 3x-2y=5", "sys.eliminate"),
        ("2x+5y=16, 2x+3y=12", "sys.eliminate"),
        ("3x+2y=7, 5x+2y=11", "sys.eliminate"),
        ("4x-3y=-2, 6x+5y=16", "sys.eliminate"),
        ("0.5x+1.5y=4, 2.5x-0.5y=4", "sys.eliminate"),
        # three or more: rows
        ("x+y+z=6, 2x-y+z=3, x+2y-z=2", "sys.eliminate_row"),
        ("2x+y-z=8, -3x-y+2z=-11, -2x+y+2z=-3", "sys.eliminate_row"),
        ("x+2y+3z=14, 2x+3y+z=11, 3x+y+2z=11", "sys.eliminate_row"),
        ("2x+4y+6z=18, 4x+5y+6z=24, 3x+y-2z=4", "sys.eliminate_row"),
        ("x-y=1, y-z=1, z-w=1, w+x=7", "sys.eliminate_row"),
        # not linear
        ("x+y=5, xy=6", "sys.substitute"),
        ("y=x^2, y=2x+3", "sys.substitute"),
        ("x^2+y^2=25, x+y=7", "sys.substitute"),
        ("x^2+y^2=5, y=2x-1", "sys.substitute"),
        ("x^2=4, y=x+1", "sys.back_substitute"),
        ("y=\\frac{1}{x}, x-y=0", "sys.substitute"),
        ("x^2+y=3, x^2-y=1", "sys.substitute"),
        ("x^2+y^2=13, x^2-y^2=5", "sys.eliminate"),
        ("2x^2+3y^2=35, 3x^2-2y^2=7", "sys.eliminate"),
        ("x^2+y^2=25, x^2+2y^2=34", "sys.eliminate"),
        ("xy=2, x+2y=5", "sys.substitute"),
    ],
)
def test_the_method_a_teacher_picks(source: str, method: str) -> None:
    doc, _, _ = solved_with_steps(source)
    assert method in rules(doc)


@pytest.mark.parametrize(
    "source",
    [
        "x+y=2, 2x+2y=4",
        "2x+4y=6, 3x+6y=9",
        "x+y+z=1, x-y+2z=3",
        "x+2y=3, 2x+4y=6, 3x+6y=9",
        "x+y+z=2, 2x+2y+2z=4",
    ],
)
def test_free_unknowns_are_the_later_ones(source: str) -> None:
    doc, result, unknowns = solved_with_steps(source)
    points = system_points(result, unknowns)
    assert points is not None and len(points) == 1
    free = [u for u, v in zip(unknowns, points[0], strict=True) if v is None]
    assert free and free == list(unknowns[len(unknowns) - len(free) :])
    assert doc["steps"][-1]["rule_id"] in ("sys.free", "sys.solve_equation")


@pytest.mark.parametrize(
    "source",
    [
        "x+y=2, x+y=3",
        "2x+4y=6, 3x+6y=10",
        "x+y=1, x-y=3, x+2y=5",
        "x+y+z=1, x+y+z=2, x-y=0",
        "x^2+y^2=1, x+y=5",
        "xy=1, x+y=1",
    ],
)
def test_no_solution_is_shown_by_a_step(source: str) -> None:
    doc, result, unknowns = solved_with_steps(source)
    assert system_points(result, unknowns) == []
    assert doc["answer"]["latex"].endswith("\\in \\varnothing")
    assert doc["steps"][-1]["rule_id"] in ("sys.contradiction", "sys.no_solution")


def test_substitution_shows_the_steps_a_student_writes() -> None:
    doc, _, _ = solved_with_steps("x+y=5, x-y=1")
    assert [st["after_text"] for st in doc["steps"]] == [
        "x = 5 - y and x - y = 1",
        "x = 5 - y and 5 - y - y = 1",
        "x = 5 - y and y = 2",
        "x = 5 - 2 and y = 2",
        "x = 3 and y = 2",
    ]
    # each step highlights the equation it changes
    assert doc["steps"][0]["before"] == (
        "\\begin{cases} \\htmlClass{hl-1}{x + y = 5} \\\\ x - y = 1 \\end{cases}"
    )
    assert doc["steps"][1]["after"] == (
        "\\begin{cases} x = 5 - y \\\\ \\htmlClass{hl-1}{\\left(5 - y\\right) - y = 1} \\end{cases}"
    )
    assert doc["steps"][2]["kind"] == "group" and doc["steps"][2]["children"]
    assert doc["answer"]["latex"] == "x = 3 \\text{ and } y = 2"


def test_elimination_names_its_multipliers() -> None:
    doc, _, _ = solved_with_steps("2x+3y=12, 3x-2y=5")
    first = doc["steps"][0]
    assert first["explanation_key"] == "sys-eliminate-scale-add"
    assert first["after_text"] == "2*x + 3*y = 12 and 13*x = 39"
    assert "4*x + 6*y = 24" in first["explanation_text"]
    assert "9*x - 6*y = 15" in first["explanation_text"]


def test_rows_are_reduced_with_whole_numbers() -> None:
    doc, result, unknowns = solved_with_steps("x+y+z=6, 2x-y+z=3, x+2y-z=2")
    assert system_points(result, unknowns) == [(Int(1), Int(2), Int(3))]
    texts = [st["explanation_text"] for st in doc["steps"] if st["rule_id"] == "sys.eliminate_row"]
    assert texts[0] == "We subtract 2 times equation 1 from equation 2, which removes x from it."
    for st in doc["steps"]:
        assert "/" not in st["after_text"], st["after_text"]


def test_the_cases_of_a_nonlinear_system_are_sorted() -> None:
    doc, _, _ = solved_with_steps("x^2+y^2=13, x^2-y^2=5")
    alt = [a["latex"] for a in doc["answer"]["alt_forms"]]
    assert alt == ["(x, y) \\in \\left\\{(-3, -2), (-3, 2), (3, -2), (3, 2)\\right\\}"]


def test_values_are_written_over_one_denominator() -> None:
    doc, _, _ = solved_with_steps("x^2+y^2=5, y=2x-1")
    assert "\\frac{4\\sqrt{6} - 1}{5}" in doc["answer"]["latex"]


def test_what_the_methods_cannot_do_is_left_to_sympy() -> None:
    doc = solve("x^2+xy=6, y^2+xy=3")
    assert doc["status"] in ("answer_only", "full_steps")
    assert solve("y=e^x, y=x+2")["status"] == "unsolved"


@pytest.mark.parametrize("n", [2, 3, 4])
def test_random_linear_systems_are_solved_with_verified_steps(n: int) -> None:
    """Random integer systems (unique, dependent and inconsistent ones):
    every step verifies and the solved form is SymPy's."""
    unknowns = (x, y, z, Sym("w"))[:n]
    rng = random.Random(100 + n)
    for _ in range(15):
        rows = _random_system(rng, n)
        if rng.random() < 0.3:  # a dependent or inconsistent row
            rows[-1] = [a + b for a, b in zip(rows[0], rows[1], strict=True)]
            rows[-1][-1] += rng.choice([0, 1])
        goal = _written(rows, unknowns)
        if len({u for e in goal.items for u in e.free_symbols()}) < n:
            continue
        found = solve_with_steps(goal, unknowns, Context(variable=unknowns[0]))
        assert found is not None
        assert sympy_points(found.result, unknowns) == sympy_points(goal, unknowns)
        verified = verify_derivation(found, None, unknowns=unknowns)
        assert worst_status(verified.steps) == VStatus.PASSED
