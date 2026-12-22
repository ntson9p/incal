"""Systems that P4.7 left without steps (P4.7e): three equations or
unknowns that are not all linear, ``xy = k`` solved for an unknown, a
homogeneous quadratic, and unknowns in denominators; the certificates
these steps need, and the wrong steps they must not pass.

Expected solutions come from SymPy's ``solve`` (the oracle), keeping the
real points, never from the engine itself."""

from __future__ import annotations

from collections.abc import Sequence

import pytest
import sympy

from incal.core.steps import Verification, VStatus
from incal.corpus import answer_solutions
from incal.ir.build import sym, system_answer
from incal.ir.nodes import And, Eq, Expr, Or, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify import equivalent
from incal.verify.systems import same_system_solutions, system_points

x, y, z = sym("x"), sym("y"), sym("z")
OK = (VStatus.PASSED, VStatus.NUMERIC)


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, None, where)


def _system(latex: str) -> And:
    s = parse_latex(latex).expr
    assert isinstance(s, And)
    return s


def _sympy_points(latex: str, unknowns: Sequence[Sym]) -> list[tuple[sympy.Expr, ...]]:
    """SymPy's real solutions, as points in the order of ``unknowns``."""
    symbols = [to_sympy(u) for u in unknowns]
    equations = [
        sympy.Eq(to_sympy(i.lhs), to_sympy(i.rhs))
        for i in _system(latex).items
        if isinstance(i, Eq)
    ]
    found = sympy.solve(equations, symbols, dict=True)
    points = [tuple(d[s] for s in symbols) for d in found]
    return [p for p in points if all(v.is_real for v in p)]


def _engine_points(answer: str, unknowns: tuple[Sym, ...]) -> list[tuple[sympy.Expr, ...]]:
    statement = answer_solutions(answer, unknowns)
    assert not isinstance(statement, str), statement
    points = system_points(statement, unknowns)
    assert points is not None, answer
    out: list[tuple[sympy.Expr, ...]] = []
    for p in points:
        assert all(v is not None for v in p), "no free unknowns expected here"
        out.append(tuple(to_sympy(v) for v in p if v is not None))
    return out


def _same_points(a: list[tuple[sympy.Expr, ...]], b: list[tuple[sympy.Expr, ...]]) -> bool:
    if len(a) != len(b):
        return False
    left = list(b)
    for p in a:
        match = next(
            (
                q
                for q in left
                if all(
                    sympy.expand(u - v) == 0 or (u - v).equals(0) for u, v in zip(p, q, strict=True)
                )
            ),
            None,
        )
        if match is None:
            return False
        left.remove(match)
    return True


def _rules(steps: list[dict[str, object]]) -> list[str]:
    return [str(s["rule_id"]) for s in steps]


# -- three equations or unknowns ------------------------------------------------------------
IN_TURN = [
    # (latex, unknowns, a rule the steps must use)
    (r"\begin{cases} x+y+z=6 \\ xy=2 \\ z=3 \end{cases}", (x, y, z), "sys.back_substitute"),
    (r"\begin{cases} x+y+z=10 \\ x-y=2 \\ x^2=16 \end{cases}", (x, y, z), "sys.cases"),
    (r"\begin{cases} x+y=2 \\ x-y=0 \\ x^2+y^2=2 \end{cases}", (x, y), "sys.check"),
    (r"\begin{cases} x+y=2 \\ x-y=0 \\ x^2+y^2=3 \end{cases}", (x, y), "sys.no_solution"),
    (r"\begin{cases} x^2=4 \\ y^2=9 \\ z=x+y \end{cases}", (x, y, z), "sys.simplify"),
    (r"\begin{cases} x+y=3 \\ xy=2 \\ x^2=1 \end{cases}", (x, y), "sys.drop_cases"),
]


@pytest.mark.parametrize(("latex", "unknowns", "rule"), IN_TURN)
def test_three_equations_by_substitution_in_turn(
    latex: str, unknowns: tuple[Sym, ...], rule: str
) -> None:
    doc = solve(latex, "solve")
    assert doc["status"] == "full_steps", doc["verification"]
    assert doc["verification"]["status"] == "passed", doc["verification"]
    assert rule in _rules(doc["steps"])  # type: ignore[arg-type]
    assert doc["answer"] is not None
    found = _engine_points(doc["answer"]["latex"], unknowns)
    assert _same_points(found, _sympy_points(latex, unknowns)), doc["answer"]["latex"]


def test_an_equation_left_without_unknowns_is_checked_in_words() -> None:
    doc = solve(r"\begin{cases} x+y=2 \\ x-y=0 \\ x^2+y^2=2 \end{cases}", "solve")
    check = next(s for s in doc["steps"] if s["rule_id"] == "sys.check")
    assert "which is true" in check["explanation_text"]  # type: ignore[operator]


# -- the certificates these steps use, and wrong steps -------------------------------------
def _eqs(*latex: str) -> tuple[Expr, ...]:
    return tuple(parse_latex(t).expr for t in latex)


def _same(a: Expr, b: Expr, unknowns: tuple[Sym, ...] = (x, y)) -> Verification:
    return same_system_solutions(a, b, unknowns, _compare)


NONE = system_answer([], (x, y))


def test_an_equation_that_holds_once_a_value_is_put_in_may_be_dropped() -> None:
    before = And(_eqs("x = 2 - y", "y = 1", "(2-y)^2 + y^2 = 2"))
    after = And(_eqs("x = 2 - y", "y = 1"))
    found = _same(before, after)
    assert found.status == VStatus.PASSED, found


def test_an_equation_that_fails_once_a_value_is_put_in_is_not_dropped() -> None:
    before = And(_eqs("x = 2 - y", "y = 1", "(2-y)^2 + y^2 = 3"))
    after = And(_eqs("x = 2 - y", "y = 1"))
    found = _same(before, after)
    assert found.status not in OK, found


def test_a_case_with_an_equation_that_fails_has_no_solution() -> None:
    failing = And(_eqs("x = 2 - y", "y = 1", "(2-y)^2 + y^2 = 3"))
    assert _same(failing, NONE).status == VStatus.PASSED
    holding = And(_eqs("x = 2 - y", "y = 1", "(2-y)^2 + y^2 = 2"))
    assert _same(holding, NONE).status not in OK


def test_cases_pair_up_before_an_empty_one_is_dropped() -> None:
    before = Or((And(_eqs("x+y=3", "xy=2", "x=1")), And(_eqs("x+y=3", "xy=2", "x=-1"))))
    after = Or((And(_eqs("1+y=3", "1y=2", "x=1")), And(_eqs("-1+y=3", "(-1)y=2", "x=-1"))))
    assert _same(before, after).status == VStatus.PASSED
    wrong = Or((And(_eqs("1+y=3", "1y=3", "x=1")), And(_eqs("-1+y=3", "(-1)y=2", "x=-1"))))
    assert _same(before, wrong).status not in OK


# -- xy = k solved for an unknown -------------------------------------------------------------
DIVIDED = [
    r"\begin{cases} x^2+y^2=8 \\ xy=4 \end{cases}",
    r"\begin{cases} x^2+y^2=5 \\ xy=2 \end{cases}",
    r"\begin{cases} x+y=3 \\ xy+y^2=6 \end{cases}",
]


@pytest.mark.parametrize("latex", DIVIDED)
def test_xy_equal_a_number_is_solved_by_dividing(latex: str) -> None:
    doc = solve(latex, "solve")
    assert doc["status"] == "full_steps", doc["verification"]
    assert doc["verification"]["status"] == "passed", doc["verification"]
    assert doc["answer"] is not None
    found = _engine_points(doc["answer"]["latex"], (x, y))
    assert _same_points(found, _sympy_points(latex, (x, y))), doc["answer"]["latex"]


def test_dividing_says_why_the_divisor_is_not_zero() -> None:
    doc = solve(r"\begin{cases} x^2+y^2=8 \\ xy=4 \end{cases}", "solve")
    first = doc["steps"][0]
    assert first["rule_id"] == "sys.solve_for"
    assert "cannot be 0" in first["explanation_text"]  # type: ignore[operator]
    assert "0 = 4" in first["explanation_text"]  # type: ignore[operator]


def test_dividing_by_an_unknown_that_may_be_zero_is_not_a_certificate() -> None:
    other = parse_latex("x^2 + y^2 = 8").expr
    for before, after in (
        ("xy = 0", r"y = \frac{0}{x}"),  # x = 0 solves xy = 0
        ("xy + y = 0", r"y = \frac{0}{x}"),  # not even the same equation
        ("xy = 4", r"y = \frac{5}{x}"),  # a wrong value
    ):
        a = And((other, parse_latex(before).expr))
        b = And((other, parse_latex(after).expr))
        assert _same(a, b).status not in OK, (before, after)
    a = And((other, parse_latex("xy = 4").expr))
    b = And((other, parse_latex(r"y = \frac{4}{x}").expr))
    assert _same(a, b).status in OK


def test_a_power_of_a_fraction_is_cleared_with_the_power_of_its_denominator() -> None:
    doc = solve(r"x^2 + \left(\frac{4}{x}\right)^2 = 8", "solve")
    assert doc["status"] == "full_steps"
    clear = next(s for s in doc["steps"] if s["rule_id"] == "eq.clear_denominators")
    assert clear["after"].startswith("x^{4} + 16 = 8x^{2}")  # type: ignore[union-attr]


# -- a homogeneous quadratic, factored ----------------------------------------------------------
HOMOGENEOUS = [
    (
        r"\begin{cases} x^2+y^2=10 \\ x^2-3xy+2y^2=0 \end{cases}",
        r"\left(x - y\right)\left(x - 2y\right) = 0",
    ),
    (r"\begin{cases} xy-y^2=0 \\ x^2+y^2=8 \end{cases}", r"y\left(x - y\right) = 0"),
    (r"\begin{cases} x^2-2xy+y^2=0 \\ x^2+y^2=8 \end{cases}", r"\left(x - y\right)^{2} = 0"),
    (
        r"\begin{cases} 2x^2-3xy+y^2=0 \\ x^2+y^2=5 \end{cases}",
        r"\left(2x - y\right)\left(x - y\right) = 0",
    ),
    (  # the terms moved so that x^2 is positive, no factor -1
        r"\begin{cases} 3xy=x^2+2y^2 \\ x^2+y^2=10 \end{cases}",
        r"\left(x - y\right)\left(x - 2y\right) = 0",
    ),
]


@pytest.mark.parametrize(("latex", "factored"), HOMOGENEOUS)
def test_a_homogeneous_quadratic_is_factored_into_cases(latex: str, factored: str) -> None:
    doc = solve(latex, "solve")
    assert doc["status"] == "full_steps", doc["verification"]
    assert doc["verification"]["status"] == "passed", doc["verification"]
    factor = next(s for s in doc["steps"] if s["rule_id"] == "sys.factor")
    assert factored in factor["after"]  # type: ignore[operator]
    assert "(-1)" not in factor["after"]  # type: ignore[operator]
    assert "sys.zero_product" in _rules(doc["steps"])  # type: ignore[arg-type]
    assert doc["answer"] is not None
    found = _engine_points(doc["answer"]["latex"], (x, y))
    assert _same_points(found, _sympy_points(latex, (x, y))), doc["answer"]["latex"]


@pytest.mark.parametrize(
    ("before", "after", "ok"),
    [
        ("x^2 - 3xy + 2y^2 = 0", ["x = y", "x = 2y"], True),
        ("(x - y)(x - 2y) = 0", ["x - y = 0", "x - 2y = 0"], True),
        ("(x - y)^2 = 0", ["x = y"], True),
        ("x^2 - 3xy + 2y^2 = 0", ["x = y", "x = 3y"], False),
        ("x^2 - 3xy + 2y^2 = 0", ["x = y"], False),
        ("(x - y)^2 = 0", ["x = y", "x = -y"], False),
        ("x^2 + y^2 = 0", ["x = y", "x = -y"], False),
    ],
)
def test_the_zero_product_in_two_unknowns(before: str, after: list[str], ok: bool) -> None:
    other = parse_latex("x^2 + y^2 = 8").expr  # keeps a wrong case wrong
    parts = _eqs(*after)
    q = parts[0] if len(parts) == 1 else Or(parts)
    found = _same(And((parse_latex(before).expr, other)), And((q, other)))
    assert (found.status in OK) == ok, found


# -- unknowns in denominators -------------------------------------------------------------------
RECIPROCALS = [
    (
        r"\begin{cases} \frac{1}{x}+\frac{1}{y}=5 \\ \frac{1}{x}-\frac{1}{y}=1 \end{cases}",
        r"3 + \frac{1}{y} = 5",
    ),
    (
        r"\begin{cases} \frac{2}{x}+\frac{3}{y}=2 \\ \frac{4}{x}-\frac{3}{y}=1 \end{cases}",
        r"1 + \frac{3}{y} = 2",
    ),
    (
        r"\begin{cases} \frac{3}{2x}-\frac{1}{y}=1 \\ \frac{1}{x}+\frac{1}{y}=4 \end{cases}",
        r"3 - \frac{1}{y} = 1",
    ),
    (r"\begin{cases} \frac{1}{x}+\frac{1}{y}=1 \\ \frac{2}{x}+\frac{2}{y}=3 \end{cases}", None),
]


@pytest.mark.parametrize(("latex", "worked"), RECIPROCALS)
def test_reciprocals_of_the_unknowns_are_eliminated(latex: str, worked: str | None) -> None:
    doc = solve(latex, "solve")
    assert doc["status"] == "full_steps", doc["verification"]
    assert doc["verification"]["status"] == "passed", doc["verification"]
    rules = _rules(doc["steps"])  # type: ignore[arg-type]
    assert "sys.eliminate" in rules
    if worked is not None:
        simplify = next(s for s in doc["steps"] if s["rule_id"] == "sys.simplify")
        assert worked in simplify["after"]  # type: ignore[operator]
    assert doc["answer"] is not None
    found = _engine_points(doc["answer"]["latex"], (x, y))
    assert _same_points(found, _sympy_points(latex, (x, y))), doc["answer"]["latex"]


@pytest.mark.parametrize(
    ("before", "after", "ok"),
    [
        (
            (r"\frac{1}{x}+\frac{1}{y}=5", r"\frac{1}{x}-\frac{1}{y}=1"),
            (r"\frac{1}{x}+\frac{1}{y}=5", r"\frac{2}{x}=6"),
            True,
        ),
        (
            (r"\frac{3}{2x}-\frac{1}{y}=1", r"\frac{1}{x}+\frac{1}{y}=4"),
            (r"\frac{3}{2x}-\frac{1}{y}=1", r"\frac{5}{2x}=5"),
            True,
        ),
        (
            (r"\frac{1}{x}+\frac{1}{y}=5", r"\frac{1}{x}-\frac{1}{y}=1"),
            (r"\frac{1}{x}+\frac{1}{y}=5", r"\frac{2}{x}=5"),
            False,
        ),
        # the same combination, but y = 0 is now excluded: (1, 0) is lost
        (("x+y=1", "x-y=1"), ("x+y=1", r"2x+\frac{1}{y}-\frac{1}{y}=2"), False),
    ],
)
def test_a_combination_keeps_the_domain(
    before: tuple[str, str], after: tuple[str, str], ok: bool
) -> None:
    found = _same(And(_eqs(*before)), And(_eqs(*after)))
    assert (found.status in OK) == ok, found
