"""Derivative variants: the value at a point, tangent and normal lines,
implicit differentiation (incal.solvers.derivative.variants).

Expected answers come from the SymPy oracle (CLAUDE.md); every step is
checked by the verifier, and no step may fail.
"""

from __future__ import annotations

import pytest

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.build import add, mul, power, sym
from incal.ir.nodes import Apply, At, Derivative, Eq, Expr, Int, Sym
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.router import route
from incal.solvers.derivative.variants import (
    Line,
    dependent,
    linear_in,
    solve_implicit,
    solve_line,
    solve_point,
)
from incal.verify import verify_derivation, worst_status

x, y = sym("x"), sym("y")


def _parse(latex: str) -> Expr:
    return parse_latex(latex).expr


def _all(steps: tuple[Step, ...]) -> list[Step]:
    out: list[Step] = []
    for s in steps:
        out.append(s)
        out.extend(_all(s.children))
    return out


def _verified(d: Derivation) -> Derivation:
    d = verify_derivation(d, oracle.symbolic_equal)
    assert worst_status(d.steps) in (VStatus.PASSED, VStatus.NUMERIC)
    return d


# -- the value at a point --------------------------------------------------------


@pytest.mark.parametrize(
    "latex",
    [
        r"\left.\frac{d}{dx}x^3\right|_{x=2}",
        r"\left.\frac{d}{dx}\sin x\right|_{x=\pi}",
        r"\left.\frac{d}{dx}\left(x\ln x\right)\right|_{x=e}",
        r"\left.\frac{d}{dx}\arctan x\right|_{x=1}",
        r"\left.\frac{d}{dx}\sqrt{x^2+9}\right|_{x=4}",
    ],
)
def test_value_at_a_point(latex: str) -> None:
    problem = route(_parse(latex))
    assert problem.kind == "point"
    d = _verified(solve_point(problem.goal, Context(variable=problem.variable)))
    assert d.result.free_symbols() == ()
    assert oracle.symbolic_equal(d.result, oracle.evaluate_task(problem.goal))
    ids = {s.rule_id for s in _all(d.steps)}
    assert "calc.substitute" in ids


# -- tangent and normal lines ------------------------------------------------------

LINES = [
    (power(x, 2), Int(-2), False),
    (add(power(x, 3), mul(Int(-2), x)), Int(2), False),
    (Apply("sin", (x,)), Int(0), False),
    (Apply("sqrt", (x,)), Int(4), True),
    (add(power(x, 2), mul(Int(-6), x)), Int(3), True),  # horizontal tangent: vertical normal
    (Apply("exp", (x,)), Int(0), True),
]


@pytest.mark.parametrize(("f", "a", "normal"), LINES, ids=str)
def test_lines_agree_with_the_oracle(f: Expr, a: Expr, normal: bool) -> None:
    if isinstance(f, Apply) and f.fn == "sqrt":
        f = _parse(r"\sqrt{x}")
    if isinstance(f, Apply) and f.fn == "exp":
        f = _parse(r"e^{x}")
    line = Line(f=f, x=x, a=a, y=y, normal=normal)
    d = solve_line(line, Context(variable=x))
    assert d is not None
    d = _verified(d)
    expected = oracle.line(f, x, a, y, normal=normal)
    assert isinstance(d.result, Eq)
    assert d.result.lhs == expected.lhs
    assert oracle.symbolic_equal(d.result.rhs, expected.rhs)
    ids = [s.rule_id for s in d.steps]
    assert ids[:2] == ["line.point", "line.slope"]


def test_vertical_normal_is_said_and_shown() -> None:
    line = Line(f=add(power(x, 2), mul(Int(-6), x)), x=x, a=Int(3), y=y, normal=True)
    d = solve_line(line, Context(variable=x))
    assert d is not None
    assert d.result == Eq(x, Int(3)) == oracle.line(line.f, x, line.a, y, normal=True)
    assert "line.vertical_normal" in [s.rule_id for s in d.steps]


# -- implicit differentiation ------------------------------------------------------

IMPLICIT = [
    r"x^2+y^2=25",
    r"x^3+y^3=6xy",
    r"xy+y^2=1",
    r"e^y=x+y",
    r"\sin(x+y)=y",
    r"x^2y+y^3=2x",
    r"\ln y=x^2",
]


@pytest.mark.parametrize("latex", IMPLICIT)
def test_implicit_derivatives_agree_with_the_oracle(latex: str) -> None:
    problem = route(_parse(latex), "implicit_differentiate")
    assert problem.kind == "implicit" and problem.implicit is not None
    d = solve_implicit(problem.implicit, Context(variable=problem.variable))
    assert d is not None
    d = _verified(d)
    assert isinstance(d.result, Eq) and d.result.lhs == problem.implicit.dydx()
    eq = problem.implicit.equation
    yfun = problem.implicit.y
    plain = substitute(d.result.rhs, {yfun: y})
    expected = oracle.implicit_derivative(
        Eq(substitute(eq.lhs, {yfun: y}), substitute(eq.rhs, {yfun: y})), y, x
    )
    assert oracle.symbolic_equal(plain, expected), f"{plain} vs {expected}"
    ids = [s.rule_id for s in d.steps]
    assert ids[0] == "implicit.both_sides"
    assert "implicit.divide" in ids


def test_linear_in() -> None:
    u = Derivative(dependent("y", x), x)
    e = add(mul(Int(2), x), mul(Int(3), u), mul(x, u))
    c, r = linear_in(e, u) or (None, None)
    assert c is not None and r is not None
    assert oracle.symbolic_equal(c, add(Int(3), x))
    assert oracle.symbolic_equal(r, mul(Int(2), x))
    assert linear_in(mul(u, u), u) is None
    assert linear_in(Apply("sin", (u,)), u) is None
    assert linear_in(x, u) == (Int(0), x)


def test_dependent_prints_as_its_name() -> None:
    from incal.present.latex import to_latex  # noqa: PLC0415

    assert to_latex(dependent("y", x)) == "y"
    assert to_latex(Apply("cos", (dependent("y", x),))) == r"\cos y"
    assert isinstance(dependent("y", x).args[0], Sym)


# -- end to end ----------------------------------------------------------------------


def _answer_rhs(doc_latex: str) -> Expr:
    e = _parse(doc_latex)
    assert isinstance(e, Eq)
    return e.rhs


@pytest.mark.parametrize(
    ("latex", "task", "shown"),
    [
        (r"y=x^3-2x", "auto", r"\frac{dy}{dx} = 3x^{2} - 2"),
        (r"x^2+y^2=25", "implicit_differentiate", r"\frac{dy}{dx} = -\frac{x}{y}"),
        (r"x^2+y^2=25", "differentiate", r"\frac{dy}{dx} = -\frac{x}{y}"),
        (r"\left.\frac{d}{dx}x^3\right|_{x=2}", "auto", "12"),
        (r"x^2,\ x=-2", "tangent_line", "y = -4x - 4"),
        (r"x^2-6x,\ x=3", "normal_line", "x = 3"),
        (r"\cos x,\ x=\frac{\pi}{2}", "tangent_line", r"y = -x + \frac{\pi}{2}"),
        (r"\frac{d}{dx}\ln\left|\cos x\right|", "auto", r"-\tan x"),
    ],
)
def test_pipeline_variants(latex: str, task: str, shown: str) -> None:
    doc = solve(latex, task)
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == shown


def test_pipeline_answers_agree_with_the_oracle() -> None:
    doc = solve(r"y=x^3-2x")
    assert doc["answer"] is not None
    rhs = _answer_rhs(doc["answer"]["latex"])
    assert oracle.symbolic_equal(rhs, oracle.differentiate(add(power(x, 3), mul(Int(-2), x)), x))
    assert [a["id"] for a in doc["assumptions"]] == ["assume-explicit-function"]

    doc = solve(r"x^2,\ x=-2", "tangent_line")
    assert doc["answer"] is not None
    expected = oracle.line(power(x, 2), x, Int(-2), y, normal=False)
    assert oracle.symbolic_equal(_answer_rhs(doc["answer"]["latex"]), expected.rhs)


def test_point_not_on_the_curve_is_refused() -> None:
    doc = solve(r"\sqrt{x},\ (4, 3)", "tangent_line")
    assert doc["status"] == "unsolved"
    assert "not on the curve" in doc.get("error", "")


def test_at_point_steps_keep_the_point() -> None:
    goal = At(Derivative(power(x, 2), x), x, Int(3))
    d = _verified(solve_point(goal, Context(variable=x)))
    assert oracle.symbolic_equal(d.result, Int(6))
    assert d.steps[0].rule_id == "diff.at_point"
