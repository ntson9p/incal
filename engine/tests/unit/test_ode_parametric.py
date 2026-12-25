r"""Answers with a parameter: ``x = X(p)`` and ``y = Y(p)`` with the slope ``p = y'``
(ADR-0020 §6, work package P5.14).

The solutions were followed by numbers without the engine (``tools/ode_references.py``,
stored in ``tests/data/parametric_odes.toml``)."""

from __future__ import annotations

import copy
import tomllib
from pathlib import Path
from typing import Any

import pytest

from incal.core.steps import VStatus
from incal.corpus_odes import reference_issue
from incal.ir.nodes import And, Expr, Sym
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.router.odes import ode_problem
from incal.verify.ode_parametric import complete_with_slope, solves_with_slope
from incal.verify.odes import Ode, branches

DATA = Path(__file__).parent.parent / "data" / "parametric_odes.toml"
ROWS = tomllib.loads(DATA.read_text())["ode"]
GOOD = (VStatus.PASSED, VStatus.NUMERIC)


def statuses(steps: list[Any]) -> set[str]:
    return {s["verification"]["status"] for s in steps} | {
        status for s in steps for status in statuses(s["children"])
    }


@pytest.mark.parametrize("row", ROWS, ids=[r["equation"] for r in ROWS])
def test_the_curves_are_the_solutions_found_by_numbers(row: dict[str, Any]) -> None:
    document = solve(row["equation"])
    assert document["status"] == "full_steps"
    assert document["verification"]["status"] in {"passed", "numeric"}
    assert statuses(document["steps"]) <= {"passed", "numeric"}
    answer = document["answer"]
    assert answer is not None
    assert r"x = " in answer["latex"]
    assert r" \text{ and } y = " in answer["latex"]
    assert r"\(p\) is the slope \(y'\)" in answer["note"]
    assert reference_issue(row["equation"], row, document) is None
    changes = [  # one curve is not the solution any more
        (r" \text{ and } y = ", r" \text{ and } y = p + "),
        ("x = ", "x = p + "),
    ]
    if answer["latex"].count("C") > 1:
        changes.append(("C", "2C"))
    for old, new in changes:
        wrong = copy.deepcopy(document)
        assert wrong["answer"] is not None
        wrong["answer"]["latex"] = answer["latex"].replace(old, new, 1)
        assert reference_issue(row["equation"], row, wrong) is not None, new


# -- the certificate -------------------------------------------------------------------------------
def equation(latex: str) -> Ode:
    ode = ode_problem(parse_latex(latex).expr, "solve").ode
    assert ode is not None
    return ode


def verdicts(latex: str, x: str, y: str, *lines: str) -> tuple[VStatus, VStatus | None]:
    """Whether the curves solve the equation, and whether they and the lines are all solutions."""
    ode = equation(latex)
    put: dict[Expr, Expr] = {Sym("y"): ode.functions[0]}

    def read(text: str) -> Expr:
        return substitute(parse_latex(text).expr, put)

    curve = And((read(f"x = {x}"), read(f"y = {y}")))
    points, right = solves_with_slope(ode, curve)
    if points is None:
        return right.status, None
    others = [b for line in lines for b in branches(ode, read(f"y = {line}"))]
    return right.status, complete_with_slope(ode, points, others).status


ANSWERS = [
    # the equation, the curves, and the lines that are solutions as well: SymPy confirms them
    # in test_the_lists_are_right_for_sympy
    (r"y = 2xy' - 3(y')^2", r"2p + \frac{C}{p^2}", r"p^2 + \frac{2C}{p}", ["0"]),
    (r"x = (y')^3 + 2y'", r"p^3 + 2p", r"\frac{3p^4}{4} + p^2 + C", []),
    (r"y = (y')^2 + 2(y')^3", r"3p^2 + 2p + C", r"2p^3 + p^2", ["0"]),
    (
        r"y = x(y')^2 + (y')^2 + y'",
        r"\frac{p - p^2 + \ln|p| + C}{(p-1)^2}",
        r"\frac{p(p\ln|p| + Cp - p + 1)}{(p-1)^2}",
        ["0", "x + 2"],
    ),
]


@pytest.mark.parametrize(("latex", "x", "y", "lines"), ANSWERS)
def test_the_lists_are_right_for_sympy(latex: str, x: str, y: str, lines: list[str]) -> None:
    """``F(X, Y, p) = 0`` and ``Y' = pX'``, and the lines put into the equation."""
    import sympy  # noqa: PLC0415 - a check without the engine

    from incal.oracle import to_sympy  # noqa: PLC0415

    ode = equation(latex)
    (eq,) = ode.equations
    f, p = to_sympy(ode.functions[0]), sympy.Symbol("p", positive=True)
    gap = (to_sympy(eq.lhs) - to_sympy(eq.rhs)).doit()
    slope = next(d for d in gap.atoms(sympy.Derivative))
    own = {s: p for s in to_sympy(parse_latex("p").expr).free_symbols}
    xs, ys = (to_sympy(parse_latex(e).expr).subs(own) for e in (x, y))
    var = to_sympy(ode.x)
    assert sympy.simplify(gap.subs(slope, p).subs(f, ys).subs(var, xs)) == 0
    assert sympy.simplify(sympy.diff(ys, p) - p * sympy.diff(xs, p)) == 0
    for line in lines:
        there = to_sympy(parse_latex(line).expr)
        assert sympy.simplify(gap.subs(slope, sympy.diff(there, var)).subs(f, there)) == 0


@pytest.mark.parametrize(("latex", "x", "y", "lines"), ANSWERS)
def test_curves_with_all_lines_are_accepted(latex: str, x: str, y: str, lines: list[str]) -> None:
    right, whole = verdicts(latex, x, y, *lines)
    assert right in GOOD
    assert whole in GOOD
    for i in range(len(lines)):
        missing = verdicts(latex, x, y, *lines[:i], *lines[i + 1 :])
        assert missing == (right, VStatus.FAILED), lines[i]


@pytest.mark.parametrize(
    ("latex", "x", "y"),
    [
        (r"y = 2xy' - 3(y')^2", r"2p + \frac{C}{p}", r"p^2 + \frac{2C}{p}"),
        (r"y = 2xy' - 3(y')^2", r"2p + \frac{C}{p^2}", r"p^2 - \frac{2C}{p}"),
        # the equation holds with p, but p is not the slope of the curve
        (r"y = 2xy' - 3(y')^2", r"C", r"2Cp - 3p^2"),
        (r"x = (y')^3 + 2y'", r"p^3 + 2p", r"\frac{3p^4}{4} + 2p^2 + C"),
        (r"x = (y')^3 + 2y'", r"p^3 + p", r"\frac{3p^4}{4} + p^2 + C"),
        (r"y = (y')^2 + 2(y')^3", r"3p^2 + 2p + C", r"2p^3 + p^2 + 1"),
    ],
)
def test_wrong_curves_are_refused(latex: str, x: str, y: str) -> None:
    assert verdicts(latex, x, y) == (VStatus.FAILED, None)


def test_a_constant_with_one_sign_only_is_not_enough() -> None:
    right, whole = verdicts(r"x = (y')^3 + 2y'", r"p^3 + 2p", r"\frac{3p^4}{4} + p^2 + C^2")
    assert right in GOOD
    assert whole is VStatus.FAILED


def test_the_parts_of_an_answer() -> None:
    answer = solve(r"y=2xy'-3(y')^2")["answer"]
    assert answer is not None
    curve, line = answer["latex"].split(r" \text{ or } ")
    assert curve.startswith(r"\left(x = ")
    assert line == "y = 0"
    assert answer["text"].endswith(") or y = 0")
