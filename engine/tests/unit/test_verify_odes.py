r"""The check of an answer to a differential equation (ADR-0020 §5): it solves the
equation, it has the given values, and no solution is missing.

The answers are those of SymPy's ``dsolve``; where it leaves out a solution, that is
the case under test."""

from __future__ import annotations

import mpmath
import pytest

from incal.core.steps import VStatus
from incal.ir.nodes import Domain, Expr, Or, Sym
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.router.odes import ode_problem
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_search import discriminant, shorter, zeros
from incal.verify.ode_solutions import complete, is_listed
from incal.verify.odes import Ode, affine_root, branches, fits, not_zero, real_value, solves, worst

GOOD = (VStatus.PASSED, VStatus.NUMERIC)


def expr(latex: str) -> Expr:
    return parse_latex(latex).expr


def equation(source: str) -> Ode:
    problem = ode_problem(expr(source), "solve")
    assert problem.ode is not None
    return problem.ode


def answer(ode: Ode, *parts: str) -> Expr:
    r"""``y = …`` for each part, joined by "or"; ``y`` is the function."""
    y = {Sym(name): f for name, f in zip(ode.names, ode.functions, strict=True)}
    found = tuple(substitute(expr(p), y) for p in parts)
    return found[0] if len(found) == 1 else Or(found)


def verdicts(source: str, *parts: str, given: tuple[str, ...] = ()) -> tuple[VStatus, VStatus]:
    """Whether every part solves the equation, whether they are all solutions."""
    ode = equation(source)
    found = branches(ode, answer(ode, *parts))
    conditions = tuple(expr(c) for c in given)
    right = worst([v for b in found for v in (solves(ode, b, conditions), fits(ode, b))])
    return right.status, complete(ode, found, conditions).status


# -- complete answers ------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "parts"),
    [
        (r"y' = xy", [r"y = C e^{x^2/2}"]),
        (r"y' = 3x^2", [r"y = x^3 + C"]),
        (r"y' = \frac{x}{y}", [r"y = \sqrt{x^2+C}", r"y = -\sqrt{x^2+C}"]),
        (r"y' = \frac{x}{y}", [r"y^2 - x^2 = C"]),
        (r"y' = y^2", [r"y = -\frac{1}{x+C}", r"y = 0"]),
        (r"y' = y(1-y)", [r"y = \frac{1}{1+Ce^{-x}}", r"y = 0"]),
        (r"y' = y(1-y)", [r"y = \frac{C}{C+e^{-x}}", r"y = 1"]),
        (r"y' = 1+y^2", [r"y = \tan(x+C)"]),
        # y = 0 is none: the root has no real value there
        (r"y' = y\sqrt{y-1}", [r"\arctan\sqrt{y-1} = \frac{x}{2} + C", "y = 1"]),
        (r"y' = e^{x-y}", [r"y = \ln(e^x+C)"]),
        (r"y' = \frac{x^2+1}{3y^2+1}", [r"y^3 + y = \frac{x^3}{3} + x + C"]),
        (r"y' + y = x", [r"y = x - 1 + Ce^{-x}"]),
        (r"xy' + y = \sin x", [r"y = \frac{C-\cos x}{x}"]),
        (r"y' - \frac{y}{x} = \ln x", [r"y = \frac{x\ln^2 x}{2} + Cx"]),
        (r"y' = \frac{x+y}{x}", [r"y = x\ln|x| + Cx"]),
        (r"y' + y = y^2", [r"y = \frac{1}{1+Ce^x}", r"y = 0"]),
        (r"(2x+y) + (x+2y)y' = 0", [r"x^2 + xy + y^2 = C"]),
        (r"y = xy' + (y')^2", [r"y = Cx + C^2", r"y = -\frac{x^2}{4}"]),
        (r"(y')^2 = 4y", [r"y = (x+C)^2", r"y = 0"]),
        (r"(y')^2 = y^2", [r"y = Ce^x", r"y = Ce^{-x}"]),
        (r"y'' + 4y = 0", [r"y = C_1\cos(2x) + C_2\sin(2x)"]),
        (r"y'' - 6y' + 9y = 0", [r"y = (C_1 + C_2x)e^{3x}"]),
        (r"y''' - y' = 0", [r"y = C_1 + C_2e^x + C_3e^{-x}"]),
        (r"x^2y'' + xy' - y = 0", [r"y = C_1x + \frac{C_2}{x}"]),
        (r"xy'' + y' = 0", [r"y = C_1 + C_2\ln|x|"]),
        # parts that differ very much in size
        (r"y'' + 85y' + 1500y = 0", [r"y = C_1e^{-25x} + C_2e^{-60x}"]),
        (r"y'' + 200y' - 2321y = 0", [r"y = C_1e^{11x} + C_2e^{-211x}"]),
        (r"y^{(3)} + 84y'' + 1415y' = 1500y", [r"y = C_1e^{-25x} + C_2e^x + C_3e^{-60x}"]),
    ],
)
def test_complete_answers_are_accepted(source: str, parts: list[str]) -> None:
    right, all_of_them = verdicts(source, *parts)
    assert right in GOOD
    assert all_of_them in GOOD


# -- answers that leave out solutions --------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "parts"),
    [
        (r"y' = y^2", [r"y = -\frac{1}{x+C}"]),
        (r"y' = y\sqrt{y-1}", [r"\arctan\sqrt{y-1} = \frac{x}{2} + C"]),
        (
            r"y' = y\sqrt{y+1}",
            [r"\ln\left(\frac{\sqrt{y+1}-1}{\sqrt{y+1}+1}\right) = x + C", "y = -1"],
        ),
        (r"y' = y(1-y)", [r"y = \frac{1}{1+Ce^{-x}}"]),
        (r"y' = \frac{x}{y}", [r"y = \sqrt{x^2+C}"]),
        (r"y' + y = y^2", [r"y = \frac{1}{1+Ce^x}"]),
        (r"y' + \frac{y}{x} = xy^2", [r"y = \frac{1}{x(C-x)}"]),
        (r"y = xy' + (y')^2", [r"y = Cx + C^2"]),
        (r"(y')^2 = 4y", [r"y = (x+C)^2"]),
        (r"(y')^2 = y^2", [r"y = Ce^x"]),
        (r"y' = \sin(x+y)", [r"y = -x - 2\arctan\left(1+\frac{2}{x+C}\right)"]),
        (r"y' = \frac{y}{x}+\tan\frac{y}{x}", [r"y = x\arcsin(Cx)"]),
        (r"y' = \frac{x+y}{x}", [r"y = x\ln x + Cx"]),
        (r"y' + y = x", [r"y = x - 1"]),
        (r"y'' + 4y = 0", [r"y = C\cos(2x)"]),
        (r"y'' + 4y = 0", [r"y = C_1\cos(2x) + C_2\cos(2x)"]),
        (r"y'' - y = 0", [r"y = C_1e^x + C_2\cdot 3e^x"]),
        (r"y'' + 200y' - 2321y = 0", [r"y = C_1e^{-211x} + C_2\cdot 10^9e^{-211x}"]),
        (
            r"y^{(3)} + 84y'' + 1415y' = 1500y",
            [r"y = C_1e^{-60x} + C_2e^x + C_3(e^{-60x} + 10^9e^x)"],
        ),
        # the solutions between two bounds and the constants; those with \tan have no bounds
        (r"y'' + yy' = 0", [r"y = 2C_1\tanh(C_1x+C_2)", "y = C_1"]),
        (r"y'' + yy' = 0", [r"y = -2C_1\tan(C_1x+C_2)", "y = C_1"]),
        # the solutions without bounds, and those that do not come to y = C
        (r"y'' = 2yy'", [r"y = C_1\tan(C_1x+C_2)", r"y = -C_1\tanh(C_1x+C_2)"]),
    ],
)
def test_answers_without_all_solutions_are_refused(source: str, parts: list[str]) -> None:
    right, all_of_them = verdicts(source, *parts)
    assert right in GOOD
    assert all_of_them is VStatus.FAILED


# -- constant solutions of y' = h(x) k(y) ----------------------------------------------------------
CONSTANTS = [
    # the equation, its relation, its constant solutions
    (
        r"y' = \frac{4(y-\frac{11}{10})^2}{x^2+1}",
        r"-\frac{1}{4y-\frac{22}{5}} = \arctan x + C",
        [r"\frac{11}{10}"],
    ),
    (r"y' = y(100-y)", r"\ln|y| - \ln|y-100| = 100x + C", ["0", "100"]),
    (
        r"y' = e^x(y-1)(y-\frac{11}{10})",
        r"10\ln|y-\frac{11}{10}| - 10\ln|y-1| = e^x + C",
        ["1", r"\frac{11}{10}"],
    ),
    (
        r"y' = (y-\frac{11}{10})(y-\frac{6}{5})",  # both between two places of the grid
        r"10\ln|y-\frac{6}{5}| - 10\ln|y-\frac{11}{10}| = x + C",
        [r"\frac{11}{10}", r"\frac{6}{5}"],
    ),
    (r"y' = x(y-1000)^2", r"-\frac{1}{y-1000} = \frac{x^2}{2} + C", ["1000"]),
    (
        r"y' = (y^2-2)\cos x",
        r"\frac{\sqrt{2}}{4}\ln|y-\sqrt{2}| - \frac{\sqrt{2}}{4}\ln|y+\sqrt{2}| = \sin x + C",
        [r"\sqrt{2}", r"-\sqrt{2}"],
    ),
    (r"y' = 2x(y-20)", r"\ln|y-20| = x^2 + C", ["20"]),
]


@pytest.mark.parametrize(("source", "relation", "constants"), CONSTANTS)
def test_every_constant_solution_is_needed(
    source: str, relation: str, constants: list[str]
) -> None:
    lines = [f"y = {c}" for c in constants]
    right, all_of_them = verdicts(source, relation, *lines)
    assert right in GOOD
    assert all_of_them in GOOD
    for i in range(len(lines)):
        assert verdicts(source, relation, *lines[:i], *lines[i + 1 :])[1] is VStatus.FAILED


@pytest.mark.parametrize(
    ("curve", "expected"),
    [
        # C_1 = 0 in v^2 = \\frac{1}{y^2} + C_1 for y'' = -\\frac{1}{y^3}: SymPy's formula
        # divides by C_1
        (r"y = \sqrt{2x + C}", False),
        (r"y = \sqrt{C - 2x}", False),
        (r"y = \sqrt{(x + C)^2 - 1}", True),
        (r"y = -\sqrt{\frac{1 - (4x + C)^2}{4}}", True),
    ],
)
def test_solutions_that_need_another_constant_are_not_listed(curve: str, expected: bool) -> None:
    ode = equation(r"y'' = -\frac{1}{y^3}")
    root = r"\sqrt{\frac{(C_1x + C_2)^2 - 1}{C_1}}"
    parts = branches(ode, answer(ode, f"y = {root}", f"y = -{root}"))
    (one,) = branches(ode, answer(ode, curve))
    assert solves(ode, one).status in GOOD
    assert is_listed(ode, parts, one) is expected
    assert is_listed(ode, (*parts, one), one)


LIMITS = [
    # the equation, the families, the solutions they only come near to
    (
        r"y'' = -\frac{2}{y^3}",  # C_1 = 0, and \sqrt 2 is no exact number of the search
        [
            r"y = \sqrt{\frac{(C_1x + C_2)^2 - 2}{C_1}}",
            r"y = -\sqrt{\frac{(C_1x + C_2)^2 - 2}{C_1}}",
        ],
        [
            r"y = \sqrt{2\sqrt{2}x + C_1}",
            r"y = -\sqrt{2\sqrt{2}x + C_1}",
            r"y = \sqrt{C_1 - 2\sqrt{2}x}",
            r"y = -\sqrt{C_1 - 2\sqrt{2}x}",
        ],
    ),
    (
        r"y'' = 2yy'",
        [
            r"y = C_1\tan(C_1x + C_2)",
            r"y = -C_1\tanh(C_1x + C_2)",
            r"y = -\frac{C_1}{\tanh(C_1x + C_2)}",
        ],
        [r"y = -\frac{1}{x + C_1}", r"y = C_1"],
    ),
    (
        r"yy'' = (y')^2 - 1",
        [
            r"y = \frac{\sinh(C_1x + C_2)}{C_1}",
            r"y = \frac{\sinh(C_2 - C_1x)}{C_1}",
            r"y = \frac{\sin(C_1x + C_2)}{C_1}",
        ],
        [r"y = x + C_1", r"y = C_1 - x"],
    ),
    (r"(xy' - y) = (x^2 + y^2)y'", [r"-\arctan\left(\frac{x}{y}\right) - y = C"], [r"y = 0"]),
]


@pytest.mark.parametrize(("source", "families", "limits"), LIMITS)
def test_a_family_does_not_have_its_limits(
    source: str, families: list[str], limits: list[str]
) -> None:
    right, all_of_them = verdicts(source, *families, *limits)
    assert right in GOOD
    assert all_of_them in GOOD
    for i in range(len(limits)):
        fewer = [*families, *limits[:i], *limits[i + 1 :]]
        assert verdicts(source, *fewer)[1] is VStatus.FAILED, limits[i]


@pytest.mark.parametrize(
    ("source", "part"),
    [
        (r"yy'' = (y')^2", r"y = C_2e^{C_1x}"),  # every C_2 is needed, also a very small one
        (r"2yy'' = 1 + (y')^2", r"y = \frac{(C_1x + C_2)^2 + 4}{4C_1}"),
        (r"y'' = -(y')^2", r"y = \ln|C_1x + C_2|"),
        (r"(xy' - y) = (x^2 + y^2)y'", r"\arctan\left(\frac{y}{x}\right) - y = C"),
    ],
)
def test_a_family_without_a_limit_is_complete(source: str, part: str) -> None:
    right, all_of_them = verdicts(source, part)
    assert right in GOOD
    assert all_of_them in GOOD


@pytest.mark.parametrize(
    ("source", "parts"),
    [
        (  # the slopes meet at x = 2, where the formulas have no derivative
            r"(y')^2 = 4 - x^2",
            [
                r"y = 2\arcsin\frac{x}{2} + \frac{x\sqrt{4-x^2}}{2} + C",
                r"y = -2\arcsin\frac{x}{2} - \frac{x\sqrt{4-x^2}}{2} + C",
            ],
        ),
        (r"(y'-3)(y'+e^x) = 0", ["y = 3x + C", "y = -e^x + C"]),
        (r"(y'-1)(y'-x)(y'+y) = 0", ["y = x + C", r"y = \frac{x^2}{2} + C", "y = Ce^{-x}"]),
        (r"(y'-3)(y'+e^x)^2 = 0", ["y = 3x + C", "y = -e^x + C"]),
    ],
)
def test_every_slope_needs_its_family(source: str, parts: list[str]) -> None:
    right, all_of_them = verdicts(source, *parts)
    assert right in GOOD
    assert all_of_them in GOOD
    for i in range(len(parts)):
        assert verdicts(source, *parts[:i], *parts[i + 1 :])[1] is VStatus.FAILED, parts[i]


def test_a_slope_that_counts_twice() -> None:
    assert all(v in GOOD for v in verdicts("(y'-x)^2 = 0", r"y = \frac{x^2}{2} + C"))
    assert verdicts("(y'-x)^2 = 0", r"y = \frac{x^2}{2}")[1] is VStatus.FAILED


TURNING = r"yy'' - (y')^2 = y^3"
POSITIVE = [
    r"y = \frac{C_1^2}{2\sinh^2(\frac{C_1x}{2} + C_2)}",
    r"y = -\frac{C_1^2}{2\cosh^2(\frac{C_1x}{2} + C_2)}",
    r"y = \frac{2}{(x + C_1)^2}",
]
WHOLE = r"y = \frac{C_1^2}{2\cos^2(\frac{C_1x}{2} + C_2)}"
HALVES = [
    r"\arctan\frac{\sqrt{2y - C_1^2}}{C_1} = \frac{C_1x}{2} + C_2",
    r"\arctan\frac{\sqrt{2y - C_1^2}}{C_1} = -\frac{C_1x}{2} + C_2",
]


def test_a_solution_that_turns_round_is_one_solution() -> None:
    """Of ``\\frac{C^2}{2\\cos^2 u}``, one relation has the part that falls, and the other one
    the part that rises. Together they have every ``y`` and ``y'``."""
    assert all(v in GOOD for v in verdicts(TURNING, *POSITIVE, WHOLE))
    right, all_of_them = verdicts(TURNING, *POSITIVE, *HALVES)
    assert right in GOOD
    assert all_of_them is VStatus.FAILED


@pytest.mark.parametrize("i", range(4))
def test_every_form_of_a_power_is_needed(i: int) -> None:
    parts = [*POSITIVE, WHOLE]
    assert verdicts(TURNING, *parts[:i], *parts[i + 1 :])[1] is VStatus.FAILED


def test_a_constant_on_which_every_second_derivative_is_allowed() -> None:
    source = r"yy'' = 2(y')^2 + y^3"  # it says nothing about y'' for y = 0
    formulas = [r"y = \frac{2}{C_1 - (x + C_2)^2}"]
    assert verdicts(source, *formulas)[1] is VStatus.FAILED
    assert all(v in GOOD for v in verdicts(source, *formulas, "y = 0"))
    inside = r"y = \frac{C_1}{\cosh(C_1x + C_2)}"  # it is y = 0 for C_1 = 0
    assert all(v in GOOD for v in verdicts(r"yy'' - (y')^2 = -y^4", inside))


def test_a_constant_that_huge_numbers_only_come_near_to() -> None:
    source, formula = r"yy'' = 2(y')^2 + y^2", r"y = \frac{1}{C_1\cos x + C_2\sin x}"
    assert verdicts(source, formula)[1] is VStatus.FAILED
    assert all(v in GOOD for v in verdicts(source, formula, "y = 0"))


def test_a_limit_of_a_relation_is_missing() -> None:
    """``y = -\\ln(C - x)`` is the limit of the relation for ``C_1`` next to 0."""
    source, limit = r"y'' = y'e^y", r"y = -\ln(C_1 - x)"
    relation = r"\frac{y}{C_1} - \frac{\ln|e^y + C_1|}{C_1} = x + C_2"
    assert verdicts(source, relation, "y = C_1")[1] is VStatus.FAILED
    assert all(v in GOOD for v in verdicts(source, relation, limit, "y = C_1"))


def test_a_constant_that_a_root_has_without_a_slope() -> None:
    """``y = 0`` is ``\\sqrt{C_1x + C_2}`` for ``C_1 = C_2 = 0``."""
    parts = [r"y = \sqrt{C_1x + C_2}", r"y = -\sqrt{C_1x + C_2}"]
    assert all(v in GOOD for v in verdicts(r"yy'' + (y')^2 = 0", *parts))


def test_equations_without_a_value_for_0() -> None:
    assert not_zero(equation(r"y'' = \frac{(y')^2}{y} - y^3")) == Sym("y#0")
    assert not_zero(equation(r"yy'' = (y')^2 - y^4")) is None


def test_the_discriminant() -> None:
    a, x, y, z = (mpmath.mpf(v) for v in ("2", "1.5", "-0.25", "3"))
    cubic = [a, -a * (x + y + z), a * (x * y + y * z + z * x), -a * x * y * z]
    wanted = a**4 * ((x - y) * (y - z) * (z - x)) ** 2
    assert mpmath.almosteq(discriminant(cubic), wanted)
    assert mpmath.almosteq(discriminant(cubic[::-1]), wanted)
    assert discriminant([mpmath.mpf(1), mpmath.mpf(-6), mpmath.mpf(9)]) == 0


def test_whole_numbers_as_constants() -> None:
    ode = equation(r"y' = \sin y")
    k = {Sym("k"): Sym("k", Domain.INTEGER)}
    relation = answer(ode, r"\ln|\tan\frac{y}{2}| = x + C")

    def found(line: str) -> tuple[VStatus, VStatus]:
        parts = branches(ode, Or((relation, substitute(answer(ode, line), k))))
        return worst([solves(ode, p) for p in parts]).status, complete(ode, parts).status

    assert all(status in GOOD for status in found(r"y = k\pi"))
    assert found(r"y = 2k\pi")[1] is VStatus.FAILED
    assert found(r"y = k")[0] is VStatus.FAILED


# -- wrong answers ---------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "part"),
    [
        (r"y' = xy", r"y = Ce^{x^2}"),
        (r"y' = xy", r"y = e^{x^2/2} + C"),
        (r"y' = \frac{x}{y}", r"y = \sqrt{x^2} + C"),
        (r"y' = \frac{x}{y}", r"y^2 + x^2 = C"),
        (r"y' = y^2", r"y = \frac{1}{x+C}"),
        (r"y' = y^2", r"y = 1"),
        (r"y' + y = x", r"y = x + 1 + Ce^{-x}"),
        (r"y'' + 4y = 0", r"y = C_1\cos(4x) + C_2\sin(4x)"),
        (r"y'' + y = \sin x", r"y = C_1\cos x + C_2\sin x + \frac{x\cos x}{2}"),
        (r"x^2y'' + xy' - y = 0", r"y = C_1x + \frac{C_2}{x^2}"),
    ],
)
def test_wrong_answers_are_refused(source: str, part: str) -> None:
    ode = equation(source)
    (branch,) = branches(ode, answer(ode, part))
    assert solves(ode, branch).status is VStatus.FAILED


@pytest.mark.parametrize(
    ("source", "part"),
    [
        (r"y' = \sqrt{y}", r"2\sqrt{y} - 2\sqrt{-1} = x"),
        (r"y' = \sqrt{y}", r"2\sqrt{y} + \ln(-1) = x + \ln(-1)"),
        (r"y' = y", r"y = \sqrt{-1}\sqrt{-1}e^x"),
        # 0 \cdot i = 0, but the equation has no real value at y = 0
        (r"y' = y\sqrt{y-1}", "y = 0"),
        (r"y' = y\sqrt{y-c^2}", "y = 0"),
        (r"y' = y\ln(y-3)", "y = 0"),
        (r"y' = xy\arcsin(y+2)", "y = 0"),
        (r"y' = (y+1)\sqrt{y}\sqrt{y-5}", "y = -1"),
    ],
)
def test_numbers_without_a_real_value_are_refused(source: str, part: str) -> None:
    ode = equation(source)
    (branch,) = branches(ode, answer(ode, part))
    found = solves(ode, branch)
    assert (found.status, found.method) == (VStatus.FAILED, "a part without a real value")


def test_an_answer_with_both_signs_has_its_parts() -> None:
    ode = equation(r"y' = \frac{x}{y}")
    both = answer(ode, r"y = \sqrt{x^2+C}", r"y = -\sqrt{x^2+C}")
    parts = branches(ode, Or((both, answer(ode, r"y = 0"))))
    assert [solves(ode, p).status in GOOD for p in parts] == [True, True, False]


def test_rational_answers_are_checked_exactly() -> None:
    ode = equation(r"y' = y^2")
    (branch,) = branches(ode, answer(ode, r"y = -\frac{1}{x+C}"))
    found = solves(ode, branch)
    assert found.status is VStatus.PASSED
    assert "exact" in found.method


def test_large_numbers_that_cancel_do_not_refuse_an_answer() -> None:
    # e^{-2x} has some 300 digits at one of the random places.
    ode = equation(r"y' + 2y = 4")
    (good, bad) = branches(ode, answer(ode, r"y = 2 + Ce^{-2x}", r"y = 3 + Ce^{-2x}"))
    assert solves(ode, good).status in GOOD
    assert solves(ode, bad).status is VStatus.FAILED


def test_an_answer_that_holds_on_one_side_needs_its_condition() -> None:
    ode = equation(r"y' = \sqrt{y}")
    parts = branches(ode, answer(ode, r"y = \frac{(x+C)^2}{4}"))
    assert solves(ode, parts[0]).status is VStatus.FAILED
    assert solves(ode, parts[0], (expr(r"x > -C"),)).status in GOOD


def test_a_condition_of_the_input_limits_the_check() -> None:
    logarithm = r"y = C_1 + C_2\ln x"
    assert verdicts(r"xy'' + y' = 0", logarithm)[1] is VStatus.FAILED
    assert verdicts(r"xy'' + y' = 0", logarithm, given=(r"x > 0",))[1] in GOOD


# -- starting values -------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "part"),
    [
        (r"y' = y^2, y(0) = 1", r"y = \frac{1}{1-x}"),
        (r"y' = \frac{x}{y}, y(0) = 2", r"y = \sqrt{x^2+4}"),
        (r"y' = \frac{x}{y}, y(0) = -2", r"y = -\sqrt{x^2+4}"),
        (r"y'' + y = 0, y(0) = 1, y'(0) = 2", r"y = \cos x + 2\sin x"),
        (r"y' = \frac{x^2+1}{3y^2+1}, y(0) = 1", r"y^3 + y = \frac{x^3}{3} + x + 2"),
        (r"y' + 2y = 4, y(0) = 5", r"y = 2 + 3e^{-2x}"),
    ],
)
def test_one_solution_has_the_starting_values(source: str, part: str) -> None:
    right, alone = verdicts(source, part)
    assert right in GOOD
    assert alone is VStatus.PASSED


@pytest.mark.parametrize(
    ("source", "part"),
    [
        (r"y' = y^2, y(0) = 1", r"y = -\frac{1}{x+1}"),
        (r"y' = \frac{x}{y}, y(0) = 2", r"y = -\sqrt{x^2+4}"),
        (r"y'' + y = 0, y(0) = 1, y'(0) = 2", r"y = \cos x + \sin x"),
        (r"y' = \frac{x^2+1}{3y^2+1}, y(0) = 1", r"y^3 + y = \frac{x^3}{3} + x"),
    ],
)
def test_an_answer_without_the_starting_values_is_refused(source: str, part: str) -> None:
    ode = equation(source)
    (branch,) = branches(ode, answer(ode, part))
    assert solves(ode, branch).status in GOOD
    assert fits(ode, branch).status is VStatus.FAILED


def test_values_that_fit_several_solutions_are_not_called_one_solution() -> None:
    # y = 0 and y = x²/4 (x ≥ 0) both start at 0.
    ode = equation(r"y' = \sqrt{y}, y(0) = 0")
    found = complete(ode, branches(ode, answer(ode, r"y = 0")))
    assert found.status is VStatus.UNKNOWN
    assert "more than one solution" in found.method


def test_values_at_two_places_do_not_prove_one_solution() -> None:
    found = verdicts(r"y'' + y = 0, y(0) = 0, y(\pi) = 0", r"y = 0")
    assert found == (VStatus.PASSED, VStatus.UNKNOWN)


def test_the_check_says_what_it_cannot_do() -> None:
    ode = equation(r"x' = y, y' = -x")
    with pytest.raises(UnsupportedError):
        complete(ode, ())
    with pytest.raises(UnsupportedError):
        branches(ode, expr(r"y = \cos t"))


def test_the_check_is_the_same_each_time() -> None:
    ode = equation(r"y' = \frac{x}{y}")
    parts = branches(ode, answer(ode, r"y = \sqrt{x^2+C}"))
    assert complete(ode, parts) == complete(ode, parts)


# -- conditions of the problem and of the answer ---------------------------------------------------
@pytest.mark.parametrize(
    ("source", "parts", "given"),
    [
        (r"y' = \sqrt{y}", [r"y = \frac{(x+C)^2}{4}", r"y = 0"], ("x > -C",)),
        (r"y' = \sqrt{y}", [r"\sqrt{y} = \frac{x+C}{2}", r"y = 0"], ("x > -C",)),
        (r"y' = y^2,\ x > 0", [r"y = -\frac{1}{x+C}", r"y = 0"], ()),
        (r"y' = ky^2,\ k > 0", [r"y = -\frac{1}{kx+C}", r"y = 0"], ()),
        (r"y' = |y|,\ y > 0", [r"y = Ce^x"], ("C > 0",)),
        (r"y' = |y|,\ y > 0", [r"y = Ce^x"], ()),
    ],
)
def test_a_condition_on_letters_that_a_part_does_not_have(
    source: str, parts: list[str], given: tuple[str, ...]
) -> None:
    r"""``x > -C`` says nothing about ``y = 0``, and ``x > 0`` holds for it."""
    right, whole = verdicts(source, *parts, given=given)
    assert right in GOOD
    assert whole in GOOD


@pytest.mark.parametrize(
    ("source", "parts", "given"),
    [
        (r"y' = \sqrt{y}", [r"y = \frac{(x+C)^2}{4}", r"y = 1"], ("x > -C",)),
        (r"y' = \sqrt{y}", [r"y = \frac{(x+C)^2}{4}", r"y = 0"], ("x < -C",)),
        (r"y' = \sqrt{y}", [r"y = \frac{(x+C)^2}{4}", r"y = 0"], ()),
        (r"y' = y^2,\ x > 0", [r"y = -\frac{1}{x+C}", r"y = 1"], ()),
        (r"y' = |y|", [r"y = Ce^x"], ()),
    ],
)
def test_a_condition_does_not_hide_a_wrong_part(
    source: str, parts: list[str], given: tuple[str, ...]
) -> None:
    assert verdicts(source, *parts, given=given)[0] is VStatus.FAILED


@pytest.mark.parametrize(
    ("equation_with_a_letter", "part"),
    [
        (r"y' = \frac{x}{\sqrt{c-x^2}}", r"y = -\sqrt{c-x^2}"),  # no values for c < 0
        (r"y' = \frac{cx}{\sqrt{1-c^2x^2}}", r"y = -\frac{\sqrt{1-c^2x^2}}{c}"),
        (r"y'' = \sqrt{a-x}", r"y = \frac{4(a-x)^{\frac{5}{2}}}{15} + C_1x"),
    ],
)
def test_letters_for_which_the_equation_has_values(equation_with_a_letter: str, part: str) -> None:
    right, all_of_them = verdicts(equation_with_a_letter, part + " + C", given=("c > 0",))
    assert right in GOOD
    assert all_of_them in GOOD
    assert verdicts(equation_with_a_letter, part, given=("c > 0",))[1] is VStatus.FAILED


def test_double_zeros_and_poles() -> None:
    """``\\sin^2 y`` touches 0 at the multiples of pi; ``\\tan y`` changes its sign there and at
    its poles, which are no zeros. Both take few evaluations."""
    seen: list[mpmath.mpf] = []

    def square(y: mpmath.mpf) -> mpmath.mpf:
        seen.append(y)
        return mpmath.sin(y) ** 2 if abs(y) <= 10 else mpmath.mpf(1)

    def tangent(y: mpmath.mpf) -> mpmath.mpf:
        seen.append(y)
        return mpmath.tan(y) if abs(y) <= 10 else mpmath.mpf(1)

    with mpmath.workdps(50):
        for g, most in ((square, 700), (tangent, 1000)):
            seen.clear()
            found = sorted(zeros(g))
            assert len(found) == 7
            for k, y in zip(range(-3, 4), found, strict=True):
                assert abs(y - k * mpmath.pi) < mpmath.mpf(10) ** -24
            assert len(seen) < most


@pytest.mark.parametrize("gap", [0, 1e-40, 1e-20, 1e-9])
def test_two_zeros_that_are_close_to_each_other(gap: float) -> None:
    """The lowest value of ``(y-1/3)^2 - d`` is 0 or less, the one of ``(y-1/3)^2 + 10^{-9}``
    is not."""
    with mpmath.workdps(50):
        third = mpmath.mpf(1) / 3
        found = zeros(lambda y: (y - third) ** 2 - mpmath.mpf(gap))
        assert len(found) == (2 if gap else 1)
        assert all(abs(abs(y - third) - mpmath.sqrt(gap)) < mpmath.mpf(10) ** -22 for y in found)
        assert not zeros(lambda y: (y - third) ** 2 + mpmath.mpf(10) ** -9)


def test_zeros_next_to_the_place_where_a_function_ends() -> None:
    r"""``\sqrt{332-y^2} - 2`` has its zeros at ``\pm\sqrt{328}``, and no values from
    ``\sqrt{332}`` on: the sign changes on a very short way."""

    def g(y: mpmath.mpf) -> mpmath.mpf | None:
        return mpmath.sqrt(332 - y * y) - 2 if y * y <= 332 else None

    with mpmath.workdps(30):
        found = zeros(g)
        for sign in (1, -1):
            assert any(abs(y - sign * mpmath.sqrt(328)) < mpmath.mpf(10) ** -12 for y in found)


@pytest.mark.parametrize(
    ("long", "short"),
    [
        (r"1 \cdot x + 0", "x"),
        (r"(x + 0)^1 \cdot 2 \cdot 3", r"x \cdot 6"),
        (r"\frac{1 \cdot \sin x}{1} + 0 \cdot x^2", r"\sin x"),
        (r"0 \cdot (x + 1) \cdot 5", "0"),
        (r"-(-x)", "x"),
        (r"0 \cdot \frac{1}{x}", None),
        (r"0 \cdot \ln x + 1 \cdot 1", None),
        (r"0 \cdot x^{-1}", None),
    ],
)
def test_shorter_expressions_have_the_same_values(long: str, short: str | None) -> None:
    """``0 \\cdot \\frac{1}{x}`` stays: it has no value for ``x = 0``."""
    e = expr(long)
    found = shorter(e)
    if short is not None:
        assert found == expr(short)
    for x in (-2, 0, 1, 3):
        env = {Sym("x"): mpmath.mpf(x)}
        assert real_value(found, env) == real_value(e, env)


def test_a_line_in_a_constant() -> None:
    c = Sym("c", Domain.REAL)
    assert affine_root(parse_latex("3c-6").expr, c) is not None
    assert affine_root(parse_latex("|c|-1").expr, c) is None  # c = -1 is a zero too
    assert affine_root(parse_latex("c^2-1").expr, c) is None
