r"""Answers with rounded numbers: linear equations whose characteristic equation has no simple
roots (``incal.solvers.odes.decimal_roots``).

The references come from the Runge-Kutta method with small steps, on the equation solved for its
highest derivative by hand. An answer without starting values must follow every one of these
solutions with suitable constants; SymPy reads the printed formula. The verifier must refuse
every step in which a digit or a number is changed."""

from __future__ import annotations

import math
import re
from collections.abc import Callable, Iterator, Sequence
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import mpmath
import pytest
import sympy

from incal import pipeline_ode_decimals
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.build import num
from incal.ir.nodes import Approx, Dec, Eq, Expr, Int
from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.text import to_text
from incal.router.odes import ode_problem
from incal.solvers.odes import decimal_roots
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_decimals import solves_about
from incal.verify.ode_steps import verify_ode_steps
from incal.verify.odes import Ode

GOOD = (VStatus.PASSED, VStatus.NUMERIC)
Slope = Callable[[float, Sequence[float]], float]

GENERAL: list[tuple[str, int, float, Slope]] = [
    (r"y'''+y'+y=0", 3, 0, lambda _, y: -y[1] - y[0]),
    (r"y'''-6y''+2y'+y=0", 3, 0, lambda _, y: 6 * y[2] - 2 * y[1] - y[0]),
    (r"y'''-3y'+y=0", 3, 0, lambda _, y: 3 * y[1] - y[0]),
    (
        r"6.11y'''+8.59y''+7.93y'+0.778y=0",
        3,
        0,
        lambda _, y: -(8.59 * y[2] + 7.93 * y[1] + 0.778 * y[0]) / 6.11,
    ),
    (r"y''''+y'''+y''+y=0", 4, 0, lambda _, y: -y[3] - y[2] - y[0]),
    (r"y^{(5)}+y'''+y''=0", 5, 0, lambda _, y: -y[3] - y[2]),
    (r"y'''+y'+y=\sin x", 3, 0, lambda x, y: math.sin(x) - y[1] - y[0]),
    (r"y'''-7y'+5y=2.5x", 3, 0, lambda x, y: 2.5 * x + 7 * y[1] - 5 * y[0]),
    (r"y^{(4)}+y'+y=e^x", 4, 0, lambda x, y: math.exp(x) - y[1] - y[0]),
    (r"x^3y'''+y=0", 3, 1, lambda x, y: -y[0] / x**3),
    (r"x^3y'''+x^2y''+xy'+2y=0", 3, -2, lambda x, y: -(x * x * y[2] + x * y[1] + 2 * y[0]) / x**3),
    (r"x^3y'''+y=\ln x", 3, 1, lambda x, y: (math.log(x) - y[0]) / x**3),
    (r"(2x+1)^3y'''+y=0", 3, 0, lambda x, y: -y[0] / (2 * x + 1) ** 3),
    (
        r"y^{(6)}+2y^{(4)}+2y'''+y''+2y'+y=0",
        6,
        0,
        lambda _, y: -(2 * y[4] + 2 * y[3] + y[2] + 2 * y[1] + y[0]),
    ),
]
WITH_VALUES: list[tuple[str, float, list[float], Slope, list[str]]] = [
    (r"y'''+y'+y=x,\ y(0)=1,\ y'(0)=0,\ y''(0)=0", 0, [1, 0, 0], lambda x, y: x - y[1] - y[0], []),
    (
        r"y^{(4)}+y'+y=e^x,\ y(0)=0,\ y'(0)=0,\ y''(0)=0,\ y'''(0)=1",
        0,
        [0, 0, 0, 1],
        lambda x, y: math.exp(x) - y[1] - y[0],
        [],
    ),
    (
        r"y'''+y''+3y'+y=0,\ y(1)=1,\ y'(1)=0,\ y''(1)=2",
        1,
        [1, 0, 2],
        lambda _, y: -y[2] - 3 * y[1] - y[0],
        [],
    ),
    (
        r"x^3y'''+x^2y''+xy'+2y=0,\ y(1)=1,\ y'(1)=0,\ y''(1)=0",
        1,
        [1, 0, 0],
        lambda x, y: -(x * x * y[2] + x * y[1] + 2 * y[0]) / x**3,
        ["x > 0"],
    ),
    (
        r"x^3y'''+x^2y''+xy'+2y=0,\ y(-2)=1,\ y'(-2)=1,\ y''(-2)=0",
        -2,
        [1, 1, 0],
        lambda x, y: -(x * x * y[2] + x * y[1] + 2 * y[0]) / x**3,
        ["x < 0"],
    ),
    (
        r"(x-1)^3y'''+y=0,\ y(2)=1,\ y'(2)=0,\ y''(2)=0",
        2,
        [1, 0, 0],
        lambda x, y: -y[0] / (x - 1) ** 3,
        ["x > 1"],
    ),
]
STEP = 1 / 2000
PLACES = 9
X = sympy.Symbol("x", real=True)


def follow(f: Slope, at: float, start: Sequence[float]) -> list[tuple[float, float]]:
    """``y`` at some places up to ``at + 0.9``, by the classical Runge-Kutta method"""

    def rates(x: float, y: Sequence[float]) -> list[float]:
        return [*y[1:], f(x, y)]

    def moved(y: Sequence[float], k: Sequence[float], h: float) -> list[float]:
        return [a + h * b for a, b in zip(y, k, strict=True)]

    out, y, count = [], list(map(float, start)), round(0.9 / STEP)
    for i in range(1, count + 1):
        x = at + (i - 1) * STEP
        k1 = rates(x, y)
        k2 = rates(x + STEP / 2, moved(y, k1, STEP / 2))
        k3 = rates(x + STEP / 2, moved(y, k2, STEP / 2))
        k4 = rates(x + STEP, moved(y, k3, STEP))
        mean = [(a + 2 * b + 2 * c + d) / 6 for a, b, c, d in zip(k1, k2, k3, k4, strict=True)]
        y = moved(y, mean, STEP)
        if i % (count // PLACES) == 0:
            out.append((at + i * STEP, y[0]))
    return out


def formula(latex: str) -> sympy.Expr:
    found = parse_latex(latex.replace(r"\approx", "=")).expr
    assert isinstance(found, Eq)
    e = to_sympy(found.rhs)
    return e.subs({s: X for s in e.free_symbols if s.name == "x"})


def digits(latex: str) -> list[str]:
    return re.findall(r"\d+\.\d+", latex)


def is_rounded(short: str, long: str) -> bool:
    places = len(short.partition(".")[2])
    return abs(Fraction(short) - Fraction(long)) <= Fraction(51, 100) / 10**places


@pytest.mark.parametrize(("equation", "order", "at", "slope"), GENERAL)
def test_the_answer_is_every_solution(equation: str, order: int, at: float, slope: Slope) -> None:
    document = solve(equation)
    answer = document["answer"]
    assert answer is not None
    assert document["status"] == "full_steps"
    assert answer["note"].endswith("the roots of the characteristic equation have no simple form.")
    (long,) = answer["alt_forms"]
    pairs = zip(digits(answer["latex"]), digits(long["latex"]), strict=True)
    assert all(is_rounded(a, b) for a, b in pairs)
    e = formula(long["latex"])
    constants = sorted((s for s in e.free_symbols if s != X), key=lambda s: s.name)
    assert len(constants) == order
    rest = e.subs(dict.fromkeys(constants, 0))
    slopes = [sympy.diff(e, c) for c in constants]
    for k in range(order):
        found = follow(slope, at, [float(i == k) for i in range(order)])
        rows = [[float(s.subs(X, x)) for s in slopes] for x, _ in found]
        gaps = [y - float(rest.subs(X, x)) for x, y in found]
        c = mpmath.lu_solve(mpmath.matrix(rows), mpmath.matrix(gaps))
        for row, gap in zip(rows, gaps, strict=True):
            assert abs(sum(a * b for a, b in zip(row, c, strict=True)) - gap) < 1e-7


@pytest.mark.parametrize(("equation", "at", "start", "slope", "where"), WITH_VALUES)
def test_the_answer_has_the_starting_values(
    equation: str, at: float, start: list[float], slope: Slope, where: list[str]
) -> None:
    document = solve(equation)
    answer = document["answer"]
    assert answer is not None
    assert document["status"] == "full_steps"
    assert [c["latex"] for c in document["conditions"]] == where
    (long,) = answer["alt_forms"]
    pairs = zip(digits(answer["latex"]), digits(long["latex"]), strict=True)
    assert all(is_rounded(a, b) for a, b in pairs)
    e = formula(long["latex"])
    assert e.free_symbols == {X}
    for x, y in follow(slope, at, start):
        assert abs(float(e.subs(X, x)) - y) < 1e-7


# -- wrong ones ------------------------------------------------------------------------------------
Checked = tuple[Derivation, Ode, tuple[Expr, ...]]


@pytest.fixture
def checked(monkeypatch: pytest.MonkeyPatch) -> list[Checked]:
    found: list[Checked] = []

    def record(d: Derivation, ode: Ode, conditions: tuple[Expr, ...] = ()) -> Derivation:
        found.append((d, ode, conditions))
        return verify_ode_steps(d, ode, conditions)

    monkeypatch.setattr(pipeline_ode_decimals, "verify_ode_steps", record)
    return found


def _next(shown: Dec, by: int) -> Dec:
    """``0.6824`` for ``0.6823``"""
    places = len(shown.text.partition(".")[2])
    whole = str(int(shown.text.replace(".", "")) + by).rjust(places + 1, "0")
    return Dec(f"{whole[:-places]}.{whole[-places:]}")


def _wrong(e: Expr) -> Iterator[Expr]:
    for path, node in e.walk():
        if isinstance(node, Int):
            yield e.replace_at(path, num(node.value + 1))
        if isinstance(node, Dec):
            yield e.replace_at(path, _next(node, 1))
            yield e.replace_at(path, _next(node, -1))


def _is_accepted(step: Step) -> bool:
    return step.verification is not None and step.verification.status in GOOD


@pytest.mark.parametrize(
    "equation",
    [
        r"y'''+y'+y=0",
        r"y^{(5)}+y'''+y''=0",
        r"y'''+y'+y=x,\ y(0)=1,\ y'(0)=0,\ y''(0)=0",
        r"x^3y'''+x^2y''+xy'+2y=0,\ y(1)=1,\ y'(1)=0,\ y''(1)=0",
        r"(2x+1)^3y'''+y=0",
    ],
)
def test_every_changed_digit_is_refused(equation: str, checked: list[Checked]) -> None:
    solve(equation)
    ((d, ode, conditions),) = checked
    accepted, tried = [], 0
    for i, step in enumerate(d.steps):
        if not step.rule_id.endswith("-about"):
            continue
        for after in _wrong(step.after):
            tried += 1
            steps = (*d.steps[:i], replace(step, after=after, children=()))
            result = verify_ode_steps(replace(d, steps=steps), ode, conditions).steps[i]
            if _is_accepted(result):
                accepted.append(to_text(after))
    assert accepted == []
    assert tried > 15


def test_every_rule_with_decimals_is_in_the_list(checked: list[Checked]) -> None:
    solve(r"y'''+y'+y=x,\ y(0)=1,\ y'(0)=0,\ y''(0)=0")
    ((d, _, _),) = checked
    used = {s.rule_id for s in d.steps}
    source = Path(decimal_roots.__file__).read_text()
    written = {f"ode.{name}" for name in re.findall(r'"([a-z-]+-about)"', source)}
    assert len(written) > 3
    assert written <= used


@pytest.mark.parametrize(
    ("equation", "answer", "fine"),
    [
        (r"y'''-3y'+y=0", r"C_1e^{-1.8794x}+C_2e^{0.3473x}+C_3e^{1.5321x}", True),
        (r"y'''-3y'+y=0", r"C_1e^{-1.88x}+C_2e^{0.35x}+C_3e^{1.5x}", True),
        (r"y'''-3y'+y=0", r"C_1e^{-1.8794x}+C_2e^{0.3473x}", False),
        (r"y'''-3y'+y=0", r"C_1e^{-1.8794x}+C_2e^{0.3473x}+C_3e^{0.3473x}", False),
        (r"y'''-3y'+y=0", r"C_1e^{1.8794x}+C_2e^{0.3473x}+C_3e^{1.5321x}", False),
        (r"y'''-3y'+y=0", r"C_1e^{-1.8794x}+C_2e^{0.3473x}+C_3e^{1.5321x}+1", False),
        (r"y'''-3y'+y=0", r"C_1e^{-1.8794x}+C_2e^{0.3473x}+C_3^2e^{1.5321x}", False),
        (r"y'''-3y'+y=0", r"C_1e^{-1.8794x}+C_2e^{0.3473x}+1.5C_3e^{1.5321x}", False),
        (r"y'''-3y'+y=1", r"C_1e^{-1.8794x}+C_2e^{0.3473x}+C_3e^{1.5321x}+1", True),
        (r"y'''-3y'+y=1", r"C_1e^{-1.8794x}+C_2e^{0.3473x}+C_3e^{1.5321x}+1.0", False),
    ],
)
def test_a_wrong_formula_is_refused(equation: str, answer: str, fine: bool) -> None:
    ode = ode_problem(parse_latex(equation).expr, "solve").ode
    assert ode is not None
    said = Approx(ode.functions[0], parse_latex(answer).expr)
    try:
        status = solves_about(ode, said).status
    except UnsupportedError:
        status = VStatus.UNKNOWN
    assert (status in GOOD) is fine
