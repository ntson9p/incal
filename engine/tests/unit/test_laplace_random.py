r"""Random problems for the Laplace transform, and the same answers in every run.

A transform is compared with the integral ``\int_0^\infty e^{-st}f(t)dt`` by quadrature. For an
inverse transform the integral of the printed function has to give ``F(s)`` back. Equations are
solved in two ways that share no steps: with the transform and with the classical methods."""

from __future__ import annotations

import json
import os
import random
import subprocess
import sys
from typing import Any

import mpmath
import pytest
import sympy
from test_laplace_inverses import split
from test_laplace_transforms import close, number, read, solved

CASES = 30
CUTS = ("1", "2", r"\pi", r"\frac{1}{2}")
PLACES = {"1": 1, "2": 2, r"\pi": sympy.pi, r"\frac{1}{2}": sympy.Rational(1, 2)}


def term(r: random.Random) -> str:
    wave = rf"\{r.choice(['sin', 'cos'])}({r.choice(['t', '2t', '3t', 'πt'])})".replace(
        "π", r"\pi "
    )
    grow = f"e^{{{r.choice(['-t', '-2t', 't', '-0.5t'])}}}"
    body = r.choice(["1", "t", "t^2", wave, grow, grow + wave, "t" + grow, "t" + wave])
    return f"{r.choice(['', '-'])}{r.choice(['2', '3', '5', '0.5'])}\\cdot {body}"


def total(r: random.Random, most: int = 2) -> str:
    out = "+".join(term(r) for _ in range(r.randint(1, most)))
    return out.replace("+-", "-")


def value(e: Any, at: Any) -> Any:
    """``e`` with a number for its letter; faster than SymPy's own evaluation"""
    if e.is_Symbol:
        return at
    if e.is_number:
        return mpmath.mpf(str(sympy.N(e, 20)))
    parts = [value(x, at) for x in e.args]
    if e.is_Add:
        return mpmath.fsum(parts)
    if e.is_Mul:
        return mpmath.fprod(parts)
    if e.is_Pow:
        return parts[0] ** parts[1]
    ways = {
        sympy.exp: mpmath.exp,
        sympy.sin: mpmath.sin,
        sympy.cos: mpmath.cos,
        sympy.sinh: mpmath.sinh,
        sympy.cosh: mpmath.cosh,
        sympy.Heaviside: lambda x, *_: mpmath.mpf(x >= 0),
    }
    return ways[e.func](*parts)


def integral(f: Any, s: float, cuts: list[Any]) -> Any:
    """``\\int_0^\\infty e^{-st}f(t)dt``"""
    ends = sorted({0, 1, 2, 4, 8, 16, *(float(sympy.N(c)) for c in cuts)})
    f = f.evalf(20)
    with mpmath.workdps(20):
        return mpmath.quad(lambda t: mpmath.exp(-s * t) * value(f, t), [*ends, 32], maxdegree=5)


@pytest.mark.parametrize("seed", range(CASES))
def test_a_transform_is_the_integral(seed: int) -> None:
    r = random.Random(f"transform {seed}")
    smooth, later, cut = total(r), total(r, 1), r.choice(CUTS)
    problem = rf"\mathcal{{L}}\{{{smooth}+({later})u(t-{cut})\}}"
    answer = read(solved({"problem": problem})["answer"]["latex"], "s", {})
    f = read(f"{smooth}+({later})u(t-{cut})", "t", {})
    for s in (3.5, 5):
        assert abs(number(answer, s) - integral(f, s, [PLACES[cut]])) < 1e-9, problem


def fraction(r: random.Random) -> str:
    bottoms = ["s", "(s+1)", "(s+2)", "(s-1)", "(s^2+1)", "(s^2+4)", "(s^2+2s+5)", "(s^2-4)"]
    top = r.choice(["1", "3", "s", "s+2", "2s-1"])
    return rf"\frac{{{top}}}{{{''.join(r.sample(bottoms, r.choice([2, 2, 3])))}}}"


@pytest.mark.parametrize("seed", range(CASES))
def test_an_inverse_transform_goes_back(seed: int) -> None:
    r = random.Random(f"inverse {seed}")
    cut = r.choice(CUTS)
    image = f"{fraction(r)}+e^{{-{cut} s}}{fraction(r)}"
    latex = solved({"problem": rf"\mathcal{{L}}^{{-1}}\{{{image}\}}"})["answer"]["latex"]
    f, impulses = split(read(latex, "t", {}))
    assert not impulses
    wanted = read(image, "s", {})
    for s in (3.5, 5):
        assert abs(number(wanted, s) - integral(f, s, [PLACES[cut]])) < 1e-9, image


@pytest.mark.parametrize("seed", range(CASES))
def test_two_methods_agree(seed: int) -> None:
    r = random.Random(f"equation {seed}")
    a, b = r.choice([-3, -1, 0, 2, 3, 4]), r.choice([-2, 1, 2, 4, 5])
    problem = f"y''+{a}y'+{b}y={total(r)}, y(0)={r.randint(-2, 2)}, y'(0)={r.randint(-2, 2)}"
    problem = problem.replace("+-", "-").replace("+0y'", "")
    laplace, other = (
        solved({"problem": problem, "task": task})["answer"]["latex"][4:]
        for task in ("laplace", "auto")
    )
    assert len(laplace) < 700, problem
    y = read(laplace, "t", {})
    if "O(t^{6})" in other:  # the classical method has a formula that is too long to read
        terms = read(other.replace("+ O(t^{6})", ""), "t", {})
        for at, near in (("0.01", 1e-9), ("0.02", 64e-9)):
            assert abs(number(y, at) - number(terms, at)) < near, problem
        return
    for at in ("0.3", "1.7", "4"):
        assert close(number(y, at), number(read(other, "t", {}), at)), problem


def test_the_same_documents_for_other_hash_seeds() -> None:
    problems = [
        ["auto", r"\mathcal{L}\{t^2e^{-t}\sin t+u(t-1)-3\delta(t-2)\}"],
        ["auto", r"\mathcal{L}\{e^{at}\cos bt\}"],
        ["auto", r"\mathcal{L}^{-1}\{\frac{s+e^{-s}}{(s^2+1)(s+a)}+\ln\frac{s+1}{s+2}\}"],
        ["laplace", "y''+by'+cy=e^{kt}"],
        ["auto", r"x'=2x-y+u(t-1),\ y'=x+\delta(t-2),\ x(0)=1,\ y(0)=-1"],
        ["auto", r"y(t)=t+3\int_0^t y(\tau)\sin(t-\tau)\,d\tau"],
    ]
    code = (
        "import json, sys\n"
        "from incal.pipeline import solve\n"
        "for task, problem in json.loads(sys.argv[1]):\n"
        "    doc = solve(problem, task)\n"
        "    doc.pop('timings_ms', None)\n"
        "    print(json.dumps(doc, sort_keys=True))\n"
    )
    printed = []
    for seed in ("0", "12345"):
        env = {**os.environ, "PYTHONHASHSEED": seed}
        command = [sys.executable, "-c", code, json.dumps(problems)]
        run = subprocess.run(command, capture_output=True, text=True, env=env, check=True)
        printed.append(run.stdout)
    assert printed[0] == printed[1]
    assert all(json.loads(line)["status"] == "full_steps" for line in printed[0].splitlines())
