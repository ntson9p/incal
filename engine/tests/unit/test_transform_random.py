r"""Random problems for Fourier series and for Fourier, Z and Mellin transforms, and the same
answers in every run.

Every reference is found while the test runs, by the tools of the textbook lists, which use no
solver of the engine: quadrature, sums, integrals over a circle, and for a recurrence its elements
one after the other. The answer is compared in the way of those lists."""

from __future__ import annotations

import importlib.util
import json
import os
import random
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath
import pytest
import sympy
import test_fourier_series as series
import test_fourier_transforms as fourier
import test_mellin_inverses as mellin_inverses
import test_mellin_transforms as mellin
import test_z_transforms as z_lists

from incal.pipeline import solve

CASES = 10
TOOLS = Path(__file__).parent.parent.parent / "tools"
FRONT = ("", "", "2", "3", r"\frac12")


def times(*factors: str) -> str:
    return r"\cdot ".join(f for f in factors if f) or "1"


def with_reference(part: str, row: dict[str, Any], tool: Any) -> dict[str, Any]:
    found = tool.reference(part, True, row)
    assert isinstance(found, dict), (row["problem"], found)
    return {**row, **found}


# -- Fourier series --------------------------------------------------------------------------------
def _series_tool() -> Any:
    name = "fourier_series_references"
    spec = importlib.util.spec_from_file_location(name, TOOLS / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


series_tool = _series_tool()


def on_a_period(r: random.Random) -> dict[str, Any]:
    """A function on one period, in one or two pieces"""
    end = r.choice(("1", "2", r"\pi", r"\pi"))
    wave = r"\cos(2x)" if end == r"\pi" else r"\sin(\pi x)"
    bodies = ("x", "x^2", "1-x", "3", "2x+1", "x^3", "e^{x}", "e^{-2x}", wave, "x" + wave, "-1")
    task = r.choice(("fourier_series", "fourier_series", "fourier_sine_series"))
    task = "fourier_cosine_series" if r.random() < 0.2 else task
    if task != "fourier_series":
        f = r.choice(bodies)
        return {"problem": rf"{f},\ 0<x<{end}", "task": task, "parts": [["0", end, f]]}
    if r.random() < 0.5:
        f = r.choice(bodies)
        return {"problem": rf"{f},\ -{end}<x<{end}", "task": task, "parts": [[f"-{end}", end, f]]}
    f, g = r.sample(("0", *bodies), 2)
    problem = rf"f(x)=\begin{{cases}}{f} & -{end}<x<0\\{g} & 0<x<{end}\end{{cases}}"
    return {"problem": problem, "task": task, "parts": [[f"-{end}", "0", f], ["0", end, g]]}


@pytest.mark.parametrize("seed", range(CASES))
def test_a_series_has_the_coefficients(seed: int) -> None:
    row = on_a_period(random.Random(f"series {seed}"))
    document = dict(solve(row["problem"], row["task"]))
    assert document["status"] == "full_steps", row["problem"]
    assert set(series.statuses(document["steps"])) <= {"passed", "numeric"}
    row.update(series_tool.reference(row))
    for found, said in zip(
        series.coefficients(document, row), (row["cos"], row["sin"]), strict=True
    ):
        for a, b in zip(found, said, strict=True):
            assert abs(a - float(b)) < series.CLOSE * max(1.0, abs(float(b))), row["problem"]


# -- Fourier transforms ----------------------------------------------------------------------------
def signal(r: random.Random) -> str:
    a, b = r.randint(1, 4), r.randint(1, 4)
    atom = r.choice(
        (
            f"e^{{-{a}|t|}}",
            f"e^{{-{a}t}}u(t)",
            f"te^{{-{a}t}}u(t)",
            f"e^{{-{a}t^2}}",
            rf"\frac{{1}}{{t^2+{a}}}",
            rf"\operatorname{{rect}}(t-{a})",
            rf"\operatorname{{tri}}({a}t)",
            f"(u(t+{a})-u(t-{b}))",
            rf"\frac{{\sin({a}t)}}{{t}}",
            rf"\cos({a}t)",
            rf"\delta(t-{a})",
        )
    )
    return times(r.choice((*FRONT, rf"\cos({b}t)", f"e^{{{b}it}}")), atom)


def spectrum(r: random.Random) -> str:
    a, b = r.randint(1, 4), r.randint(1, 4)
    atom = r.choice(
        (
            rf"\frac{{1}}{{{a}+i\omega}}",
            rf"\frac{{1}}{{({a}+i\omega)({a + b}+i\omega)}}",
            rf"\frac{{1}}{{({a}+i\omega)^2}}",
            rf"\frac{{1}}{{\omega^2+{a * a}}}",
            rf"e^{{-{a}|\omega|}}",
            rf"e^{{-{a}\omega^2}}",
            rf"\cos({a}\omega)",
            rf"\delta(\omega-{a})",
        )
    )
    return times(r.choice((*FRONT, rf"e^{{-{b}i\omega}}")), atom)


@pytest.mark.parametrize("seed", range(2 * CASES))
def test_a_fourier_transform_has_the_weighed_numbers(seed: int) -> None:
    r = random.Random(f"fourier {seed}")
    if seed % 2:
        row = {"problem": spectrum(r), "task": "inverse_fourier"}
    else:
        tasks = ("fourier", "fourier", "fourier_unitary", "fourier_frequency")
        problem = "+".join(signal(r) for _ in range(r.randint(1, 2)))
        row = {"problem": problem, "task": r.choice(tasks)}
    row = with_reference("transform", row, fourier.tool)
    fourier.test_the_answer_has_the_weighed_numbers_of_the_function(row)


# -- Z transforms ----------------------------------------------------------------------------------
def sequence(r: random.Random) -> str:
    k = r.randint(1, 4)
    base = r.choice(("2", "3", r"(\frac12)", "(-2)", r"(-\frac13)"))
    atom = r.choice(
        (
            "1",
            "n",
            "n^2",
            f"{base}^n",
            f"n{base}^n",
            rf"\cos(\frac{{n\pi}}{{{r.choice((2, 3, 4))}}})",
            rf"\delta[n-{k}]",
            f"u[n-{k}]",
            f"{base}^nu[n-{k}]",
            f"(u[n]-u[n-{k}])",
            rf"\frac{{{base}^n}}{{n!}}",
            f"e^{{-{k}n}}",
        )
    )
    return times(r.choice(FRONT), atom)


def image(r: random.Random) -> str:
    a, b = r.sample(("(z-1)", "(z-2)", "(z+1)", "(z-3)", r"(z-\frac12)", r"(z+\frac13)"), 2)
    top = r.choice(("1", "z", "z^2", "2z-1"))
    atom = r.choice(
        (
            rf"\frac{{{top}}}{{{a}}}",
            rf"\frac{{{top}}}{{{a}{b}}}",
            rf"\frac{{{top}}}{{{a}^2}}",
            rf"\frac{{{top}}}{{z^2+{r.randint(1, 4)}}}",
            rf"\frac{{{top}}}{{{a}(z^2+1)}}",
            rf"\frac{{1+z^{{-1}}}}{{1-\frac{{1}}{{{r.randint(2, 4)}}}z^{{-1}}}}",
            r"e^{1/z}",
        )
    )
    return times(r.choice(("", "", "2", "z^{-1}", "z^{-2}")), atom)


@pytest.mark.parametrize("seed", range(2 * CASES))
def test_a_z_transform_has_the_sums_and_elements(seed: int) -> None:
    r = random.Random(f"z {seed}")
    if seed % 2:
        row = {"problem": image(r), "task": "inverse_z_transform"}
        row = with_reference("inverse", row, z_lists.tool)
        z_lists.test_the_answer_has_the_elements_of_the_contour_integral(row)
        return
    problem = "+".join(sequence(r) for _ in range(r.randint(1, 3)))
    row = with_reference("transform", {"problem": problem, "task": "z_transform"}, z_lists.tool)
    z_lists.test_the_answer_has_the_sums_of_the_definition(row)


def term(q: Fraction, rest: str) -> str:
    size = str(abs(q)) if q.denominator == 1 else rf"\frac{{{abs(q.numerator)}}}{{{q.denominator}}}"
    return ("-" if q < 0 else "+") + ("" if abs(q) == 1 else size) + rest


INPUTS = {
    "u[n]": lambda n: Fraction(1),
    r"\delta[n]": lambda n: Fraction(n == 0),
    r"\delta[n-2]": lambda n: Fraction(n == 2),
    "u[n-1]": lambda n: Fraction(n >= 1),
    r"(\frac12)^nu[n]": lambda n: Fraction(1, 2) ** n,
}


@pytest.mark.parametrize("seed", range(CASES))
def test_a_recurrence_has_the_elements(seed: int) -> None:
    r = random.Random(f"recurrence {seed}")
    roots = [r.choice((1, -1, 2, -2, 3, Fraction(1, 2))) for _ in range(r.randint(1, 2))]
    known = [Fraction(1)]
    for q in roots:  # the coefficients of (x - q)(x - q')
        known = [a - q * b for a, b in zip([*known, 0], [0, *known], strict=True)]
    text = r.choice(list(INPUTS))
    y = {-i: Fraction(r.randint(-2, 3)) for i in range(1, len(known))}
    problem = "y[n]" + "".join(term(q, f"y[n-{i}]") for i, q in enumerate(known) if i and q)
    problem += f"={text}" + "".join(rf",\ y[{i}]={v}" for i, v in sorted(y.items()))
    for n in range(14):
        y[n] = INPUTS[text](n) - sum((q * y[n - i] for i, q in enumerate(known) if i), Fraction(0))
    document = z_lists.solved({"problem": problem, "task": "z_transform"})
    latex = document["answer"]["latex"].split("=", 1)[1]
    with mpmath.workdps(30):
        found = z_lists.tool.members(z_lists.tool.read(latex), sympy.Symbol("n", integer=True))
        for n in range(14):
            v = mpmath.mpf(y[n].numerator) / y[n].denominator
            assert abs(found(n) - v) < 1e-12 * (1 + abs(v)), (problem, n)


# -- Mellin transforms -----------------------------------------------------------------------------
def original(r: random.Random) -> str:
    a, m = r.randint(1, 4), r.choice((1, 1, 2))
    x = "x" if m == 1 else "x^2"
    atom = r.choice(
        (
            f"e^{{-{a}{x}}}",
            rf"\frac{{1}}{{1+{a}{x}}}",
            rf"\frac{{1}}{{(1+{x})^{r.randint(2, 3)}}}",
            f"u({a}-x)",
            f"(1-x)^{a}u(1-x)",
            rf"\ln(1+{a}{x})",
            rf"\frac{{1}}{{e^{{{a}x}}-1}}",
            rf"\operatorname{{erfc}}({a}x)",
        )
    )
    return times(r.choice(FRONT), r.choice(("", "", "x", "x^2", r"\sqrt x", r"\frac1x")), atom)


def product_of_gammas(r: random.Random) -> str:
    a, b = r.randint(1, 4), r.randint(1, 3)
    atom = r.choice(
        (
            rf"\Gamma(s+{a})",
            r"\Gamma(\frac{s}{2})",
            r"\frac{\pi}{\sin(\pi s)}",
            rf"\frac{{1}}{{s+{a}}}",
            rf"\frac{{1}}{{(s+{a})(s+{a + b})}}",
            rf"\frac{{\Gamma(s)}}{{\Gamma(s+{a})}}",
            rf"\Gamma({a}-s)",
        )
    )
    return times(r.choice(FRONT), r.choice(("", "", f"{a + 1}^{{-s}}")), atom)


@pytest.mark.parametrize("seed", range(CASES))
def test_a_mellin_transform_has_the_integrals(seed: int) -> None:
    r = random.Random(f"mellin {seed}")
    if seed % 2:
        row = {"problem": product_of_gammas(r), "task": "inverse_mellin"}
        mellin_inverses.test_the_answer_has_the_given_transform(row)
        return
    row = with_reference("transform", {"problem": original(r), "task": "mellin"}, mellin.tool)
    mellin.test_the_answer_has_the_integrals_of_the_definition(row)


# -- the same answer in every run ------------------------------------------------------------------
def test_the_same_documents_for_other_hash_seeds() -> None:
    problems = [
        ["fourier_series", r"f(x)=\begin{cases}0 & -L<x<0\\x & 0<x<L\end{cases}"],
        ["complex_fourier_series", r"e^{ax},\ -\pi<x<\pi"],
        ["auto", r"\mathcal{F}\{te^{-a|t|}+\cos(bt)\},\ a>0"],
        ["auto", r"\mathcal{F}^{-1}\{\frac{i\omega}{(2+i\omega)(3+i\omega)}\}"],
        ["auto", r"\mathcal{Z}\{n2^nu[n-1]+\cos(\frac{n\pi}{3})\}"],
        ["auto", r"\mathcal{Z}^{-1}\{\frac{z}{(z-a)(z-b)}\},\ |z|>b,\ 0<a<b"],
        ["auto", r"y[n]-ay[n-1]=b^nu[n],\ y[-1]=0,\ a\ne b"],
        ["auto", r"\mathcal{M}\{\frac{x^a}{1+x^b}\},\ 0<a<b"],
        ["auto", r"\mathcal{M}^{-1}\{\frac{\Gamma(s)}{s+a}\},\ a>0"],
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
    assert [json.loads(line)["status"] for line in printed[0].splitlines()] == ["full_steps"] * 9
