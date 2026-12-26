r"""How a question for a Fourier series can be written, what is assumed, and what is refused
with a reason (work package P5.16)."""

from __future__ import annotations

import subprocess
import sys

import pytest

from incal.parse import ParseError, parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.router import RouteError, route
from incal.verify.fourier_series import Question

FULL, SINE, COSINE, COMPLEX = (
    "fourier_series",
    "fourier_sine_series",
    "fourier_cosine_series",
    "complex_fourier_series",
)


def question(problem: str, task: str = FULL) -> tuple[Question, tuple[str, ...]]:
    found = route(parse_latex(problem, task=task).expr, task)
    assert found.fourier is not None
    return found.fourier, found.notes


@pytest.mark.parametrize(
    ("problem", "low", "high"),
    [
        (r"f(x)=x,\ -\pi<x<\pi", r"-\pi", r"\pi"),
        (r"f(x)=x,\ -\pi\le x\le\pi", r"-\pi", r"\pi"),
        (r"f(x)=x,\ -\pi\leq x<\pi,\ f(x+2\pi)=f(x)", r"-\pi", r"\pi"),
        (r"f(x)=x,\ f(x+2\pi)=f(x),\ -\pi<x<\pi", r"-\pi", r"\pi"),
        (r"f(x)=x \quad (-\pi<x<\pi)", r"-\pi", r"\pi"),
        (r"f(x)=x,\ [-\pi,\pi]", r"-\pi", r"\pi"),
        (r"f(x)=x,\ x\in(-\pi,\pi)", r"-\pi", r"\pi"),
        (r"f(x)=x,\ x\in[-\pi,\pi)", r"-\pi", r"\pi"),
        (r"x,\ (-\pi,\pi)", r"-\pi", r"\pi"),
        (r"f(x)=x\text{ on }(-\pi,\pi)", r"-\pi", r"\pi"),
        (r"f(x)=x\text{ for }-\pi<x<\pi", r"-\pi", r"\pi"),
        (r"f(x)=x,\ |x|<\pi", r"-\pi", r"\pi"),
        (r"y=x,\ -\pi<x<\pi", r"-\pi", r"\pi"),
        (r"f(t)=t,\ 0<t<2,\ T=2", "0", "2"),
        (r"f(t)=t,\ 0<t<2,\ \text{period } 2", "0", "2"),
        (r"f(t)=t^2,\ T=4", "-2", "2"),
        (r"f(x)=\begin{cases}0&-1<x<0\\x&0<x<1\end{cases}", "-1", "1"),
        (r"f(x)=\begin{cases}0,&-1<x<0,\\x,&0<x<1,\end{cases}", "-1", "1"),
        (r"f(x)=\begin{cases}x&0<x<1\\0&-1<x<0\end{cases}", "-1", "1"),
        (r"f(x)=\begin{cases}1&|x|<1\\0&1<|x|<2\end{cases}", "-2", "2"),
        (r"f(x)=\begin{cases}1&|x|<1\\0&\text{otherwise}\end{cases},\ -2<x<2", "-2", "2"),
        (r"f(x)=0\text{ for }-1<x<0,\ f(x)=x\text{ for }0<x<1", "-1", "1"),
        (r"f(t)=t,\ -L<t<L", "-L", "L"),
        (r"f(t)=\sin\frac{t}{3}", r"-3\pi", r"3\pi"),
        (r"f(t)=\cos 2\pi t", "-1", "1"),
    ],
)
def test_the_interval_of_a_question(problem: str, low: str, high: str) -> None:
    q, _ = question(problem)
    if "cos 2" in problem:  # one period of the function
        low, high = r"-\frac{1}{2}", r"\frac{1}{2}"
    assert (to_latex(q.low), to_latex(q.high)) == (low, high)
    assert to_latex(q.x) in ("x", "t")


@pytest.mark.parametrize(
    ("problem", "task", "notes"),
    [
        (r"f(x)=x,\ -\pi<x<\pi", FULL, ()),
        ("x^2", FULL, ("assume-fourier-interval",)),
        ("x^2", SINE, ("assume-fourier-half",)),
        ("x^2", COMPLEX, ("assume-fourier-interval",)),
        (r"\sin\frac{x}{2}", FULL, ("assume-fourier-own-period",)),
        (r"f(x)=x,\ -\pi<x<\pi", SINE, ("assume-fourier-from-zero",)),
        (r"f(x)=x,\ -\pi<x<\pi,\ f(x+2\pi)=f(x)", "auto", ("assume-fourier-series",)),
    ],
)
def test_what_is_assumed_is_said(problem: str, task: str, notes: tuple[str, ...]) -> None:
    assert question(problem, task)[1] == notes
    said = {n["message_key"] for n in solve(problem, task)["assumptions"]}
    assert set(notes) <= said


@pytest.mark.parametrize(
    ("problem", "task", "conditions"),
    [
        (r"f(x)=x,\ -L<x<L", FULL, ["L > 0"]),
        (r"f(x)=x,\ -L<x<L,\ L>0", FULL, ["L > 0"]),
        (r"f(t)=\begin{cases}V&0<t<d\\0&d<t<T\end{cases}", FULL, ["d > 0", "d < T"]),
        # \pi - a > 0 is no condition on the sign of a
        (r"f(x)=\begin{cases}1&|x|<a\\0&a<|x|<\pi\end{cases}", FULL, ["a > 0", r"a < \pi"]),
        (r"f(x)=\begin{cases}1&0<x<a\\0&a<x<\pi\end{cases}", SINE, ["a > 0", r"a < \pi"]),
        (r"f(x)=\cos ax,\ -\pi<x<\pi", FULL, [r"a \text{ is not a whole number}"]),
        (r"f(x)=e^{ax},\ -\pi<x<\pi", FULL, [r"a \neq 0"]),
        (r"f(t)=\sin\omega t", FULL, [r"\omega > 0"]),
    ],
)
def test_what_has_to_hold_for_the_letters(problem: str, task: str, conditions: list[str]) -> None:
    doc = solve(problem, task)
    assert doc["status"] == "full_steps"
    shown = [c["latex"] for c in doc["conditions"]]
    assert set(conditions) <= set(shown)
    where = [c for c in shown if c not in conditions]
    assert all("x" in c or "t" in c for c in where)


@pytest.mark.parametrize(
    ("problem", "task", "key"),
    [
        (r"f(x)=x,\ 2<x<1", FULL, "route-fourier-interval"),
        (r"f(x)=x,\ -\infty<x<\infty", FULL, "route-fourier-infinite"),
        (r"f(x)=x,\ x>0", FULL, "route-fourier-form"),
        (r"f(x)=x,\ -\pi<x<\pi,\ T=3", FULL, "route-fourier-period"),
        (r"f(x)=x,\ 1<x<2", SINE, "route-fourier-half"),
        (r"f(x)=x,\ 0<x<2,\ T=2", COSINE, "route-fourier-half"),
        (r"f(x)=\begin{cases}1&0<x<1\\2&2<x<3\end{cases}", FULL, "route-fourier-gap"),
        (r"f(x)=\begin{cases}1&0<x<2\\2&1<x<3\end{cases}", FULL, "route-fourier-overlap"),
        (r"f(x)=\delta(x),\ -\pi<x<\pi", FULL, "route-fourier-impulse"),
        (r"f(x)=ix,\ -\pi<x<\pi", FULL, "route-fourier-real"),
        (r"\int x\,dx", FULL, "route-fourier-form"),
        ("x^2+1=0", FULL, "route-fourier-form"),
        (r"f(x)=\lim_{t\to 0}xt,\ -\pi<x<\pi", FULL, "route-fourier-form"),
        (r"f(x)=\begin{cases}0&-\pi<x<0\\1&0<x<\pi\end{cases}", "auto", "route-pieces-later"),
    ],
)
def test_the_reason_for_a_refusal_is_named(problem: str, task: str, key: str) -> None:
    with pytest.raises(RouteError) as gone:
        route(parse_latex(problem, task=task).expr, task)
    assert gone.value.key == key
    doc = solve(problem, task)
    assert doc["status"] == "unsolved"
    assert doc["error"]
    assert "{" not in doc["error"].replace(r"\text{", "").replace(r"\frac{", "")


@pytest.mark.parametrize(
    "problem",
    [r"f(x)=\frac{1}{x},\ -\pi<x<\pi", r"f(x)=\sqrt{x},\ 0<x<1", r"f(x)=\tan x", r"\ln x,\ (0,1)"],
)
def test_no_formula_is_said_and_nothing_is_invented(problem: str) -> None:
    doc = solve(problem, FULL)
    assert doc["status"] == "unsolved"
    assert doc["answer"] is None
    assert "Fourier coefficients" in doc["error"]


def test_intervals_are_only_read_for_these_tasks() -> None:
    """``(-1, 2)`` stays a pair of numbers and ``[a, b]`` an error everywhere else."""
    before = parse_latex("(1,2)").expr
    assert to_latex(before) == to_latex(parse_latex("(1,2)", task="auto").expr)
    with pytest.raises(ParseError):
        parse_latex(r"x,\ [0,1)")


def test_steps_and_notes_of_a_square_wave() -> None:
    doc = solve(r"f(x)=\begin{cases}-1&-\pi<x<0\\1&0<x<\pi\end{cases}", FULL)
    keys = [s["rule_id"] for s in doc["steps"]]
    assert keys == [
        f"fourier-series.{k}"
        for k in ("form", "odd", "coefficient", "only-odd", "together", "jumps")
    ]
    assert doc["answer"] is not None
    note = doc["answer"]["note"]
    assert "The first terms are" in note
    assert "the series has the value" in note


def test_the_same_documents_for_other_hash_seeds() -> None:
    code = (
        "import json; from incal.pipeline import solve;"
        r"p = [(r'f(t)=\begin{cases}A&|t|<\frac{d}{2}\\0&\frac{d}{2}<|t|<\frac{T}{2}\end{cases}',"
        r"'fourier_series'), (r'f(x)=x\cos x,\ -\pi<x<\pi', 'complex_fourier_series')];"
        "print(json.dumps([solve(*q) for q in p]))"
    )
    runs = [
        subprocess.Popen(
            [sys.executable, "-c", code],
            env={"PYTHONHASHSEED": seed, "PATH": ""},
            stdout=subprocess.PIPE,
        )
        for seed in ("1", "2")
    ]
    first, second = (r.communicate()[0] for r in runs)
    assert first
    assert first == second
