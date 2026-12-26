r"""Wrong steps and wrong answers of Fourier series: the verifier must refuse every one.

The series of these problems are found, and every step in them is changed on purpose: each
number in it by one, a sign, a place at which the series has another value than the function.
The problems are chosen so that every rule of ``incal.solvers.fourier_series`` occurs."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace

import pytest
from test_wrong_laplace_steps import GOOD, numbers_changed

from incal.core.steps import Verification
from incal.ir.nodes import And, Claim, Eq, Expr, Int, Le, Lt, Mul, Ne, Neg, Sum, Tuple
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.text import to_text
from incal.router import route
from incal.verify.fourier_series import Checker, Question

HOLDS = Checker.holds
ANSWER = Checker.answer

PROBLEMS = [
    ("fourier_series", r"f(x)=x,\ -\pi<x<\pi"),
    ("fourier_series", r"f(x)=|x|,\ -2<x<2"),
    ("fourier_series", r"f(x)=\begin{cases}0 & -\pi<x<0\\ x & 0<x<\pi\end{cases}"),
    ("fourier_series", r"f(x)=\begin{cases}0 & -\pi<x<0\\ \sin x & 0<x<\pi\end{cases}"),
    ("fourier_series", r"f(x)=\begin{cases}1 & |x|<1\\ 0 & 1<|x|<3\end{cases}"),
    ("fourier_series", r"f(x)=\cosh x,\ -\pi<x<\pi"),
    ("fourier_series", r"f(x)=\sin^3 x+\cos 2x"),
    ("fourier_series", r"f(t)=t^2,\ 0<t<T"),
    ("fourier_series", r"f(x)=\cos ax,\ -\pi<x<\pi"),
    ("fourier_sine_series", r"f(x)=x(\pi-x),\ 0<x<\pi"),
    ("fourier_sine_series", r"f(x)=\cos x,\ 0<x<\pi"),
    ("fourier_cosine_series", r"f(x)=\begin{cases}x & 0<x<1\\ 2-x & 1<x<2\end{cases}"),
    ("complex_fourier_series", r"f(x)=x,\ -\pi<x<\pi"),
    ("complex_fourier_series", r"f(x)=e^x,\ -1<x<1"),
    ("complex_fourier_series", r"f(t)=t,\ 0<t<1"),
    ("complex_fourier_series", r"f(x)=\cos^2 x"),
]

type Checked = list[tuple[Checker, Expr, Expr | None]]


@pytest.fixture
def checked(monkeypatch: pytest.MonkeyPatch) -> Checked:
    """What the pipeline has checked and found correct."""
    seen: Checked = []

    def holds(self: Checker, a: Expr, b: Expr) -> Verification:
        found = HOLDS(self, a, b)
        if found.status in GOOD and a != b:
            seen.append((self, a, b))
        return found

    def answer(self: Checker, a: Expr) -> Verification:
        found = ANSWER(self, a)
        if found.status in GOOD:
            seen.append((self, a, None))
        return found

    monkeypatch.setattr(Checker, "holds", holds)
    monkeypatch.setattr(Checker, "answer", answer)
    return seen


def changed(e: Expr) -> Iterator[Expr]:
    """Other statements, one after the other"""
    yield from numbers_changed(e)
    parts = list(e.items) if isinstance(e, Tuple) else [e]
    for i, x in enumerate(parts):
        for y in _of_one(x):
            out = (*parts[:i], y, *parts[i + 1 :])
            yield replace(e, items=out) if isinstance(e, Tuple) else y
        if isinstance(e, Tuple) and isinstance(x, Ne) and len(parts) > 2:  # x = 0 is said too
            yield replace(e, items=(*parts[:i], *parts[i + 1 :]))


def _of_one(x: Expr) -> Iterator[Expr]:
    if isinstance(x, Eq):
        if x.rhs == Int(0):
            return  # 2 · 0
        yield Eq(x.lhs, Mul((Int(2), x.rhs)))
        yield Eq(x.lhs, Neg(x.rhs))
        for old, new in _signs(x.rhs):
            yield Eq(x.lhs, _put(x.rhs, old, new))
    elif isinstance(x, And):  # an end at which the series has another value
        for i, c in enumerate(x.items):
            if isinstance(c, Lt):
                yield And((*x.items[:i], Le(c.lhs, c.rhs), *x.items[i + 1 :]))
    elif not isinstance(x, (Claim, Ne)):
        yield Mul((Int(2), x))
        yield Neg(x)


def _signs(e: Expr) -> Iterator[tuple[Expr, Expr]]:
    """Every sum over ``n`` with the other sign"""
    for _, n in e.walk():
        if isinstance(n, Sum):
            yield n, Neg(n)


def _put(e: Expr, old: Expr, new: Expr) -> Expr:
    if e == old:
        return new
    children = e.children()
    return e.rebuild(tuple(_put(c, old, new) for c in children)) if children else e


def says_no_less(checker: Checker, a: Expr, right: Expr, wrong: Expr) -> bool:
    """Zero with a factor more, or another whole number left out of a formula that holds for
    all of them"""
    if not isinstance(right, (Eq, Tuple)):
        return HOLDS(checker, a, Int(0)).status in GOOD
    if not (isinstance(right, Tuple) and isinstance(wrong, Tuple)):
        return False
    both = [[p for p in e.items if not isinstance(p, Ne)] for e in (right, wrong)]
    if both[0] != both[1] or not isinstance(a, Tuple) or not isinstance(a.items[0], Eq):
        return False
    return HOLDS(checker, a.items[0], both[1][0]).status in GOOD


@pytest.mark.parametrize("number", range(len(PROBLEMS)))
def test_changed_steps_are_refused(number: int, checked: Checked) -> None:
    task, problem = PROBLEMS[number]
    doc = solve(problem, task)
    assert doc["status"] == "full_steps"
    assert len(checked) > 1
    accepted, tried = [], 0
    for checker, a, b in checked:
        right = a if b is None else b
        for wrong in changed(right):
            tried += 1
            found = ANSWER(checker, wrong) if b is None else HOLDS(checker, a, wrong)
            if found.status in GOOD and not says_no_less(checker, a, right, wrong):
                accepted.append(f"{to_text(a)}  ->  {to_text(wrong)}")
    assert not accepted, "\n".join(accepted)
    assert tried > 15


def question(task: str, problem: str) -> Question:
    found = route(parse_latex(problem, task=task).expr, task).fourier
    assert found is not None
    return found


SAID = [
    # true series in another form than the one of the solver are accepted
    (r"x,\ -\pi<x<\pi", r"f(x)=2\sum_{n=1}^\infty \frac{(-1)^{n+1}\sin(nx)}{n}", True),
    (r"x,\ -\pi<x<\pi", r"f(x)=\sum_{n=1}^\infty \frac{2\cos(n\pi)\sin(-nx)}{n}", True),
    (
        r"x^2,\ -\pi<x<\pi",
        r"f(x)=\frac{\pi^2}{3}+4\sum_{n=1}^\infty \frac{(-1)^n\cos(nx)}{n^2},\ -\pi\le x\le\pi",
        True,
    ),
    (
        r"|\sin x|",
        r"f(x)=\frac{2}{\pi}-\frac{4}{\pi}\sum_{k=1}^\infty\frac{\cos(2kx)}{4k^2-1}",
        True,
    ),
    # and wrong ones are not
    (r"x,\ -\pi<x<\pi", r"f(x)=2\sum_{n=1}^\infty \frac{(-1)^{n}\sin(nx)}{n}", False),
    (
        r"x,\ -\pi<x<\pi",
        r"f(x)=2\sum_{n=1}^\infty \frac{(-1)^{n+1}\sin(nx)}{n},\ -\pi<x\le\pi",
        False,
    ),
    (
        r"x^2,\ -\pi<x<\pi",
        r"f(x)=\frac{\pi^2}{3}+4\sum_{n=1}^\infty \frac{(-1)^n\cos(nx)}{n^2},\ -\pi<x<0",
        False,
    ),
    (r"x,\ -\pi<x<\pi", r"f(x)=x", False),  # true, but no Fourier series
    (r"\sin^3 x", r"f(x)=\sin^3 x", False),
    (
        r"x,\ -\pi<x<\pi",
        r"f(x)=\frac{1}{1000}+2\sum_{n=1}^\infty\frac{(-1)^{n+1}\sin(nx)}{n}",
        False,
    ),
    (r"x,\ -\pi<x<\pi", r"f(x)=2\sum_{n=1}^{60}\frac{(-1)^{n+1}\sin(nx)}{n}", False),
]


@pytest.mark.parametrize(("problem", "series", "right"), SAID)
def test_series_in_another_form(problem: str, series: str, *, right: bool) -> None:
    q = question("fourier_series", "f(x)=" + problem)
    found = Checker(q).answer(parse_latex(series, task="fourier_series").expr)
    assert (found.status in GOOD) == right, found


@pytest.mark.parametrize(
    ("problem", "other"),
    [
        (r"|1-|x||,\ -3<x<3", r"|1-x|,\ -3<x<3"),
        (r"|1-|x||,\ -3<x<3", r"\begin{cases}1-x & -3<x<1\\ x-1 & 1<x<3\end{cases}"),
        (r"\sqrt{x^2},\ -2<x<2", r"x,\ -2<x<2"),
        (r"x\sqrt{x^2},\ -2<x<2", r"x^2,\ -2<x<2"),
        (r"u(1-|x|),\ -2<x<2", r"u(1-x),\ -2<x<2"),
    ],
)
def test_functions_that_are_the_same_for_positive_x_only(problem: str, other: str) -> None:
    """The first one was accepted once: ``1 - |x|`` has the values of a line at 0, 1 and 2."""
    document = solve("f(x)=" + other, "fourier_series")
    assert document["status"] == "full_steps"
    series = parse_latex(document["answer"]["latex"], task="fourier_series").expr
    assert Checker(question("fourier_series", "f(x)=" + other)).answer(series).status in GOOD
    assert Checker(question("fourier_series", "f(x)=" + problem)).answer(series).status not in GOOD
