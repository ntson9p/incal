r"""How a question for a Z transform or a recurrence for it can be written, and what is refused
with a reason (work package P5.16). Also definitions after a transform of any kind."""

from __future__ import annotations

import random
from fractions import Fraction
from typing import Any

import pytest

from incal.ir.nodes import Derivative, Transform
from incal.ir.sequences import elements
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.router import RouteError, route
from incal.verify.draws import Draws

HALF = r"\frac{z}{z - 2}"


def goal(problem: str, task: str = "auto") -> Transform:
    found = route(parse_latex(problem, task=task).expr, task).goal
    assert isinstance(found, Transform)
    return found


@pytest.mark.parametrize(
    ("problem", "task", "kind", "inside"),
    [
        (r"\mathcal{Z}\{2^n\}", "auto", "z_transform", "2^{n}"),
        (r"\mathcal{Z}\left\{2^n\right\}", "auto", "z_transform", "2^{n}"),
        (r"\mathcal{Z}[2^n]", "auto", "z_transform", "2^{n}"),
        (r"\mathcal{Z}(2^n)(z)", "auto", "z_transform", "2^{n}"),
        (r"\mathscr{Z}\{2^n\}", "auto", "z_transform", "2^{n}"),
        (r"X(z)=\mathcal{Z}\{2^n\}", "auto", "z_transform", "2^{n}"),
        (r"2^n", "z_transform", "z_transform", "2^{n}"),
        (r"2^k", "z_transform", "z_transform", "2^{k}"),
        (r"x[n]=2^n", "z_transform", "z_transform", "2^{n}"),
        (r"x(n)=2^n", "z_transform", "z_transform", "2^{n}"),
        (r"x_n=2^n", "z_transform", "z_transform", "2^{n}"),
        (r"\mathcal{Z}\{x[n]\}, x[n]=2^n", "auto", "z_transform", "2^{n}"),
        (r"\mathcal{Z}\{x(n)\}, x(n)=2^n", "auto", "z_transform", "2^{n}"),
        (r"\mathcal{Z}\{x[n]\}, x[n]=2^nu[n]", "auto", "z_transform", "2^{n}u[n]"),
        (r"\mathcal{Z}^{-1}\{\frac{z}{z-2}\}", "auto", "inverse_z_transform", HALF),
        (r"\mathcal{Z}^{-1}\{X(z)\}, X(z)=\frac{z}{z-2}", "auto", "inverse_z_transform", HALF),
        (r"\frac{z}{z-2}", "inverse_z_transform", "inverse_z_transform", HALF),
        # the definition of y by x, not a recurrence for y
        (r"y[n]=x[n]+x[n-1]", "z_transform", "z_transform", "x[n] + x[n - 1]"),
        # a definition after other transforms
        (r"\mathcal{L}\{f(t)\}, f(t)=u(t-2)", "auto", "laplace", r"u(t - 2)"),
        (r"\mathcal{L}\{x(t)\}, x(t)=\delta(t-1)", "auto", "laplace", r"\delta(t - 1)"),
        (r"\mathcal{F}\{f(t)\}, f(t)=e^{-t}u(t)", "auto", "fourier", r"e^{-t}u(t)"),
    ],
)
def test_ways_to_ask(problem: str, task: str, kind: str, inside: str) -> None:
    found = goal(problem, task)
    assert found.kind == kind
    assert to_latex(found.expr) == inside


@pytest.mark.parametrize(
    ("problem", "order", "place"),
    [
        (r"X'(z)", 1, "z"),
        (r"X'(\frac z2)", 1, r"\frac{z}{2}"),
        (r"X''(z-1)", 2, "z - 1"),
    ],
)
def test_derivatives_of_a_transform(problem: str, order: int, place: str) -> None:
    found = goal(problem, "inverse_z_transform").expr
    slopes = [e for _, e in found.walk() if isinstance(e, Derivative)]
    assert [e.order for e in slopes] == [order]
    assert place in to_latex(found) or place == "z"


@pytest.mark.parametrize(
    ("problem", "task", "count"),
    [
        (r"y[n+1]=2y[n], y[0]=1", "auto", 2),
        (r"y[n]-\frac12y[n-1]=u[n]", "auto", 2),
        (r"y(n+1)=2y(n), y(0)=1", "z_transform", 2),
        (r"y_{n+1}=2y_n, y_0=1", "z_transform", 2),
        (r"y_{k+2}-5y_{k+1}+6y_k=0, y_0=0, y_1=1", "z_transform", 3),
        (r"y[n]-\frac12y[n-1]=x[n], x[n]=u[n]", "auto", 2),
    ],
)
def test_recurrences(problem: str, task: str, count: int) -> None:
    found = route(parse_latex(problem, task=task).expr, task)
    assert found.recurrence is not None
    (eq,) = found.recurrence.equations
    assert len(elements(eq)) == count


@pytest.mark.parametrize(
    ("problem", "task"),
    [
        (r"2x[n]=2^n", "z_transform"),
        (r"\mathcal{Z}\{\mathcal{Z}\{2^n\}\}", "auto"),
        (r"\mathcal{Z}\{2^n\}, x[n]+x[n-1]=2", "auto"),
    ],
)
def test_refusals(problem: str, task: str) -> None:
    with pytest.raises(RouteError):
        goal(problem, task)


def test_brackets_that_are_no_sequence() -> None:
    """``2[x+1]`` and one element alone stay products."""
    assert to_latex(parse_latex(r"y[n]=3").expr) == "yn = 3"
    assert to_latex(parse_latex(r"x[2]+x=3").expr) == r"x \cdot 2 + x = 3"


@pytest.mark.parametrize(
    ("problem", "answer"),
    [
        (r"\mathcal{L}\{f(t)\}, f(t)=u(t-2)", r"\frac{e^{-2s}}{s}"),
        (r"\mathcal{L}\{tf(t)\}, f(t)=\delta(t-1)", "e^{-s}"),
        (r"\mathcal{F}\{x(t)\}, x(t)=e^{-t}u(t)", r"\frac{1}{1 + i\omega}"),
    ],
)
def test_a_step_in_a_definition_is_no_product(problem: str, answer: str) -> None:
    """Before, ``u(t-2)`` after the comma was read as ``u`` times ``t - 2``."""
    document: Any = solve(problem)
    assert document["answer"]["latex"] == answer


def test_every_letter_has_both_signs() -> None:
    """A wrong ``a`` for ``|a|`` must not pass by luck."""
    a, b = (parse_latex(x).expr for x in "ab")
    for seed in range(30):
        draws = Draws((), random.Random(seed))
        rows = [draws.row([a, b], lambda _: Fraction(3, 7)) for _ in range(4)]  # type: ignore[list-item]
        signs = {tuple(v > 0 for v in row.values()) for row in rows if row}
        assert len(signs) == 4
        draws = Draws((parse_latex("a>0").expr,), random.Random(seed))
        rows = [draws.row([a, b], lambda _: Fraction(3, 7)) for _ in range(2)]  # type: ignore[list-item]
        assert all(row is not None and row[a] > 0 for row in rows)  # type: ignore[index]
