r"""Recurrences of the second order whose coefficients change with ``n`` (P5.8).

The formulas are compared with the elements that the recurrence gives one after the other."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction
from typing import Any

import mpmath
import pytest

from incal.core.rules import Context
from incal.core.steps import Derivation, VStatus
from incal.ir.nodes import Eq, Expr, Tuple
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.router import route
from incal.solvers.recurrences.common import Names
from incal.solvers.recurrences.solver import solve_recurrence
from incal.verify.evaluate import mp_value
from incal.verify.recurrence_steps import verify_recurrence
from incal.verify.recurrences import Recurrence

Q = Fraction
Step = Callable[[int, Any, Any], Any]
"""``a_{n+2}`` from ``n``, ``a_{n+1}`` and ``a_n``."""


def recurrence(latex: str) -> Recurrence:
    rec = route(parse_latex(latex).expr).recurrence
    assert rec is not None
    return rec


def every(steps: list[Any]) -> list[Any]:
    return [x for s in steps for x in (s, *every(s.get("children") or []))]


SOLVED: list[tuple[str, int, Step, str]] = [
    # b_n = h(n) a_n has coefficients that are numbers
    (
        r"a_{n+2} = \frac{a_n}{(n+1)(n+2)},\ a_0 = 1,\ a_1 = 3",
        0,
        lambda n, _, a: Q(a) / ((n + 1) * (n + 2)),
        "rec-changing-factors",
    ),
    (
        r"a_{n+2} = (n+2)(n+1)a_n,\ a_0 = 1,\ a_1 = 3",
        0,
        lambda n, _, a: (n + 2) * (n + 1) * a,
        "rec-changing-factors",
    ),
    (
        r"a_{n+2} = 3(n+2)a_{n+1} - 2(n+2)(n+1)a_n,\ a_0 = 1,\ a_1 = 3",
        0,
        lambda n, b, a: 3 * (n + 2) * b - 2 * (n + 2) * (n + 1) * a,
        "rec-changing-factors",
    ),
    (
        r"(n+2)a_{n+2} = (n+1)a_{n+1} + n a_n,\ a_1 = 1,\ a_2 = 1",
        1,
        lambda n, b, a: ((n + 1) * Q(b) + n * a) / (n + 2),
        "rec-changing-factors",
    ),
    (
        r"(n+1)(n+2)a_{n+2} = 5(n+1)a_{n+1} - 6a_n,\ a_0 = 2,\ a_1 = 5",
        0,
        lambda n, b, a: (5 * (n + 1) * Q(b) - 6 * a) / ((n + 1) * (n + 2)),
        "rec-changing-factors",
    ),
    # b_n = a_{n+1} - r(n) a_n is of the first order
    (
        r"a_n = (n-1)(a_{n-1} + a_{n-2}),\ a_1 = 0,\ a_2 = 1",
        1,
        lambda n, b, a: (n + 1) * (b + a),
        "rec-difference",
    ),
    (
        r"a_{n+1} = (n+2)a_n - (n+1)a_{n-1},\ a_0 = 0,\ a_1 = 1",
        0,
        lambda n, b, a: (n + 3) * b - (n + 2) * a,
        "rec-difference",
    ),
    (
        r"a_{n+2} = (n+3)a_{n+1} - (n+1)a_n,\ a_0 = 1,\ a_1 = 1",
        0,
        lambda n, b, a: (n + 3) * b - (n + 1) * a,
        "rec-difference",
    ),
    (
        r"a_{n+2} = (n+2)a_{n+1} - na_n - 1,\ a_1 = 1,\ a_2 = 3",
        1,
        lambda n, b, a: (n + 2) * b - n * a - 1,
        "rec-difference",
    ),
]


@pytest.mark.parametrize(
    ("latex", "start", "step", "message"), SOLVED, ids=[r[0].partition(",")[0] for r in SOLVED]
)
def test_the_formula_gives_the_elements(latex: str, start: int, step: Step, message: str) -> None:
    doc = solve(latex)
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] == "passed"
    steps = every(doc["steps"])
    assert {s["verification"]["status"] for s in steps} == {"passed"}
    assert message in [s["explanation_key"] for s in steps]
    answer = parse_latex(doc["answer"]["latex"]).expr
    assert isinstance(answer, Eq)
    given = [i.value for i in recurrence(latex).initial]
    row: list[Any] = [Q(str(int(mp_value(v, {})))) for v in given]
    for n in range(start, start + 9):
        row.append(step(n, row[-1], row[-2]))
    (n_,) = {s for s in answer.rhs.free_symbols() if s.name == "n"}
    for i, known in enumerate(row):
        got = mp_value(answer.rhs, {n_: Q(start + i)})
        assert abs(got - mpmath.mpf(Q(known).numerator) / Q(known).denominator) <= abs(got) * 1e-12


@pytest.mark.parametrize(
    "latex",
    [
        r"a_{n+2} = a_{n+1} + (n+1)a_n,\ a_0 = 1,\ a_1 = 1",
        r"a_{n+2} = na_{n+1} + a_n,\ a_0 = 1,\ a_1 = 1",
    ],
)
def test_without_a_formula_nothing_is_claimed(latex: str) -> None:
    doc = solve(latex)
    assert doc["status"] == "unsolved"
    assert doc["error_key"].startswith("recurrence-no-formula")


def test_wrong_steps_are_refused() -> None:
    """The step that goes down to the first order with another recurrence or
    another first element."""

    latex = r"a_{n+2} = (n+1)(a_{n+1} + a_n),\ a_1 = 0,\ a_2 = 1"
    e, rec = parse_latex(latex).expr, recurrence(latex)
    found = solve_recurrence(rec, Names.of(rec), Context())
    assert found is not None
    place = next(i for i, s in enumerate(found.steps) if s.rule_id == "rec.lower")

    def status(after: Expr) -> VStatus:
        steps = list(found.steps)
        steps[place] = replace(steps[place], after=after)
        d = Derivation(e, steps[-1].after, tuple(steps), 0.0)
        return verify_recurrence(d, rec).steps[place].verification.status

    right = found.steps[place].after
    assert status(right) is VStatus.PASSED
    wrong = [
        r"a_{n+1} = (n+1)a_n + (-1)^{n},\ a_1 = 0",
        r"a_{n+1} = na_n + (-1)^{n+1},\ a_1 = 0",
        r"a_{n+1} = (n+1)a_n + (-1)^{n+1},\ a_1 = 1",
    ]
    for latex in wrong:
        after = parse_latex(latex).expr
        assert isinstance(after, Tuple)
        assert status(after) is VStatus.FAILED, latex


def test_one_fraction_bar_is_enough() -> None:
    r"""``\frac{(-1)^n + 1}{2 \cdot n!}`` and not a fraction above ``n!``."""
    doc = solve(r"a_{n+2} = \frac{a_n}{(n+1)(n+2)},\ a_0 = 1,\ a_1 = 0")
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] == "passed"
    assert doc["answer"]["latex"].count(r"\frac") == 1
