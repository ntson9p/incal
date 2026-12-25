r"""Differential equations that are solved by a series, of a textbook's kind (work package P5.13).

The references are solutions that were followed by numbers with many digits, without the
engine (``tools/ode_series_references.py``, stored in ``tests/data/ode_series.toml``).
Everything is read from the printed answer. The constants are fixed by the first places on
one of these solutions; at the others a full series has to be right, and the error of
first terms up to ``O(x^6)`` has to get a million times smaller when all places are ten
times closer to the place of the series. One wrong coefficient, however small, spoils this."""

from __future__ import annotations

import re
import tomllib
from collections.abc import Sequence
from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath
import pytest
from test_first_order_odes import Answer, statuses

from incal.ir.build import num
from incal.ir.nodes import Expr, Sum, Sym
from incal.ir.subst import free_letters, substitute
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex

DATA = Path(__file__).parent.parent / "data" / "ode_series.toml"
ROWS = tomllib.loads(DATA.read_text())["ode"]
ORDER = re.compile(r" \+ O(?:\\left)?\((.*?)(?:\\right)?\)$")
VALUE = re.compile(r"(.+)\((-?[\d.]+)\) \\approx (-?[\d.]+)")
TERMS = 40
"""Of a full series: all places are closer than 0.06 to the place of the series."""
DIGITS = 60
RIGHT = mpmath.mpf(10) ** -34
MARGIN = 4
"""The next term is not yet the whole error at places that are not closer. (With a wrong
coefficient the error is at least 10 times larger.)"""


def about(row: dict[str, Any]) -> mpmath.mpf:
    q = Fraction(row.get("about", "0"))
    return mpmath.mpf(q.numerator) / q.denominator


class Formulas(Answer):
    """The printed formulas ``x = … \\text{ and } y = …``, with numbers for the letters."""

    def __init__(self, row: dict[str, Any], latex: str, conditions: list[Any]) -> None:
        *names, x = row["names"]
        first, *_ = parts = latex.split(r" \text{ and } ")
        nothing = {"answer": {"latex": first.split(" + O")[0]}, "conditions": conditions}
        super().__init__({**row, "names": [names[0], x]}, nothing)
        self.formulas: list[Expr] = []
        self.orders: list[Expr | None] = []
        for name, part in zip(names, parts, strict=True):
            left, right = part.split(" = ")
            assert left in {to_latex(Sym(name)), f"{to_latex(Sym(name))}({to_latex(self.x)})"}
            found = ORDER.search(right)
            self.orders.append(parse_latex(found.group(1)).expr if found else None)
            self.formulas.append(cut_off(parse_latex(ORDER.sub("", right)).expr))
        own = {s for f in self.formulas for s in free_letters(f)} - {self.x, *self.numbers}
        self.constants = sorted(own, key=lambda s: s.name)

    def values(self, at: mpmath.mpf, constants: Sequence[mpmath.mpf]) -> list[mpmath.mpf]:
        env = {self.x: at, **dict(zip(self.constants, constants, strict=True))}
        found = [self.value(f, env) for f in self.formulas]
        assert None not in found
        return found

    # -- a solution that was followed ----------------------------------------
    def errors(self, a: mpmath.mpf, run: Sequence[mpmath.mpf]) -> list[mpmath.mpf]:
        """The largest error of every formula, with the best constants for the first places."""
        step = len(self.formulas) + 1
        places = [run[i : i + step] for i in range(0, len(run), step)]
        many = len(self.constants)
        assert len(places) > many
        c = self.fitted(a, places[:many]) if many else []
        rows = [(self.values(a + t, c), wanted) for t, *wanted in places[many:]]
        return [max(abs(v[i] - w[i]) for v, w in rows) for i in range(len(self.formulas))]

    def fitted(self, a: mpmath.mpf, places: Sequence[Sequence[mpmath.mpf]]) -> list[mpmath.mpf]:
        """Newton's method; ``C = y(a)`` and ``C_2 = y'(a)`` are nearly known."""

        def gaps(c: Sequence[mpmath.mpf]) -> list[mpmath.mpf]:
            return [self.values(a + t, c)[0] - v for t, v, *_ in places]

        c = [places[0][1]]
        if len(places) > 1:
            (t0, v0, *_), (t1, v1, *_) = places[:2]
            c = [v0, (v1 - v0) / (t1 - t0), *(mpmath.mpf(1) for _ in places[2:])]
        tiny = mpmath.mpf(10) ** (-DIGITS // 2)
        for _ in range(12):
            base = gaps(c)
            columns = [
                [(v - w) / tiny for v, w in zip(gaps(moved), base, strict=True)]
                for moved in ([v + tiny * (i == j) for i, v in enumerate(c)] for j in range(len(c)))
            ]
            by = mpmath.lu_solve(mpmath.matrix(columns).T, mpmath.matrix(base))
            c = [v - by[i] for i, v in enumerate(c)]
            if max(map(abs, by)) < mpmath.mpf(10) ** (-DIGITS + 8) * (1 + max(map(abs, c))):
                break
        return c


def cut_off(e: Expr) -> Expr:
    """Every sum up to infinity with its first terms only."""
    sums = [n for _, n in e.walk() if isinstance(n, Sum)]
    return substitute(e, {n: replace(n, upper=num(TERMS)) for n in sums})


def assert_right(row: dict[str, Any], latex: str, conditions: list[Any]) -> None:
    answer = Formulas(row, latex, conditions)
    a = about(row)
    runs = [[mpmath.mpf(v) for v in run] for run in row["near"]]
    many = len(answer.formulas) + 1
    half = len(runs) // 2
    for far, close in zip(runs[:half], runs[half:], strict=True):
        assert all(answer.holds({answer.x: a + t}) for t in far[::many]), conditions
        pairs = zip(answer.errors(a, far), answer.errors(a, close), strict=True)
        for (one, two), order in zip(pairs, answer.orders, strict=True):
            if order is None:
                assert max(one, two) < RIGHT, latex
                continue
            # with y = 1 at the first place the constants grow: C(x - a)^r is about 1
            top = mpmath.mpf(row.get("exponents", ["0"])[0])
            at = [answer.value(order, {answer.x: a + t[0]}) for t in (far, close)]
            wanted = abs(at[1] / at[0]) * mpmath.mpf(10) ** top
            assert two <= MARGIN * wanted * one, latex


@pytest.mark.parametrize("row", ROWS, ids=[r["equation"] for r in ROWS])
def test_the_answer_has_the_solutions_found_by_numbers(row: dict[str, Any]) -> None:
    document = solve(row["equation"])
    # an integral on the way to a formula can come from one of the engines
    is_series = "O(" in document["answer"]["latex"] or r"\sum" in document["answer"]["latex"]
    assert document["status"] == "full_steps" or not is_series
    assert document["verification"]["status"] in {"passed", "numeric"}
    assert statuses(document["steps"]) <= {"passed", "numeric"}
    answer = document["answer"]
    with mpmath.workdps(DIGITS):
        for form in (answer, *answer["alt_forms"]):
            assert_right(row, form["latex"], document["conditions"])


FAR = [r for r in ROWS if "values" in r]


@pytest.mark.parametrize("row", FAR, ids=[r["equation"] for r in FAR])
def test_the_decimal_values_are_right_to_the_last_digit(row: dict[str, Any]) -> None:
    *names, _ = row["names"]
    step = len(names) + 1
    wanted = {
        (to_latex(Sym(name)), Fraction(row["values"][i])): Fraction(row["values"][i + j])
        for i in range(0, len(row["values"]), step)
        for j, name in enumerate(names, 1)
    }
    answer = solve(row["equation"])["answer"]
    if "O(" not in answer["latex"]:  # a formula has a value at every place
        return
    said = [VALUE.fullmatch(v["latex"]) for v in answer["values"]]
    assert len(said) >= 2
    for one in said:
        assert one is not None
        name, at, number = one.groups()
        last = Fraction(1, 10 ** len(number.partition(".")[2]))
        assert abs(Fraction(number) - wanted[name, Fraction(at)]) <= last / 2 * Fraction(1001, 1000)


@pytest.mark.parametrize(
    "equation", [r"y''=\frac{1}{y^3}+x", r"yy''-\frac{3}{2}(y')^2=-\frac{3}{y^3}"]
)
def test_a_condition_on_a_constant_is_said_once(equation: str) -> None:
    """``C_1 \\neq 0`` also says that ``C_1^3`` is not 0."""
    document = solve(equation)
    assert "O(" in document["answer"]["latex"]
    assert [c["latex"] for c in document["conditions"]] == [r"C_{1} \neq 0"]
