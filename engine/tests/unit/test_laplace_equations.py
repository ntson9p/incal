r"""Differential and integral equations solved with the Laplace transform, of a textbook's
kind (work package P5.15).

The references are solutions that were followed in ``t`` by numbers, without a transform and
without the engine (``tools/followed_equations.py``, stored in ``tests/data/laplace.toml``).
The printed answer is read again; for each of these solutions some constants put it through
all the places, which are more than there can be constants."""

from __future__ import annotations

import re
from typing import Any

import mpmath
import pytest
from test_laplace_inverses import split
from test_laplace_transforms import DATA, close, number, read, solved


def formulas(row: dict[str, Any], latex: str) -> list[Any]:
    """The right sides of ``x = ... \text{ and } y = ...``, without impulses"""
    parts = [p.partition(" = ")[2] for p in latex.split(r"\text{ and }")]
    return [split(read(p, "t", row))[0] for p in parts]


def constants_of(found: list[Any]) -> list[Any]:
    names = {x for f in found for x in f.free_symbols if re.fullmatch(r"C(_\{?\d\}?)?", x.name)}
    return sorted(names, key=str)


@pytest.mark.parametrize("row", DATA["equation"], ids=lambda r: r["problem"])
def test_the_answer_is_the_solution_that_was_followed(row: dict[str, Any]) -> None:
    found = formulas(row, solved(row)["answer"]["latex"])
    constants = constants_of(found)
    size = len(found) + 1
    for run in row["runs"]:
        wanted = [
            (f, run[i], mpmath.mpf(run[i + 1 + j]))
            for i in range(0, len(run), size)
            for j, f in enumerate(found)
        ]
        assert len(wanted) > len(constants)
        zero = dict.fromkeys(constants, 0)
        base = [number(f.subs(zero), at) for f, at, _ in wanted]
        units = [
            [number(f.subs({**zero, c: 1}), at) - b for c in constants]
            for (f, at, _), b in zip(wanted, base, strict=True)
        ]
        given = [mpmath.mpf(0)] * len(constants)
        if constants:  # least squares: the answer is linear in the constants
            right = mpmath.matrix([y - b for (_, _, y), b in zip(wanted, base, strict=True)])
            given = list(mpmath.lu_solve(mpmath.matrix(units), right))
        for (_, at, y), b, row_ in zip(wanted, base, units, strict=True):
            value = b + sum(c * u for c, u in zip(given, row_, strict=True))
            assert close(value, y), (at, value, y)


def test_two_runs_need_constants() -> None:
    """Without values at the start the answer has a constant for each of them."""
    row = next(r for r in DATA["equation"] if len(r["runs"]) == 2)
    assert constants_of(formulas(row, solved(row)["answer"]["latex"]))
