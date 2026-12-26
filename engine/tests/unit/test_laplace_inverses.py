r"""Inverse Laplace transforms of a textbook's kind (work package P5.15).

The references are values of the function that the transform belongs to, found by numerical
inversion along two paths, and its impulses, without the engine
(``tools/laplace_references.py``, stored in ``tests/data/laplace.toml``). The printed answer
is read again and has these values."""

from __future__ import annotations

from typing import Any

import mpmath
import pytest
import sympy
from test_laplace_transforms import DATA, close, number, read, solved


def split(answer: Any) -> tuple[Any, dict[tuple[float, int], float]]:
    """The answer without its impulses, and ``{(a, q): c}`` for ``c\\delta^{(q)}(t-a)``"""
    rest, found = [], {}
    for term in sympy.Add.make_args(sympy.expand(answer)):
        deltas = [x for x in sympy.Mul.make_args(term) if isinstance(x, sympy.DiracDelta)]
        if not deltas:
            rest.append(term)
            continue
        (delta,) = deltas
        (t,) = delta.free_symbols
        assert delta.args[0].diff(t) == 1
        order = int(delta.args[1]) if len(delta.args) > 1 else 0
        found[round(float(t - delta.args[0]), 9), order] = float(term / delta)
    return sympy.Add(*rest), found


@pytest.mark.parametrize("row", DATA["inverse"], ids=lambda r: r["problem"])
def test_the_answer_has_the_values_of_the_function(row: dict[str, Any]) -> None:
    latex = solved(row)["answer"]["latex"].rpartition(" = ")[2]
    answer, impulses = split(read(latex, "t", row))
    said = row.get("impulses", [])
    wanted = {
        (round(float(a), 9), int(q)): float(c)
        for a, q, c in zip(said[::3], said[1::3], said[2::3], strict=True)
    }
    assert impulses == pytest.approx(wanted)
    places = row["values"]
    for at, value in zip(places[::2], places[1::2], strict=True):
        assert close(number(answer, at), mpmath.mpf(value)), (at, value)
