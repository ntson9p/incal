r"""Laplace transforms of a textbook's kind (work package P5.15).

The references are values of the integral ``\int_{0^-}^\infty e^{-st}f(t)dt`` that were
found by quadrature, and the growth of ``f`` for large ``t``, without the engine
(``tools/laplace_references.py``, stored in ``tests/data/laplace.toml``). The printed answer
is read again: it has these values, and its condition ``s > a`` is the growth of ``f``."""

from __future__ import annotations

import tomllib
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import mpmath
import pytest
import sympy
from sympy.core.function import AppliedUndef

from incal.ir.nodes import Transform
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve

FILE = Path(__file__).parent.parent / "data" / "laplace.toml"
DATA = tomllib.loads(FILE.read_text())
CLOSE = mpmath.mpf(10) ** -9


def solved(row: dict[str, Any]) -> dict[str, Any]:
    """The document of a problem with full steps, each of them checked."""
    document = solve(row["problem"], row.get("task", "auto"))
    assert document["status"] == "full_steps", document
    assert set(statuses(document["steps"])) <= {"passed", "numeric"}
    return document


def statuses(steps: list[dict[str, Any]]) -> Iterator[str]:
    for step in steps:
        yield step["verification"]["status"]
        yield from statuses(step["children"])


def read(latex: str, var: str, row: dict[str, Any]) -> Any:
    """A printed answer as SymPy has it, with numbers for the letters and functions for the
    unknown ones; ``u(t-1)`` and ``Y(s)`` are read as they are next to a transform."""
    for name, (f, _) in row.get("with", {}).items():
        body = to_sympy(parse_latex(f).expr)
        for k in (2, 1, 0):  # y''(0)
            start = body.diff(*body.free_symbols, k).subs(dict.fromkeys(body.free_symbols, 0))
            latex = latex.replace(name + "'" * k + "(0)", f"({start})")
    around = r"\mathcal{L}\{%s\}" if var == "t" else r"\mathcal{L}^{-1}\{%s\}"
    goal = parse_latex(around % latex).expr
    assert isinstance(goal, Transform)
    return numbered(to_sympy(goal.expr), row)


def numbered(e: Any, row: dict[str, Any]) -> Any:
    letters = {n: sympy.Rational(x) for n, x in row.get("letters", {}).items()}
    letters["gamma"] = sympy.EulerGamma
    e = e.subs({x: letters[x.name] for x in e.free_symbols if x.name in letters})
    known: dict[str, Any] = {}
    for name, (f, image) in row.get("with", {}).items():
        known[name] = to_sympy(parse_latex(f).expr)
        known[name.capitalize()] = to_sympy(parse_latex(image).expr)
    for call in sorted(e.atoms(AppliedUndef), key=str):
        body = known[call.func.__name__]
        (var,) = body.free_symbols
        e = e.xreplace({call: body.subs(var, call.args[0])})
    return e.doit()


def number(e: Any, at: Any = 0) -> Any:
    """The value of ``e`` with the only letter that is left."""
    names = sorted(e.free_symbols, key=str)
    assert len(names) <= 1, names
    value = e.subs(dict.fromkeys(names, sympy.Rational(str(at))))
    return mpmath.mpf(str(sympy.re(sympy.N(value, 25))))


def close(a: Any, b: Any) -> bool:
    return bool(abs(a - b) <= CLOSE * max(1, abs(b)))


def bound_of(conditions: list[dict[str, Any]], var: str, row: dict[str, Any]) -> float:
    """The largest ``a`` of the conditions ``s > a``"""
    found = [-mpmath.inf]
    for c in conditions:
        for part in c["latex"].split(r"\text{ and }"):
            left, sign, right = part.partition(" > ")
            if sign and left.strip() == var:
                found.append(number(read(right, "s", row)))
    return float(max(found))


@pytest.mark.parametrize("row", DATA["transform"], ids=lambda r: r["problem"])
def test_the_answer_has_the_values_of_the_integral(row: dict[str, Any]) -> None:
    document = solved(row)
    (var,) = {
        n.target.name
        for _, n in parse_latex(row["problem"]).expr.walk()
        if isinstance(n, Transform)
    } or {"s"}
    answer = read(document["answer"]["latex"].rpartition(" = ")[2], "s", row)
    places = row["values"]
    for at, value in zip(places[::2], places[1::2], strict=True):
        assert close(number(answer, at), mpmath.mpf(value)), (at, value)
    if "with" in row and not document["conditions"]:
        return  # F(s) in the answer: the set is that of F
    assert bound_of(document["conditions"], var, row) == pytest.approx(float(row["from"]), abs=0.03)
