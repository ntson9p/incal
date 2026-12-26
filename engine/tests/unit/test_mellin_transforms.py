r"""Mellin transforms and inverse transforms of a textbook's kind (work package P5.16).

The numbers were found without the engine (``tools/mellin_references.py``, stored in
``tests/data/mellin_transforms.toml``): integrals ``\int_0^\infty x^{s-1}f(x)\,dx`` and the
strip in which they exist. The printed answer is read again and gives the same numbers, and
its conditions are the strip. For an inverse transform the printed function is integrated:
that gives ``F(s)`` back in the printed strip, and the strip is the whole strip in which the
integral exists."""

from __future__ import annotations

import importlib.util
import sys
import tomllib
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import mpmath
import pytest
import sympy

from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve

HOME = Path(__file__).parent.parent
DATA = tomllib.loads((HOME / "data" / "mellin_transforms.toml").read_text())
NEAR = sympy.Rational(1, 100)


def _tool() -> Any:
    name = "mellin_references"
    spec = importlib.util.spec_from_file_location(name, HOME.parent / "tools" / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


tool = _tool()


def statuses(steps: list[dict[str, Any]]) -> Iterator[str]:
    for step in steps:
        yield step["verification"]["status"]
        yield from statuses(step["children"])


def solved(row: dict[str, Any]) -> dict[str, Any]:
    """The document of a problem with full steps, each of them checked"""
    document = solve(row["problem"], row.get("task", "auto"))
    assert document["status"] == "full_steps", document["error"]
    assert set(statuses(document["steps"])) <= {"passed", "numeric"}
    return document


def holds(conditions: list[dict[str, str]], row: dict[str, Any], s: Any) -> bool:
    """The printed conditions, read again and looked at with numbers"""
    put = {n: sympy.Rational(x) for n, x in row.get("letters", {}).items()}
    for condition in conditions:
        latex = condition["latex"]
        claim = to_sympy(parse_latex(latex).expr)
        claim = claim.subs({x: {**put, "s": s}[x.name] for x in claim.free_symbols})
        assert claim in (sympy.true, sympy.false), latex
        if claim == sympy.false:
            return False
    return True


def is_strip(conditions: list[dict[str, str]], row: dict[str, Any], strip: list[Any]) -> None:
    """The conditions begin and end where the strip does."""
    for v, way in zip(map(mpmath.mpf, strip), (1, -1), strict=True):
        if mpmath.isinf(v):
            assert holds(conditions, row, -1000 * way)
            continue
        end = sympy.Rational(round(10000 * v), 10000)
        assert holds(conditions, row, end + way * NEAR), end
        assert not holds(conditions, row, end - way * NEAR), end


@pytest.mark.parametrize("row", DATA["transform"], ids=lambda r: r["problem"])
def test_the_answer_has_the_integrals_of_the_definition(row: dict[str, Any]) -> None:
    document = solved(row)
    values = row["values"]
    with mpmath.workdps(tool.DIGITS):
        answer = tool.numbered(tool.read(document["answer"]["latex"]), row)
        quick = sympy.lambdify(sympy.Symbol("s", real=True), answer, "mpmath")
        for s, value in zip(values[::2], values[1::2], strict=True):
            assert tool.close(mpmath.mpmathify(quick(mpmath.mpf(s))), mpmath.mpf(value)), s
    if "with" not in row:  # the strip depends on the unknown function
        is_strip(document["conditions"], row, row["strip"].split())


@pytest.mark.parametrize("row", DATA["inverse"], ids=lambda r: r["problem"])
def test_the_answer_has_the_given_transform(row: dict[str, Any]) -> None:
    document = solved(row)
    with mpmath.workdps(tool.DIGITS):
        goal = tool.goal_of(row)
        given = tool.numbered(to_sympy(goal.expr), row)
        image = sympy.lambdify(to_sympy(goal.var), given, "mpmath")
        answer = tool.numbered(tool.read_function(document["answer"]["latex"]), row)
        (x,) = answer.free_symbols
        f = tool.Function(answer, x, row)
        strip = tool.strip_of(f)
        for s in tool.places(strip):
            assert tool.close(tool.integral(f, s, strip), mpmath.mpmathify(image(s))), s
        if "with" not in row:
            is_strip(document["conditions"], row, [tool.end_of(v) for v in strip])


@pytest.mark.parametrize("row", DATA["none"], ids=lambda r: r["problem"])
def test_a_function_without_a_strip_has_no_transform(row: dict[str, Any]) -> None:
    document = solve(row["problem"])
    assert document["status"] == "unsolved"
    assert document["answer"] is None
    assert document["error"].startswith("There is no Mellin transform"), document["error"]
