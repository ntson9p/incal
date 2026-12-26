r"""Z transforms and inverse transforms of a textbook's kind (work package P5.16).

The stored numbers were found without the engine (``tools/z_transform_references.py``,
stored in ``tests/data/z_transforms.toml``): sums ``\sum x[n]z^{-n}`` added up term by term,
and elements ``x[n]`` from the integral over a circle. The printed answer is read again and
gives the same numbers, and its condition ``|z| > R`` begins at the circle where the sum
begins to exist."""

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
DATA = tomllib.loads((HOME / "data" / "z_transforms.toml").read_text())


def _tool() -> Any:
    name = "z_transform_references"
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
    """The document of a problem with full steps, each of them checked."""
    document = solve(row["problem"], row.get("task", "auto"))
    assert document["status"] == "full_steps", document["error"]
    assert set(statuses(document["steps"])) <= {"passed", "numeric"}
    return document


def holds(conditions: list[dict[str, str]], row: dict[str, Any], **at: Any) -> bool:
    """The printed conditions, read again and looked at with numbers"""
    put = {n: sympy.Rational(x) for n, x in row.get("letters", {}).items()}
    for condition in conditions:
        latex = condition["latex"]
        claim = to_sympy(parse_latex(latex).expr)
        claim = claim.subs({x: {**put, **at}[x.name] for x in claim.free_symbols})
        assert claim in (sympy.true, sympy.false), latex
        if claim == sympy.false:
            return False
    return True


@pytest.mark.parametrize("row", DATA["transform"], ids=lambda r: r["problem"])
def test_the_answer_has_the_sums_of_the_definition(row: dict[str, Any]) -> None:
    document = solved(row)
    values = row["values"]
    with mpmath.workdps(tool.DIGITS):
        answer = tool.numbered(tool.read(document["answer"]["latex"]), row, tool.read)
        quick = sympy.lambdify(sympy.Symbol("z", real=True), answer, "mpmath")
        for x, y, re, im in zip(*(values[k::4] for k in range(4)), strict=True):
            found = mpmath.mpmathify(quick(mpmath.mpc(x, y)))
            assert tool.close(found, mpmath.mpc(re, im)), (x, y, found)
    if "with" in row:
        return  # the region depends on the unknown sequence
    inner, *outer = (sympy.Rational(r) for r in row["radius"].split())
    conditions = document["conditions"]
    near = sympy.Rational(1, 50)
    assert holds(conditions, row, z=inner * (1 + near) or near)
    assert not inner or not holds(conditions, row, z=inner * (1 - near))
    for circle in outer:
        assert holds(conditions, row, z=circle * (1 - near) or 100)
        assert not circle or not holds(conditions, row, z=circle * (1 + near))


@pytest.mark.parametrize("row", DATA["inverse"], ids=lambda r: r["problem"])
def test_the_answer_has_the_elements_of_the_contour_integral(row: dict[str, Any]) -> None:
    document = solved(row)
    values = row["values"]
    with mpmath.workdps(tool.DIGITS):
        answer = tool.numbered(tool.read(document["answer"]["latex"]), row, tool.read)
        element = tool.members(answer, sympy.Symbol("n", integer=True))
        for n, value in zip(values[::2], values[1::2], strict=True):
            assert tool.close(element(int(n)), mpmath.mpf(value)), n


@pytest.mark.parametrize("row", DATA["none"], ids=lambda r: r["problem"])
def test_a_sequence_that_grows_too_fast_has_no_transform(row: dict[str, Any]) -> None:
    document = solve(row["problem"], row.get("task", "auto"))
    assert document["status"] == "unsolved"
    assert document["answer"] is None
    assert document["error"].startswith("There is no Z transform"), document["error"]
