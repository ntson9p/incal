r"""Fourier transforms and inverse transforms of a textbook's kind (work package P5.16).

An answer with impulses or poles has no values to compare, so it is weighed with a bell
curve: ``\int F(\omega)e^{-(\omega-c)^2/2}d\omega`` is a number for every generalized
function. The stored numbers were found from the function alone, without the engine
(``tools/fourier_transform_references.py``, stored in ``tests/data/fourier_transforms.toml``).
The printed answer is read again and gives the same numbers."""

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

from incal.ir.nodes import Transform
from incal.ir.transforms import opposite
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve

HOME = Path(__file__).parent.parent
DATA = tomllib.loads((HOME / "data" / "fourier_transforms.toml").read_text())


def _tool() -> Any:
    name = "fourier_transform_references"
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
    assert document["status"] == "full_steps", document
    assert set(statuses(document["steps"])) <= {"passed", "numeric"}
    return document


def read(latex: str, goal: Transform, row: dict[str, Any]) -> tuple[Any, Any]:
    """A printed answer as SymPy has it, with numbers for the letters, and its variable"""
    latex = latex.removeprefix("y = ")
    found = parse_latex(latex, task=opposite(goal.kind)).expr
    assert isinstance(goal.target, type(goal.var))
    return tool.numbered(to_sympy(found), row), sympy.Symbol(goal.target.name, real=True)


@pytest.mark.parametrize("row", DATA["transform"], ids=lambda r: r["problem"])
def test_the_answer_has_the_weighed_numbers_of_the_function(row: dict[str, Any]) -> None:
    document = solved(row)
    goal = tool.goal_of(row)
    values = row["values"]
    with mpmath.workdps(tool.DIGITS):
        answer, y = read(document["answer"]["latex"], goal, row)
        for place, re, im in zip(values[::3], values[1::3], values[2::3], strict=True):
            found = tool.of_transform(answer, y, mpmath.mpf(place))
            assert tool.close(found, mpmath.mpc(mpmath.mpf(re), mpmath.mpf(im))), (place, found)


@pytest.mark.parametrize("row", DATA["none"], ids=lambda r: r["problem"])
def test_a_function_that_grows_has_no_transform(row: dict[str, Any]) -> None:
    document = solve(row["problem"], row.get("task", "auto"))
    assert document["status"] == "unsolved"
    assert document["answer"] is None
    assert document["error"].startswith("There is no Fourier transform")
