r"""Inverse Mellin transforms of a textbook's kind (work package P5.16), from the list
``tests/data/mellin_transforms.toml``.

The printed function is integrated by the reference tool (``tools/mellin_references.py``): that
gives ``F(s)`` back in the printed strip, and the strip is the whole strip in which the integral
exists."""

from __future__ import annotations

from typing import Any

import mpmath
import pytest
import sympy
from test_mellin_transforms import DATA, is_strip, solved, tool

from incal.oracle import to_sympy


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
