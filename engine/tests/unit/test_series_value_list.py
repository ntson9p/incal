r"""Values of infinite sums and products of a textbook's kind (work package
P5.3), compared with SymPy and mpmath
(``tools/series_value_references.py``, stored in
``tests/data/series_values.toml``)."""

from __future__ import annotations

import tomllib
from pathlib import Path
from typing import Any

import mpmath
import pytest

from incal.ir.nodes import Approx
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify.evaluate import mp_value

DATA = Path(__file__).parent.parent / "data" / "series_values.toml"
ROWS = tomllib.loads(DATA.read_text())["series"]


def statuses(steps: list[Any]) -> set[str]:
    """The verification statuses of the steps, at every level."""
    out: set[str] = set()
    for s in steps:
        out.add(s["verification"]["status"])
        out |= statuses(s.get("children") or [])
    return out


def decimal(latex: str) -> str:
    """The rounded number at the end of ``… \\approx 1.6449``."""
    return latex.rpartition(r"\approx ")[2]


@pytest.mark.parametrize("row", ROWS, ids=[r["latex"] for r in ROWS])
def test_the_value_is_that_of_the_oracles_and_every_step_is_verified(row: dict[str, Any]) -> None:
    doc = solve(row["latex"])
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["answer"] is not None
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert statuses(doc["steps"]) <= {"passed", "numeric"}
    with mpmath.workdps(30):
        value = mpmath.mpf(row["value"])
        near = mpmath.mpf(10) ** -13 * max(1, abs(value))
        shown = [doc["answer"]["latex"], *(a["latex"] for a in doc["answer"]["alt_forms"])]
        decimals = [decimal(s) for s in shown if r"\approx" in s]
        if row.get("closed", True):
            answer = parse_latex(shown[0]).expr
            assert not isinstance(answer, Approx)
            assert r"\sum" not in shown[0]
            assert r"\prod" not in shown[0]
            found = mp_value(answer, {})
            assert found is not None
            assert abs(found - value) <= mpmath.mpf(10) ** -17 * max(1, abs(value))
        else:
            assert decimals, "no decimal"
        for d in decimals:
            digits = len(d.replace("-", "").replace(".", "").lstrip("0"))
            assert digits >= 4
            size = mpmath.floor(mpmath.log10(abs(value))) + 1 if value else 0
            assert abs(mpmath.mpf(d) - value) <= max(near, mpmath.mpf(10) ** (size - digits))
