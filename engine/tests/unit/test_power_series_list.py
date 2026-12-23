r"""Series with a letter of a textbook's kind (work package P5.4): where they
converge, and their sums as functions, compared with SymPy and mpmath at
single numbers (``tools/power_series_references.py``, stored in
``tests/data/power_series.toml``)."""

from __future__ import annotations

import re
import tomllib
from pathlib import Path
from typing import Any

import mpmath
import pytest

from incal.ir.nodes import And, Eq, Expr, Ge, Gt, Le, Lt, Ne, Or, Sym
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify.evaluate import mp_value

DATA = Path(__file__).parent.parent / "data" / "power_series.toml"
ROWS = tomllib.loads(DATA.read_text())["series"]
SMALL = mpmath.mpf(10) ** -22

Values = dict[Sym, mpmath.mpf]


def statuses(steps: list[Any]) -> set[str]:
    """The verification statuses of the steps, at every level."""
    out: set[str] = set()
    for s in steps:
        out.add(s["verification"]["status"])
        out |= statuses(s.get("children") or [])
    return out


def number(latex: str, values: Values) -> mpmath.mpf:
    found = mp_value(parse_latex(latex).expr, values)
    assert found is not None
    return found


def holds(s: Expr, values: Values) -> bool:
    """A statement about ``x`` at a number."""
    if isinstance(s, (And, Or)):
        return (all if isinstance(s, And) else any)(holds(c, values) for c in s.items)
    assert isinstance(s, (Lt, Le, Gt, Ge, Eq, Ne)), s
    a, b = mp_value(s.lhs, values), mp_value(s.rhs, values)
    if a is None or b is None or mpmath.im(a) != 0 or not mpmath.isfinite(a):
        return False
    way = 0 if abs(a - b) < SMALL else mpmath.sign(a - b)
    told = {Lt: way < 0, Le: way <= 0, Gt: way > 0, Ge: way >= 0, Eq: way == 0, Ne: way != 0}
    return told[type(s)]


def ends(s: Expr, x: Sym, values: Values) -> list[mpmath.mpf]:
    """The numbers with which the letter itself is compared."""
    if isinstance(s, (And, Or)):
        return [e for c in s.items for e in ends(c, x, values)]
    assert isinstance(s, (Lt, Le, Gt, Ge, Eq, Ne))
    sides = ((s.lhs, s.rhs), (s.rhs, s.lhs))
    found = [mp_value(b, values) for a, b in sides if a == x and b.free_of(x)]
    return [v for v in found if v is not None]


def read(row: dict[str, Any]) -> tuple[Sym, Values]:
    values = {Sym(k): number(v, {}) for k, v in row.get("letters", {}).items()}
    return Sym(row.get("variable", "x")), values


def check_region(claimed: Expr, row: dict[str, Any]) -> None:
    """The statement at every number of the row, and its ends."""
    x, values = read(row)
    looked = [number(e, values) for e in row["ends"]]
    for e in ends(claimed, x, values):
        assert any(abs(e - v) < SMALL for v in looked), f"the end {e} is not looked at"
    for truth in ("converges", "diverges"):
        for place in row[truth]:
            at = {**values, x: number(place, values)}
            assert holds(claimed, at) is (truth == "converges"), f"x = {place}: {truth}"


def statement(latex: str) -> Expr:
    """``-2 < x < -1 \\text{ or } x \\ge 1``; the input reads no words."""
    parts = [p.strip() for p in latex.split(r"\text{ or }")]
    read = [parse_latex(p.removeprefix(r"\left(").removesuffix(r"\right)")).expr for p in parts]
    return read[0] if len(read) == 1 else Or(tuple(read))


def claims(latex: str) -> dict[str, str]:
    """The kind of each part of the answer, with what is said after it."""
    out = {}
    for part in latex.split(r";\ "):
        found = CLAIM.fullmatch(part)
        assert found is not None, part
        out[found[1]] = found[2].strip()
    return out


CLAIM = re.compile(
    r"\\text\{(converges for all|converges only for|converges for|radius of convergence:) \}(.*)"
)


@pytest.mark.parametrize("row", ROWS, ids=[r["latex"] for r in ROWS])
def test_the_series_converges_where_the_oracles_say_so(row: dict[str, Any]) -> None:
    with mpmath.workdps(30):
        doc = solve(row["latex"], task="convergence")
        assert doc["status"] == "full_steps", doc.get("error")
        assert doc["answer"] is not None
        assert statuses(doc["steps"]) <= {"passed", "numeric"}
        if doc["answer"]["latex"] == r"\text{diverges}":
            assert not row["converges"]
            return
        found = claims(doc["answer"]["latex"])
        _x, values = read(row)
        if "converges for all" in found:
            assert not row["diverges"]
            return
        (claim,) = (c for k, c in found.items() if k.startswith("converges"))
        check_region(statement(claim), row)
        radius = found.get("radius of convergence:")
        if radius is not None:
            size = number(radius, values)
            looked = [number(e, values) for e in row["ends"]]
            assert abs(2 * size - (max(looked) - min(looked))) < SMALL


@pytest.mark.parametrize("row", ROWS, ids=[r["latex"] for r in ROWS])
def test_the_sum_is_the_function_of_the_oracles(row: dict[str, Any]) -> None:
    with mpmath.workdps(30):
        doc = solve(row["latex"])
        assert doc["status"] == "full_steps", doc.get("error")
        assert doc["answer"] is not None
        assert statuses(doc["steps"]) <= {"passed", "numeric"}
        if not row.get("function", True):
            answer = doc["answer"]["latex"]
            assert answer == r"\text{diverges}" or claims(answer)
            return
        x, values = read(row)
        f = parse_latex(doc["answer"]["latex"]).expr
        where = [statement(c["latex"]) for c in doc["conditions"]]
        about = And(tuple(where)) if len(where) > 1 else next(iter(where), None)
        beside = doc["answer"].get("note") or ""
        looked = 0
        for place, value in row["values"].items():
            at = {**values, x: number(place, values)}
            if about is not None and not holds(about, at):
                assert beside, f"nothing is said about x = {place}"
                continue
            looked += 1
            found, expected = mp_value(f, at), mpmath.mpf(value)
            assert found is not None
            assert abs(found - expected) < mpmath.mpf(10) ** -15 * (1 + abs(expected)), place
        assert looked >= 2
        for place in row["diverges"]:
            at = {**values, x: number(place, values)}
            assert about is not None, place
            assert not holds(about, at), place
