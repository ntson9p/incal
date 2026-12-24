r"""Taylor series and polynomials of a textbook's kind (work package P5.5):
their coefficients, and where the series is equal to the function, compared
with mpmath and SymPy (``tools/taylor_references.py``, stored in
``tests/data/taylor.toml``). Everything is read from the printed answer."""

from __future__ import annotations

import re
import tomllib
from pathlib import Path
from typing import Any

import mpmath
import pytest
import sympy

from incal.ir.nodes import Add, And, Eq, Expr, Ge, Gt, Int, Le, Lt, Ne, Sum, Sym
from incal.ir.subst import substitute
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify.evaluate import mp_value

DATA = Path(__file__).parent.parent / "data" / "taylor.toml"
ROWS = tomllib.loads(DATA.read_text())["taylor"]
SMALL = mpmath.mpf(10) ** -18
TERMS = 14


def source(row: dict[str, Any]) -> str:
    parts = [row["function"]]
    if "centre" in row:
        parts.append(f"x={row['centre']}")
    if "degree" in row:
        parts.append(f"n={row['degree']}")
    return r",\ ".join(parts)


def statuses(steps: list[Any]) -> set[str]:
    """The verification statuses of the steps, at every level."""
    out: set[str] = set()
    for s in steps:
        out.add(s["verification"]["status"])
        out |= statuses(s.get("children") or [])
    return out


def number(latex: str) -> mpmath.mpf:
    found = mp_value(parse_latex(latex).expr, {})
    assert found is not None
    return found


def written_out(e: Expr) -> Expr:
    """The first terms in place of every series."""
    if isinstance(e, Sum):
        first = e.lower
        assert isinstance(first, Int)
        terms = [
            substitute(e.expr, {e.var: Int(k)}) for k in range(first.value, first.value + TERMS)
        ]
        return Add(tuple(terms))
    kids = tuple(written_out(c) for c in e.children())
    return e if kids == e.children() else e.rebuild(kids)


def coefficients(e: Expr, x: Sym, a: Expr, many: int) -> list[mpmath.mpf]:
    """The coefficients of the powers of ``x - a``, found with SymPy."""
    h = sympy.Symbol("h")
    moved = to_sympy(written_out(e)).subs(sympy.Symbol("x", real=True), to_sympy(a) + h)
    p = sympy.Poly(sympy.expand(moved), h)
    return [mpmath.mpf(str(p.coeff_monomial(h**k).evalf(30))) for k in range(many)]


def holds(s: Expr, x: Sym, v: mpmath.mpf) -> bool:
    if isinstance(s, And):
        return all(holds(c, x, v) for c in s.items)
    assert isinstance(s, (Lt, Le, Gt, Ge, Eq, Ne)), s
    a, b = mp_value(s.lhs, {x: v}), mp_value(s.rhs, {x: v})
    if a is None or b is None:
        return False
    way = 0 if abs(a - b) < SMALL else mpmath.sign(a - b)
    told = {Lt: way < 0, Le: way <= 0, Gt: way > 0, Ge: way >= 0, Eq: way == 0, Ne: way != 0}
    return told[type(s)]


def ends(s: Expr, x: Sym) -> list[mpmath.mpf]:
    """The numbers with which the letter is compared."""
    if isinstance(s, And):
        return [e for c in s.items for e in ends(c, x)]
    assert isinstance(s, (Lt, Le, Gt, Ge, Eq, Ne))
    found = [mp_value(b, {}) for a, b in ((s.lhs, s.rhs), (s.rhs, s.lhs)) if a == x]
    return [v for v in found if v is not None]


def region(latex: str) -> Expr | None:
    """``-1 < x \\le 1,\\ x \\neq 0``; ``None`` for all numbers."""
    if latex == r"\text{for all } x":
        return None
    said = latex.removeprefix(r"\text{for }").strip()
    assert said != latex
    parts = [parse_latex(p).expr for p in said.split(r",\ ")]
    return parts[0] if len(parts) == 1 else And(tuple(parts))


@pytest.mark.parametrize("row", ROWS, ids=[source(r) for r in ROWS])
def test_the_answer_is_the_series_of_the_oracles(row: dict[str, Any]) -> None:
    x, a = Sym("x"), parse_latex(row.get("centre", "0")).expr
    with mpmath.workdps(30):
        doc = solve(source(row), task="taylor")
        assert doc["status"] == "full_steps", doc.get("error")
        assert doc["answer"] is not None
        assert statuses(doc["steps"]) <= {"passed", "numeric"}
        wanted = [mpmath.mpf(c) for c in row["coefficients"]]
        statement, _, where = doc["answer"]["latex"].partition(r";\ ")
        sides = statement.split(" = ")
        whole = row.get("series", True) and "degree" not in row
        assert whole is bool(where), "a series says where it holds, a polynomial does not"
        for side in sides[1:]:
            shown = side.removesuffix(r" + \cdots")
            found = coefficients(parse_latex(shown).expr, x, a, len(wanted))
            if shown != side:  # only the first terms are written out
                last = max(k for k, c in enumerate(found) if c) if any(found) else 0
                assert sum(1 for c in found if c) >= min(4, sum(1 for c in wanted if c))
                found, expected = found[: last + 1], wanted[: last + 1]
            elif not whole:
                found, expected = found[: len(wanted)], polynomial(wanted, row)
            else:
                expected = wanted
            for k, (one, other) in enumerate(zip(found, expected, strict=True)):
                assert abs(one - other) < SMALL * (1 + abs(other)), f"power {k} in {side}"
        if not whole:
            return
        said = region(where)
        looked = [number(e) for e in row.get("ends", [])]
        for e in ends(said, x) if said is not None else ():
            assert any(abs(e - v) < SMALL for v in looked), f"the end {e} is not looked at"
        for truth in ("holds", "fails"):
            for place in row.get(truth, []):
                claimed = said is None or holds(said, x, number(place))
                if place in row.get("apart", []):
                    assert sides[1].count(r"\sum") > 1
                    assert not claimed
                    continue
                assert claimed is (truth == "holds"), f"x = {place}: {truth}"


def polynomial(wanted: list[mpmath.mpf], row: dict[str, Any]) -> list[mpmath.mpf]:
    """The coefficients up to the degree that was asked for, or 5."""
    top = row.get("degree", 5)
    return [c if k <= top else mpmath.mpf(0) for k, c in enumerate(wanted)]


def test_the_references_cover_every_kind() -> None:
    kinds = re.compile(r"series = false|degree|centre|ends|fails")
    found = {k: sum(k.split(" ")[0] in r for r in ROWS) for k in kinds.pattern.split("|")}
    assert len(ROWS) > 300
    assert all(v >= 20 for v in found.values()), found
