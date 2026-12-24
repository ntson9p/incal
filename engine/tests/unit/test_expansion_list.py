r"""Laurent, Puiseux and asymptotic expansions of a textbook's kind (work package
P5.6): their coefficients, their ``O`` and the numbers for which they hold,
compared with mpmath (``tools/expansion_references.py``, stored in
``tests/data/expansions.toml``). Everything is read from the printed answer."""

from __future__ import annotations

import sys
import tomllib
from collections.abc import Callable
from itertools import pairwise
from pathlib import Path
from typing import Any

import mpmath
import pytest

ROOT = Path(__file__).parent.parent
sys.path.insert(0, str(ROOT.parent / "tools"))

import expansion_references as references  # noqa: E402

from incal.ir.nodes import (  # noqa: E402
    Add,
    And,
    Expr,
    Ge,
    Gt,
    Int,
    Le,
    Lt,
    Ne,
    Or,
    Sum,
    Sym,
)
from incal.ir.subst import substitute  # noqa: E402
from incal.oracle import to_sympy  # noqa: E402
from incal.parse import parse_latex  # noqa: E402
from incal.pipeline import solve  # noqa: E402

ROWS = tomllib.loads((ROOT / "data" / "expansions.toml").read_text())["expansion"]
TERMS = 20
"""The terms of a series that are written out for its coefficients."""
MANY = 120
"""The terms that are added up for its value."""
SMALL = mpmath.mpf(10) ** -25


def source(row: dict[str, Any]) -> str:
    x = row.get("variable", "x")
    parts = [row["function"]]
    if "centre" in row:
        parts.append(f"{x}={row['centre']}")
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


def written_out(e: Expr, many: int) -> Expr:
    """The first terms in place of every series."""
    if isinstance(e, Sum):
        assert isinstance(e.lower, Int)
        first = e.lower.value
        terms = [substitute(e.expr, {e.var: Int(k)}) for k in range(first, first + many)]
        return Add(tuple(terms))
    kids = tuple(written_out(c, many) for c in e.children())
    return e if kids == e.children() else e.rebuild(kids)


def function(e: Expr, x: Any) -> Callable[[Any], Any]:
    """The values of an expression, by SymPy's reading of it and mpmath."""
    read = references.named(to_sympy(e), x)
    return lambda v: references.value(read, x, v)


# -- the numbers for which it holds ----------------------------------------------------------------
def region(latex: str) -> Expr | None:
    """``-1 < x \\le 1,\\ x \\neq 0``; ``None`` for all numbers."""
    if latex.startswith(r"\text{for all }"):
        return None
    said = latex.removeprefix(r"\text{for }").strip()
    assert said != latex
    parts = []
    for part in said.split(r",\ "):
        either = [parse_latex(p).expr for p in part.split(r"\text{ or }")]
        parts.append(either[0] if len(either) == 1 else Or(tuple(either)))
    return parts[0] if len(parts) == 1 else And(tuple(parts))


def holds(s: Expr | None, x: Any, v: Any) -> bool:
    if s is None:
        return True
    if isinstance(s, And):
        return all(holds(c, x, v) for c in s.items)
    if isinstance(s, Or):
        return any(holds(c, x, v) for c in s.items)
    assert isinstance(s, (Lt, Le, Gt, Ge, Ne)), s
    gap = function(s.lhs, x)(v) - function(s.rhs, x)(v)
    way = 0 if abs(gap) < mpmath.mpf(10) ** -25 else mpmath.sign(gap)
    told = {Lt: way < 0, Le: way <= 0, Gt: way > 0, Ge: way >= 0, Ne: way != 0}
    return told[type(s)]


def ends(s: Expr | None, x: Any) -> list[Any]:
    """The numbers with which the letter is compared."""
    if isinstance(s, (And, Or)):
        return [e for c in s.items for e in ends(c, x)]
    if s is None:
        return []
    assert isinstance(s, (Lt, Le, Gt, Ge, Ne))
    found = []
    for a, b in ((s.lhs, s.rhs), (s.rhs, s.lhs)):
        if isinstance(a, Sym) and a.name == str(x):
            found.append(function(b, x)(None))
    return found


def looked_at(limits: list[Any], a: Any) -> list[Any]:
    """Numbers between the ends, and beyond them."""
    marks = sorted({*limits, a})
    out = [p + (q - p) * d for p, q in pairwise(marks) for d in (0.35, 0.6)]
    far = max((abs(m - a) for m in marks), default=0) or 1
    return [marks[0] - far * 1.5, marks[0] - far / 2, *out, marks[-1] + far / 2, marks[-1] + far]


def real(f: Callable[[Any], Any], v: Any) -> Any:
    """The value of a function, ``None`` without a real one."""
    try:
        found = f(v)
    except (ZeroDivisionError, ValueError, OverflowError):
        return None
    return found


def check_set(row: dict[str, Any], side: str, where: Expr | None, x: Any, a: Any) -> None:
    """The series, or the finite sum, has the value of the function exactly on
    the set, away from its ends; and the ends belong to it when the series
    has a sum there."""
    f = function(parse_latex(row["function"]).expr, x)
    read = parse_latex(side).expr
    total, less = (function(written_out(read, n), x) for n in (MANY, MANY - 7))
    for v in looked_at(ends(where, x), a):
        value, one, two = real(f, v), real(total, v), real(less, v)
        same = None not in (value, one, two)
        if same:
            last = abs(one - two)  # of terms that get smaller
            same = last < 0.01 * (1 + abs(value)) and abs(one - value) < 100 * last + 1e-12
        if any(abs(v - mpmath.mpf(w)) < SMALL for w in row.get("apart", [])):
            assert same and not holds(where, x, v)
            continue
        assert same is holds(where, x, v), f"{side} at {mpmath.nstr(v, 8)}"


# -- the terms -------------------------------------------------------------------------------------
def with_order(side: str) -> tuple[str, str | None]:
    """``x + 0`` and ``x + (x^3)`` for ``x + O(x^3)``."""
    start = side.find("O(")
    start = side.find(r"O\left(") if start < 0 else start
    if start < 0:
        return side, None
    inside = side.index("(", start) + 1
    depth, end = 1, inside
    while depth:
        depth += {"(": 1, ")": -1}.get(side[end], 0)
        end += 1
    size = side[inside : end - 1].removesuffix(r"\right")
    return f"{side[:start]}0{side[end:]}", f"{side[:start]}({size}){side[end:]}"


def check_terms(side: str, row: dict[str, Any], q: Any, at: list[list[Any]]) -> None:
    """The coefficients of the scale in one side of the answer."""
    begun = side.removesuffix(r" + \cdots")
    shown, order = with_order(begun)
    p = function(written_out(parse_latex(shown).expr, TERMS), q.x)
    scale = [lambda v, g=g: references.value(g, q.x, v) for g in q.every]
    found = references.fit(p, scale, at[0])[: len(q.scale)]
    wanted = [mpmath.mpf(c) for c in row["coefficients"]]
    if order is not None:
        size = function(parse_latex(order).expr, q.x)
        near, far = at[0][0], at[2][-1]
        ratios = [[abs(g(v) / (size(v) - p(v))) for v in (near, far)] for g in scale]
        wanted = [c if b > 2 * a else 0 for c, (a, b) in zip(wanted, ratios, strict=False)]
        assert any(wanted), "a term of the scale is larger than O"
    elif begun != side:  # only the first terms are written out
        kept = [k for k, c in enumerate(found) if abs(c) > SMALL]
        assert len(kept) >= min(4, len(wanted))
        wanted = [c if k <= kept[-1] else 0 for k, c in enumerate(wanted)]
    close = mpmath.mpf(10) ** (3 - row.get("digits", references.DIGITS))
    for k, (one, other) in enumerate(zip(found, wanted, strict=True)):
        assert abs(one - other) <= close * abs(other) + SMALL, f"{row['scale'][k]} in {side}"


def check_order(side: str, row: dict[str, Any], q: Any, *, both: bool) -> None:
    """``f`` minus the terms, divided by the size in ``O``, stays bounded, and
    does not tend to 0: a smaller ``O`` would be wrong."""
    shown, order = with_order(side)
    assert order is not None
    p, size = function(parse_latex(shown).expr, q.x), function(parse_latex(order).expr, q.x)
    if _is_exponential(q):
        mpmath.mp.dps *= 3  # the numbers below are larger than those of the references
    a = references.value(to_sympy(parse_latex(q.a).expr), q.x, None)
    for where in (q.where, "-") if both else (q.where,):
        if where in ("inf", "-inf"):
            sizes = [mpmath.mpf(40), mpmath.mpf(80)]
            if not _is_exponential(q):
                sizes = [mpmath.mpf(10) ** k for k in (40, 80)]
            near = [v if where == "inf" else -v for v in sizes]
        else:
            near = [a + int(f"{where}1") * mpmath.mpf(10) ** -k for k in (40, 80)]
        ratios = []
        for v in near:
            ratios.append(abs((references.value(q.f, q.x, v) - p(v)) / (size(v) - p(v))))
        assert ratios[1] <= 3 * ratios[0] + SMALL, f"O in {side} on the side {where}"
        assert ratios[1] >= ratios[0] / 3, f"a larger O than needed in {side}"


def _is_exponential(q: Any) -> bool:
    return any(g.has(references.sympy.exp) for g in q.every)


# -- the test --------------------------------------------------------------------------------------
@pytest.mark.parametrize("row", ROWS, ids=[source(r) for r in ROWS])
def test_the_answer_is_the_expansion_of_the_references(row: dict[str, Any]) -> None:
    doc = solve(source(row), task="series")
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["answer"] is not None
    assert statuses(doc["steps"]) <= {"passed", "numeric"}
    statement, _, valid = doc["answer"]["latex"].partition(r";\ ")
    sides = statement.split(" = ")[1:]
    assert row["series"] is statement.endswith(r"\cdots")
    q = references.read(row)
    with mpmath.workdps(references.START):
        at = references.numbers(q)
        for side in sides:
            check_terms(side, row, q, at)
        cut = with_order(sides[0])[1] is not None
        if cut:
            two = q.where == "+" and not valid and not row.get("centre", "0").endswith("^+")
            check_order(sides[0], row, q, both=two)
            return
    with mpmath.workdps(40):
        a = references.value(to_sympy(parse_latex(q.a).expr), q.x, None)
        check_set(row, sides[0], region(valid), q.x, a)
