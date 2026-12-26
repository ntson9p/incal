r"""What follows from the conditions of a question (``incal.verify.given``).

What is said to follow has to be right wherever the conditions hold: SymPy works both sides
out, exactly, at random fractions that satisfy them."""

from __future__ import annotations

import random
from collections.abc import Iterator

import pytest
import sympy

from incal.ir.nodes import Domain, Expr, Ge, Gt, Le, Lt, Sym
from incal.ir.subst import free_letters, substitute
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.present.latex import to_latex
from incal.verify.given import (
    edges,
    in_new_letters,
    inside,
    is_settled,
    never_together,
    one_by_one,
    signs,
    with_signs,
)

SETTLED = [
    ("a>0", r"a \ne 0", True),
    ("a>0", "a>0", True),
    ("a>0", "a<0", False),
    ("a>0", "a>1", None),
    ("a<0", "-a>0", True),
    ("a<0", "a>0", False),
    ("0<a", r"a \ne 0", True),
    ("0<a<1", "1-a>0", True),
    ("0<a<1", "a-1>0", False),
    ("0<a<1", "a^2-a<0", None),  # it holds, but that is not seen
    ("p>1", r"1-p \ne 0", True),
    ("p>1", "p-1>0", True),
    ("p>-1", r"p+1 \ne 0", True),
    ("p>-1", "p>0", None),
    ("b^2<4c", "4c-b^2>0", True),
    ("b^2<4c", "4c-b^2<0", False),
    ("b^2<4c", "c>0", True),
    ("b^2<4c", r"c \ne 0", True),
    ("b^2<4ac", r"a \ne 0", None),
    (r"a \ne 0", r"a \ne 0", True),
    (r"a \ne 0", r"2a \ne 0", True),
    (r"n \ne -1", r"n+1 \ne 0", True),
    (r"n \ne -1", r"-2n-2 \ne 0", True),
    (r"n \ne 0", r"n^2 \ne 0", True),
    (r"n \ne 0", r"n+1 \ne 0", None),  # so for n > 0, but not for -1
    (r"n \ne 0", r"n^2+n \ne 0", None),
    (r"n \ne 0", r"n \ne 1", None),
    (r"a \ne b", r"b-a \ne 0", True),
    (r"a \ne b", r"a+b \ne 0", None),
    (r"a \ne b", r"a^2-b^2 \ne 0", None),
    (r"a \ne 0", "a>0", None),
    (r"a \ge 0", "a>0", None),
    (r"a \ge 0", "a<0", False),
    (r"a \ge 2", "a>1", True),
    (r"a \ge 2", "a>0", True),
    (r"a \ge 2", r"a \ne 0", True),
    (r"a \le 0", "a>0", False),
]


def _items(latex: str) -> tuple[Expr, ...]:
    return one_by_one((parse_latex(latex).expr,))


def _places(conditions: tuple[Expr, ...], rng: random.Random) -> Iterator[dict[Expr, Expr]]:
    """Fractions for the letters where all of the conditions hold."""
    letters = sorted({s for c in conditions for s in free_letters(c)}, key=lambda s: s.name)
    found = 0
    for i in range(4000):
        size = (1, 3, 12)[i % 3]
        numbers = [rng.randint(-10 * size, 10 * size) for _ in letters]
        point = {to_sympy(s): sympy.Rational(n, 10) for s, n in zip(letters, numbers, strict=True)}
        if all(_holds(c, point) for c in conditions):
            found += 1
            yield point
        if found == 60:
            return


def _holds(c: Expr, point: dict[Expr, Expr]) -> bool:
    a, b = (to_sympy(side).subs(point) for side in c.children())
    if isinstance(c, Gt):
        return bool(a > b)
    if isinstance(c, Lt):
        return bool(a < b)
    if isinstance(c, Ge):
        return bool(a >= b)
    if isinstance(c, Le):
        return bool(a <= b)
    return bool(a != b)


@pytest.mark.parametrize(("given", "asked", "expected"), SETTLED)
def test_what_follows(given: str, asked: str, expected: bool | None) -> None:
    conditions = _items(given)
    (c,) = _items(asked)
    assert is_settled(c, conditions) is expected
    if expected is not None:
        places = list(_places(conditions, random.Random(f"{given}|{asked}")))
        assert len(places) > 20
        assert all(_holds(c, p) is expected for p in places)


SIDES = ("a", "b", "a+1", "a-2", "2a", "-a", "a^2", "a^2+a", "a^2-1", "ab", "a+b", "a-b", "a^2+b^2",
         "b^2-4a", "3-a", "a^2-2a+1", "ab+1")  # fmt: skip


@pytest.mark.parametrize("seed", range(12))
def test_what_follows_from_random_conditions(seed: int) -> None:
    rng = random.Random(f"given {seed}")

    def condition() -> Expr:
        relation = rng.choice(("<", ">", r"\le ", r"\ge ", r"\ne ", r"\ne "))
        (c,) = _items(f"{rng.choice(SIDES)}{relation}{rng.choice(('0', '0', '1', '-1', '3', 'b'))}")
        return c

    for _ in range(60):
        given = tuple(condition() for _ in range(rng.choice((1, 1, 2))))
        asked = condition()
        settled = is_settled(asked, given)
        if settled is not None:
            for point in _places(inside(given) if settled is False else given, rng):
                assert _holds(asked, point) is settled, (given, asked, point)


@pytest.mark.parametrize(
    ("conditions", "excluded"),
    [
        ("a>0, a<0", True),
        ("a>1, a<0", True),
        ("a>1, a<1", True),
        ("a>0, b<0", False),
        ("a>0, a<1", False),
        (r"a>0, a \ne 1", False),
        ("b^2<4c, c<0", True),
        ("b^2<4c, c>0", False),
    ],
)
def test_conditions_that_exclude_each_other(conditions: str, excluded: bool) -> None:
    items = one_by_one(parse_latex(conditions).expr.children())
    assert never_together(items) is excluded
    assert bool(list(_places(items, random.Random(conditions)))) is not excluded


def test_edges_and_inside() -> None:
    items = one_by_one(parse_latex(r"c \le 0, p \ge 1, a > 2").expr.children())
    assert [to_latex(c) for c in inside(items)] == ["c < 0", "p > 1", "a > 2"]
    assert [to_latex(c) for c in edges(items)] == [r"c \neq 0", r"p \neq 1"]


def test_letters_get_their_sign() -> None:
    items = one_by_one(parse_latex(r"a > 0, b < -1, 0 < r < 1, p > -1").expr.children())
    known = signs(items)
    assert {s.name: t.domain for s, t in known.items()} == {
        "a": Domain.POSITIVE,
        "b": Domain.NEGATIVE,
        "r": Domain.POSITIVE,
    }
    e = parse_latex(r"\int \frac{a}{x^2 + b}\,dx").expr
    typed = with_signs(e, known)
    assert to_latex(typed) == to_latex(e)
    assert {s.name: s.domain for s in free_letters(typed)}["b"] is Domain.NEGATIVE
    assert with_signs(typed, {t: s for s, t in known.items()}) == e


@pytest.mark.parametrize(
    "given", ["p>1", "0<a<1", "-1<r<1", "a>0, b>a", "c<0", "k<-2", "1<p<3, a>0", "b>a>0"]
)
def test_new_letters_reach_the_same_values(given: str) -> None:
    r"""``p = 1 + p_1``: for every positive ``p_1`` the conditions hold, and ``p_1`` can be
    found again from ``p``."""
    expr = parse_latex(given).expr
    items = one_by_one(expr.children() if "," in given else (expr,))
    letters = in_new_letters(items)
    rng = random.Random(given)
    new = sorted((s for s in letters.positive if isinstance(s, Sym)), key=lambda s: s.name)
    assert new
    for _ in range(30):
        point = {to_sympy(s): sympy.Rational(rng.randint(1, 90), rng.randint(1, 30)) for s in new}
        for c in items:
            assert _holds(substitute(c, letters.values), point)
        for more, meaning in letters.meaning.items():
            back = to_sympy(substitute(meaning, letters.values)).subs(point)
            assert sympy.simplify(back - point[to_sympy(more)]) == 0


def test_a_letter_that_is_left_alone() -> None:
    items = one_by_one(parse_latex(r"a > 0, x > 1").expr.children())
    x = Sym("x")
    letters = in_new_letters(items, leave=(x,))
    assert x not in letters.values
