r"""Systems of two differential equations, of a textbook's kind: linear ones (work package
P5.12), and others in which a function stays at its starting value (P5.13).

The references are solutions that were followed by numbers, without the engine
(``tools/ode_system_references.py``, stored in ``tests/data/ode_systems.toml``), and how many
constants all solutions together have. Everything is read from the printed answer: it has
this number of constants, and for each of these solutions some constants put both formulas
through all its places."""

from __future__ import annotations

import tomllib
from pathlib import Path
from typing import Any

import mpmath
import pytest
from test_first_order_odes import Answer, statuses

from incal.ir.nodes import Expr, Sym
from incal.ir.subst import free_letters
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex

DATA = Path(__file__).parent.parent / "data" / "ode_systems.toml"
ROWS = tomllib.loads(DATA.read_text())["ode"]
CLOSE = mpmath.mpf(10) ** -7


class Pair(Answer):
    """The printed formulas ``x = … \\text{ and } y = …``, with numbers for the letters."""

    def __init__(self, row: dict[str, Any], document: dict[str, Any]) -> None:
        *names, x = row["names"]
        first, second = document["answer"]["latex"].split(r" \text{ and } ")
        super().__init__({**row, "names": [names[0], x]}, {**document, "answer": {"latex": first}})
        self.formulas: list[Expr] = []
        for name, part in zip(names, (first, second), strict=True):
            left, right = part.split(" = ")
            assert left in (to_latex(Sym(name)), f"{name}({to_latex(self.x)})")
            self.formulas.append(parse_latex(right).expr)
        own = {s for f in self.formulas for s in free_letters(f)} - {self.x, *self.numbers}
        self.constants = sorted(own, key=lambda s: s.name)

    def values(self, at: mpmath.mpf, constants: list[int]) -> list[mpmath.mpf]:
        env = {self.x: at, **dict(zip(self.constants, map(mpmath.mpf, constants), strict=True))}
        found = [self.value(f, env) for f in self.formulas]
        assert None not in found
        return found

    def goes_through(self, run: list[mpmath.mpf]) -> bool:
        """The formulas are linear in the constants: the best ones for all the places have to
        be right at every place."""
        many = range(len(self.constants))
        rows, right = [], []
        for at, *wanted in zip(run[::3], run[1::3], run[2::3], strict=True):
            base = self.values(at, [0 for _ in many])
            units = [self.values(at, [int(i == j) for j in many]) for i in many]
            rows += [[u[k] - base[k] for u in units] for k in (0, 1)]
            right += [w - b for w, b in zip(wanted, base, strict=True)]
        assert len(rows) >= len(self.constants) + 4
        found = mpmath.lu_solve(mpmath.matrix(rows), mpmath.matrix(right)) if many else []
        gaps = [
            abs(mpmath.fdot(row, found) - b) / (1 + abs(b))
            for row, b in zip(rows, right, strict=True)
        ]
        return bool(max(gaps) < CLOSE)


@pytest.mark.parametrize("row", ROWS, ids=[r["equation"] for r in ROWS])
def test_the_answer_has_the_solutions_found_by_numbers(row: dict[str, Any]) -> None:
    document = solve(row["equation"])
    assert document["status"] == "full_steps"
    assert document["verification"] is not None
    assert document["verification"]["status"] in {"passed", "numeric"}
    assert statuses(document["steps"]) <= {"passed", "numeric"}
    assert document["answer"] is not None
    if row.get("solutions") == "none":
        assert document["answer"]["latex"].endswith(r"\in \varnothing")
        return
    with mpmath.workdps(30):
        answer = Pair(row, document)
        assert len(answer.constants) == row["free"]
        checked = 0
        for run in row["runs"]:
            numbers = [mpmath.mpf(v) for v in run]
            if all(answer.holds({answer.x: at}) for at in numbers[::3]):
                assert answer.goes_through(numbers), run
                checked += 1
        assert checked >= 1  # an answer can be for t > 0
        for at, end, side in _ends(row):
            near = mpmath.mpf(10) ** -3
            far = at + 5 * side if mpmath.isinf(end) else end - side * near
            assert answer.holds({answer.x: far}), row["ends"]
            if mpmath.isfinite(end):
                assert not answer.holds({answer.x: end + side * near}), row["ends"]


def _ends(row: dict[str, Any]) -> list[tuple[mpmath.mpf, mpmath.mpf, int]]:
    start = mpmath.mpf(row["runs"][0][0])
    ends = [mpmath.mpf(e) for e in row.get("ends", [])]
    return [(start, end, side) for end, side in zip(ends, (-1, 1), strict=False)]


FORMS: list[tuple[str, str, list[str]]] = [
    (
        r"x'=y,\ y'=-x",
        r"x = C_{1}\cos t + C_{2}\sin t \text{ and } y = C_{2}\cos t - C_{1}\sin t",
        [],
    ),
    (
        r"\begin{cases}x_1'=x_1+x_2\\x_2'=4x_1+x_2\end{cases}",
        r"x_{1} = C_{1}e^{-t} + C_{2}e^{3t} \text{ and } "
        r"x_{2} = -2C_{1}e^{-t} + 2C_{2}e^{3t}",
        [],
    ),
    (r"f'=g,\ g'=-f,\ f(0)=0,\ g(0)=1", r"f(x) = \sin x \text{ and } g(x) = \cos x", []),
    (
        r"x'=y,\ y'=\frac{2x}{t^2},\ x(-1)=1,\ y(-1)=1",
        r"x = -\frac{1}{t} \text{ and } y = \frac{1}{t^{2}}",
        ["t < 0"],
    ),
    (
        r"x'=y,\ y'=-x,\ x(0)=1",
        r"x = C_{2}\sin t + \cos t \text{ and } y = C_{2}\cos t - \sin t",
        [],
    ),
    (r"x'=y,\ y'=-x,\ x(0)=1,\ x(\pi)=1", r"(x, y) \in \varnothing", []),
    # the constants in front of the sine and the cosine, and one bracket for the rest
    (
        r"x'=2x-5y-\cos t,\ y'=x-2y+\sin t",
        r"x = (2C_{1} + C_{2})\cos t + (2C_{2} - C_{1})\sin t + (2t + 1)\cos t - (t + 1)\sin t"
        r" \text{ and } y = C_{1}\cos t + C_{2}\sin t + t\cos t",
        [],
    ),
    # powers of |t|, without the bars for t > 0
    (
        r"2tx'=x-y,\ 2ty'=x+y",
        r"x = \sqrt{\left|t\right|}\left(C_{1}\cos\left(\frac{\ln \left|t\right|}{2}\right) + "
        r"C_{2}\sin\left(\frac{\ln \left|t\right|}{2}\right)\right) \text{ and } "
        r"y = \sqrt{\left|t\right|}\left(C_{1}\sin\left(\frac{\ln \left|t\right|}{2}\right) - "
        r"C_{2}\cos\left(\frac{\ln \left|t\right|}{2}\right)\right)",
        [],
    ),
    (
        r"tx'=x-y,\ ty'=x+y,\ x(1)=1,\ y(1)=0",
        r"x = t\cos(\ln t) \text{ and } y = t\sin(\ln t)",
        ["t > 0"],
    ),
    (
        r"x'=-\omega y,\ y'=\omega x,\ x(0)=A,\ y(0)=0",
        r"x = A\cos(\omega t) \text{ and } y = A\sin(\omega t)",
        [r"\omega \neq 0"],
    ),
    # functions that stay at their starting values
    (r"x'=x-xy,\ y'=xy-y,\ x(0)=1,\ y(0)=1", r"x = 1 \text{ and } y = 1", []),
    (r"x'=x-xy,\ y'=xy-y,\ x(0)=2,\ y(0)=0", r"x = 2e^{t} \text{ and } y = 0", []),
    (
        r"x'=ax-bxy,\ y'=dxy-cy,\ x(0)=\frac{c}{d},\ y(0)=\frac{a}{b}",
        r"x = \frac{c}{d} \text{ and } y = \frac{a}{b}",
        [],
    ),
    (
        r"x'=x^2+y,\ y'=xy,\ x(0)=1,\ y(0)=0",
        r"x = \frac{1}{1 - t} \text{ and } y = 0",
        ["t < 1"],
    ),
]


@pytest.mark.parametrize(("equation", "answer", "where"), FORMS, ids=[f[0] for f in FORMS])
def test_the_form_of_the_answer(equation: str, answer: str, where: list[str]) -> None:
    """The forms are decisions about the product (ADR-0020 §4). That they are right is in the
    test above: these systems are in its list."""
    assert equation in {r["equation"] for r in ROWS}
    document = solve(equation)
    assert document["answer"] is not None
    assert document["answer"]["latex"] == answer
    assert [c["latex"] for c in document["conditions"]] == where


@pytest.mark.parametrize(
    ("equation", "key"),
    [
        (r"x'=x-xy,\ y'=xy-y", "ode-system-nonlinear"),
        (r"x'=\sin y,\ y'=x", "ode-system-nonlinear"),
        # x = y = 0 is a solution here, and x = t^3/36 with y = t^4/144 is another one
        (r"x'=\sqrt{y},\ y'=x,\ x(0)=0,\ y(0)=0", "ode-system-nonlinear"),
        (r"x'+y'=1,\ 2x'+2y'=2", "ode-system-dependent"),
        (r"x'+y=1,\ x''+y'=0", "ode-system-dependent"),
        (r"tx'=x+y,\ ty'=x+y,\ x(0)=1,\ y(0)=2", "ode-values-not-used"),
        (r"x'=y,\ y'=e^{t^2}x", "ode-no-formula"),
    ],
)
def test_a_system_without_an_answer_says_why(equation: str, key: str) -> None:
    document = solve(equation)
    assert document["status"] == "unsolved"
    assert document["error_key"] == key


@pytest.mark.parametrize(
    ("equation", "key", "constants"),
    [
        (r"x'=y,\ y'=-x", "ode-several-constants", ["C_{1}", "C_{2}"]),
        (r"x'+y'=x,\ x'+y'=y", "ode-one-constant", ["C"]),
        (r"x'=y,\ y'=-x,\ x(0)=1", "ode-any-constant", ["C_{2}"]),
        (r"x'=y,\ y'=-x,\ x(0)=1,\ y(0)=0", None, []),
    ],
)
def test_the_answer_says_which_letters_are_constants(
    equation: str, key: str | None, constants: list[str]
) -> None:
    answer = solve(equation)["answer"]
    assert answer is not None
    assert answer.get("note_key") == key
    assert all(c in (answer.get("note") or "") for c in constants)


def test_a_step_that_an_engine_found_is_a_gap() -> None:
    """The integral of ``\\sqrt{|t|}/t^2`` has no steps, so the solution has not all of them."""
    document = solve(r"2tx'=x,\ ty'=x+y")
    assert document["status"] == "partial_steps"
    assert statuses(document["steps"]) <= {"passed", "numeric"}


def test_the_list_is_long_enough() -> None:
    assert len(ROWS) >= 125
    assert sum(r.get("solutions") == "none" for r in ROWS) >= 4
    assert sum("ends" in r for r in ROWS) >= 12
