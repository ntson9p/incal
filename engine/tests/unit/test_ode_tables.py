"""Euler's method, the improved Euler method and the Runge–Kutta method (ADR-0020 §2, P5.13).

The values are compared with those of Maxima's ``rk`` and with the methods done again here from
their definitions; the error falls with the step size as fast as the theory says. Every
number in a solution is changed once, and the verifier must refuse each change."""

import re
from collections.abc import Iterator
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import mpmath
import pytest

from incal import pipeline_ode_tables
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.nodes import Dec, Expr, Int, Table
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.messages import Bundle
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router import route
from incal.router.problem import RouteError
from incal.solvers.iteration import odes as solver
from incal.verify.ode_tables import value_of_solution, verify_table

TASKS = ("euler", "improved_euler", "runge_kutta")
MESSAGES = Path(pipeline_ode_tables.__file__).parent / "locales" / "en" / "odes_tables.ftl"

# (f, x_0, y_0, end, steps, the value of Maxima 5.46 ``rk(f, y, y_0, [x, x_0, end, h])``)
MAXIMA = [
    (r"x+y", "0", "1", "0.5", 5, "1.797441277193677"),
    (r"\sin(xy)", "0", "1", "1", 10, "1.534098534791221"),
    (r"x^2+y^2", "0", "0", "1", 10, "0.3502337418314096"),
    (r"x-2xy", "1", "1.41421356", "2", 4, "0.5464919852463738"),
    (r"\frac{x-y}{x+y}", "1", "2", "3", 10, "2.000000306673013"),
    (r"\ln(x+y)", "1", "1", "1.5", 5, "1.446364727319199"),
    (r"0.2y\left(1-\frac{y}{50}\right)", "0", "10", "10", 20, "32.43927972260337"),
    (r"-\sqrt{y}", "0", "4", "1", 5, "2.25000046951592"),
    (r"e^{-xy}", "0", "0", "1", 4, "0.7738747863653847"),
    (r"\cos x-y\tan x", "0", "1", "1", 10, "1.080599868184589"),
    (r"y-x^2+1", "0", "0.5", "2", 10, "5.305363000692653"),
    (r"2xy", "1", "1", "1.5", 5, "3.49021063637295"),
]

# (the question, f as SymPy reads it, x_0, y_0, end, steps)
OTHERS = [
    (r"y'=x+y,\ y(0)=1,\ h=0.1,\ y(0.5)", "x+y", "0", "1", "0.5", 5),
    (r"y'+2xy=x,\ y(1)=2,\ y(0.5),\ n=5", "x-2xy", "1", "2", "0.5", 5),
    (r"y'=\sin x,\ y(0)=1,\ y(\pi),\ n=8", r"\sin x", "0", "1", r"\pi", 8),
    (r"\frac{dP}{dt}=0.2P,\ P(0)=\sqrt{2},\ h=0.25,\ P(2)", "0.2y", "0", r"\sqrt{2}", "2", 8),
    (r"y'=\frac{y}{x},\ y(-2)=-3,\ h=0.25,\ y(-1)", r"\frac{y}{x}", "-2", "-3", "-1", 4),
    (r"xy'=y^2-x,\ y(1)=0.5,\ h=\frac{1}{3},\ y(3)", r"\frac{y^2-x}{x}", "1", "0.5", "3", 6),
    (r"dy=(x^2-y)dx,\ y(0)=1,\ h=0.05,\ y(1)", "x^2-y", "0", "1", "1", 20),
    (r"\frac{d}{dx}(xy)=x,\ y(1)=1,\ h=0.1,\ y(1.5)", r"1-\frac{y}{x}", "1", "1", "1.5", 5),
]


def _number(latex: str) -> mpmath.mpf:
    value = to_sympy(parse_latex(latex).expr).evalf(40)
    return mpmath.mpf(str(value))


def _rows(doc: SolutionDoc) -> list[tuple[Fraction, Fraction]]:
    """``n`` and ``y_n`` of the table"""
    (table,) = [s["after"] for s in doc["steps"] if s["rule_id"] == "num.ode_table"]
    lines = table.partition(r"\hline")[2].partition(r"\end")[0].split(r"\\")
    cells = [[c.strip() for c in line.split("&")] for line in lines]
    return [(Fraction(n), Fraction(y)) for n, _, y in cells]


def _done_again(task: str, f: str, start: list[str], count: int) -> list[mpmath.mpf]:
    """The method from its definition, without rounding on the way"""
    x0, y0, end = map(_number, start)
    rule = to_sympy(parse_latex(f).expr)
    names = {s.name: s for s in rule.free_symbols}

    def slope(x: mpmath.mpf, y: mpmath.mpf) -> mpmath.mpf:
        at = {names[k]: v for k, v in (("x", x), ("y", y)) if k in names}
        return mpmath.mpf(str(rule.subs({s: str(v) for s, v in at.items()}).evalf(30)))

    h, y, out = (end - x0) / count, y0, [y0]
    for i in range(count):
        x = x0 + i * h
        k1 = slope(x, y)
        if task == "euler":
            y += h * k1
        elif task == "improved_euler":
            y += h * (k1 + slope(x + h, y + h * k1)) / 2
        else:
            k2 = slope(x + h / 2, y + h * k1 / 2)
            k3 = slope(x + h / 2, y + h * k2 / 2)
            k4 = slope(x + h, y + h * k3)
            y += h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
        out.append(y)
    return out


# -- the values ------------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("f", "x0", "y0", "end", "count", "value"), MAXIMA, ids=[m[0] for m in MAXIMA]
)
def test_runge_kutta_has_the_value_of_maxima(  # noqa: PLR0917
    f: str, x0: str, y0: str, end: str, count: int, value: str
) -> None:
    doc = solve(rf"y'={f},\ y({x0})={y0},\ n={count},\ y({end})", task="runge_kutta")
    assert doc["status"] == "full_steps"
    n, y = _rows(doc)[-1]
    assert n == count
    assert abs(y - Fraction(value)) < Fraction(1, 10**6)


@pytest.mark.parametrize("task", TASKS)
@pytest.mark.parametrize(
    ("question", "f", "x0", "y0", "end", "count"), OTHERS, ids=[o[0] for o in OTHERS]
)
def test_every_row_of_the_table(  # noqa: PLR0917
    question: str, f: str, x0: str, y0: str, end: str, count: int, task: str
) -> None:
    doc = solve(question, task=task)
    assert doc["status"] == "full_steps"
    with mpmath.workdps(30):
        wanted = _done_again(task, f, [x0, y0, end], count)
        rows = _rows(doc)
        assert [n for n, _ in rows] == list(range(count + 1))
        for (_, y), v in zip(rows, wanted, strict=True):
            assert abs(mpmath.mpf(y.numerator) / y.denominator - v) < mpmath.mpf(10) ** -6
    assert doc["answer"] is not None
    assert doc["answer"]["text"].endswith(f"~= {doc['steps'][-1]['before'].split()[-1]}")


@pytest.mark.parametrize(("task", "order"), [(TASKS[0], 1), (TASKS[1], 2), (TASKS[2], 4)])
def test_the_error_falls_with_the_step_size(task: str, order: int) -> None:
    """Half the step size: a half, a quarter, a sixteenth of the error"""

    def error(n: int) -> float:
        doc = solve(rf"y'=x+y,\ y(0)=1,\ n={n},\ y(1)", task=task)
        return abs(float(_rows(doc)[-1][1]) - (2 * float(mpmath.e) - 2))

    assert error(4) / error(8) == pytest.approx(2**order, rel=0.25)


def test_a_table_from_a_textbook() -> None:
    """Stewart, Calculus, "Euler's Method": y' = x + y, y(0) = 1, h = 0.1"""
    rows = _rows(solve(r"y'=x+y,\ y(0)=1,\ h=0.1,\ y(1)", task="euler"))
    shown = [1.1, 1.22, 1.362, 1.5282, 1.721020, 1.943122, 2.197434, 2.487178, 2.815895, 3.187485]
    assert [float(y) for _, y in rows[1:]] == pytest.approx(shown, abs=1e-6)


def test_halves_are_rounded_in_one_way() -> None:
    """At x = 3.25 the root is 2.5, and the value ends exactly in 5 after 8 places."""
    question = r"y'=\frac{2}{3}y-0.25\sqrt{x+3},\ y(0.5)=-1,\ h=0.25,\ n=12"
    assert solve(question, task="euler")["status"] == "full_steps"


# -- the error of the method -------------------------------------------------------------------
@pytest.mark.parametrize(
    ("question", "exact"),
    [
        (r"y'=x+y,\ y(0)=1,\ y(0.5)", r"2e^{0.5}-1.5"),
        (r"y'=-2xy,\ y(0)=3,\ y(-1)", r"3e^{-1}"),
        (r"y'=y^2,\ y(0)=1,\ y(0.5)", "2"),
        (r"y'=\frac{y}{x},\ y(1)=\sqrt{2},\ y(4)", r"4\sqrt{2}"),
        (r"y'=\cos x,\ y(0)=0,\ y(\frac{\pi}{6})", "0.5"),
        (r"y'=-\sqrt{y},\ y(0)=4,\ y(1)", "2.25"),
    ],
)
def test_the_value_of_the_solution_itself(question: str, exact: str) -> None:
    problem = route(parse_latex(question).expr, "euler")
    assert problem.ode is not None and problem.ode_steps is not None
    with mpmath.workdps(30):
        found = value_of_solution(problem.ode, problem.ode_steps.end)
        assert abs(found - _number(exact)) < mpmath.mpf(10) ** -14


def test_the_note_says_how_large_the_error_is() -> None:
    doc = solve(r"y'=x+y,\ y(0)=1,\ h=0.1,\ y(0.5)", task="euler")
    assert doc["answer"] is not None
    assert doc["answer"]["note_key"] == "answer-ode-table-error"
    assert r"y(0.5) \approx 1.79744254" in doc["answer"]["note"]
    assert "0.076" in doc["answer"]["note"]


def test_a_solution_that_ends_before() -> None:
    """The steps jump over 0, where the solution of y' = 1/x ends."""
    doc = solve(r"y'=\frac{1}{x},\ y(-1)=1,\ h=0.4,\ y(1)", task="euler")
    assert doc["answer"] is not None
    assert doc["answer"]["note_key"] == "answer-ode-table-unknown"


# -- what the reader writes ----------------------------------------------------------------------
@pytest.mark.parametrize(
    "question",
    [
        r"y'=x+y,\ y(0)=1,\ h=0.1,\ y(0.5)",
        r"y'=x+y,\ y(0)=1,\ h=0.1,\ x=0.5",
        r"y'=x+y,\ y(0)=1,\ n=5,\ y(0.5)",
        r"y'=x+y,\ y(0)=1,\ h=0.1,\ n=5",
        r"y'=x+y,\ y(0)=1,\ h=0.1,\ n=5,\ y(0.5)",
        r"y'=x+y,\ x_0=0,\ y_0=1,\ h=0.1,\ n=5",
        r"y'=x+y,\ y(0)=1,\ 0\le x\le 0.5,\ h=0.1",
        r"y'=x+y,\ h=\frac{1}{10},\ y(\frac{1}{2}),\ y(0)=1",
        r"\frac{dy}{dx}=x+y,\ y(0)=1,\ h=0.1,\ y(0.5)",
        r"\frac{dy}{dx}-y=x,\ y(0)=1,\ h=0.1,\ y(0.5)",
        r"dy=(x+y)dx,\ y(0)=1,\ h=0.1,\ y(0.5)",
    ],
)
def test_the_same_question_in_other_words(question: str) -> None:
    doc = solve(question, task="euler")
    assert doc["answer"] is not None
    assert doc["answer"]["text"] == "y(0.5) ~= 1.72102"


@pytest.mark.parametrize(
    ("question", "end", "count"),
    [
        (r"y'=y,\ y(0)=1", "1", 10),
        (r"y'=y,\ y(0)=1,\ h=0.2", "2", 10),
        (r"y'=y,\ y(0)=1,\ n=4", "0.4", 4),
        (r"y'=y,\ y(0)=1,\ y(3)", "3", 10),
        (r"y'=y,\ y(2)=1,\ h=0.5,\ y(1)", "1", 2),
        (r"y'=y,\ y(2)=1,\ h=-0.5,\ y(1)", "1", 2),
        (r"y'=y,\ y(0)=1,\ h=0.001,\ y(1)", "1", 1000),
    ],
)
def test_what_is_missing_is_chosen(question: str, end: str, count: int) -> None:
    doc = solve(question, task="improved_euler")
    assert doc["answer"] is not None
    assert doc["answer"]["text"].startswith(f"y({end}) ~= ")
    assert _rows(doc)[-1][0] == count


@pytest.mark.parametrize(
    ("question", "letters"),
    [
        (r"h'=-\sqrt{h},\ h(0)=4,\ n=5,\ h(1)", ("f(x, h)", r"s = \frac{1 - 0}{5}")),
        (r"f'(x)=f(x),\ f(0)=1,\ h=0.5,\ f(1)", ("g(x, f)", r"n = \frac{1 - 0}{0.5}")),
        (r"\frac{dk}{dt}=k,\ k(0)=1,\ h=0.5,\ k(1)", ("f(t, k)", r"m_{1} = 1")),
        (r"\theta'=t,\ \theta(0)=1,\ h=0.5,\ \theta(1)", (r"f(t, \theta)", r"\theta_{1} = 1")),
    ],
)
def test_letters_that_are_in_use(question: str, letters: tuple[str, ...]) -> None:
    doc = solve(question, task="improved_euler")
    assert doc["status"] == "full_steps"
    lines = [
        w
        for s in doc["steps"]
        for one in (s, *s["children"])
        for w in (one["before"], one["after"])
    ]
    assert all(any(w.startswith(letter) for w in lines) for letter in letters)


@pytest.mark.parametrize(
    ("question", "key"),
    [
        (r"y''=y,\ y(0)=1,\ h=0.1,\ y(1)", "route-ode-table-order"),
        (r"x'=y,\ y'=x,\ x(0)=1,\ y(0)=1,\ h=0.1,\ x(1)", "route-ode-table-order"),
        (r"y'=ky,\ y(0)=1,\ h=0.1,\ y(1)", "route-ode-table-letters"),
        (r"y'=y,\ y(0)=a,\ h=0.1,\ y(1)", "route-ode-table-letters"),
        (r"y'=y,\ h=0.1,\ y(1)", "route-ode-table-start"),
        (r"y'=y,\ y(0)=1,\ h=0.3,\ y(1)", "route-ode-table-steps"),
        (r"y'=y,\ y(0)=1,\ h=0.1,\ n=7,\ y(1)", "route-ode-table-steps"),
        (r"y'=y,\ y(0)=1,\ h=0,\ y(1)", "route-ode-table-steps"),
        (r"y'=y,\ y(0)=1,\ n=0,\ y(1)", "route-ode-table-steps"),
        (r"y'=y,\ y(0)=1,\ n=2.5,\ y(1)", "route-ode-table-steps"),
        (r"y'=y,\ y(0)=1,\ n=1001,\ y(1)", "route-ode-table-steps"),
        (r"y'=y,\ y(0)=1,\ h=0.1,\ y(0)", "route-ode-table-steps"),
        (r"y'=y,\ y(0)=1,\ h=0.1,\ h=0.2,\ y(1)", "route-ode-table-twice"),
        (r"y'=y,\ y(0)=1,\ y(1)=2,\ h=0.1", "route-ode-table-twice"),
        (r"y'=y,\ y(0)=1,\ h=0.1,\ z(1)", "route-ode-table-form"),
        (r"y'=y,\ y(0)=1,\ h=0.1,\ 2\le x\le 3", "route-ode-table-form"),
        (r"x^2=2,\ h=1", "route-ode-table-form"),
        (r"h=1", "route-ode-table-form"),
    ],
)
def test_questions_that_are_refused(question: str, key: str) -> None:
    with pytest.raises(RouteError) as gone:
        route(parse_latex(question).expr, "euler")
    assert gone.value.key == key
    assert solve(question, task="euler")["error_key"] == key


@pytest.mark.parametrize("question", [r"y'=y,\ y(0)=1,\ h=0.1", r"y'=y,\ y(0)=1,\ n=5,\ y(1)"])
def test_a_step_size_needs_one_of_the_tasks(question: str) -> None:
    assert solve(question)["error_key"] == "route-ode-table-task"


@pytest.mark.parametrize(
    ("question", "key"),
    [
        (r"(y')^2=y,\ y(0)=1,\ h=0.1,\ y(1)", "ode-table-slope"),
        (r"y'=\sqrt{y-1},\ y(0)=0,\ h=0.1,\ y(1)", "ode-table-undefined"),
        (r"y'=\frac{1}{x},\ y(-1)=1,\ h=0.5,\ y(1)", "ode-table-undefined"),
        (r"y'=y^2,\ y(0)=1,\ h=0.1,\ y(3)", "ode-table-large"),
    ],
)
def test_methods_that_cannot_go_on(question: str, key: str) -> None:
    doc = solve(question, task="euler")
    assert (doc["status"], doc["error_key"]) == ("unsolved", key)


# -- wrong steps ---------------------------------------------------------------------------------
def _other_numbers(e: Expr) -> Iterator[Expr]:
    """``e`` with one decimal changed in its last digit"""
    if isinstance(e, Table):
        for i, row in enumerate(e.rows):
            for j, cell in enumerate(row):
                for new in _other_numbers(cell):
                    rows = (*e.rows[:i], (*row[:j], new, *row[j + 1 :]), *e.rows[i + 1 :])
                    yield replace(e, rows=rows)
        return
    for path, n in e.walk():
        if isinstance(n, Dec):
            last = int(n.text[-1])
            yield e.replace_at(path, Dec(n.text[:-1] + str(last + 1 if last < 9 else 0)))
        elif isinstance(n, Int):
            yield e.replace_at(path, Int(n.value + 1))


def _wrong(step: Step) -> Iterator[Step]:
    for new in _other_numbers(step.before):
        yield replace(step, before=new)
    for new in _other_numbers(step.after):
        yield replace(step, after=new)
    for i, (name, e) in enumerate(step.bindings):
        if name in ("start", "end", "h", "n", "point", "next"):
            for new in _other_numbers(e):
                bindings = (*step.bindings[:i], (name, new), *step.bindings[i + 1 :])
                yield replace(step, bindings=bindings)
    for i, child in enumerate(step.children):
        for wrong in _wrong(child):
            children = (*step.children[:i], wrong, *step.children[i + 1 :])
            yield replace(step, children=children)


def _solution(question: str, task: str, monkeypatch: pytest.MonkeyPatch) -> list[object]:
    """The arguments of the check, which passes"""
    seen: list[object] = []

    def record(*args: object) -> object:
        seen.extend(args)
        return verify_table(*args)  # type: ignore[arg-type]

    monkeypatch.setattr(pipeline_ode_tables, "verify_table", record)
    assert solve(question, task=task)["status"] == "full_steps"
    return seen


@pytest.mark.parametrize("task", TASKS)
@pytest.mark.parametrize(
    "question",
    [
        r"y'=0.3x+y^2,\ y(0)=0.7,\ h=0.2,\ y(0.4)",
        r"y'+xy=\sin x,\ y(1)=\sqrt{2},\ y(0.4),\ n=2",
        r"y'=\frac{y}{x},\ y(\frac{1}{3})=2,\ h=\frac{1}{3},\ n=12",
    ],
)
def test_every_changed_number_is_refused(
    question: str, task: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    d, *rest = _solution(question, task, monkeypatch)
    assert isinstance(d, Derivation)
    accepted, tried = [], 0
    for i, step in enumerate(d.steps):
        for wrong in _wrong(step):
            steps = (*d.steps[:i], wrong, *d.steps[i + 1 :])
            result = d.result if i + 1 < len(d.steps) else wrong.after
            tried += 1
            _, found = verify_table(replace(d, steps=steps, result=result), *rest)  # type: ignore[arg-type]
            if found.status in (VStatus.PASSED, VStatus.NUMERIC):
                accepted.append((wrong.rule_id, to_text(wrong.before), to_text(wrong.after)))
    assert not accepted
    assert tried > 40


def test_steps_that_are_left_out_or_doubled(monkeypatch: pytest.MonkeyPatch) -> None:
    question = r"y'=x+y,\ y(0)=1,\ h=0.1,\ y(0.5)"
    d, *rest = _solution(question, "euler", monkeypatch)
    assert isinstance(d, Derivation)
    for i, step in enumerate(d.steps):
        for steps in (
            (*d.steps[:i], *d.steps[i + 1 :]),
            (*d.steps[:i], step, step, *d.steps[i + 1 :]),
        ):
            if step.rule_id == "num.ode_step" and i == 6 and len(steps) < len(d.steps):
                continue  # the last step may be left to the table
            _, found = verify_table(replace(d, steps=steps), *rest)  # type: ignore[arg-type]
            assert found.status is VStatus.FAILED


def test_the_values_of_another_method_are_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    question = r"y'=x+y,\ y(0)=1,\ h=0.1,\ y(0.5)"
    for task in TASKS:
        with monkeypatch.context() as patched:
            d, ode, _, way = _solution(question, task, patched)
        for other in TASKS:
            _, found = verify_table(d, ode, other, way)  # type: ignore[arg-type]
            assert (found.status is VStatus.FAILED) == (other != task)


# -- texts ---------------------------------------------------------------------------------------
def test_every_message_is_used(monkeypatch: pytest.MonkeyPatch) -> None:
    used: set[str] = set()
    plain = Bundle.format

    def record(self: Bundle, key: str, *args: object, **more: object) -> str:
        used.add(key)
        return plain(self, key, *args, **more)  # type: ignore[arg-type]

    monkeypatch.setattr(Bundle, "format", record)
    questions = (
        [(q, "runge_kutta") for q, *_ in OTHERS[:3]]
        + [(r"y'=x+y,\ y(0)=1,\ n=5,\ h=0.1", t) for t in TASKS]
        + [(r"y'=x+y,\ y(0)=1" + more, "euler") for more in ("", r",\ h=0.01,\ y(1)", r",\ y(1)")]
        + [(r"y'=x+y,\ y(0)=1" + more, "euler") for more in (r",\ h=0.1", r",\ n=20")]
        + [(r"y'=x+y,\ y(0)=\sqrt{2},\ h=0.1,\ y(-1)", "euler")]
        + [(r"y'=\frac{1}{x},\ y(-1)=1,\ h=0.4,\ y(1)", "euler")]
        + [(r"y'=2,\ y(0)=1,\ h=0.1,\ y(1)", "euler")]
    )
    for question, task in questions:
        assert solve(question, task=task)["status"] == "full_steps"
    names = re.findall(r"^([a-z][\w-]*) =", MESSAGES.read_text(), re.MULTILINE)
    refusals = {n for n in names if n.startswith(("route-", "ode-table-"))}
    assert len(names) > 30
    assert {*names} - refusals <= used
    source = "".join(p.read_text() for p in Path(pipeline_ode_tables.__file__).parent.rglob("*.py"))
    assert all(f'"{n}"' in source for n in refusals)


def test_many_steps_are_shown_in_a_table() -> None:
    """The first three steps are written out, and the table has 50 rows or so."""
    doc = solve(r"y'=x+y,\ y(0)=1,\ h=0.005,\ y(1)", task="runge_kutta")
    steps = [s for s in doc["steps"] if s["rule_id"] == "num.ode_step"]
    assert [len(s["children"]) for s in steps] == [4] * solver.FIRST
    assert [n for n, _ in _rows(doc)] == list(range(0, 201, 5))
