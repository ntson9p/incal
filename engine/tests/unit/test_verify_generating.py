r"""The checker of generating functions (work package P5.7) against wrong
claims: each step and each part of the answer with one thing changed."""

from __future__ import annotations

from dataclasses import replace

import pytest

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.nodes import Eq, Expr, Int
from incal.ir.subst import substitute
from incal.oracle import symbolic_equal
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify.generating import Answer, Question, verify_generating

GOOD = (VStatus.PASSED, VStatus.NUMERIC)
Case = tuple[Derivation, Question, Answer, tuple[Expr, ...]]


def solved(latex: str, monkeypatch: pytest.MonkeyPatch) -> Case:
    """What the solver asks the checker about."""
    seen: list[Case] = []

    def spy(
        d: Derivation, q: Question, a: Answer, c: tuple[Expr, ...], symbolic: object
    ) -> tuple[Derivation, Verification]:
        seen.append((d, q, a, c))
        return verify_generating(d, q, a, c, symbolic)  # type: ignore[arg-type]

    monkeypatch.setattr("incal.pipeline_generating.verify_generating", spy)
    assert solve(latex, "generating_function")["status"] == "full_steps"
    return seen[-1]


def step_of(d: Derivation, rule: str) -> tuple[int, Step]:
    return next((i, s) for i, s in enumerate(d.steps) if s.rule_id == rule)


def checked(case: Case, rule: str, after: Expr) -> VStatus:
    """The status of the step ``rule`` when it claims ``after``."""
    d, q, a, c = case
    i, step = step_of(d, rule)
    steps = (*d.steps[:i], replace(step, after=after), *d.steps[i + 1 :])
    done, _ = verify_generating(replace(d, steps=steps), q, a, c, symbolic_equal)
    found = done.steps[i].verification
    assert found is not None
    return found.status


FIBONACCI = r"F_{n+2}=F_{n+1}+F_n,F_0=0,F_1=1"
AFFINE = r"a_{n+1}=2a_n+n,a_0=1"


def change(e: Expr, old: int, new: int, which: int = 0) -> Expr:
    """``e`` with one of its numbers ``old`` changed."""
    places = [path for path, x in e.walk() if x == Int(old)]
    return e.replace_at(places[which], Int(new))


@pytest.mark.parametrize("text", [FIBONACCI, AFFINE, r"a_n=\sum_{k=1}^n \frac{1}{k}"])
def test_right_steps_pass(text: str, monkeypatch: pytest.MonkeyPatch) -> None:
    d, q, a, c = solved(text, monkeypatch)
    done, own = verify_generating(d, q, a, c, symbolic_equal)
    assert own.status in GOOD
    assert all(s.verification is not None and s.verification.status in GOOD for s in done.steps)


@pytest.mark.parametrize(
    ("rule", "old", "new", "which"),
    [
        ("gen.add", 2, 3, 0),  # the power of x
        ("gen.with-g", 2, 3, 0),
        ("gen.collect", 1, 2, 0),
        ("gen.divide", 2, 1, 0),
        ("gen.fractions", 5, 7, 0),
        ("gen.expand", 5, 7, 0),
        ("gen.read", 5, 7, 0),
    ],
)
def test_a_wrong_number_in_a_step(
    rule: str, old: int, new: int, which: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = solved(FIBONACCI, monkeypatch)
    _, step = step_of(case[0], rule)
    assert checked(case, rule, step.after) in GOOD
    assert checked(case, rule, change(step.after, old, new, which)) is VStatus.FAILED


def test_a_wrong_partial_fraction(monkeypatch: pytest.MonkeyPatch) -> None:
    """The number of a fraction, and the steps to it."""
    d, q, a, c = solved(AFFINE, monkeypatch)
    i, step = step_of(d, "gen.fractions")
    last = step.children[-1]
    for old, new in ((2, 3), (0, 1), (-1, 1)):
        wrong = replace(
            step, children=(*step.children[:-1], replace(last, after=_put(last.after, old, new)))
        )
        done, _ = verify_generating(
            replace(d, steps=(*d.steps[:i], wrong, *d.steps[i + 1 :])), q, a, c, symbolic_equal
        )
        status = {s.verification.status for s in done.steps[i].children if s.verification}
        assert VStatus.FAILED in status or VStatus.UNKNOWN in status


def _put(e: Expr, old: int, new: int) -> Expr:
    found = [path for path, x in e.walk() if x == Int(old)]
    if found:
        return e.replace_at(found[0], Int(new))
    return e.replace_at(next(p for p, x in e.walk() if isinstance(x, Int)), Int(97))


@pytest.mark.parametrize(
    ("text", "wrong"),
    [
        (FIBONACCI, r"\frac{x}{1-x+x^2}"),
        (FIBONACCI, r"\frac{1}{1-x-x^2}"),
        (FIBONACCI, r"\frac{x+x^{30}}{1-x-x^2}"),
        (AFFINE, r"\frac{1-2x+2x^2}{(1-2x)(1-x)}"),
        (r"a_n=\binom{2n}{n}", r"\frac{1}{\sqrt{1-2x}}"),
        (r"a_n=\frac{1}{n+1}", r"-\ln(1-x)"),
        (r"a_n=\binom{5}{n}", r"(1+x)^4"),
        (r"a_n=\cos n", r"\frac{1-x\sin 1}{1-2x\cos 1+x^2}"),
        (r"a_n=\sin(n\theta)", r"\frac{x\cos\theta}{1-2x\cos\theta+x^2}"),
        (r"a_n=r^n", r"\frac{1}{1-x}"),
    ],
)
def test_wrong_functions(text: str, wrong: str, monkeypatch: pytest.MonkeyPatch) -> None:
    d, q, a, c = solved(text, monkeypatch)
    e = parse_latex(wrong).expr
    names = {s.name: s for s in a.function.free_symbols()}
    e = substitute(e, {s: names[s.name] for s in e.free_symbols() if s.name in names})
    bad = replace(a, function=e)
    _, own = verify_generating(replace(d, steps=()), q, bad, c, symbolic_equal)
    assert own.status is VStatus.FAILED


@pytest.mark.parametrize(
    ("text", "wrong"),
    [
        (AFFINE, r"-\frac{3}{5}<x<\frac{3}{5}"),  # the zero 1/2 is inside
        (AFFINE, r"-1<x<1"),
        (r"a_n=\binom{2n}{n}", r"-\frac13<x<\frac13"),
        (r"a_n=\frac{1}{n+1}", r"-1\le x\le 1"),  # the harmonic series at 1
        (r"a_{n+1}=2a_n+\frac{1}{n+1},a_0=0", r"-1<x<1"),
    ],
)
def test_wrong_intervals(text: str, wrong: str, monkeypatch: pytest.MonkeyPatch) -> None:
    d, q, a, c = solved(text, monkeypatch)
    e = parse_latex(wrong).expr
    e = substitute(e, {s: q.x for s in e.free_symbols()})
    _, own = verify_generating(d, q, replace(a, where=e), c, symbolic_equal)
    assert own.status not in GOOD


def test_a_wrong_formula(monkeypatch: pytest.MonkeyPatch) -> None:
    d, q, a, c = solved(AFFINE, monkeypatch)
    assert a.formula is not None
    wrong = change(a.formula, 1, 2, 0)
    _, own = verify_generating(d, q, replace(a, formula=wrong), c, symbolic_equal)
    assert own.status is VStatus.FAILED


def test_partial_sums_of_other_numbers(monkeypatch: pytest.MonkeyPatch) -> None:
    case = solved(r"a_n=\sum_{k=0}^n 2^k", monkeypatch)
    _, step = step_of(case[0], "gen.partial-sums")
    assert checked(case, "gen.partial-sums", step.after) is VStatus.PASSED
    assert checked(case, "gen.partial-sums", change(step.after, 2, 3)) not in GOOD


def test_a_step_without_a_series_is_not_a_definition(monkeypatch: pytest.MonkeyPatch) -> None:
    case = solved(FIBONACCI, monkeypatch)
    _, q, a, _ = case
    assert checked(case, "gen.define", Eq(q.call, a.function)) not in GOOD


SUM_INSIDE = r"a_n=\sum_{k=0}^n 2^k 3^{n-k}"
SIGNED = r"a_n=|n-3|"


def test_a_sum_that_is_worked_out_first(monkeypatch: pytest.MonkeyPatch) -> None:
    case = solved(SUM_INSIDE, monkeypatch)
    _, step = step_of(case[0], "gen.worked-out")
    assert checked(case, "gen.worked-out", step.after) is VStatus.PASSED
    assert isinstance(step.after, Eq)
    for old, new, which in ((3, 4, 0), (2, 3, 0), (1, 2, 0)):
        wrong = Eq(step.after.lhs, change(step.after.rhs, old, new, which))
        assert checked(case, "gen.worked-out", wrong) not in GOOD


def test_first_terms_that_are_written_out(monkeypatch: pytest.MonkeyPatch) -> None:
    r"""``3 + 2x + x^2 + \sum_{n=3}^{\infty} (n-3)x^n``"""
    case = solved(SIGNED, monkeypatch)
    _, step = step_of(case[0], "gen.first-terms")
    assert checked(case, "gen.first-terms", step.after) in GOOD
    assert isinstance(step.after, Eq)
    twos = sum(x == Int(2) for _, x in step.after.rhs.walk())
    assert twos >= 2
    for which in range(twos):
        wrong = Eq(step.after.lhs, change(step.after.rhs, 2, 5, which))
        assert checked(case, "gen.first-terms", wrong) not in GOOD
