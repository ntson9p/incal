r"""Wrong steps and wrong answers of Fourier transforms: the verifier must refuse every one.

The solutions of these problems are found, and every step in them is changed on purpose: a
factor or a term more, and each number in it by one. The problems are chosen so that every
rule of ``incal.solvers.fourier`` occurs."""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction

import pytest
from test_wrong_laplace_steps import GOOD, numbers_changed

from incal.core.steps import Verification
from incal.ir.build import add, mul, num, power
from incal.ir.nodes import And, Const, ConstKind, Expr, Int, Neg, Piecewise, Pow
from incal.ir.subst import free_letters
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.text import to_text
from incal.verify.check import conditions_hold
from incal.verify.fourier_transforms import Checker

HOLDS = Checker.holds

PROBLEMS = [
    # the definition: areas, half of an even or odd function, limits at infinity
    r"@fourier:e^{-2|t|}",
    r"@fourier:u(t)-u(t-3)",
    r"@fourier:\operatorname{tri}(t)",
    r"@fourier:t(u(t+1)-u(t-1))",
    r"@fourier:\begin{cases}1-t^2&|t|<1\\0&|t|>1\end{cases}",
    r"@fourier:e^{-|t|}\sin 2t",
    # the table and the rules
    r"@fourier:\frac{3}{t^2+4}-\frac{t}{(t^2+1)^2}",
    r"@fourier:te^{-3t}u(t)",
    r"@fourier:e^{-t^2+2t}",
    r"@fourier:(1+t^2)e^{-t^2}",
    r"@fourier:\frac{\sin 2t}{t}",
    r"@fourier:\frac{\sin^2 t}{t^2}",
    r"@fourier:\operatorname{sinc}(t)",
    r"@fourier:\frac{1}{\cosh t}",
    r"@fourier:\frac{1}{|t|^{1/2}}",
    r"@fourier:\frac{t}{t^2+2t+5}",
    r"@fourier:\frac{1}{t^4+4}",
    # impulses
    r"@fourier:3\cos 2t-\sin t",
    r"@fourier:t^2-2t+3",
    r"@fourier:u(t)\cos t",
    r"@fourier:|t-1|",
    r"@fourier:2\delta(t-3)+\delta'(t)",
    r"@fourier:\frac{1}{t-2}",
    # the inverse
    r"@inverse_fourier:\frac{1}{(1+i\omega)(2+i\omega)}",
    r"@inverse_fourier:\frac{i\omega}{1+i\omega}",
    r"@inverse_fourier:\frac{e^{-2i\omega}}{(3+i\omega)^2}",
    r"@inverse_fourier:\frac{2\sin\omega}{\omega}",
    r"@inverse_fourier:\frac{1}{(1+\omega^2)(4+\omega^2)}",
    r"@inverse_fourier:\cos 3\omega",
    r"@inverse_fourier:\frac{1}{5-\omega^2+2i\omega}",
    # other definitions
    r"@fourier_unitary:\frac{1}{x^2+9}",
    r"@fourier_unitary:xe^{-x^2}",
    r"@fourier_frequency:e^{-|x|}",
    r"@inverse_fourier_frequency:\frac{1}{1+2\pi i\xi}",
    # functions without a formula
    r"@fourier:f(2t-3)",
    r"@fourier:f''(t)+3f'(t)",
    r"@fourier:tf(t)",
    r"@fourier:f(t)\cos 3t",
    r"@fourier:\int_{-\infty}^{t}f(\tau)\,d\tau",
    r"@fourier:f(t)*g(t)",
    r"@inverse_fourier:e^{-3i\omega}F(\omega)",
    r"@inverse_fourier:F(2\omega-1)",
]

type Checked = list[tuple[Checker, Expr, Expr]]


@pytest.fixture
def checked(monkeypatch: pytest.MonkeyPatch) -> Checked:
    """What the pipeline has checked and found correct."""
    seen: Checked = []

    def holds(self: Checker, a: Expr, b: Expr) -> Verification:
        found = HOLDS(self, a, b)
        if found.status in GOOD and a != b:
            seen.append((self, a, b))
        return found

    monkeypatch.setattr(Checker, "holds", holds)
    return seen


def changed(c: Checker, e: Expr) -> Iterator[Expr]:
    """Other values, one after the other."""
    if e != Int(0):
        yield mul(num(Fraction(3, 2)), e)
    letters = free_letters(e)
    if c.w in letters:
        yield add(e, mul(num(Fraction(1, 4)), power(add(power(c.w, Int(2)), Int(3)), Int(-1))))
    elif c.t in letters:
        yield add(e, mul(num(Fraction(1, 4)), Pow(Const(ConstKind.E), Neg(Pow(c.t, Int(2))))))
    yield from (x for x in numbers_changed(e) if not overlap(x))


def overlap(e: Expr) -> bool:
    """Two cases hold at the same place; the first one counts, so nothing is wrong."""
    found = [n for _, n in e.walk() if isinstance(n, Piecewise)]
    for n in found:
        (x,) = free_letters(n.pieces[0][1])
        for k in range(-20, 20):
            at = {x: Fraction(2 * k + 1, 4)}
            here = (c.items if isinstance(c, And) else (c,) for _, c in n.pieces)
            if sum(conditions_hold(c, at) for c in here) > 1:
                return True
    return False


@pytest.mark.parametrize("problem", PROBLEMS)
def test_changed_steps_are_refused(problem: str, checked: Checked) -> None:
    task, _, latex = problem[1:].partition(":")
    doc = solve(latex, task)
    assert doc["status"] == "full_steps"
    assert checked
    accepted = []
    for checker, a, b in checked:
        for wrong in changed(checker, b):
            if HOLDS(checker, a, wrong).status in GOOD:
                accepted.append(f"{to_text(a)}  ->  {to_text(wrong)}")
    assert not accepted


T, W = (parse_latex(x).expr for x in ("t", r"\omega"))


def of(problem: str) -> Expr:
    return parse_latex(rf"\mathcal{{F}}\{{{problem}\}}").expr


SAME = [
    (r"\sqrt{t^2}", "|t|", "t"),
    (r"(t^2)^{3/2}", "|t|^3", "t^3"),
    (r"\sqrt{t^2}e^{-t^2}", "|t|e^{-t^2}", "te^{-t^2}"),
    (r"\sqrt{t^2}e^{-|t|}", "|t|e^{-|t|}", "te^{-|t|}"),
    (r"|1-|t||e^{-t^2}", r"(|t|-1)e^{-t^2}+2(1-|t|)e^{-t^2}(u(t+1)-u(t-1))", r"|1-t|e^{-t^2}"),
    ("u(1-|t|)", "u(t+1)-u(t-1)", "u(1-t)"),
    ("(t+1)u(t)", "tu(t)+u(t)", "t+1"),
    (r"\delta(2t-1)", r"\frac{1}{2}\delta(t-\frac{1}{2})", r"\delta(t-\frac{1}{2})"),
    (r"\delta(-t)", r"\delta(t)", r"-\delta(t)"),
    (r"\delta(|t|-1)", "", r"\delta(t-1)"),
    (r"\cos t", r"\frac{1}{2}(e^{it}+e^{-it})", "0"),  # SymPy says 0
    (r"\frac{1}{t}", r"\frac{1}{2t}+\frac{1}{2t}", r"\frac{1}{|t|}"),
]


@pytest.mark.parametrize(("problem", "same", "other"), SAME)
def test_the_same_function_and_another_one(problem: str, same: str, other: str) -> None:
    """Functions that are equal for ``t > 0`` only have other transforms."""
    checker = Checker("fourier", T, W, ())  # type: ignore[arg-type]
    if same:
        assert checker.holds(of(problem), of(same)).status in GOOD
    assert checker.holds(of(problem), of(other)).status not in GOOD


ANSWERS = [
    (r"\cos t", r"\pi(\delta(\omega-1)+\delta(\omega+1))", True),
    (r"\cos t", r"\pi\delta(\omega-1)+\pi\delta(1+\omega)", True),
    (r"\cos t", r"\frac{1}{2}(\delta(\omega-1)+\delta(\omega+1))", False),
    (r"\cos t", r"\pi(\delta(\omega-1)-\delta(\omega+1))", False),
    (r"\cos t", "0", False),
    ("1", r"2\pi\delta(\omega)", True),
    ("1", r"\delta(\omega)", False),
    ("u(t)", r"\pi\delta(\omega)+\frac{1}{i\omega}", True),
    ("u(t)", r"\frac{1}{i\omega}", False),
    ("u(t)", r"\pi\delta(\omega)-\frac{1}{i\omega}", False),
    ("t", r"2\pi i\delta'(\omega)", True),
    ("t", r"2\pi i\delta(\omega)", False),
    ("e^{-|t|}", r"\frac{1}{1+i\omega}+\frac{1}{1-i\omega}", True),
    ("e^{-|t|}", r"\frac{2}{1+4\pi^2\omega^2}", False),  # another definition
    ("e^{-|t|}", r"\sqrt{\frac{2}{\pi}}\frac{1}{1+\omega^2}", False),
]


@pytest.mark.parametrize(("problem", "answer", "right"), ANSWERS)
def test_answers_in_another_form(problem: str, answer: str, *, right: bool) -> None:
    checker = Checker("fourier", T, W, ())  # type: ignore[arg-type]
    value = parse_latex(answer, task="inverse_fourier").expr
    found = checker.holds(of(problem), value)
    assert (found.status in GOOD) == right, found
