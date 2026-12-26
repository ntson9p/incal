r"""How a question for a Fourier transform can be written, what is assumed, what is said next
to the answer, and what is refused with a reason (work package P5.16)."""

from __future__ import annotations

import subprocess
import sys

import pytest

from incal.ir.nodes import Apply, Transform
from incal.oracle import OracleError, to_sympy
from incal.parse import ParseError, parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.present.messages import load_bundle
from incal.router import RouteError, route

BARS = r"e^{-\left|t\right|}"
BELOW = r"\frac{1}{1 + \omega^{2}}"


def goal(problem: str, task: str = "auto") -> Transform:
    found = route(parse_latex(problem, task=task).expr, task).goal
    assert isinstance(found, Transform)
    return found


@pytest.mark.parametrize(
    ("problem", "task", "kind", "inside"),
    [
        (r"\mathcal{F}\{e^{-|t|}\}", "auto", "fourier", BARS),
        (r"\mathcal{F}\left\{e^{-|t|}\right\}", "auto", "fourier", BARS),
        (r"\mathcal{F}[e^{-|t|}]", "auto", "fourier", BARS),
        (r"\mathcal{F}(e^{-|t|})(\omega)", "auto", "fourier", BARS),
        (r"\mathscr{F}\{e^{-|t|}\}", "auto", "fourier", BARS),
        (r"F(\omega)=\mathcal{F}\{e^{-|t|}\}", "auto", "fourier", BARS),
        (r"e^{-|t|}", "fourier", "fourier", BARS),
        (r"f(t)=e^{-|t|}", "fourier", "fourier", BARS),
        (r"\mathcal{F}\{f(t)\},\ f(t)=e^{-|t|}", "auto", "fourier", BARS),
        (
            r"\int_{-\infty}^{\infty}e^{-|t|}e^{-i\omega t}\,dt",
            "auto",
            "fourier",
            BARS,
        ),
        (r"\int_{-\infty}^{\infty}t e^{-2\pi i\xi t}\,dt", "auto", "fourier_frequency", "t"),
        (
            r"\frac{1}{\sqrt{2\pi}}\int_{-\infty}^{\infty}\frac{e^{-ikx}}{x^2+1}\,dx",
            "auto",
            "fourier_unitary",
            r"\frac{1}{x^{2} + 1}",
        ),
        (
            r"\frac{1}{2\pi}\int_{-\infty}^{\infty}\frac{e^{i\omega t}}{1+\omega^2}\,d\omega",
            "auto",
            "inverse_fourier",
            BELOW,
        ),
        (
            r"\mathcal{F}^{-1}\{\frac{1}{1+\omega^2}\}",
            "auto",
            "inverse_fourier",
            BELOW,
        ),
        (
            r"\mathcal{F}\{y\}=\frac{1}{1+\omega^2}",
            "auto",
            "inverse_fourier",
            BELOW,
        ),
        (r"\frac{1}{1+t^2}", "inverse_fourier", "inverse_fourier", r"\frac{1}{1 + t^{2}}"),
        (r"\text{rect}(t)", "fourier", "fourier", r"\operatorname{rect}(t)"),
        (r"\Pi(t)", "fourier", "fourier", r"\operatorname{rect}(t)"),
        (
            r"\Lambda\left(\frac{t}{2}\right)",
            "fourier",
            "fourier",
            r"\operatorname{tri}\left(\frac{t}{2}\right)",
        ),
        (r"\cos t(u(t)-u(t-\pi))", "fourier", "fourier", r"\cos(t)(u(t) - u(t - \pi))"),
    ],
)
def test_what_is_read(problem: str, task: str, kind: str, inside: str) -> None:
    found = goal(problem, task)
    assert found.kind == kind
    assert to_latex(found.expr) == inside


@pytest.mark.parametrize(
    ("problem", "task", "letters"),
    [
        (r"\mathcal{F}\{e^{-t^2}\}", "auto", ("t", "omega")),
        (r"\mathcal{F}\{e^{-x^2}\}", "auto", ("x", "omega")),
        (r"\mathcal{F}\{e^{-x^2}\}(k)", "auto", ("x", "k")),
        (r"\mathcal{F}\{\cos\omega_0t\}", "auto", ("t", "omega")),
        (r"\mathcal{F}^{-1}\{e^{-\omega^2}\}", "auto", ("omega", "t")),
        (r"\mathcal{F}^{-1}\{e^{-k^2}\}", "auto", ("k", "x")),
        (r"\mathcal{F}\{y\}=e^{-\omega^2}", "auto", ("omega", "t")),
        (r"\frac{1}{1+t^2}", "inverse_fourier", ("t", "x")),
        (r"e^{-x^2}", "fourier_frequency", ("x", "xi")),
    ],
)
def test_the_letters(problem: str, task: str, letters: tuple[str, str]) -> None:
    found = goal(problem, task)
    assert (found.var.name, found.target.name) == letters  # type: ignore[attr-defined]


def test_j_is_the_imaginary_unit_in_a_transform() -> None:
    first, second = (
        goal(rf"\mathcal{{F}}^{{-1}}\{{\frac{{1}}{{1+{unit}\omega}}\}}") for unit in "ij"
    )
    assert first == second
    said = [a.id for a in parse_latex(r"\mathcal{F}^{-1}\{\frac{1}{1+j\omega}\}").assumptions]
    assert "const-j" in said
    as_letter = parse_latex(r"\mathcal{F}^{-1}\{\frac{1}{1+j\omega}\}", {"const-j": "variable"})
    assert "j" in {s.name for s in as_letter.expr.free_symbols()}


@pytest.mark.parametrize(
    ("problem", "task", "key"),
    [
        (r"\mathcal{F}\{t\}, y(0)=1", "auto", "route-transform-form-fourier"),
        (r"\mathcal{F}\{t\}+1", "auto", "route-transform-form-fourier"),
        (r"\mathcal{F}\{t\},\ \mathcal{F}\{t^2\}", "auto", "route-transform-form-fourier"),
        (r"x=2,\ y=3", "fourier", "route-transform-form-fourier"),
        (r"\mathcal{F}\{f(t)\},\ f(t+2)=f(t)", "auto", "route-transform-laplace-only"),
        (r"\mathcal{F}\{\mathcal{F}\{t\}\}", "auto", "route-transform-inside"),
        (r"\mathcal{F}\{t\}", "inverse_fourier", "route-transform-twice"),
        (r"\mathcal{F}\{t\}", "limit", "route-transform-task"),
        (r"\mathcal{L}\{e^{it}\}", "auto", "route-transform-real"),
    ],
)
def test_wrong_questions_are_named(problem: str, task: str, key: str) -> None:
    with pytest.raises(RouteError) as error:
        route(parse_latex(problem, task=task).expr, task)
    assert error.value.key == key
    assert load_bundle("en").format(key, {})


@pytest.mark.parametrize(
    ("problem", "key"),
    [
        (r"\mathcal{F}\{\Pi(3;t\mid 2)", "parse-unexpected"),
        (r"\Lambda(t)", "parse-unsupported"),
        (r"\text{rect}t", "parse-unsupported-text"),
    ],
)
def test_signals_stay_what_they_are_elsewhere(problem: str, key: str) -> None:
    with pytest.raises(ParseError) as error:
        parse_latex(problem)
    assert error.value.key.startswith(key.rpartition("-")[0])


def test_an_elliptic_integral_stays_one() -> None:
    inside = goal(r"\mathcal{F}\{\Pi(3; 1\mid\frac12)t\}").expr
    assert any(isinstance(n, Apply) and n.fn == "EllipticPi" for _, n in inside.walk())


# -- what is said with the answer ------------------------------------------------------
def messages(problem: str, task: str = "auto") -> tuple[str, str]:
    """All assumptions in one text, and the note"""
    document = solve(problem, task)
    assert document["status"] == "full_steps"
    said = " ".join(a["message"] for a in document["assumptions"])
    return said, document["answer"].get("note") or ""


@pytest.mark.parametrize(
    ("problem", "task", "definition"),
    [
        (r"\mathcal{F}\{e^{-|t|}\}", "auto", r"F(\omega) = \int_{-\infty}^{\infty} f(t)"),
        (r"\mathcal{F}^{-1}\{e^{-|\omega|}\}", "auto", r"\frac{1}{2\pi}"),
        (r"e^{-|x|}", "fourier_unitary", r"\frac{1}{\sqrt{2\pi}}\int"),
        (r"e^{-|x|}", "fourier_frequency", r"e^{-2\pi i\xi x}"),
    ],
)
def test_the_definition_is_always_said(problem: str, task: str, definition: str) -> None:
    assert definition in messages(problem, task)[0]


@pytest.mark.parametrize(
    ("problem", "words"),
    [
        (r"\mathcal{F}\{\cos t\}", "does not fall to 0"),
        (r"\mathcal{F}\{u(t)\}", "does not fall to 0"),
        (r"\mathcal{F}\{\frac{1}{t}\}", "principal value"),
        (r"\mathcal{F}^{-1}\{\frac{i\omega}{1+i\omega}\}", "generalized functions"),
        (r"\mathcal{F}\{\operatorname{rect}(t)\}", r"\omega = 0"),
        (r"\mathcal{F}^{-1}\{\frac{1}{1+i\omega}\}", r"\begin{cases}"),
    ],
)
def test_a_note_says_what_the_answer_means(problem: str, words: str) -> None:
    assert words in messages(problem)[1]


@pytest.mark.parametrize(
    "problem",
    [r"\mathcal{F}\{e^{-t^2}\}", r"\mathcal{F}\{\delta(t-1)\}", r"\mathcal{F}\{te^{-t}u(t)\}"],
)
def test_no_note_without_a_reason(problem: str) -> None:
    assert messages(problem)[1] == ""


def test_signals_are_explained() -> None:
    said = messages(r"\mathcal{F}\{\operatorname{sinc}(t)\}")[0]
    assert r"\frac{\sin \pi t}{\pi t}" in said
    assert "rectangular pulse" in said


# -- the adapter, determinism ----------------------------------------------------------
def test_sympy_gets_only_the_definition_that_it_has() -> None:
    assert "FourierTransform" in type(to_sympy(goal("e^{-x^2}", "fourier_frequency"))).__name__
    with pytest.raises(OracleError):
        to_sympy(goal("e^{-x^2}", "fourier"))


def test_the_same_documents_for_other_hash_seeds() -> None:
    code = (
        "import json; from incal.pipeline import solve;"
        r"p = [(r'\frac{t+1}{(t^2+1)(t^2+2t+5)}', 'fourier'),"
        r"(r'\frac{e^{-i\omega}}{(a+i\omega)(b+i\omega)}', 'inverse_fourier')];"
        "print(json.dumps([solve(*q) for q in p]))"
    )
    runs = [
        subprocess.Popen(
            [sys.executable, "-c", code],
            env={"PYTHONHASHSEED": seed, "PATH": ""},
            stdout=subprocess.PIPE,
        )
        for seed in ("1", "2")
    ]
    first, second = (r.communicate()[0] for r in runs)
    assert first
    assert first == second
