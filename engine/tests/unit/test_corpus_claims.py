"""The corpus checks of ADR-0018 answers (incal.corpus_claims).

Each answer is compared with references that say the same thing written
another way (accepted) and with references changed on purpose (rejected):
the checks must tell them apart by mathematics, not by text.
"""

from __future__ import annotations

from typing import cast

import pytest

from incal.corpus_claims import Part, answer_issue, read_parts
from incal.parse import parse_latex
from incal.present.schema import AnswerDoc
from incal.router import route


def _issue(latex: str, task: str, answer: str, reference: str | None, value: str | None = None):
    problem = route(parse_latex(latex).expr, task)
    doc = cast("AnswerDoc", {"latex": answer, "alt_forms": []})
    return answer_issue(problem, task, doc, reference, value)


def test_parts_are_read_by_their_phrases() -> None:
    parts = read_parts(
        r"\text{vertical asymptotes: } x = -1,\ x = 1;\ \text{no horizontal asymptotes};\ "
        r"\text{slant asymptote: } y = x + 1"
    )
    assert parts == [
        Part("vertical_asymptotes", ("x = -1", "x = 1")),
        Part("horizontal_asymptotes", ()),
        Part("slant_asymptotes", ("y = x + 1",)),
    ]
    assert read_parts(r"f \text{ is neither even nor odd}") == [Part("neither", ("f",))]
    assert read_parts(r"\text{local maximum: } f(1, 1) = -1") == [
        Part("local_max", ("f(1, 1) = -1",))
    ]
    assert read_parts(r"\text{maximum: } f(3) = 18") == [Part("maximum", ("f(3) = 18",))]
    assert read_parts(
        r"\sin(2x) \not\equiv 2\sin x;\ \text{counterexample: } x = 0,\ 0 \neq 1"
    ) == [
        Part("not_identity", (r"\sin(2x)", r"2\sin x")),
        Part("counterexample", ("x = 0", r"0 \neq 1")),
    ]
    assert read_parts(
        r"\text{increasing on } \left(-\infty, -1\right),\ \left(1, \infty\right)"
    ) == [Part("increasing", (r"\left(-\infty, -1\right)", r"\left(1, \infty\right)"))]


MONO = (
    r"x^3-3x",
    "monotonicity",
    r"\text{increasing on } \left(-\infty, -1\right),\ \left(1, \infty\right);\ "
    r"\text{decreasing on } \left(-1, 1\right)",
)


@pytest.mark.parametrize(
    "reference",
    [
        MONO[2],
        # the same, in another order and with ends written otherwise
        r"\text{decreasing on } \left(-\frac{2}{2}, 1\right);\ "
        r"\text{increasing on } \left(1, \infty\right),\ \left(-\infty, -1\right)",
    ],
)
def test_the_same_intervals_are_accepted(reference: str) -> None:
    assert _issue(MONO[0], MONO[1], MONO[2], reference) is None


@pytest.mark.parametrize(
    "reference",
    [
        # an end moved, an end closed, the intervals joined, one missing, a part missing
        r"\text{increasing on } \left(-\infty, -2\right),\ \left(1, \infty\right);\ "
        r"\text{decreasing on } \left(-1, 1\right)",
        r"\text{increasing on } \left(-\infty, -1\right],\ \left(1, \infty\right);\ "
        r"\text{decreasing on } \left(-1, 1\right)",
        r"\text{increasing on } \left(-\infty, \infty\right);\ "
        r"\text{decreasing on } \left(-1, 1\right)",
        r"\text{increasing on } \left(1, \infty\right);\ \text{decreasing on } \left(-1, 1\right)",
        r"\text{increasing on } \left(-\infty, -1\right),\ \left(1, \infty\right)",
        r"\text{decreasing on } \left(-\infty, -1\right),\ \left(1, \infty\right);\ "
        r"\text{increasing on } \left(-1, 1\right)",
    ],
)
def test_other_intervals_are_rejected(reference: str) -> None:
    assert _issue(MONO[0], MONO[1], MONO[2], reference) is not None


def test_points_and_values() -> None:
    ex = r"\text{local maximum: } f(-1) = 2;\ \text{local minimum: } f(1) = -2"
    assert _issue("x^3-3x", "extrema", ex, ex) is None
    assert _issue("x^3-3x", "extrema", ex, ex.replace("= -2", "= -3")) is not None
    assert _issue("x^3-3x", "extrema", ex, ex.replace("f(1)", "f(2)")) is not None
    swapped = r"\text{local maximum: } f(1) = -2;\ \text{local minimum: } f(-1) = 2"
    assert _issue("x^3-3x", "extrema", ex, swapped) is not None
    pts = r"\text{x-intercepts: } (0, 0),\ (-2, 0),\ (2, 0);\ \text{y-intercept: } (0, 0)"
    other = r"\text{y-intercept: } (0, 0);\ \text{x-intercepts: } (2, 0),\ (0, 0),\ (-2, 0)"
    assert _issue("x^3-4x", "intercepts", pts, other) is None
    assert _issue("x^3-4x", "intercepts", pts, other.replace("(2, 0),", "")) is not None
    asym = (
        r"\text{vertical asymptote: } x = 1;\ \text{no horizontal asymptotes};\ "
        r"\text{slant asymptote: } y = x + 1"
    )
    assert _issue(r"\frac{x^2+1}{x-1}", "asymptotes", asym, asym) is None
    assert (
        _issue(r"\frac{x^2+1}{x-1}", "asymptotes", asym, asym.replace("x + 1", "x + 2")) is not None
    )
    assert (
        _issue(r"\frac{x^2+1}{x-1}", "asymptotes", asym, asym.replace("x = 1", "x = -1"))
        is not None
    )


def test_parity_and_period() -> None:
    assert _issue("x^3-x", "parity", r"f \text{ is odd}", r"f \text{ is odd}") is None
    assert _issue("x^3-x", "parity", r"f \text{ is odd}", r"f \text{ is even}") is not None
    assert (
        _issue(r"\sin 2x", "period", r"\text{period: } \pi", r"\text{period: } \frac{2\pi}{2}")
        is None
    )
    assert _issue(r"\sin 2x", "period", r"\text{period: } \pi", r"\text{period: } 2\pi") is not None
    assert _issue(r"\sin 2x", "period", r"\text{period: } \pi", r"\text{not periodic}") is not None


def test_families() -> None:
    # the same family with another offset, and split in two
    crit = r"x = \frac{\pi}{3} + 2\pi k \text{ or } x = \frac{5\pi}{3} + 2\pi k"
    same = r"x = -\frac{\pi}{3} + 2\pi k \text{ or } x = \frac{\pi}{3} + 2\pi k"
    assert _issue(r"x-2\sin x", "critical_points", crit, same) is None
    assert _issue(r"x-2\sin x", "critical_points", crit, r"x = \frac{\pi}{3} + 2\pi k") is not None
    va = (
        r"\text{vertical asymptotes: } x = \frac{\pi}{2} + \pi k;\ "
        r"\text{no horizontal asymptotes};\ \text{no slant asymptotes}"
    )
    two = va.replace(
        r"x = \frac{\pi}{2} + \pi k", r"x = -\frac{\pi}{2} + 2\pi k,\ x = \frac{\pi}{2} + 2\pi k"
    )
    assert _issue(r"\tan x", "asymptotes", va, two) is None
    assert _issue(r"\tan x", "asymptotes", va, va.replace(r"\pi k", r"2\pi k")) is not None
    mx = r"\text{maximum: } f\left(\frac{\pi}{2} + 2\pi k\right) = 1"
    assert (
        _issue(r"\sin x", "maximize", mx, mx.replace(r"\frac{\pi}{2} +", r"\frac{5\pi}{2} +"))
        is None
    )
    assert _issue(r"\sin x", "maximize", mx, mx.replace("= 1", "= 2")) is not None
    assert _issue(r"\sin x", "maximize", mx, r"\text{no maximum}") is not None


def test_domains_and_ranges() -> None:
    d = r"x \in \left(-\infty, -1\right) \cup \left(-1, 1\right) \cup \left(1, \infty\right)"
    assert _issue(r"\frac{1}{x^2-1}", "domain", d, d) is None
    assert (
        _issue(r"\frac{1}{x^2-1}", "domain", d, d.replace(r"\left(1, \infty", r"\left[1, \infty"))
        is not None
    )
    assert _issue(r"\frac{1}{x^2-1}", "domain", d, r"x \in \mathbb{R}") is not None
    # a closed bracket at infinity is not an interval
    assert (
        _issue(r"\frac{1}{x^2-1}", "domain", d, d.replace(r"\left(-\infty", r"\left[-\infty"))
        is not None
    )
    t = r"x \neq \frac{\pi}{2} + \pi k"
    assert _issue(r"\tan x", "domain", t, r"x \neq -\frac{\pi}{2} + \pi k") is None
    assert _issue(r"\tan x", "domain", t, r"x \neq \pi k") is not None
    r = r"f(x) \in \left[-1, \infty\right)"
    assert _issue("x^2-4x+3", "range", r, r) is None
    assert _issue("x^2-4x+3", "range", r, r"f(x) \in \left(-1, \infty\right)") is not None
    assert _issue("x^2-4x+3", "range", r, r"f(x) \in \left[-2, \infty\right)") is not None


def test_a_domain_with_points_left_out_of_a_set() -> None:
    mixed = r"x \in \left(0, \infty\right) \text{ and } x \neq 1"
    pieces = r"x \in \left(0, 1\right) \cup \left(1, \infty\right)"
    assert _issue(r"\frac{1}{\ln x}", "domain", mixed, pieces) is None
    assert _issue(r"\frac{1}{\ln x}", "domain", mixed, r"x \in \left(0, \infty\right)") is not None
    assert (
        _issue(
            r"\frac{1}{\ln x}",
            "domain",
            mixed,
            r"x \in \left(0, 2\right) \cup \left(2, \infty\right)",
        )
        is not None
    )
    # a closed end left out, and a point left out of the real numbers
    assert (
        _issue(
            r"\frac{1}{x}",
            "domain",
            r"x \neq 0",
            r"x \in \left(-\infty, 0\right) \cup \left(0, \infty\right)",
        )
        is None
    )
    closed = r"x \in \left[0, \infty\right) \text{ and } x \neq 0"
    assert _issue(r"\ln x", "domain", closed, r"x \in \left(0, \infty\right)") is None


def test_critical_points_in_two_variables() -> None:
    a = r"(x = 0 \text{ and } y = 0) \text{ or } (x = 1 \text{ and } y = 1)"
    b = r"(x = 1 \text{ and } y = 1) \text{ or } (x = 0 \text{ and } y = 0)"
    assert _issue(r"f(x,y)=x^3-3xy+y^3", "critical_points", a, b) is None
    assert (
        _issue(r"f(x,y)=x^3-3xy+y^3", "critical_points", a, r"x = 0 \text{ and } y = 0") is not None
    )


def test_values_of_applications() -> None:
    value = "0.1666666666666666666666666666666666666666666667"
    assert _issue(r"y=x^2,\ y=x", "area", r"A = \frac{1}{6}", r"A = \frac{2}{12}", value) is None
    assert _issue(r"y=x^2,\ y=x", "area", r"A = \frac{1}{6}", r"A = \frac{1}{3}", value) is not None
    assert _issue(r"y=x^2,\ y=x", "area", r"V = \frac{1}{6}", r"A = \frac{1}{6}", value) is not None
    length = "3.82019778902771201790476208217144329191"  # mpmath quad, 50 digits
    arc = r"y=\sin x,\ 0 \le x \le \pi"
    assert _issue(arc, "arc_length", r"L \approx 3.8202", None, length) is None
    assert _issue(arc, "arc_length", r"L \approx 3.8203", None, length) is not None
    assert _issue(arc, "arc_length", r"L \approx 3.82", None, length) is None


def test_identities_and_counterexamples() -> None:
    p = r"\sin 2x = 2\sin x"
    ok = r"\sin(2x) \not\equiv 2\sin x;\ \text{counterexample: } x = \frac{\pi}{2},\ 0 \neq 2"
    assert _issue(p, "prove", ok, r"\sin(2x) \not\equiv 2\sin x") is None
    assert _issue(p, "prove", ok, r"\sin(2x) \equiv 2\sin x") is not None
    # a wrong value, the same values, a point where the sides are equal
    assert (
        _issue(p, "prove", ok.replace(r"0 \neq 2", r"0 \neq 3"), r"\sin 2x \not\equiv 2\sin x")
        is not None
    )
    bad = r"\sin(2x) \not\equiv 2\sin x;\ \text{counterexample: } x = 0,\ 0 \neq 0"
    assert _issue(p, "prove", bad, r"\sin 2x \not\equiv 2\sin x") is not None
    away = r"\sin(2x) \not\equiv 2\sin x;\ \text{counterexample: } x = 1,\ \sin 2 \neq 2\sin 1"
    assert _issue(p, "prove", away, r"\sin 2x \not\equiv 2\sin x") is None
    q = r"\sin^2 x+\cos^2 x=1"
    assert (
        _issue(q, "prove", r"\sin^{2} x + \cos^{2} x \equiv 1", r"\sin^2 x+\cos^2 x \equiv 1")
        is None
    )
    # a reference about other sides
    assert _issue(p, "prove", ok, r"\sin(5x) \not\equiv 2\sin x") is not None
    # an identity about other sides
    assert _issue(q, "prove", r"\sin^{2} x \equiv 1", r"\sin^2 x+\cos^2 x \equiv 1") is not None


def test_no_answer_is_an_issue() -> None:
    problem = route(parse_latex("x^3-3x").expr, "extrema")
    assert answer_issue(problem, "extrema", None, r"\text{no local maximum}", None) is not None
