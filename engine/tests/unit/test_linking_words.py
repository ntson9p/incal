r"""Words between the items of a list, ``\text{ for } x > 0``, and functions whose pieces follow
one after the other (ADR-0021 §3). Each input has to give the solution of the same problem
written with commas and ``cases``."""

from __future__ import annotations

from typing import Any

import pytest

from incal.parse import parse_latex
from incal.parse.errors import ParseError
from incal.pipeline import solve


def solution(latex: str) -> dict[str, Any]:
    doc = solve(latex, "auto")
    return {key: doc.get(key) for key in ("status", "answer", "conditions", "steps", "error_key")}


SAWTOOTH = r"\mathcal{L}\{f(t)\},\ f(t)=\begin{cases}t & 0\le t<2\end{cases},\ f(t+2)=f(t)"
TRIANGLE = (
    r"\mathcal{L}\{f(t)\},\ f(t)=\begin{cases}t & 0\le t<1\\ 2-t & 1\le t<2\end{cases},"
    r"\ f(t+2)=f(t)"
)
FORCED = (
    r"y''+4y=f(t),\ y(0)=0,\ y'(0)=0,"
    r"\ f(t)=\begin{cases}1 & 0\le t<\pi\\ 0 & t\ge\pi\end{cases}"
)


@pytest.mark.parametrize(
    ("latex", "same"),
    [
        (r"\mathcal{L}\{f(t)\},\ f(t)=t,\ 0\le t<2,\ f(t+2)=f(t)", SAWTOOTH),
        (r"\mathcal{L}\{f(t)\},\ f(t)=t \text{ for } 0\le t<2,\ f(t+2)=f(t)", SAWTOOTH),
        (
            r"\mathcal{L}\{f(t)\} \text{ where } f(t)=t \text{ if } 0\le t<2,"
            r" \text{ with } f(t+2)=f(t) \text{ for all } t",
            SAWTOOTH,
        ),
        (r"\mathcal{L}\{f(t)\},\ f(t)=t,\ 0\le t<1,\ f(t)=2-t,\ 1\le t<2,\ f(t+2)=f(t)", TRIANGLE),
        (r"y''+4y=f(t),\ y(0)=0,\ y'(0)=0,\ f(t)=1,\ 0\le t<\pi,\ f(t)=0,\ t\ge\pi", FORCED),
        (
            r"y''+4y=f(t) \text{ with } y(0)=0,\ y'(0)=0 \text{ where } f(t)=1"
            r" \text{ for } 0\le t<\pi,\ f(t)=0 \text{ when } t\ge\pi",
            FORCED,
        ),
        (r"\mathcal{L}\{f(t)\},\ f(t)=t^2,\ t>0", r"\mathcal{L}\{t^2\}"),
        (r"\mathcal{L}\{e^{at}\},\ t\ge 0", r"\mathcal{L}\{e^{at}\}"),
        (r"\mathcal{L}^{-1}\{\frac{1}{s-2}\},\ s>2", r"\mathcal{L}^{-1}\{\frac{1}{s-2}\}"),
        (r"y'=2y \text{ with } y(0)=3", r"y'=2y,\ y(0)=3"),
        (r"y'+y=f(t),\ f(t)=\sin t,\ t>0,\ y(0)=1", r"y'+y=\sin t,\ t>0,\ y(0)=1"),
        (r"y''+4y=0 \text{ for all } x", r"y''+4y=0"),
        (r"\int\frac{1}{x^2+a^2}\,dx \text{ for } a>0", r"\int\frac{1}{x^2+a^2}\,dx,\ a>0"),
        (r"\sin x=1 \text{ for } x", r"\sin x=1,\ x"),
    ],
)
def test_the_same_solution(latex: str, same: str) -> None:
    found, wanted = solution(latex), solution(same)
    assert wanted["status"] == "full_steps"
    assert found == wanted


@pytest.mark.parametrize(
    ("latex", "code"),
    [
        (r"x=1 \text{ or } x=2", "parse-unsupported-text"),
        (r"\text{ for } x>0", "parse-unsupported-text"),
        (r"\frac{x \text{ for } x>0}{2}", "parse-unsupported-text"),
        (r"\sin(x \text{ for } x>0)", "parse-unsupported-text"),
        (r"x^2=4 \text{ for }", "parse-unexpected-end"),
        (r"x^2=4 \text{ for }, x", "parse-missing-operand"),
    ],
)
def test_words_in_other_places(latex: str, code: str) -> None:
    with pytest.raises(ParseError) as found:
        parse_latex(latex)
    assert found.value.key == code


@pytest.mark.parametrize(
    ("latex", "key"),
    [
        (r"\mathcal{L}\{f(t)\},\ f(t)=t,\ 0\le t<2", "laplace-gap"),
        (r"\mathcal{L}\{\sin t\}(s+1)", "route-transform-form"),
        (r"\mathcal{L}\{\sin t\}(2)", "route-transform-form"),
        (r"\mathcal{L}\{e^{at}\},\ t>1", "route-conditions-variable"),
        (r"\mathcal{L}^{-1}\{\frac{1}{s-a}\},\ s<1", "route-conditions-variable"),
    ],
)
def test_refusals(latex: str, key: str) -> None:
    assert solve(latex, "auto")["error_key"] == key
