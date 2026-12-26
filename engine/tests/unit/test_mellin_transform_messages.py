r"""Every message about Mellin transforms can be printed, and is needed.

A message whose parameter is not passed stops the whole solution, and no test of the steps
sees that before the message is needed. So the problems here need every message of the file."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import pytest

from incal.pipeline import solve
from incal.present.messages import Bundle

MESSAGES = Path(__file__).parents[2] / "src" / "incal" / "locales" / "en"

PROBLEMS = [
    ("inverse_mellin", r"(s-1)^5\Gamma(s)"),
    ("auto", r"\mathcal{M}\{\frac{1}{(x+1)(x^2+1)}\}"),
    ("mellin", r"\operatorname{erf}(x)+e^{-x}-\tanh x-\frac{1}{1+x}"),
    ("inverse_mellin", r"\frac{1}{(s+1)(s+2)^2}"),
    ("inverse_mellin", r"F(s)G(1-s)"),
    ("mellin", r"\mathcal{M}\{\ln(x)u(1-x)\}"),
    ("mellin", r"4\ln(1+x)"),
    ("mellin", r"\int_0^xf(t)\,dt"),
    ("inverse_mellin", r"\Gamma(-s), 0<s<1"),
    ("mellin", r"\frac{1}{(2+2x)^2}"),
    ("mellin", r"\mathcal{M}\{\sin^2 x\}"),
    ("inverse_mellin", r"\frac{\Gamma(s)}{s}, -1<s<0"),
    ("mellin", r"\mathcal{M}\{\frac{1}{1-x}\}"),
    ("inverse_mellin", r"\frac{1}{(s+1)(s+2)^2}, s<-2"),
    ("auto", r"\mathcal{M}^{-1}\{2^se^{s^2}\}"),
    ("mellin", r"\int_0^\infty\sin(xv)e^{-v}\,dv"),
    ("inverse_mellin", r"0"),
    ("mellin", r"0"),
    ("mellin", r"5"),
    ("mellin", r"E_1(x)"),
    ("inverse_mellin", r"F(s)G(s)"),
    ("mellin", r"\delta(x+1)"),
    ("mellin", r"e^{-t}+f(x)"),
    ("inverse_mellin", r"vtuwF(s)G(s)"),
    ("mellin", r"3\delta(x-2)"),
    ("inverse_mellin", r"\frac{F(s)}{s}"),
    ("inverse_mellin", r"\frac{3^s}{s+2}"),
    ("mellin", r"e^{-ax}\sin(bx)"),
    ("inverse_mellin", r"\Gamma(s), s+1>0"),
    ("mellin", r"u(1-x)-x^2u(x-1)"),
    ("inverse_mellin", r"\frac{2^s}{s^2+4}"),
    ("inverse_mellin", r"s\cdot 2^{-s}F(s)"),
    ("mellin", r"\frac{1}{(1-x)^2}"),
    ("inverse_mellin", r"\frac{2^s}{s}, s<0"),
    ("mellin", r"(x-1)^{-1/3}u(x-1)"),
    ("mellin", r"\frac{1}{\sinh^2x}"),
    ("mellin", r"e^{-x}\cdot 2^{-x}"),
    ("inverse_mellin", r"\frac{2^s}{(s+1)^2}"),
    ("mellin", r"\mathcal{M}\{f'(x)\}"),
    ("inverse_mellin", r"\frac{1}{s^2+4}, s<0"),
    ("inverse_mellin", r"\mathcal{M}^{-1}\{1\}"),
    ("mellin", r"\operatorname{Ei}(-x)"),
    ("inverse_mellin", r"\frac{2^s}{s^2+4}, s<0"),
    ("inverse_mellin", r"\frac{F(s)}{s}, -1<s<1"),
    ("mellin", r"\int_x^\infty f(v)\,dv"),
    ("mellin", r"\mathcal{M}\{\ln|1-x|\}"),
    ("mellin", r"\operatorname{erfc}(2x)"),
    ("mellin", r"\ln(1+x)+e^{-x}-e^{-2x}"),
    ("mellin", r"\mathcal{M}\{\arctan x\}"),
    ("auto", r"\mathcal{M}\{\coth x-1\}"),
    ("inverse_mellin", r"\mathcal{M}^{-1}\{F(2s)\}"),
    ("inverse_mellin", r"\mathcal{M}^{-1}\{F'(s)\}"),
    ("inverse_mellin", r"\frac{2^s}{(s+1)^2}, s<-1"),
    ("inverse_mellin", r"\mathcal{M}^{-1}\{F(s+1)\}"),
    ("auto", r"\mathcal{M}\{(1-x)u(1-x)\}"),
    ("mellin", r"\mathcal{M}\{x^2e^{-3x^2}\}"),
    ("auto", r"\mathcal{M}\{(1-e^{-x})^2\}"),
    ("mellin", r"\mathcal{M}\{\ln(1-e^{-x})\}"),
    ("auto", r"\mathcal{M}\{xe^{-x}\cos x\}"),
    ("auto", r"\mathcal{M}\{\ln(1+e^{-x})\}"),
    ("mellin", r"\mathcal{M}\{e^{-(\ln x)^2}\}"),
    ("inverse_mellin", r"\mathcal{M}^{-1}\{\Gamma(s)^2\}"),
    ("mellin", r"\mathcal{M}\{\frac{1}{x^2+x+1}\}"),
    ("mellin", r"\mathcal{M}\{\frac{\ln x}{x-1}\}"),
    ("mellin", r"\mathcal{M}\{\frac{1}{\sinh x}\}"),
    ("mellin", r"\mathcal{M}\{\cos(\ln x)u(1-x)\}"),
    ("auto", r"\mathcal{M}\{(1-x)^{a-1}u(1-x)\}"),
    ("auto", r"\mathcal{M}\{\sin(2\ln x)u(1-x)\}"),
    ("auto", r"\mathcal{M}\{\frac{1}{\cosh^2 x}\}"),
    ("inverse_mellin", r"\mathcal{M}^{-1}\{\frac{s}{s^2+4}\}"),
    ("auto", r"\mathcal{M}^{-1}\{\Gamma(s)\psi(s)\}"),
    ("inverse_mellin", r"\frac{(s+3)\Gamma(s)}{\Gamma(s+4)}"),
    ("mellin", r"\mathcal{M}\{\operatorname{arccot} x\}"),
    ("mellin", r"\int_0^\infty f(\frac xv)g(v)\frac{dv}{v}"),
    ("mellin", r"\mathcal{M}\{\ln\left|\frac{1+x}{1-x}\right|\}"),
    ("mellin", r"\mathcal{M}\{J_1(2x)\}"),
]


def test_every_message_is_needed_and_has_its_parameters(monkeypatch: pytest.MonkeyPatch) -> None:
    used: set[str] = set()
    printed = Bundle.format

    def noted(self: Bundle, key: str, *rest: Any, **more: Any) -> str:
        used.add(key)
        return printed(self, key, *rest, **more)

    monkeypatch.setattr(Bundle, "format", noted)
    for task, problem in PROBLEMS:
        solve(problem, task)
    text = (MESSAGES / "mellin.ftl").read_text()
    keys = re.findall(r"^((?:assume-)?mellin[\w-]+) =", text, re.M)
    assert len(keys) > 100
    assert [k for k in keys if k not in used] == []
