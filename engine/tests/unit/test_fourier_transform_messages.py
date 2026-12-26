r"""Every message about Fourier transforms can be printed, and is needed.

A message whose parameter is not passed stops the whole solution, and no test of the steps
sees that before the message is needed. So the problems here need every message of the file."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import pytest

from incal.pipeline import solve
from incal.present.messages import Bundle, load_bundle

MESSAGES = Path(__file__).parents[2] / "src" / "incal" / "locales" / "en"

PROBLEMS = [
    ("auto", r"\mathcal{F}\{\begin{cases}t^2+1 & t>1\\ 0 & t<1\end{cases}\}"),
    ("auto", r"\mathcal{F}^{-1}\{\frac{\sin 3\omega}{\omega(2+i\omega)}\}"),
    ("auto", r"\mathcal{F}\{t^2e^{-|t|}\}"),
    ("auto", r"\mathcal{F}\{t(u(t)-u(t-1))\}"),
    ("auto", r"\mathcal{F}\{\cosh(t)e^{-t^2}\}"),
    ("auto", r"\mathcal{F}\{\operatorname{sinc}^2(t)\}"),
    ("auto", r"\mathcal{F}\{\frac{d^2}{dt^2}\left(\operatorname{tri}(t)\right)\}"),
    ("auto", r"\mathcal{F}\{\frac{1}{t^2(t^2+1)}\}"),
    ("auto", r"\mathcal{F}\{\cos^2 t\}"),
    ("auto", r"\mathcal{F}^{-1}\{\frac{i\omega}{1+i\omega}\}"),
    ("auto", r"\mathcal{F}^{-1}\{\frac{1}{5-\omega^2+2i\omega}\}"),
    ("auto", r"\mathcal{F}^{-1}\{\frac{4\sin\omega}{\omega}e^{-3i\omega}\}"),
    ("auto", r"\mathcal{F}\{|2t-1|\}"),
    ("auto", r"\mathcal{F}\{e^{i t^2}\}"),
    ("fourier_unitary", r"e^{-ax^2}"),
    ("auto", r"\mathcal{F}\{3\delta(t-5)-2\delta'(t)\}"),
    ("auto", r"\mathcal{F}\{\operatorname{sech}(at)\}"),
    ("auto", r"\mathcal{F}\{f(t)+2f(t-1)\}"),
    ("auto", r"\mathcal{F}\{\frac{1}{t^2+a^2}\}"),
    ("auto", r"\mathcal{F}\{\frac{t}{t^2+2t+5}\}"),
    ("auto", r"\mathcal{F}\{\frac{1}{t^2-1}\}"),
    ("auto", r"\mathcal{F}^{-1}\{\frac{1}{i\omega}+\pi\delta(\omega)\}"),
    ("auto", r"\mathcal{F}^{-1}\{\cos 3\omega\}"),
    ("inverse_fourier_frequency", r"\frac{1}{1+2\pi i\xi}"),
    ("auto", r"\mathcal{F}\{t\cos t\}"),
    ("auto", r"\mathcal{F}\{\operatorname{sgn}(t-1)\}"),
    ("auto", r"\mathcal{F}\{\sin(t)\cos(2t)\}"),
    ("auto", r"\mathcal{F}\{u(-t)\}"),
    ("auto", r"\mathcal{F}\{u(t)\cos(t-1)\}"),
    ("auto", r"\mathcal{F}\{\delta(3t-6)\}"),
    ("auto", r"\mathcal{F}\{t^2\delta(t-3)\}"),
    ("auto", r"\mathcal{F}\{e^{-t}\delta'(t)\}"),
    ("auto", r"\mathcal{F}\{e^{-(1+2i)t}u(t)\}"),
    ("auto", r"\mathcal{F}\{\operatorname{sinc}(2t)\}"),
    ("auto", r"\mathcal{F}\{\frac{\sin(at)}{t}\}"),
    ("auto", r"\mathcal{F}\{\sin(\omega_0t)\}"),
    ("auto", r"\mathcal{F}\{A\cos(\omega_0t+\phi)\}"),
    (
        "auto",
        r"\mathcal{F}\{\begin{cases}-1 & -1<x<0\\ 1 & 0<x<1\\ 0 & \text{otherwise}\end{cases}\}",
    ),
    ("auto", r"\mathcal{F}\{e^{3it}\}"),
    ("auto", r"\mathcal{F}\{f(2t)\}"),
    ("auto", r"\mathcal{F}\{f(-t)\}"),
    ("auto", r"\mathcal{F}\{f(2t-3)\}"),
    ("auto", r"\mathcal{F}^{-1}\{\text{rect}(\omega)\}"),
    ("auto", r"\mathcal{F}\{\begin{cases}t^2 & t>0\\ 0 & t<0\end{cases}\}"),
    ("auto", r"\mathcal{F}\{\sqrt{t^2}\}"),
    ("auto", r"\mathcal{F}\{e^{2t}\}"),
    ("auto", r"\mathcal{F}\{\tanh t\}"),
    ("auto", r"\mathcal{F}\{0\}"),
    ("auto", r"\mathcal{F}\{f(t)*g(t)\}"),
    ("auto", r"\mathcal{F}\{f(t)g(t)\}"),
    ("auto", r"\mathcal{F}\{\int_{-\infty}^{t}f(\tau)\,d\tau\}"),
    ("auto", r"\mathcal{F}^{-1}\{\sin 3\omega\}"),
    ("auto", r"\mathcal{F}^{-1}\{\sin a\omega\}"),
    ("auto", r"\mathcal{F}^{-1}\{\cos a\omega\}"),
    ("auto", r"\mathcal{F}^{-1}\{e^{3i\omega}\}"),
    ("auto", r"\mathcal{F}^{-1}\{\omega^2\}"),
    ("auto", r"\mathcal{F}\{\frac{\sin^2 at}{t^2}\}"),
    ("auto", r"\mathcal{F}\{\frac{1}{t^2-a^2}\}"),
    ("auto", r"\mathcal{F}^{-1}\{e^{ia\omega}\}"),
    ("auto", r"\mathcal{F}\{(t^2+1)u(-t)\}"),
    ("auto", r"\mathcal{F}\{e^{iat}\}"),
    ("auto", r"\mathcal{F}^{-1}\{(1+|\omega|)e^{-|\omega|}\}"),
    ("auto", r"\mathcal{F}\{e^{-t^2}e^{-3t^2}\}"),
    ("auto", r"\mathcal{F}\{u(t+1)-u(t-1)+u(t+2)-u(t-2)\}"),
]
NO_LETTER = "fourier-no-letter"  # when a problem uses f, g, h, q and r


def test_every_message_is_needed_and_has_its_parameters(monkeypatch: pytest.MonkeyPatch) -> None:
    used: set[str] = set()
    printed = Bundle.format

    def noted(self: Bundle, key: str, *rest: Any, **more: Any) -> str:
        used.add(key)
        return printed(self, key, *rest, **more)

    monkeypatch.setattr(Bundle, "format", noted)
    for task, problem in PROBLEMS:
        solve(problem, task)
    text = (MESSAGES / "fourier_transforms.ftl").read_text()
    keys = re.findall(r"^((?:assume-)?fourier-[\w-]+) =", text, re.M)
    assert len(keys) > 100
    assert [k for k in keys if k not in used] == [NO_LETTER]
    assert load_bundle("en").format(NO_LETTER, {})
