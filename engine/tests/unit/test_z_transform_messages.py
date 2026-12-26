r"""Every message about Z transforms can be printed, and is needed.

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
    ("auto", r"y[n]-\frac12y[n-1]=u[n]-u[n-4]"),
    ("auto", r"y[n]-y[n-1]=x[n-1], y[-1]=2"),
    ("z_transform", r"\begin{cases}n & n<3\\ 2^n & n\ge 3\end{cases}"),
    ("z_transform", r"a_{n+1}=2a_n, a_1=1"),
    ("auto", r"\mathcal{Z}\{na^nx[n-1]\}"),
    ("z_transform", r"u[-n]"),
    ("auto", r"y[n]+y[n-2]=\delta[n]"),
    ("inverse_z_transform", r"\frac{1}{z^2+4}"),
    ("auto", r"y[n]-y[n-1]=x[n]"),
    ("z_transform", r"\frac{1}{(n+1)(n+2)}"),
    ("z_transform", r"y[n]-\frac12y[n-1]=0"),
    ("inverse_z_transform", r"(z-1)\ln\frac{z}{z-1}"),
    ("inverse_z_transform", r"\frac{z}{z^2-2z\cosh b+1}"),
    ("auto", r"\mathcal{Z}^{-1}\{X'(z)\}"),
    ("auto", r"y[n]-2y[n-1]=3^nu[n], y[0]=1"),
    ("auto", r"\mathcal{Z}\{n(\frac12)^{|n|}\}"),
    ("auto", r"\mathcal{Z}\{\cos(\frac{\pi(n-1)}{2})u[n-1]\}"),
    ("auto", r"\mathcal{Z}^{-1}\{\frac{1-z^{-3}}{1-z^{-1}}\}"),
    ("inverse_z_transform", r"0"),
    ("z_transform", r"0"),
    ("z_transform", r"n!"),
    ("z_transform", r"|n-2|"),
    ("inverse_z_transform", r"X(2z)"),
    ("z_transform", r"2^n|n|"),
    ("z_transform", r"|n|x[n]"),
    ("z_transform", r"(n+1)2^n"),
    ("inverse_z_transform", r"\sqrt{z}"),
    ("z_transform", r"\cos(n\pi)"),
    ("z_transform", r"\cos^2(bn)"),
    ("inverse_z_transform", r"\sin\frac1z"),
    ("z_transform", r"n\delta[n-2]"),
    ("z_transform", r"2^nu[n]u[5-n]"),
    ("inverse_z_transform", r"\ln(1-2z^{-1})"),
    ("z_transform", r"T(n)=2T(n/2)+n"),
    ("z_transform", r"2^nu[n]u[50-n]"),
    ("inverse_z_transform", r"\frac{z^3}{z-1}"),
    ("z_transform", r"\sum_{k=0}^n 2^k"),
    ("inverse_z_transform", r"zY(z)-zy[0]-2Y(z)"),
    ("z_transform", r"e^{-anT}\cos(bnT)"),
    ("inverse_z_transform", r"\ln\frac{z-2}{z-3}"),
    ("z_transform", r"n\cos\frac{n\pi}{2}"),
    ("inverse_z_transform", r"\frac{z}{(z^2+1)^2}"),
    ("inverse_z_transform", r"\frac{1}{(z-1)(z-2)}"),
    ("z_transform", r"y[n+1]=ny[n], y[0]=1"),
    ("z_transform", r"y[n+2]-y[n]=0, y[4]=2"),
    ("inverse_z_transform", r"\frac{z^3}{z-1}, |z|>1"),
    ("z_transform", r"\sum_{k=0}^n 2^k3^{n-k}"),
    ("inverse_z_transform", r"\frac{z-1}{z-\frac12}X(z)"),
    ("z_transform", r"y[n]-y[n-1]=x[n], y[-3]=2"),
    ("auto", r"\mathcal{Z}\{-a^nu[-n-1]\}"),
    ("auto", r"\mathcal{Z}\{\delta[2-n]\}"),
    ("inverse_z_transform", r"\frac{z}{(z-1)(z-2)}, |z|>1"),
    ("auto", r"\mathcal{Z}^{-1}\{zX''(z)\}"),
    ("z_transform", r"y[n+2]-y[n]=0, y[0]=1, y[5]=3"),
    ("z_transform", r"y[n+2]-y[n]=0, y[0]=1, y[4]=3"),
    ("inverse_z_transform", r"\frac{z\sin b}{z^2-2z\cos b+1}"),
    ("auto", r"\mathcal{Z}^{-1}\{\cosh\frac{1}{z}\}"),
    ("auto", r"\mathcal{Z}^{-1}\{\frac{z}{z-2}\}, z>2"),
    ("auto", r"\mathcal{Z}^{-1}\{\frac{z}{z^2-az+a^2}\}"),
    ("inverse_z_transform", r"abcdefghijklmopqrstuvwxy\frac{z}{z^2-6z+4}"),
    ("z_transform", r"x[n+1]=x[n]+y[n], y[n+1]=x[n], x[0]=1, y[0]=0"),
    ("auto", r"\mathcal{Z}^{-1}\{\frac{z}{z^2-4z\cosh b+4}\}"),
    ("auto", r"\mathcal{Z}^{-1}\{\frac{z}{z^2-2z\cosh 2c+1}\}"),
    ("auto", r"\mathcal{Z}^{-1}\{\frac{z}{z^2-2az\cosh 2c+a^2}\}"),
    ("z_transform", r"y[n+5]-y[n+1]+3y[n]=0, y[0]=1, y[1]=0, y[2]=0, y[3]=0,y[4]=0"),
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
    text = (MESSAGES / "z_transforms.ftl").read_text()
    keys = re.findall(r"^((?:assume-)?z-[\w-]+) =", text, re.M)
    assert len(keys) > 100
    assert [k for k in keys if k not in used] == []
