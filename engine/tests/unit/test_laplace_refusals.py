r"""Laplace problems without an answer: the reason has to be the right one.

The functions without a transform come from ``tests/data/laplace.toml``, where
``tools/laplace_references.py`` has shown by numbers that the integral has no value."""

from __future__ import annotations

from typing import Any

import pytest
from test_laplace_transforms import DATA

from incal.pipeline import solve

KINDS = {"0": "laplace-none-zero", "inf": "laplace-none-growth"}


def refused(problem: str) -> dict[str, Any]:
    task, _, latex = problem.rpartition("@")
    doc = solve(latex, task or "auto")
    assert doc["status"] == "unsolved"
    assert doc["answer"] is None
    assert doc["error"]
    return doc


@pytest.mark.parametrize("row", DATA["none"], ids=lambda r: r["problem"])
def test_functions_without_a_transform(row: dict[str, Any]) -> None:
    doc = refused(row["problem"])
    assert doc["error_key"] == KINDS.get(row["at"], "laplace-none-pole")
    if doc["error_key"] == "laplace-none-pole":
        assert f"= {row['at']}" in doc["error"]


@pytest.mark.parametrize(
    ("problem", "key"),
    [
        # no function has these transforms: they do not go to 0
        (r"\mathcal{L}^{-1}\{e^{2s}\frac{1}{s}\}", "laplace-none-advance"),
        (r"\mathcal{L}^{-1}\{\sqrt{s}\}", "laplace-none-limit"),
        (r"\mathcal{L}^{-1}\{\ln s\}", "laplace-none-limit"),
        (r"\mathcal{L}^{-1}\{\cos s\}", "laplace-none-limit"),
        # an impulse is possible: nothing is claimed
        (r"\mathcal{L}^{-1}\{s\ln\frac{s+1}{s}\}", "laplace-unknown-inverse"),
        (r"\mathcal{L}^{-1}\{\frac{1}{s^3-2}\}", "laplace-unknown-inverse"),
        (r"\mathcal{L}\{\sin(t^2)\}", "laplace-unknown"),
        # no meaning, or not enough is known
        (r"\mathcal{L}\{\delta(t-1)u(t-1)\}", "laplace-impulse-jump"),
        (r"\mathcal{L}\{\begin{cases}1&0\le t<1\\2&t>2\end{cases}\}", "laplace-gap"),
        (r"\mathcal{L}\{f(t-2)\}", "laplace-unknown-shift"),
        (r"\mathcal{L}^{-1}\{\sin t\}", "route-transform-letter"),
        # equations
        ("laplace@y''+ty=0, y(0)=1, y'(0)=0", "laplace-ode-constant"),
        ("y''+ty=u(t-1)", "laplace-ode-constant"),
        ("laplace@y''+y^2=0, y(0)=1, y'(0)=0", "laplace-ode-linear"),
        (r"y''+\sin y=\delta(t-1)", "laplace-ode-linear"),
        ("laplace@yy'=1", "laplace-ode-linear"),
        (r"laplace@y''+y=0, y(0)=1, y(\pi)=1", "laplace-ode-values-not-one"),
        ("laplace@y'+y=1, y(0)=1, y(1)=1", "laplace-ode-values-count"),
        (r"laplace@y''+y=\tan t", "laplace-unknown"),
        # integral equations
        (r"y'+\int_0^t y(\tau)^2\,d\tau=1, y(0)=0", "laplace-ode-linear"),
        (r"y(t)=1+\int_0^t t\tau y(\tau)\,d\tau", "laplace-ode-kernel"),
        # functions in pieces somewhere else: a later work package
        (r"\int_0^3\begin{cases}1&0\le t<1\\2&t\ge1\end{cases}dt", "route-pieces-later"),
        (r"\lim_{x\to1}\begin{cases}1&x<1\\2&x\ge1\end{cases}", "route-pieces-later"),
    ],
)
def test_the_reason_is_named(problem: str, key: str) -> None:
    assert refused(problem)["error_key"] == key
