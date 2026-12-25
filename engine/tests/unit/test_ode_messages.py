r"""Every message about differential equations can be printed.

A message whose parameter is not passed stops the whole solution, and no test of the steps
sees that before the message is needed: ``y''' + y' = \tan x`` had no answer for this reason.
So the equations here need every message of the files."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import pytest

from incal.pipeline import solve
from incal.present.messages import Bundle

MESSAGES = Path(__file__).parents[2] / "src" / "incal" / "locales" / "en"

FIRST_ORDER = [
    r"y'=\sqrt{y}+x,\ y(0)=0",  # no formula and no power series
    r"(3xy+y^2)+(x^2+xy)y'=0",
    r"(x+y)dx+x\,dy=0",
    r"(y')^2=4y",
    r"(y')^2=y^2,\ y(0)=1",
    r"\frac{du}{dt}=\frac{2t+\sec^2 t}{2u},\ u(0)=-5",
    r"\frac{dy}{dx}=1+e^{y-x+1}",
    r"\frac{dy}{dx}=y(xy^3-1)",
    r"xy'=2y,\ y(0)=0",
    r"xy'=y,\ y(0)=1",
    r"xy'=y\ln|y|",
    r"y'=0",
    r"y'=y^2",
    r"y'+\frac{y}{x}=\sqrt{x},\ y(1)=0",
    r"y'=1+x+y^2+xy^2",
    r"y'=1+x^2-2xy+y^2",
    r"y'=\frac{1}{2\sqrt{x}},\ y(4)=3,\ y(0)=5",
    r"y'=\frac{1}{x},\ y(0)=1",
    r"y'=\frac{1}{y+1}",
    r"y'=\frac{4y-3x}{2x-y}",
    r"y'=\frac{x+y+1}{x+y-1}",
    r"y'=\frac{x+y+4}{x-y-6}",
    r"y'=\frac{x}{y},\ y(0)=0",
    r"y'=\frac{y\ln y}{x}",
    r"y'=\frac{y^4+1}{4y^3}",
    r"y'=\frac{y}{x},\ y(0)=1",
    r"y'=\sin y",
    r"y'=\sqrt[3]{y^2},\ y(0)=1,\ y(3)=0",
    r"y'=\sqrt[3]{y}",
    r"y'=\sqrt{1+y^2}",
    r"y'=\sqrt{1-y^2},\ y(0)=1",
    r"y'=\sqrt{\sqrt{y}},\ y(0)=1",
    r"y'=\sqrt{xy}",
    r"(y')^2=y^2-1",
    r"y'=(1+y^2)^{\frac{3}{2}}",
    r"y'=\frac{\sqrt{2-y^2}}{y}",
    r"y'=kx^2,\ y(0)=1,\ y(1)=3",
    r"y'=xy^3",
    r"y'=y^2,\ y(0)=1,\ y(2)=3",
    r"y=xy'+\sqrt{1+(y')^2}",
    r"y\,dx=2(x+y)dy",
    r"yy'=y",
    r"y(1+2xy)\,dx+x(1-xy)\,dy=0",
    r"x+yy'=x(x^2+y^2)^2",
    r"e^{y'}=x",
    r"(y')^3-x^2y'=0",
    r"(y'-3)(y'+e^x)=0",
    r"y''=e^y",
    r"yy''-(y')^2=y^3",
    r"yy''-(y')^2=-y^4",
    r"yy''=2(y')^2+y^3",
    r"y''+e^y=0,\ y(0)=0,\ y'(0)=0",
    r"x(y')^2-2yy'+x=0",
    r"x=(y')^3+2y'",
    r"y=2xy'-3(y')^2",
    r"x\,dy-y\,dx=(x^2+y^2)\,dy",
]

HIGHER_ORDER = [
    r"(x-1)y''-xy'+y=(x-1)^2",
    r"y''-4xy'+(4x^2-1)y=0",
    r"4xy''+2y'+y=0",
    r"xy''-y'+4x^3y=0",
    r"(1-x^2)y''=xy'",
    r"2x^2y''+3xy'-y=0",
    r"2yy''=1+(y')^2",
    r"x^2y''+xy'+y=0",
    r"x^2y''-x(x+2)y'+(x+2)y=2x^3",
    r"x^3y'''+xy'-y=0",
    r"xy'''+y''=0",
    r"xy''-xy=x^2",
    r"xy''=y',\ y(0)=0,\ y'(0)=0",
    r"y'''+8y=0",
    r"y'''-3y''+3y'-y=\frac{e^x}{x}",
    r"y'''=x",
    r"y''+y=0,\ y(0)=0,\ y(\pi)=1",
    r"y''+y=\cos^2 x",
    r"y''-2y'+y=e^x",
    r"y''+\sin y=0,\ y(0)=\pi,\ y'(0)=0",
    r"y''=2yy'",
    r"y''=y'e^y",
    r"y'=\sqrt{\sqrt{y}},\ y(0)=1",
    r"y^{(4)}+2y''+y=0",
    r"y^{(4)}-2y'''+2y''-2y'+y=0",
    r"yy''+(y')^2=1,\ y(0)=1,\ y'(0)=0",
    r"y''=y'(y+1)",
    r"x^2y''+x^2y'-2y=0",
    r"xy''-2y'+xy=0",
    r"(1+x^2)y''-4xy'+6y=0",
    r"yy''=1+(y')^2",
    r"yy''=1+(y')^2,\ y(0)=2,\ y'(0)=1",
    r"y''=(1+(y')^2)^{\frac{3}{2}}",
    r"y''=-\frac{1}{y^3}",
    r"xyy''-x(y')^2=yy'",
    r"m\ddot{x}+c\dot{x}+kx=F_0\cos(\omega t),\ m>0,\ c>0,\ k>0,\ \omega>0",
    r"y''=1+(y')^2,\ y(0)=0,\ y'(0)=1",
    r"y''=e^y,\ y(0)=0,\ y'(0)=\sqrt{2}",
    r"(1+x^2)y''+1+(y')^2=0",
    r"2x(1-x)y''+(1-2x)y'+2y=0",
    r"(x^5-8x^2-3x)y''-(6x^4-24x-6)y'+12x^3y=0",  # two polynomials
]

SYSTEMS = [
    r"x'=x-xy,\ y'=xy-y,\ x(0)=1,\ y(0)=1",
    r"x'=x-xy,\ y'=xy-y,\ x(0)=2,\ y(0)=0",
    r"tx'=x-y,\ ty'=x+y,\ x(1)=1,\ y(1)=0",
    r"x''=5y',\ y''=-5x'",
    r"x''+y''=t^2,\ x''-y''=4t",
    r"x''+y'=t,\ x'+y'''=1",
    r"x'+2y'=x,\ 3x'+5y'=y",
    r"x'+y'+2x=t,\ x'+y'=1",
    r"x'+y'=1,\ 2x'+2y'=3",
    r"x'+y'=3x,\ x'+y'=3x",
    r"x'+y'=x,\ x'+y'=y",
    r"x'+y-y=1,\ 2x'=2+y'-y'",
    r"x'+y=1,\ x''+y'=t",
    r"x'=xy,\ y'=x",
    r"x'=y,\ y'=0",
    r"2x'+3y'=x,\ 3x'-2y'=y",
]


WITHOUT_FORMULA = [
    r"y'=\sin(x^3),\ y(0)=0",
    r"y''+y=e^{x^2}",
]


WITH_DECIMALS = [
    r"y'''+y'+y=0",
    r"y^{(5)}+y'''+y''=0",
    r"y'''+y'+y=x,\ y(0)=1,\ y'(0)=0,\ y''(0)=0",
]


BY_SERIES = [
    r"(1-x^2)y''-2xy'+\frac{3}{4}y=0",
    r"x^2y''+x^2y'-2y=0",
    r"x^3y''+y=0",
    r"xy''+(1-x)y'+\frac{1}{2}y=0",
    r"xy''+2y'+xy=0,\ y(0)=1",
    r"xy''+y'+xy=0,\ y(0)=1",
    r"xy''+y=0",
    r"xy''-2y'+x^3y=0",
    r"y''+(x+1)y=0,\ y(0)=1",
    r"y''+\sin y=0",
    r"y''+e^xy=0",
    r"y''+xy=0,\ y(0)=1,\ y'(0)=2",
    r"y''-2xy'+y=0",
    r"y''-\frac{y}{x}=0,\ y(1)=1,\ y'(1)=0",
    r"y''=xy",
    r"y''=xy,\ y(0)=1",
    r"y'=\sin(xy)",
    r"y'=x+y^2,\ y(0)=0",
]


@pytest.mark.parametrize(
    ("file", "equations", "messages"),
    [
        ("odes.ftl", FIRST_ORDER, 128),
        ("odes_higher.ftl", HIGHER_ORDER, 92),
        ("odes_systems.ftl", SYSTEMS, 34),
        ("odes_open.ftl", WITHOUT_FORMULA, 4),
        ("odes_series.ftl", BY_SERIES, 50),
        ("odes_decimals.ftl", WITH_DECIMALS, 4),
    ],
    ids=lambda x: x if isinstance(x, str) else "",
)
def test_every_message_is_needed_and_has_its_parameters(
    file: str, equations: list[str], messages: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    used: set[str] = set()
    printed = Bundle.format

    def noted(self: Bundle, key: str, *rest: Any, **more: Any) -> str:
        used.add(key)
        return printed(self, key, *rest, **more)

    monkeypatch.setattr(Bundle, "format", noted)
    for equation in equations:
        solve(equation)
    # the refusals `route-ode-…` have their tests in test_odes_router.py
    keys = re.findall(r"^(ode-[\w-]*) =", (MESSAGES / file).read_text(), re.M)
    assert len(keys) >= messages
    assert [k for k in keys if k not in used] == []
