r"""Wrong steps of the solutions by a series: the verifier must refuse every one of them.

In every step every whole number is changed by 1, one after the other: a factor, a power, an
index, a value. The only changes that may pass leave a statement true: another constant
factor in front of ``C_1``, or in an equation ``2a_2 = 0``."""

from __future__ import annotations

import re
from collections.abc import Iterator
from dataclasses import replace
from pathlib import Path

import pytest
from test_wrong_ode_steps import Checked

from incal import pipeline_ode, pipeline_ode_series
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.build import num
from incal.ir.nodes import And, Expr, Int, Tuple
from incal.pipeline import solve
from incal.present.schema import StepDoc
from incal.present.text import to_text
from incal.verify.ode_steps import verify_ode_steps
from incal.verify.odes import Ode

GOOD = (VStatus.PASSED, VStatus.NUMERIC)
OWN = re.compile(r"ode\.(series|frobenius|terms)-")
EQUATIONS = [
    # power series about an ordinary place
    r"y''=xy",
    r"y''-2xy'+y=0",
    r"y''+xy'+2y=x",
    r"y''-xy=1,\ y(0)=0,\ y'(0)=0",
    r"(2+x^2)y''-xy'+4y=0",
    r"y''+(x+1)y=0",
    r"y''-xy=0,\ y(1)=1,\ y'(1)=0",
    # about a singular place, with and without a logarithm
    r"4xy''+2y'+xy=0",
    r"xy''+y'+xy=0",
    r"x^2y''+xy'+(x^2-1)y=0",
    r"xy''+y=0",
    r"xy''+3y'-y=0",
    r"3x^2y''-xy'+(1+x)y=0",
    r"x^2y''+(x^2+\frac{1}{4})y=0",
    r"xy''+y'+xy=0,\ y(0)=1",
    # one coefficient after the other
    r"y'=\sin(xy),\ y(0)=1",
    r"y'=x^2+y^2",
    r"y'=\ln(y)+x",
    r"y''+e^xy=0",
    r"y''+\sin y=0,\ y(0)=1,\ y'(0)=0",
    r"y''=y^2+x,\ y(0)=1",
    r"x'=x-xy,\ y'=xy-y,\ x(0)=2,\ y(0)=1",
    r"x'+2y'=xy,\ x'-y'=x+t,\ x(0)=1,\ y(0)=0",
    # values that are 0
    r"y'=x^2+y^2,\ y(0)=0",
    r"y'=x^2+y^2,\ y(1)=0",
]


STILL_TRUE = {
    # another factor in one of the equations between the coefficients
    r"y''=xy": ["3*a_2 = 0"],
    r"4xy''+2y'+xy=0": ["3*r*(2*r - 1)*a_0 = 0", "3*(r + 1)*(2*r + 1)*a_1 = 0"],
    r"x^2y''+(x^2+\frac{1}{4})y=0": [
        "2/4*(2*r - 1)^2*a_0 = 0",
        "1/5*(2*r - 1)^2*a_0 = 0",
        "2/4*(2*r + 1)^2*a_1 = 0",
        "1/5*(2*r + 1)^2*a_1 = 0",
    ],
    # a multiple of C_1 is any number too
    r"xy''+3y'-y=0": ["C_1*sum(3*x^k/(k!*(k + 2)!), k, 0, oo)"] * 2,
    # the next term is 2x^11/2079
    r"y'=x^2+y^2,\ y(0)=0": ["y = x^3/3 + x^7/63 + O(x^11)"],
}
"""Where a changed number leaves a statement true"""


@pytest.fixture
def checked(monkeypatch: pytest.MonkeyPatch) -> list[Checked]:
    """The solutions that the pipeline has found correct."""
    found: list[Checked] = []

    def record(d: Derivation, ode: Ode, conditions: tuple[Expr, ...] = (), *rest: object) -> object:
        out = verify_ode_steps(d, ode, conditions, *rest)  # type: ignore[arg-type]
        if all(map(_is_accepted, out.steps)):
            found.append((d, ode, conditions))
        return out

    monkeypatch.setattr(pipeline_ode_series, "verify_ode_steps", record)
    return found


def _is_accepted(step: Step) -> bool:
    if step.verification is None or step.verification.status not in GOOD:
        return False
    return all(map(_is_accepted, step.children))


def _wrong(step: Step) -> Iterator[Step]:
    for i, child in enumerate(step.children):
        if _is_own(child):
            for new in _wrong(child):
                yield replace(step, children=(*step.children[:i], new, *step.children[i + 1 :]))
    for path, node in step.after.walk():
        if isinstance(node, Int):
            after = step.after.replace_at(path, num(node.value + 1))
            yield replace(step, after=after, children=())
    if isinstance(step.after, And | Tuple) and len(step.after.items) > 1:
        for i in range(len(step.after.items)):  # one of the statements is missing
            rest = (*step.after.items[:i], *step.after.items[i + 1 :])
            if step.rule_id.endswith(("compare", "start", "try")):
                after = rest[0] if len(rest) == 1 else type(step.after)(rest)
                yield replace(step, after=after, children=())


@pytest.mark.parametrize("equation", EQUATIONS)
def test_every_changed_number_is_refused(equation: str, checked: list[Checked]) -> None:
    solve(equation)
    d, ode, conditions = max(checked, key=lambda c: sum(map(_is_own, c[0].steps)))
    accepted, tried = [], 0
    for i, step in enumerate(d.steps):
        if not _is_own(step):
            continue
        for wrong in _wrong(step):
            tried += 1
            steps = (*d.steps[:i], wrong)
            result = verify_ode_steps(replace(d, steps=steps), ode, conditions).steps[i]
            if _is_accepted(result):
                accepted.append(to_text(wrong.after))
    fine = STILL_TRUE.get(equation, [])
    assert len(accepted) == len(fine), accepted
    assert all(part in text for part, text in zip(fine, accepted, strict=True)), accepted
    assert tried > 40


def _is_own(step: Step) -> bool:
    return OWN.match(step.rule_id) is not None


def test_the_equations_have_steps_of_every_rule() -> None:
    def rules(steps: list[StepDoc]) -> Iterator[str]:
        for s in steps:
            yield s["rule_id"]
            yield from rules(s["children"])

    used = {r for e in EQUATIONS for r in rules(solve(e)["steps"]) if OWN.match(r)}
    folder = Path(pipeline_ode.__file__).parent / "solvers" / "odes"
    source = "".join(p.read_text() for p in sorted(folder.glob("series_*.py")))
    written = {
        f"ode.{n}" for n in re.findall(r"fact\(\s*\"((?:series|frobenius|terms)-[a-z-]+)\"", source)
    }
    assert len(written) > 20
    assert written - used == set()
