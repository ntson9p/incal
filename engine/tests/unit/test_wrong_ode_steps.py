"""Wrong steps of differential equations: the verifier must refuse every one of them.

Every step of a correct solution is changed on purpose: a term or a factor more in its
result, another starting value, a condition that is shifted. A change that the verifier
accepts would be an error that a reader could be shown. The equations are chosen so that
every rule occurs."""

import re
from collections.abc import Iterator
from dataclasses import replace
from pathlib import Path

import pytest

from incal import pipeline_ode
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import And, Eq, Expr, Frac, Ge, Gt, Le, Lt, Or, Pow, Sym, Tuple
from incal.pipeline import solve
from incal.present.schema import StepDoc
from incal.present.text import to_text
from incal.verify.ode_steps import verify_ode_steps
from incal.verify.odes import Ode

GOOD = (VStatus.PASSED, VStatus.NUMERIC)
VALUES = ("ode.start-put", "ode.start-constant", "ode.letter-put", "ode.letter-value")
INTERVALS = ("ode.start-interval", "ode.start-side", "ode.start-edge")

EQUATIONS = [
    r"y'=x^2",
    r"y'=\frac{x}{y}",
    r"yy'=y",
    r"y'=xy+x+y+1",
    r"xy'+y=\sin x",
    r"y'+2y=e^x",
    r"(2x+y)dx+(x+2y)dy=0",
    r"y'=|y|",
    r"y'+y=y^2",
    r"y'=\frac{x+y}{x}",
    r"y'=(x+y)^2",
    r"(y')^2-(x+y)y'+xy=0",
    r"(y')^2=4y",
    r"y=xy'+\sqrt{1+(y')^2}",
    r"y'=y^2,\ y(0)=1",
    r"y'=\frac{y}{x},\ y(-1)=2",
    r"y'=y\cot x,\ y(\frac{\pi}{2})=2",
    r"y'=\frac{x}{y},\ y(0)=0",
    r"y'=\sqrt{x},\ y(0)=1",
    r"y'=3y^{2/3},\ y(0)=0",
    r"\frac{du}{dt}=\frac{2t+\sec^2 t}{2u},\ u(0)=-5",
    r"x^2\frac{dy}{dx}-2xy=3y^4,\ y(1)=\frac{1}{2}",
    r"xy'=y,\ y(0)=1",
    r"2xy'=y,\ y(0)=0",
    r"xy'=ky,\ y(1)=2,\ y(2)=8",
    r"y'=2y,\ y(0)=1,\ y(1)=3",
    r"y'''=x+1",
    r"y''-3y'+2y=0",
    r"y''+4y'+13y=0",
    r"y'''-3y''+3y'-y=0",
    r"y''-3y'+2y=x^2+e^x",
    r"y''+4y=x\cos 2x",
    r"y'''+y'=\sin^2 x",
    r"2y''+2y=\tan x",
    r"x^2y''-3xy'+4y=\ln x",
    r"xy''-y'=x^2",
    r"xy''+y'=0",
    r"yy''=(y')^2",
    r"y''=(y')^2+1",
    r"2xy+(x^2+2y)y'=0,\ y(1)=1",
    r"y''=-ke^y",
    r"y''-3y'+2y=0,\ y(0)=1,\ y'(0)=0",
    r"y''=(y')^2,\ y(0)=5,\ y'(0)=0",
    r"y''+y=\sec x,\ y(0)=1,\ y'(0)=2",
    r"y''+y=0,\ y(0)=0,\ y(\pi)=0",
    r"y''+y=0,\ y(0)=0,\ y(\pi)=1",
    r"y''=2yy'",
    r"y''=6y^2,\ y(0)=1,\ y'(0)=2",
    r"y'+xy=\sqrt{1+x^3},\ y(0)=1",
    r"y''+y=e^{x^2}",
    r"y''+\sin y=0,\ y(0)=\pi,\ y'(0)=0",
    r"(1-x^2)y'-xy=1",
    r"(1-x^2)y''=xy'",
    r"(1+x^2)y''+4xy'+2y=0",
    r"yy''+(y')^2=x",
    r"(1-x^2)y''-2xy'+2y=0",
    r"xy''-(x+1)y'+y=0",
    r"(x-1)y''-xy'+y=(x-1)^2",
    r"yy'=\frac{1}{4\sqrt{x}},\ y(1)=1",
    r"y''-4xy'+(4x^2-1)y=-3e^{x^2}\sin 2x",
    r"4xy''+2y'+y=0",
    r"xy''-y'-4x^3y=8x^3\sin x^2",
    r"(1-x^2)y''-xy'+4y=x",
    r"xy''-(2x-1)y'+(x-1)y=0",
    r"x^2y''+x^2y'-2y=0",
    r"xy''-2y'+xy=0",
    r"(1+x^2)y''-4xy'+6y=0",
    r"y'=(1+y^2)^{\frac{3}{2}}",
    r"(y')^2=y^2-1",
    r"yy''=1+(y')^2",
    r"yy''=1+(y')^2,\ y(1)=2,\ y'(1)=0",
    r"xyy''-x(y')^2=yy'",
    r"y''=y'(y+1)",
    r"y''=(1+(y')^2)^{\frac{3}{2}}",
    r"y''=-\frac{2}{y^3},\ y(0)=1,\ y'(0)=1",
    r"y'''-(a+b)y''+aby'=0",
    r"y(1+2xy)\,dx+x(1-xy)\,dy=0",
    r"x+yy'=x(x^2+y^2)^2",
    r"e^{y'}=x",
    r"(y')^3-x^2y'=0",
    r"y''=e^y",
    r"yy''-(y')^2=y^3",
    r"y''=\frac{(y')^2}{y}-y^3",
    r"y''+e^y=0,\ y(0)=0,\ y'(0)=0",
    r"x(y')^2-2yy'+x=0",
    r"x=(y')^3+2y'",
    r"y=2xy'-3(y')^2",
    r"m\ddot{x}+c\dot{x}+kx=F_0\cos(\omega t),\ m>0,\ c>0,\ k>0,\ \omega>0",
    r"y''=1+(y')^2,\ y(0)=0,\ y'(0)=1",
    r"y''=e^y,\ y(0)=0,\ y'(0)=\sqrt{2}",
    r"(1+x^2)y''+1+(y')^2=0",
    r"2x(1-x)y''+(1-2x)y'+2y=0",
    r"yy''-(y')^2=y^2\ln y",
    r"(y'-3)(y'+e^x)=0",
    r"(y'-1)(y'-x)(y'+y)=0",
    r"(y'-x)^2=0",
    r"y''-a^2y=e^{ax},\ a>0",
    r"y''=-2y^{-3}",
    r"y=xy'-\sqrt{y'}",
    r"x\,dy-y\,dx=(x^2+y^2)\,dy",
    r"y(2x^2y^3+3)\,dx+x(x^2y^3-1)\,dy=0",
    r"y^2\,dx+(xy-1)\,dy=0",
    r"y'=\sqrt{\frac{y}{x+1}}",
    r"y'=\sqrt{\frac{1-y^2}{1-x^2}}",
]

Checked = tuple[Derivation, Ode, tuple[Expr, ...]]


def _accepted(step: Step) -> bool:
    return step.verification is not None and step.verification.status in GOOD


@pytest.fixture
def checked(monkeypatch: pytest.MonkeyPatch) -> list[Checked]:
    """The solutions that the pipeline has found correct."""
    found: list[Checked] = []

    def record(d: Derivation, ode: Ode, conditions: tuple[Expr, ...] = (), *rest: object) -> object:
        out = verify_ode_steps(d, ode, conditions, *rest)  # type: ignore[arg-type]
        if all(map(_accepted, out.steps)):
            found.append((d, ode, conditions))
        return out

    monkeypatch.setattr(pipeline_ode, "verify_ode_steps", record)
    return found


def _changed(e: Expr, x: Sym, times: bool, rule: str) -> Expr | None:
    if isinstance(e, Eq):
        by = num(1) if rule in VALUES else Pow(x, num(7))
        return Eq(e.lhs, mul(e.rhs, x) if times else add(e.rhs, by))
    if isinstance(e, Or | And | Tuple):
        first = _changed(e.children()[0], x, times, rule)
        return None if first is None else type(e)((first, *e.children()[1:]))
    return None


def _shifted(c: Expr, by: Expr) -> Iterator[Expr]:
    """The condition with one of its bounds at another place."""
    if isinstance(c, And):
        for i, one in enumerate(c.items):
            for new in _shifted(one, by):
                yield And((*c.items[:i], new, *c.items[i + 1 :]))
    elif isinstance(c, Lt | Le | Gt | Ge):
        up = isinstance(c, Lt | Le) == isinstance(c.lhs, Sym)
        move = by if up else neg(by)
        at_left = not isinstance(c.lhs, Sym)
        yield type(c)(add(c.lhs, move), c.rhs) if at_left else type(c)(c.lhs, add(c.rhs, move))


def _wrong(step: Step, x: Sym) -> Iterator[Step]:
    for times in (False, True):
        after = (
            None
            if times and step.rule_id in VALUES
            else _changed(step.after, x, times, step.rule_id)
        )
        # 0·x is still 0
        if after is not None and f"0*{x.name}" not in to_text(after):
            yield replace(step, after=after, children=())
    for i, (name, value) in enumerate(step.bindings):
        if name in ("at", "value"):
            other = (name, add(value, num(1)))
            changed = (*step.bindings[:i], other, *step.bindings[i + 1 :])
            yield replace(step, bindings=changed, children=())
    for condition in step.conditions_added:
        by = num(2) if step.rule_id == "ode.factor" else Frac(num(1), num(10))
        for move in (by, neg(by)) if step.rule_id in INTERVALS else (by,):
            for new in _shifted(condition, move):
                yield replace(step, conditions_added=(new,), children=())


@pytest.mark.parametrize("equation", EQUATIONS)
def test_every_changed_step_is_refused(equation: str, checked: list[Checked]) -> None:
    document = solve(equation)
    assert document["status"] != "unsolved"
    assert checked
    accepted, tried = [], 0
    for d, ode, conditions in checked[-3:]:
        for i, step in enumerate(d.steps):
            for wrong in _wrong(step, ode.x):
                tried += 1
                steps = (*d.steps[:i], wrong)
                result = verify_ode_steps(replace(d, steps=steps), ode, conditions).steps[i]
                if _accepted(result):
                    where = "; ".join(map(to_text, wrong.conditions_added))
                    accepted.append((wrong.rule_id, to_text(wrong.after), where))
    assert not accepted
    assert tried > 0


def _other_signs(step: Step) -> Iterator[tuple[Step, tuple[int, ...]]]:
    """The step with ``-f`` for ``f`` in it or in a step inside of it, and where that is."""
    if isinstance(step.after, Eq) and step.after.rhs != num(0):
        after = Eq(step.after.lhs, neg(step.after.rhs))
        yield replace(step, after=after, children=()), ()
    for i, child in enumerate(step.children):
        for new, path in _other_signs(child):
            children = (*step.children[:i], new, *step.children[i + 1 :])
            yield replace(step, children=children), (i, *path)


@pytest.mark.parametrize(
    ("equation", "still_true"),
    [
        (r"y'=\sqrt{\frac{2}{y}}", []),
        (r"y'=\frac{\sqrt{2-y^2}}{y}", []),
        (r"y''=(1+(y')^2)^{\frac{3}{2}}", []),
        # the other one of two solutions, and of two values of C for the same y(0)
        (
            r"y''=-\frac{2}{y^3},\ y(0)=1,\ y'(0)=1",
            ["ode.start-sign", "ode.start-sign", "ode.start-constant"],
        ),
    ],
)
def test_the_other_sign_of_a_root_is_refused(
    equation: str, still_true: list[str], checked: list[Checked]
) -> None:
    """A root is real on one side only, and a check that looks at the other one says nothing."""
    solve(equation)
    d, ode, conditions = checked[-1]
    accepted, tried = [], 0
    for i, step in enumerate(d.steps):
        for wrong, path in _other_signs(step):
            tried += 1
            steps = (*d.steps[:i], wrong)
            result = verify_ode_steps(replace(d, steps=steps), ode, conditions).steps[i]
            for k in path:
                result = result.children[k]
            if _accepted(result):
                accepted.append(result.rule_id)
    assert accepted == still_true
    assert tried > 3


def test_the_equations_have_steps_of_every_rule() -> None:
    def rules(steps: list[StepDoc]) -> Iterator[str]:
        for s in steps:
            yield s["rule_id"]
            yield from rules(s["children"])

    used = {r for e in EQUATIONS for r in rules(solve(e)["steps"])}
    # those of systems are in test_wrong_ode_system_steps.py, those of series in
    # test_wrong_series_steps.py, those with decimals in test_decimal_root_odes.py
    files = sorted(Path(pipeline_ode.__file__).parent.glob("solvers/odes/*.py"))
    source = "".join(
        p.read_text() for p in files if not re.match(r"systems|resting|series_|decimal_", p.name)
    )
    written = {f"ode.{name}" for name in re.findall(r"q\.fact\(\s*\"([a-z-]+)\"", source)}
    assert len(written) > 40
    assert not written - used
