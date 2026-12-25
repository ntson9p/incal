"""Wrong steps and wrong answers of systems of differential equations: the verifier must
refuse every one of them.

Every step of a correct solution is changed on purpose: a term or a factor more in one of its
equations, another factor when two equations are combined, another starting value, a condition
that is shifted. The systems are chosen so that every rule occurs."""

import re
from collections.abc import Iterator
from dataclasses import replace
from pathlib import Path

import pytest
from test_wrong_ode_steps import INTERVALS, _accepted, _shifted

from incal import pipeline_ode_systems
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import EMPTY_SET, And, Eq, Expr, Frac, In, Pow, Sym, Tuple
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.schema import StepDoc
from incal.present.text import to_text
from incal.router import route
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_system_steps import verify_system_steps
from incal.verify.ode_systems import (
    Family,
    complete_family,
    complete_with_given,
    family_of,
    fits_all,
    holds_where,
    solves_all,
)
from incal.verify.odes import Ode

GOOD = (VStatus.PASSED, VStatus.NUMERIC)
VALUES = ("ode.general-rates", "ode.start-system", "ode.start-constants")

SYSTEMS = [
    r"x'=y,\ y'=-x",
    r"x'=x+2y,\ y'=3x+2y,\ x(0)=1,\ y(0)=4",
    r"x'=2x,\ y'=x+y",
    r"x'=2y+3t,\ y'=-2x+4",
    r"x'+y'=2x,\ x'-y'=2y",
    r"2x'-5x+y'=e^t,\ x'-x+y'=5e^t",
    r"3x'+2y'=x,\ 2x'+5y'=y",
    r"x''=y',\ y'=x",
    r"x'+y'=x,\ x'+y'=y",
    r"x'+y'+x=t,\ x'+y'=1",
    r"x'+y'+2x=t,\ x'+y'=1",
    r"x'-4x+y''=t^2,\ x'+x+y'=0",
    r"x''=5y',\ y''=-5x',\ x(0)=0,\ y(0)=0,\ x'(0)=1,\ y'(0)=0",
    r"tx'=x+y,\ ty'=x+y,\ x(1)=1,\ y(1)=2",
    r"x'=y+\tan t,\ y'=-x,\ x(0)=0,\ y(0)=1",
    r"x'=y,\ y'=\frac{2x}{t^2},\ x(-1)=1,\ y(-1)=1",
    r"x'=y,\ y'=-x,\ x(0)=1",
    r"x'=y,\ y'=-x,\ x(0)=1,\ x(\pi)=1",
    r"x'+y'=1,\ 2x'+2y'=3",
    r"x'+y=1,\ x''+y'=t",
    r"x'=ax+by,\ y'=cx+dy",
    r"x'=x-xy,\ y'=xy-y,\ x(0)=1,\ y(0)=1",
    r"x'=x-xy,\ y'=xy-y,\ x(0)=2,\ y(0)=0",
    r"x'=x^2+y,\ y'=xy,\ x(0)=1,\ y(0)=0",
    r"x'=ax-bxy,\ y'=dxy-cy,\ x(0)=0,\ y(0)=K",
    r"x''=x+y'+y^2,\ y'=y^2-y,\ x(1)=1,\ x'(1)=0,\ y(1)=1",
]

Checked = tuple[Derivation, Ode, Family | None, tuple[Expr, ...]]


@pytest.fixture
def checked(monkeypatch: pytest.MonkeyPatch) -> list[Checked]:
    """The solutions that the pipeline has found correct."""
    found: list[Checked] = []

    def record(
        d: Derivation,
        ode: Ode,
        general: Family | None,
        conditions: tuple[Expr, ...] = (),
        *rest: object,
    ) -> object:
        out = verify_system_steps(d, ode, general, conditions, *rest)  # type: ignore[arg-type]
        if all(map(_accepted, out.steps)):
            found.append((d, ode, general, conditions))
        return out

    monkeypatch.setattr(pipeline_ode_systems, "verify_system_steps", record)
    return found


def _changed(e: Expr, x: Sym, times: bool, rule: str) -> Iterator[Expr]:
    """One of the equations with a term or a factor more on its right side."""
    if isinstance(e, Eq):
        by = num(1) if rule in VALUES else Pow(x, num(7))
        yield Eq(e.lhs, mul(e.rhs, x) if times else add(e.rhs, by))
    elif isinstance(e, And | Tuple):
        items = e.children()
        for i, item in enumerate(items):
            for new in _changed(item, x, times, rule):
                yield type(e)((*items[:i], new, *items[i + 1 :]))


def _wrong(step: Step, ode: Ode) -> Iterator[Step]:
    x = ode.x
    for times in (False, True):
        if times and step.rule_id in VALUES:
            continue
        for after in _changed(step.after, x, times, step.rule_id):
            if not re.search(r"\b0\*x|\b0\*t", to_text(after)):  # 0·x is still 0
                yield replace(step, after=after, children=())
    for i, (name, value) in enumerate(step.bindings):
        if name in ("at", "p", "r"):
            other = (name, add(value, num(1)))
            changed = (*step.bindings[:i], other, *step.bindings[i + 1 :])
            yield replace(step, bindings=changed, children=())
    # what the letters need is a part of the answer, and has a test of its own
    for condition in step.conditions_added if step.rule_id in INTERVALS else ():
        by = Frac(num(1), num(10))
        for move in (by, neg(by)):
            for new in _shifted(condition, move):
                yield replace(step, conditions_added=(new,), children=())
    if not isinstance(step.after, In):
        yield replace(step, after=In(Tuple(ode.functions), EMPTY_SET), children=())


@pytest.mark.parametrize("system", SYSTEMS)
def test_every_changed_step_is_refused(system: str, checked: list[Checked]) -> None:
    document = solve(system)
    assert document["status"] == "full_steps"
    assert checked
    accepted, tried = [], 0
    for d, ode, general, conditions in checked:
        for i, step in enumerate(d.steps):
            for wrong in _wrong(step, ode):
                tried += 1
                changed = replace(d, steps=(*d.steps[:i], wrong))
                result = verify_system_steps(changed, ode, general, conditions).steps[i]
                if _accepted(result):
                    where = "; ".join(map(to_text, wrong.conditions_added))
                    accepted.append((wrong.rule_id, to_text(wrong.after), where))
    assert not accepted
    assert tried > 0


def test_the_systems_have_steps_of_every_rule() -> None:
    def rules(steps: list[StepDoc]) -> Iterator[str]:
        for s in steps:
            yield s["rule_id"]
            yield from rules(s["children"])

    used = {r for e in SYSTEMS for r in rules(solve(e)["steps"])}
    folder = Path(pipeline_ode_systems.__file__).parent / "solvers" / "odes"
    files = ("systems.py", "starting_systems.py", "resting.py")
    source = "".join((folder / f).read_text() for f in files)
    written = {f"ode.{name}" for name in re.findall(r"q\.fact\(\s*\"([a-z-]+)\"", source)}
    assert len(written) > 15
    assert written - used == set()


# -- answers ---------------------------------------------------------------------------------------
def _status(system: str, *formulas: str, where: str = "") -> str:
    """What the certificate says about an answer with constants."""
    ode = route(parse_latex(system).expr, "auto").ode
    assert ode is not None
    ode = replace(ode, given=())
    conditions = tuple(parse_latex(c).expr for c in where.split(",") if c)
    try:
        family = _family(ode, *formulas)
        if solves_all(family, conditions).status not in GOOD:
            return "no solution"
        whole = complete_family(family, conditions)
        return "every solution" if whole.status in GOOD else "not every one"
    except UnsupportedError:
        return "not decided"


def _family(ode: Ode, *formulas: str) -> Family:
    pairs = zip(ode.names, formulas, strict=True)
    items = tuple(Eq(ode.function(name), parse_latex(f).expr) for name, f in pairs)
    return family_of(ode, And(items))


ROTATION = r"x'=y,\ y'=-x"
TOGETHER = r"x'+y'=x,\ x'+y'=y"


@pytest.mark.parametrize(
    ("system", "formulas", "verdict"),
    [
        (ROTATION, (r"C_1\cos t+C_2\sin t", r"C_2\cos t-C_1\sin t"), "every solution"),
        (ROTATION, (r"C_1\sin(t+1)+C_2\cos t", r"C_1\cos(t+1)-C_2\sin t"), "every solution"),
        (ROTATION, (r"C_1\cos t+C_2\sin t", r"C_2\cos t+C_1\sin t"), "no solution"),
        (ROTATION, (r"C_1\cos t+C_2\sin t", r"C_3\cos t-C_4\sin t"), "no solution"),
        (ROTATION, (r"C_1\cos t", r"-C_1\sin t"), "not every one"),
        (ROTATION, (r"(C_1+C_2)\cos t", r"-(C_1+C_2)\sin t"), "not every one"),
        (ROTATION, (r"\cos t", r"-\sin t"), "not every one"),
        # one constant is all here, and two orders do not say so
        (TOGETHER, (r"Ce^{\frac{t}{2}}", r"Ce^{\frac{t}{2}}"), "every solution"),
        (TOGETHER, ("0", "0"), "not every one"),
        (r"tx'=x+y,\ ty'=x+y", ("C_1t^2+C_2", "C_1t^2-C_2"), "every solution"),
        (r"tx'=x+y,\ ty'=x+y", ("C_1t^2", "C_1t^2"), "not every one"),
        (r"x'=2x,\ y'=3y", ("C_1e^{2t}", "C_2e^{3t}"), "every solution"),
        (r"x'=2x,\ y'=3y", ("C_1e^{2t}", "0"), "not every one"),
        (r"x'=ax,\ y'=x", (r"C_1e^{at}", r"\frac{C_1e^{at}}{a}+C_2"), "every solution"),
    ],
)
def test_the_solutions_have_to_be_right_and_all(
    system: str, formulas: tuple[str, ...], verdict: str
) -> None:
    assert _status(system, *formulas) == verdict


def test_the_conditions_for_letters_have_to_be_enough() -> None:
    formulas = (
        r"C_1e^{\sqrt{ab}t}+C_2e^{-\sqrt{ab}t}",
        r"\frac{\sqrt{ab}}{a}(C_1e^{\sqrt{ab}t}-C_2e^{-\sqrt{ab}t})",
    )
    system = r"x'=ay,\ y'=bx"
    assert _status(system, *formulas, where="ab>0") == "every solution"
    assert _status(system, *formulas, where="a>0,b>0") == "every solution"
    for where in ("", "ab>-1", "a>0", "ab<0"):
        assert _status(system, *formulas, where=where) != "every solution", where


@pytest.mark.parametrize(
    ("given", "formulas", "right"),
    [
        ("x(0)=1,y(0)=0", (r"\cos t", r"-\sin t"), True),
        ("x(0)=1,y(0)=0", (r"\cos t+\sin t", r"\cos t-\sin t"), False),
        ("x(0)=1,y(0)=0", None, False),
        # one value leaves a constant, and it has to be in the answer
        ("x(0)=1", (r"\cos t+C\sin t", r"C\cos t-\sin t"), True),
        ("x(0)=1", (r"\cos t", r"-\sin t"), False),
        (r"x(0)=1,x(\pi)=1", None, True),
        (r"x(0)=1,x(\pi)=-1", None, False),
        (r"x(0)=1,x(\pi)=-1", (r"\cos t+C\sin t", r"C\cos t-\sin t"), True),
        (r"x(0)=1,x'(0)=2", (r"\cos t+2\sin t", r"2\cos t-\sin t"), True),
        (r"x(0)=1,x'(0)=2,y(0)=1", None, True),
    ],
)
def test_the_solutions_with_given_values(
    given: str, formulas: tuple[str, ...] | None, right: bool
) -> None:
    ode = route(parse_latex(rf"{ROTATION},{given}").expr, "auto").ode
    assert ode is not None
    general = _family(replace(ode, given=()), r"C_1\cos t+C_2\sin t", r"C_2\cos t-C_1\sin t")
    own = None if formulas is None else _family(ode, *formulas)
    checks = [complete_with_given(general, ode.given, own)]
    if own is not None:
        checks += [solves_all(own), fits_all(own, ode.given), holds_where(own, ode.given, ())]
    assert all(c.status in GOOD for c in checks) is right


def test_an_interval_that_is_too_large_is_refused() -> None:
    system = r"x'=y,\ y'=\frac{2x}{t^2},\ x(-1)=1,\ y(-1)=1"
    ode = route(parse_latex(system).expr, "auto").ode
    assert ode is not None
    own = _family(ode, r"-\frac{1}{t}", r"\frac{1}{t^2}")
    for where, right in (("t<0", True), (r"t \neq 0", False), ("t<1", False), ("t>0", False)):
        found = holds_where(own, ode.given, (parse_latex(where).expr,))
        assert (found.status in GOOD) is right, where
    assert holds_where(own, ode.given, ()).status not in GOOD
