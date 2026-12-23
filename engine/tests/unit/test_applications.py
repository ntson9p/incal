r"""P4.9e: the area between curves, the volume of a solid of revolution and
the arc length of a curve (ADR-0018 §6).

The expected values come from SymPy, never from the engine. The region is
read by the router (the input path); then SymPy:

* finds the ends itself: the bounds, else its smallest and largest real
  solution of ``f = g`` (``solveset`` over the reals), or with one line
  ``t = c`` the line and its real solution nearest to ``c`` (all of them
  on one side of it);
* cuts ``[a, b]`` at its own real solutions of ``f = g`` (and, about a line
  ``y = c``, of ``f = c`` and ``g = c``) and integrates on each piece, with
  the sign at the piece's midpoint: ``|f - g|`` (area),
  ``\pi |(f - c)^2 - (g - c)^2|`` (disks and washers: the area of a
  cross-section) or ``2\pi |t - c| |f - g|`` (cylindrical shells);
* arc lengths: SymPy's numerical value of
  ``\int_a^b \sqrt{1 + f'(t)^2}\,dt`` at 40 digits, with its own ``f'``;
* curves whose meeting equation SymPy cannot solve either
  (``e^x = x``): SymPy's numerical value of the integral of the absolute
  value of the integrand over ``[a, b]`` at 40 digits (a crossing the
  engine missed would make the two differ).

The engine's answer must equal SymPy's: exactly (their difference simplifies
to 0) and at 25 digits; a decimal answer ``L \approx d`` (an integral
without a closed form) must lie within half a unit of its last place of
SymPy's value.
"""

from __future__ import annotations

import itertools
import re
from dataclasses import replace
from pathlib import Path
from typing import Any

import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Step, StepKind, VStatus
from incal.ir.build import add, mul, sub
from incal.ir.nodes import Approx, Dec, Derivative, Eq, Expr, Int, Integral, Pow, Root, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.pipeline_applications import SOLVERS, _perfect_square, _Work
from incal.present.messages import load_bundle
from incal.router import route
from incal.verify import equivalent
from incal.verify.applications import (
    Region,
    answer_check,
    defined_inside,
    defined_on,
    integrand_check,
    no_meeting_check,
    numeric_check,
    own_slope,
    sign_on,
    slope_check,
    verify_application,
)

OK = (VStatus.PASSED, VStatus.NUMERIC)
ENGINE = Path(__file__).parents[2] / "src" / "incal"
X = Sym("x")

AREAS = [
    r"y=x^2,\ y=x",
    r"y=x^2,\ x=0,\ x=1",
    r"y=x^2,\ x=1,\ x=0",
    r"y=x^3,\ y=x",
    r"y=\sin x,\ 0 \le x \le 2\pi",
    r"y=x^2-1,\ x=-2,\ x=2",
    r"x=y^2,\ x=4",
    r"x=y^2-1,\ -2 \le y \le 2",
    r"y=\sin x,\ y=\cos x,\ 0 \le x \le \frac{\pi}{2}",
    r"y=x^2,\ y=x+1",
    r"y=\sqrt{x},\ y=x^2",
    r"y=4-x^2,\ y=0",
    r"y=x^4,\ y=x^2,\ -1 \le x \le 1",
    r"y=|x|,\ -1 \le x \le 2",
    r"y=\ln x,\ x=1,\ x=e",
    # one line closes the region; the other end is where the curves meet
    r"y=\sqrt{x},\ y=0,\ x=4",
    r"y=x^2,\ x=1",
    r"y=x^2,\ y=x,\ x=1",
    r"y=x^3,\ y=x,\ x=2",
    r"y=x^3,\ y=x,\ x=-2",
    r"x=y^2,\ x=0,\ y=2",
]

VOLUMES = [
    r"y=\sqrt{x},\ 0 \le x \le 4",
    r"y=x^2,\ y=x",
    r"y=x^2,\ y=x,\ \text{about } y=-1",
    r"y=x^2,\ y=x,\ \text{about } y=2",
    r"y=x^2,\ y=x,\ \text{about } x=0",
    r"y=x^2,\ y=x,\ \text{about } x=-1",
    r"y=x^2,\ y=x,\ \text{about } x=2",
    r"y=\sqrt{x},\ 0 \le x \le 4,\ \text{about } y=2",
    r"y=x^3,\ y=x",
    r"y=x^2-1,\ x=-1,\ x=1",
    r"y=\sin x,\ 0 \le x \le \pi",
    r"y=e^{x},\ 0 \le x \le 1",
    r"y=\frac{1}{x},\ 1 \le x \le 2,\ \text{about } x=0",
    r"x=y^2,\ x=4,\ \text{about } x=4",
    r"x=y^2,\ x=4,\ \text{about } x=-1",
    r"x=y^2,\ x=4,\ \text{about } y=-3",
    r"y=\sqrt{x},\ y=0,\ x=4",
    r"y=\sqrt{x},\ y=0,\ x=4,\ \text{about } x=-1",
    r"y=x^2,\ x=2,\ \text{about } x=0",
]

NUMERIC = [
    (r"y=\sin x,\ 0 \le x \le \pi", "arc_length", True),
    (r"y=x^3,\ 0 \le x \le 1", "arc_length", True),
    (r"y=\frac{1}{x},\ 1 \le x \le 2", "arc_length", True),
    (r"y=\sqrt[3]{x},\ 0 \le x \le 1", "arc_length", True),  # infinite slope at 0
    (r"y=\sqrt[4]{1+x^4},\ 0 \le x \le 1", "volume", False),
    (r"y=\sqrt{1+x^3},\ 0 \le x \le 1", "area", False),
]
"""Integrals without a closed form (or, without the oracle, none the rules
find): a decimal answer, with or without the oracle."""

NO_MEETING = [
    (r"y=e^x,\ y=x,\ 0 \le x \le 1", "area"),
    (r"y=e^{x},\ y=\ln x,\ 1 \le x \le 2", "area"),
    (r"y=e^{x},\ y=x,\ 0 \le x \le 1,\ \text{about } y=-1", "volume"),
    (r"y=e^{x}+\sin x,\ 0 \le x \le 1", "volume"),
    (r"y=e^{x},\ y=x,\ 0 \le x \le 1,\ \text{about } x=-1", "volume"),
]
"""Regions whose curves do not meet on the interval, by an equation no
rule solves (the engine shows it by interval arithmetic)."""

LENGTHS = [
    r"y=x^{\frac{3}{2}},\ 0 \le x \le 4",
    r"y=\frac{x^{2}}{2} - \frac{\ln x}{4},\ 1 \le x \le 2",
    r"y=\ln(\cos x),\ 0 \le x \le \frac{\pi}{4}",
    r"y=\frac{x^{3}}{6} + \frac{1}{2x},\ 1 \le x \le 2",
    r"y=\cosh x,\ 0 \le x \le 1",
    r"y=2x+1,\ 0 \le x \le 3",
    r"y=x^2,\ 0 \le x \le 1",
    r"y=\frac{2}{3}(x-1)^{\frac{3}{2}},\ 1 \le x \le 4",
    r"x=\frac{y^{3}}{3} + \frac{1}{4y},\ 1 \le y \le 3",
    # the slope is infinite at an end: an improper integral
    r"y=\sqrt{1-x^2},\ -1 \le x \le 1",
    r"y=\sqrt{4-x^2},\ 0 \le x \le 2",
]

LENGTHS_BY_AN_ENGINE = [
    r"y=\sqrt{x},\ 0 \le x \le 1",
    r"y=x^{\frac{2}{3}},\ 0 \le x \le 8",
]
"""Improper arc lengths whose integral an engine works out (a gap step)."""


# -- SymPy's values ------------------------------------------------------------------
def _region(source: str, task: str) -> Region:
    found = route(parse_latex(source).expr, task).region
    assert found is not None
    return Region(task, found.variable, found.curves, found.bounds, found.axis, found.line)


def _real_roots(e: sympy.Expr, t: sympy.Symbol, lo: Any = None, hi: Any = None) -> list[Any]:
    domain = sympy.S.Reals if lo is None else sympy.Interval.open(lo, hi)
    roots = sympy.solveset(sympy.simplify(e), t, domain)
    if roots is sympy.S.EmptySet:
        return []
    assert isinstance(roots, sympy.FiniteSet), roots
    return sorted(roots, key=float)


def _integrand(region: Region, f: sympy.Expr, g: sympy.Expr, t: sympy.Symbol) -> sympy.Expr:
    if region.task == "area":
        return f - g
    c = to_sympy(region.level)
    if region.method == "washers":
        return sympy.pi * ((f - c) ** 2 - (g - c) ** 2)
    return 2 * sympy.pi * (t - c) * (f - g)


def _ends(region: Region, f: sympy.Expr, g: sympy.Expr, t: sympy.Symbol) -> tuple[Any, Any]:
    if region.bounds is not None:
        a, b = (to_sympy(e) for e in region.bounds)
        return (a, b) if float(a) <= float(b) else (b, a)
    roots = _real_roots(f - g, t)
    if region.line is not None:
        c = to_sympy(region.line)
        below = [r for r in roots if bool(r < c)]
        above = [r for r in roots if bool(r > c)]
        assert not (below and above), "a region on each side of the line"
        return (below[-1], c) if below else (c, above[0])
    return roots[0], roots[-1]


def _sympy_value(source: str, task: str) -> sympy.Expr:
    """SymPy's area, volume or arc length (see the module docstring)."""
    region = _region(source, task)
    t = to_sympy(region.variable)
    f = to_sympy(region.pair[0])
    g = to_sympy(region.pair[1])
    a, b = _ends(region, f, g, t)
    if task == "arc_length":
        return sympy.Integral(sympy.sqrt(1 + sympy.diff(f, t) ** 2), (t, a, b)).evalf(40)
    integrand = _integrand(region, f, g, t)
    cuts = [f - g]
    if region.method == "washers":
        c = to_sympy(region.level)
        cuts += [f - c, g - c]
    points = sorted(
        {a, b, *(r for e in cuts if e.has(t) for r in _real_roots(e, t, a, b))},
        key=float,
    )
    total = sympy.Integer(0)
    for lo, hi in itertools.pairwise(points):
        mid = (lo + hi) / 2
        sign = sympy.sign(integrand.subs(t, mid).evalf(30))
        total += sign * sympy.integrate(integrand, (t, lo, hi))
    return total


def _answer(doc: Any) -> sympy.Expr:
    answer = parse_latex(doc["answer"]["latex"]).expr
    assert isinstance(answer, Eq)
    return to_sympy(answer.rhs)


def _same(found: sympy.Expr, expected: sympy.Expr, *, exact: bool) -> None:
    assert abs(sympy.N(found - expected, 40)) < sympy.Float("1e-25"), (found, expected)
    if exact:
        assert sympy.simplify(found - expected) == 0, (found, expected)


# -- answers ---------------------------------------------------------------------------
@pytest.mark.parametrize("source", AREAS)
def test_area_is_sympys(source: str) -> None:
    doc = solve(source, "area")
    assert doc["status"] == "full_steps", doc.get("error_key")
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert doc["answer"]["latex"].startswith("A = ")
    _same(_answer(doc), _sympy_value(source, "area"), exact=True)


@pytest.mark.parametrize("source", VOLUMES)
def test_volume_is_sympys(source: str) -> None:
    doc = solve(source, "volume")
    assert doc["status"] == "full_steps", doc.get("error_key")
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert doc["answer"]["latex"].startswith("V = ")
    _same(_answer(doc), _sympy_value(source, "volume"), exact=True)


@pytest.mark.parametrize("source", LENGTHS)
def test_arc_length_is_sympys(source: str) -> None:
    doc = solve(source, "arc_length")
    assert doc["status"] == "full_steps", doc.get("error_key")
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert doc["answer"]["latex"].startswith("L = ")
    _same(_answer(doc), _sympy_value(source, "arc_length"), exact=False)


@pytest.mark.parametrize("source", LENGTHS_BY_AN_ENGINE)
def test_arc_length_by_an_engine_is_sympys(source: str) -> None:
    doc = solve(source, "arc_length")
    assert doc["status"] == "partial_steps", doc.get("error_key")
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert "core.gap" in [s["rule_id"] for s in doc["steps"]]
    _same(_answer(doc), _sympy_value(source, "arc_length"), exact=False)


@pytest.mark.parametrize(("source", "task", "oracle"), NUMERIC)
def test_a_value_without_a_closed_form_is_sympys_rounded(
    source: str, task: str, oracle: bool
) -> None:
    doc = solve(source, task, use_oracle=oracle)
    assert doc["status"] == "full_steps", doc.get("error_key")
    assert doc["verification"]["status"] == "numeric"
    assert "app.numeric" in [s["rule_id"] for s in doc["steps"]]
    name, _, decimal = doc["answer"]["latex"].partition(r" \approx ")
    assert name == {"area": "A", "volume": "V", "arc_length": "L"}[task]
    places = len(decimal.partition(".")[2])
    assert places >= 4
    expected = sympy.N(_sympy_value(source, task), 40)
    assert abs(sympy.Rational(decimal) - expected) <= sympy.Rational(1, 2 * 10**places)


@pytest.mark.parametrize(("source", "task"), NO_MEETING)
def test_curves_that_do_not_meet_are_sympys(source: str, task: str) -> None:
    doc = solve(source, task)
    assert doc["status"] == "full_steps", doc.get("error_key")
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert "app.no-meeting" in [s["rule_id"] for s in doc["steps"]]
    region = _region(source, task)
    t = to_sympy(region.variable)
    f, g = (to_sympy(e) for e in region.pair)
    a, b = _ends(region, f, g, t)
    expected = sympy.Integral(sympy.Abs(_integrand(region, f, g, t)), (t, a, b)).evalf(40)
    _same(_answer(doc), expected, exact=False)


@pytest.mark.parametrize(
    ("source", "task"),
    [
        (r"y=x^2,\ y=x", "area"),
        (r"y=\sin x,\ y=\cos x,\ 0 \le x \le \frac{\pi}{2}", "area"),
        (r"y=|x|,\ -1 \le x \le 2", "area"),
        (r"y=x^2,\ y=x,\ \text{about } y=-1", "volume"),
        (r"y=x^2,\ y=x,\ \text{about } x=-1", "volume"),
        (r"y=\frac{x^{3}}{6} + \frac{1}{2x},\ 1 \le x \le 2", "arc_length"),
    ],
)
def test_without_the_oracle(source: str, task: str) -> None:
    doc = solve(source, task, use_oracle=False)
    assert doc["status"] == "full_steps", doc.get("error_key")
    assert doc["verification"]["status"] in ("passed", "numeric")
    _same(_answer(doc), _sympy_value(source, task), exact=task != "arc_length")


@pytest.mark.parametrize(
    ("source", "task", "key"),
    [
        (r"y=\sin x,\ y=\cos x", "area", "app-region-many"),
        (r"y=x^2,\ y=x^2+1", "area", "app-region-open"),
        (r"y=\frac{1}{x},\ x=-1,\ x=1", "area", "app-not-continuous"),
        (r"y=\sqrt{x},\ 0 \le x \le 4,\ \text{about } y=1", "volume", "app-axis-crosses"),
        (r"y=x^2,\ y=x,\ \text{about } x=\frac{1}{2}", "volume", "app-axis-crosses"),
        (r"y=x^3,\ y=x,\ \text{about } x=0", "volume", "app-axis-crosses"),
        # the slope is infinite inside the interval, or the curve has a corner
        (r"y=\sqrt[3]{x},\ -1 \le x \le 1", "arc_length", "app-not-smooth"),
        (r"y=|x|,\ -1 \le x \le 1", "arc_length", "app-not-smooth"),
        # one line: the curves meet on both sides of it, nowhere, or infinitely often
        (r"y=x^2,\ y=4,\ x=0", "area", "app-region-ambiguous"),
        (r"y=x^2+1,\ x=1", "area", "app-region-open"),
        # the curves cross where no rule solves the equation (x ≈ 0.739)
        (r"y=\cos x,\ y=x,\ 0 \le x \le 1", "area", "app-meet-unsolved"),
        (r"y=\sin x,\ y=0,\ x=\frac{\pi}{2}", "area", "app-region-many"),
    ],
)
def test_refused(source: str, task: str, key: str) -> None:
    doc = solve(source, task)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == key
    assert doc["answer"] is None


# -- the steps -------------------------------------------------------------------------
def _keys(doc: Any) -> list[str]:
    return [s["explanation_key"] for s in doc["steps"]]


@pytest.mark.parametrize(
    ("source", "task", "rule", "key"),
    [
        (r"y=x^2,\ y=x", "area", "app.area", "app-area-ends"),
        (r"y=x^3,\ y=x", "area", "app.area", "app-area-split-ends"),
        (r"y=\sin x,\ 0 \le x \le 2\pi", "area", "app.area", "app-area-axis"),
        (r"x=y^2,\ x=4", "area", "app.area", "app-area-right-ends"),
        (r"y=\sqrt{x},\ 0 \le x \le 4", "volume", "app.washers", "app-disks"),
        (r"y=x^2,\ y=x", "volume", "app.washers", "app-washers-ends"),
        (r"y=x^3,\ y=x", "volume", "app.washers", "app-washers-split-ends"),
        (r"y=x^2,\ y=x,\ \text{about } x=-1", "volume", "app.shells", "app-shells-ends"),
        (r"x=y^2,\ x=4,\ \text{about } y=-3", "volume", "app.shells", "app-shells-right-ends"),
        (r"y=2x+1,\ 0 \le x \le 3", "arc_length", "app.length", "app-length"),
    ],
)
def test_the_set_up_names_the_method(source: str, task: str, rule: str, key: str) -> None:
    doc = solve(source, task)
    setups = [s for s in doc["steps"] if s["rule_id"] == rule]
    assert len(setups) == 1
    assert setups[0]["explanation_key"] == key
    assert setups[0]["verification"]["status"] in ("passed", "numeric")
    assert all(s["verification"]["status"] in ("passed", "numeric") for s in doc["steps"])


@pytest.mark.parametrize(
    ("source", "key"),
    [
        (r"y=\sqrt{x},\ y=0,\ x=4", "app-ends-line"),
        (r"y=x^2,\ y=x,\ x=1", "app-ends-line-through"),
    ],
)
def test_one_line_closes_the_region(source: str, key: str) -> None:
    doc = solve(source, "area")
    keys = _keys(doc)
    assert keys[1] == key
    assert "app-area" in keys
    assert all(s["verification"]["status"] in ("passed", "numeric") for s in doc["steps"])


def test_washers_show_the_radii_at_a_test_point() -> None:
    doc = solve(r"y=x^2,\ y=x,\ \text{about } y=-1", "volume")
    assert _keys(doc)[:3] == ["app-meet", "app-axis-meet-none", "app-axis-meet"]
    side = next(s for s in doc["steps"] if s["rule_id"] == "app.side")
    assert side["explanation_key"] == "app-side-above"
    assert "R = x + 1" in side["explanation"] and "r = x^{2} + 1" in side["explanation"]


def test_curves_of_y_say_right_and_left() -> None:
    doc = solve(r"x=y^2,\ x=4,\ \text{about } x=-1", "volume")
    keys = _keys(doc)
    assert "app-upper-right" in keys and "app-side-above-right" in keys


def test_arc_length_takes_the_root_of_a_perfect_square() -> None:
    doc = solve(r"y=\frac{x^{2}}{2} - \frac{\ln x}{4},\ 1 \le x \le 2", "arc_length")
    assert [s["rule_id"] for s in doc["steps"]][:4] == [
        "app.slope",
        "app.length",
        "app.square",
        "app.root-square",
    ]
    root = doc["steps"][3]
    assert root["after"] == r"\int_{1}^{2} \left(x + \frac{1}{4x}\right)\,dx"


def test_arc_length_simplifies_under_the_root() -> None:
    doc = solve(r"y=\ln(\cos x),\ 0 \le x \le \frac{\pi}{4}", "arc_length")
    rules = [s["rule_id"] for s in doc["steps"]]
    assert rules[:4] == ["app.slope", "app.length", "app.radicand", "app.root-square"]
    assert doc["steps"][3]["after"] == r"\int_{0}^{\frac{\pi}{4}} \sec x\,dx"


def test_a_semicircle_has_steps_to_pi() -> None:
    doc = solve(r"y=\sqrt{1-x^2},\ -1 \le x \le 1", "arc_length")
    assert doc["status"] == "full_steps"
    rules = [s["rule_id"] for s in doc["steps"]]
    assert rules[:4] == ["app.slope", "app.length", "app.radicand", "app.root-fraction"]
    assert doc["steps"][3]["after"] == r"\int_{-1}^{1} \frac{1}{\sqrt{1 - x^{2}}}\,dx"
    _same(_answer(doc), sympy.pi, exact=True)


def test_perfect_square() -> None:
    slope = parse_latex(r"x - \frac{1}{4x}").expr
    found = _perfect_square(slope)
    assert found is not None
    p, q, base = found
    for e, expected in ((p, "x"), (q, r"-\frac{1}{4x}"), (base, r"x + \frac{1}{4x}")):
        assert sympy.simplify(to_sympy(e) - to_sympy(parse_latex(expected).expr)) == 0
    assert _perfect_square(parse_latex(r"2x").expr) is None
    assert _perfect_square(parse_latex(r"x - \frac{1}{2x}").expr) is None


def test_determinism() -> None:
    for source, task in ((r"y=x^3,\ y=x", "volume"), (r"y=\cosh x,\ 0 \le x \le 1", "arc_length")):
        assert solve(source, task) == solve(source, task)


# -- the certificates ----------------------------------------------------------------
def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)


def _work(source: str, task: str) -> tuple[_Work, Any]:
    region = _region(source, task)
    work = _Work(region, Context(variable=region.variable), None, _compare, False, [], {})
    return work, SOLVERS[region.method](work)


def _reverified(work: _Work, steps: tuple[Step, ...]) -> Derivation:
    fresh = tuple(_unverified(s) for s in steps)
    derivation = Derivation(work.region.name, steps[-1].after, fresh, float(len(steps)))
    return verify_application(derivation, work.region, _compare, work.facts)


def _unverified(step: Step) -> Step:
    if step.rule_id.startswith("app."):
        return replace(
            step, verification=None, children=tuple(_unverified(c) for c in step.children)
        )
    return step


def _status(derivation: Derivation, rule: str) -> VStatus:
    found = [s for s in derivation.steps if s.rule_id == rule]
    assert len(found) == 1
    assert found[0].verification is not None
    return found[0].verification.status


def _with_setup(steps: tuple[Step, ...], rule: str, setup: Expr) -> tuple[Step, ...]:
    i = next(i for i, s in enumerate(steps) if s.rule_id == rule)
    return (*steps[:i], replace(steps[i], after=setup), *steps[i + 1 :])


def test_the_certificates_pass_the_engines_steps() -> None:
    for source, task in (
        (r"y=x^3,\ y=x", "area"),
        (r"y=x^2,\ y=x,\ \text{about } y=2", "volume"),
        (r"y=x^2,\ y=x,\ \text{about } x=2", "volume"),
        (r"y=\frac{x^{3}}{6} + \frac{1}{2x},\ 1 \le x \le 2", "arc_length"),
    ):
        work, found = _work(source, task)
        assert found.status == "full_steps"
        derivation = _reverified(work, found.steps)
        assert all(
            s.verification is not None and s.verification.status in OK for s in derivation.steps
        )


@pytest.mark.parametrize(
    ("source", "task", "rule", "wrong"),
    [
        # the lower curve minus the upper one
        (r"y=x^2,\ y=x", "area", "app.area", r"\int_{0}^{1} (x^{2} - x)\,dx"),
        # one piece over a change of the upper curve
        (r"y=x^3,\ y=x", "area", "app.area", r"\int_{-1}^{1} (x - x^{3})\,dx"),
        # a wrong end
        (r"y=x^2,\ y=x", "area", "app.area", r"\int_{0}^{2} (x - x^{2})\,dx"),
        # radii from the x-axis, not from y = -1
        (
            r"y=x^2,\ y=x,\ \text{about } y=-1",
            "volume",
            "app.washers",
            r"\pi\int_{0}^{1} (x^{2} - x^{4})\,dx",
        ),
        # the radius from the y-axis, not from x = -1
        (
            r"y=x^2,\ y=x,\ \text{about } x=-1",
            "volume",
            "app.shells",
            r"2\pi\int_{0}^{1} x(x - x^{2})\,dx",
        ),
        # the arc length without the 1
        (
            r"y=x^2,\ 0 \le x \le 1",
            "arc_length",
            "app.length",
            r"\int_{0}^{1} \sqrt{(2x)^{2}}\,dx",
        ),
    ],
)
def test_a_wrong_set_up_fails(source: str, task: str, rule: str, wrong: str) -> None:
    work, found = _work(source, task)
    assert found.status == "full_steps"
    steps = _with_setup(found.steps, rule, parse_latex(wrong).expr)
    assert _status(_reverified(work, steps), rule) is VStatus.FAILED


def test_wrong_ends_of_a_region_closed_by_a_line_fail() -> None:
    work, found = _work(r"y=x^3,\ y=x,\ x=2", "area")
    assert found.status == "full_steps"
    i = next(i for i, s in enumerate(found.steps) if s.rule_id == "app.ends")
    assert _status(_reverified(work, found.steps), "app.ends") in OK
    for wrong in (r"-1 \le x \le 2", r"0 \le x \le 2"):
        steps = (
            *found.steps[:i],
            replace(found.steps[i], after=parse_latex(wrong).expr),
            *found.steps[i + 1 :],
        )
        assert _status(_reverified(work, steps), "app.ends") is VStatus.FAILED


def test_a_wrong_claim_that_curves_do_not_meet_fails() -> None:
    work, found = _work(r"y=e^x,\ y=x,\ 0 \le x \le 1", "area")
    assert found.status == "full_steps"
    assert _status(_reverified(work, found.steps), "app.no-meeting") in OK
    step = next(s for s in found.steps if s.rule_id == "app.no-meeting")
    region = work.region
    other = replace(step, after=parse_latex(r"e^{x} - x < 0").expr)
    assert no_meeting_check(other, region, _compare, {}).status is VStatus.FAILED
    wrong = replace(step, after=parse_latex(r"e^{x} - 2x > 0").expr)
    assert no_meeting_check(wrong, region, _compare, {}).status is VStatus.FAILED
    # curves that do cross: interval arithmetic cannot show one sign
    crossing = _region(r"y=\cos x,\ y=x,\ 0 \le x \le 1", "area")
    claim = replace(step, before=crossing.meeting, after=parse_latex(r"\cos x - x > 0").expr)
    assert no_meeting_check(claim, crossing, _compare, {}).status is VStatus.UNKNOWN


def test_a_wrong_decimal_fails() -> None:
    work, found = _work(r"y=\sin x,\ 0 \le x \le \pi", "arc_length")
    assert found.status == "full_steps"
    assert found.answer == Approx(work.region.name, Dec("3.8202"))
    steps = _reverified(work, found.steps).steps
    assert _status(_reverified(work, found.steps), "app.numeric") in OK
    step = next(s for s in found.steps if s.rule_id == "app.numeric")
    for wrong in ("3.8203", "3.821", "3.82018"):
        assert numeric_check(replace(step, after=Dec(wrong))).status is VStatus.FAILED
    assert numeric_check(replace(step, after=Int(4))).status is VStatus.UNKNOWN
    right = answer_check(found.answer, steps, work.region, _compare, work.facts)
    assert right.status is VStatus.NUMERIC
    lying = (*steps[:-1], replace(steps[-1], after=Dec("3.8203")))
    wrong_answer = Approx(work.region.name, Dec("3.8203"))
    check = answer_check(wrong_answer, lying, work.region, _compare, work.facts)
    assert check.status is VStatus.FAILED


def test_a_wrong_answer_fails() -> None:
    work, found = _work(r"y=x^2,\ y=x", "area")
    derivation = _reverified(work, found.steps)
    steps = derivation.steps
    right = answer_check(found.answer, steps, work.region, _compare, work.facts)
    assert right.status in OK
    wrong = Eq(work.region.name, parse_latex(r"\frac{1}{5}").expr)
    # no chain of steps reaches the wrong value
    alone = answer_check(wrong, steps, work.region, _compare, work.facts)
    assert alone.status not in OK
    # a last step that claims it: the quadrature disagrees
    lying = (*steps[:-1], replace(steps[-1], after=wrong.rhs))
    assert answer_check(wrong, lying, work.region, _compare, work.facts).status is VStatus.FAILED


def _step(rule: str, before: Expr, after: Expr) -> Step:
    return Step(rule, StepKind.REWRITE, Level.MAJOR, Msg.of("app-radicand.title"), before, after)


def test_a_wrong_rewrite_of_the_integrand_fails() -> None:
    before = Integral(Root(add(Int(1), Pow(mul(Int(2), X), Int(2))), Int(2)), X, Int(0), Int(1))
    right = Integral(Root(add(mul(Int(4), Pow(X, Int(2))), Int(1)), Int(2)), X, Int(0), Int(1))
    wrong = Integral(add(mul(Int(2), X), Int(1)), X, Int(0), Int(1))
    moved = Integral(before.expr, X, Int(0), Int(2))
    step = _step("app.radicand", before, right)
    assert integrand_check(step, _compare).status in OK
    assert integrand_check(replace(step, after=wrong), _compare).status is VStatus.FAILED
    assert integrand_check(replace(step, after=moved), _compare).status is VStatus.FAILED
    outside = replace(step, after=mul(Int(2), right))
    assert integrand_check(outside, _compare).status is VStatus.FAILED


def test_root_of_a_square_holds_only_where_the_base_is_positive() -> None:
    u = sub(X, Int(1))
    root = Root(Pow(u, Int(2)), Int(2))
    step = _step(
        "app.root-square", Integral(root, X, Int(2), Int(3)), Integral(u, X, Int(2), Int(3))
    )
    assert integrand_check(step, _compare).status in OK
    across = _step(
        "app.root-square", Integral(root, X, Int(0), Int(3)), Integral(u, X, Int(0), Int(3))
    )
    assert integrand_check(across, _compare).status is VStatus.FAILED


def test_slope_check() -> None:
    region = _region(r"y=x^2,\ 0 \le x \le 1", "arc_length")
    f = region.curves[0]
    right = _step("app.slope", Derivative(f, X), mul(Int(2), X))
    assert slope_check(right, region, _compare, {}).status in OK
    wrong = replace(right, after=X)
    assert slope_check(wrong, region, _compare, {}).status is VStatus.FAILED


def test_defined_inside_allows_an_infinite_slope_at_an_end_only() -> None:
    def slope(s: str) -> Expr:
        found = own_slope(_region(s + r",\ 0 \le x \le 1", "arc_length"))
        assert found is not None
        return found

    root, circle, cube = slope(r"y=\sqrt{x}"), slope(r"y=\sqrt{1-x^2}"), slope(r"y=\sqrt[3]{x}")
    assert defined_on((root,), X, Int(0), Int(1)) is not True
    assert defined_inside((root,), X, Int(0), Int(1)) is True
    assert defined_inside((circle,), X, Int(-1), Int(1)) is True
    assert defined_inside((cube,), X, Int(0), Int(1)) is True
    assert defined_inside((cube,), X, Int(-1), Int(1)) is None  # infinite at 0, inside
    assert defined_inside((root,), X, Int(-1), Int(1)) is None  # not defined left of 0


def test_sign_on_and_defined_on() -> None:
    one_over = parse_latex(r"x + \frac{1}{4x}").expr
    assert sign_on(one_over, X, Int(1), Int(2)) == 1
    assert sign_on(sub(Int(0), X), X, Int(1), Int(2)) == -1
    assert sign_on(sub(X, Int(1)), X, Int(0), Int(2)) is None
    assert defined_on((parse_latex(r"\sqrt{x}").expr,), X, Int(0), Int(4)) is True
    assert defined_on((parse_latex(r"\frac{1}{x}").expr,), X, Int(-1), Int(1)) is not True


# -- the messages ----------------------------------------------------------------------
def _composed_keys() -> set[str]:
    keys: set[str] = set()
    for base in ("app-area", "app-area-split", "app-shells", "app-shells-split"):
        for right in ("", "-right"):
            keys |= {base + right, base + right + "-ends"}
    keys |= {"app-area-axis", "app-area-axis-right"}
    for base in ("app-disks", "app-washers"):
        for split in ("", "-split"):
            keys |= {base + split, base + split + "-ends"}
    for base in (
        "app-upper",
        "app-above-axis",
        "app-below-axis",
        "app-side-above",
        "app-side-below",
    ):
        for right in ("", "-right"):
            keys |= {base + right, base + right + "-approx"}
    keys |= {"app-meet", "app-meet-none", "app-meet-axis", "app-meet-axis-none"}
    keys |= {"app-axis-meet", "app-axis-meet-none"}
    keys |= {"app-inside", "app-inside-none", "app-inside-none-axis", "app-inside-none-revolution"}
    keys |= {"app-slope", "app-length", "app-square", "app-radicand"}
    keys |= {"app-root-square", "app-root-square-negative", "app-integral", "app-integral-engine"}
    return keys


def test_every_step_message_has_a_title() -> None:
    bundle = load_bundle("en")
    missing = sorted(
        k for k in _composed_keys() if not bundle.has(k) or not bundle.has(f"{k}.title")
    )
    assert not missing


def test_every_error_key_has_a_message() -> None:
    source = (ENGINE / "pipeline_applications.py").read_text()
    keys = set(re.findall(r'AnalysisError\(\s*"(app-[a-z-]+)"', source))
    assert keys >= {"app-axis-crosses", "app-not-smooth", "app-slope-unsolved"}
    bundle = load_bundle("en")
    assert not sorted(k for k in keys if not bundle.has(k))


def test_assumptions_of_a_volume_are_listed() -> None:
    doc = solve(r"y=\sqrt{x},\ 0 \le x \le 4", "volume")
    assert [a["id"] for a in doc["assumptions"]] == ["assume-region-axis", "assume-axis-x"]
    assert doc["status"] == "full_steps"
