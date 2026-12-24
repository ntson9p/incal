r"""The checks of expansions with ``O(\dots)`` and of series with a general term
(work package P5.6): right answers pass, and answers with a wrong coefficient, a
wrong order, a missing term or a wrong set are rejected. The right ones are
those of ``tests/data/expansions.toml``, whose references come from mpmath."""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction

import mpmath
import pytest

from incal.core.rules import Context
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.nodes import (
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Gt,
    In,
    Int,
    Lt,
    Meta,
    Mul,
    Or,
    Sym,
    Table,
    Tuple,
)
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.present.messages import load_bundle
from incal.solvers.expansions.first import Place, first_terms
from incal.solvers.expansions.forms import rewritten
from incal.solvers.expansions.full import full_series
from incal.solvers.sums.common import Chain
from incal.verify.constants import ONE
from incal.verify.evaluate import mp_value
from incal.verify.expansion_check import verify_expansion
from incal.verify.expansions import Asked, Reader, missing, same_on_both_sides
from incal.verify.full_expansion import verify_full
from incal.verify.growth import constant, direction

GOOD = {VStatus.PASSED, VStatus.NUMERIC}
PARTS = Meta(hints=("parts",))
X = Sym("x")
INF = Const(ConstKind.INF)


def read(latex: str) -> Expr:
    return parse_latex(latex).expr


def with_order(terms: str, order: str) -> Expr:
    """``x + O(x^3)`` for ``x + q`` and ``x^3``."""
    return substitute(read(terms), {Sym("q"): Apply("O", (read(order),))})


def region(latex: str) -> Claim:
    if latex == "all":
        return Claim("valid_everywhere", (X,))
    items = []
    for part in latex.split(", "):
        either = [read(p) for p in part.split(" or ")]
        items.append(either[0] if len(either) == 1 else Or(tuple(either)))
    return Claim("valid_for", tuple(items))


def asked(f: str, at: str, degree: int | None = None) -> Asked:
    side = at[-1] if at.endswith(("+", "-")) else None
    at = at.rstrip("+-") if side else at
    a: Expr = {"inf": INF, "-inf": Const(ConstKind.NEG_INF)}.get(at) or read(at)
    return Asked(read(f), X, a, side, degree)


def status(f: str, at: str, terms: str, order: str, where: str = "") -> VStatus:
    """The verdict for ``f`` equal to the terms, in which ``q`` stands for
    ``O(order)``, for the numbers ``where``. A degree is written ``0,4``."""
    at, _, degree = at.partition(",")
    q = asked(f, at, int(degree) if degree else None)
    said: Expr = Eq(q.f, with_order(terms, order))
    if where:
        said = Tuple((said, region(where)), PARTS)
    chain = Chain(q.f)
    chain.go(said, "series.result", "series-result", {})
    return verify_expansion(chain.derivation(), q)[1].status


def full_status(f: str, at: str, series: str, shown: str, where: str) -> VStatus:
    q = asked(f, at)
    said = Claim("expansion", (q.f, read(series), read(shown)))
    answer = Tuple((said, region(where)), PARTS)
    chain = Chain(q.f)
    chain.go(answer, "series.result", "series-back", {})
    return verify_full(chain.derivation(), q)[1].status


def finite_status(f: str, at: str, terms: str, where: str) -> VStatus:
    q = asked(f, at)
    answer = Tuple((Eq(q.f, read(terms)), region(where)), PARTS)
    chain = Chain(q.f)
    chain.go(answer, "series.finite", "series-ends", {})
    return verify_full(chain.derivation(), q)[1].status


# -- the arithmetic of expansions ------------------------------------------------------------------
@pytest.mark.parametrize(
    ("f", "at"),
    [
        (r"\sin x", "0"),
        (r"x + x^{\frac32} - \sqrt[3]{x}", "0+"),
        (r"e^x - 1 - x", "0-"),
        (r"\ln x + x", "0+"),
        (r"1 + \frac{\ln x}{x}", "inf"),
        (r"x^2 + \pi x + e", "inf"),
        (r"\frac{1}{x} + e^{-x}", "inf"),
        (r"\cos x", r"\frac{\pi}{2}"),
        (r"\sqrt{x}", "4"),
        (r"\sqrt{x^2+1} - x", "inf"),
    ],
)
def test_the_arithmetic_of_expansions(f: str, at: str) -> None:
    r"""``f \cdot \frac1f - 1`` and the like have no terms, and what is left
    out is small."""
    side = asked(f, at).sides[0]
    for terms in (4, 8, 16):
        r = Reader(side, terms)
        w = r.work
        s = r.of(read(f))
        gaps = [w.add(w.times(s, w.inverse(s)), constant(-ONE))]
        small = w.times(s, w.inverse(w.add(constant(ONE), w.times(s, s))))  # f/(1+f^2)
        sine, cosine = w.sine_cosine(small)
        gaps.append(w.add(w.times(sine, sine), w.times(cosine, cosine), constant(-ONE)))
        up, down = w.exponential(small), w.exponential(w.negative(small))
        gaps.append(w.add(w.times(up, down), constant(-ONE)))
        gaps.append(w.add(w.logarithm(up), w.negative(small)))
        for gap in gaps:
            assert not gap.terms, f"{terms}: {gap}"
            assert gap.rest is None or direction(gap.rest) < 0


# -- first terms and O -----------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("f", "at", "terms", "order", "where"),
    [
        (r"\frac{1}{\sin x}", "0", r"\frac{1}{x} + \frac{x}{6} + \frac{7x^3}{360} + q", "x^5", ""),
        (
            r"\frac{1}{\sin x}",
            "0,3",
            r"\frac{1}{x} + \frac{x}{6} + \frac{7x^3}{360} + q",
            "x^5",
            "",
        ),
        (r"\frac{1}{\sin x}", "0", r"\frac{1}{x} + q", "x", ""),
        (r"\sqrt{x^2+x}", "inf", r"x + \frac12 - \frac{1}{8x} + q", r"\frac{1}{x^2}", ""),
        (r"\sqrt{x^2+x}", "-inf", r"-x - \frac12 + \frac{1}{8x} + q", r"\frac{1}{x^2}", ""),
        (r"\sqrt{\sin x}", "0", r"\sqrt{x} - \frac{x^{5/2}}{12} + q", "x^{9/2}", "x > 0"),
        (r"\ln(\sin x)", "0", r"\ln x - \frac{x^2}{6} + q", "x^4", "x > 0"),
        (r"\arccos x", "1", r"\sqrt{2(1-x)} + q", r"(1-x)^{\frac32}", "x < 1"),
        (r"\tan x", r"\frac{\pi}{2}", r"-\frac{1}{x-\frac{\pi}{2}} + q", r"x-\frac{\pi}{2}", ""),
        (
            r"\Gamma(x)",
            "inf",
            r"\sqrt{\frac{2\pi}{x}}(\frac{x}{e})^x(1 + \frac{1}{12x} + q)",
            r"\frac{1}{x^2}",
            "",
        ),
        (r"x^{1/x}", "inf", r"1 + \frac{\ln x}{x} + q", r"\frac{(\ln x)^2}{x^2}", ""),
        (r"\tanh x", "inf", "1 - 2e^{-2x} + q", "e^{-4x}", ""),
        (
            r"\operatorname{erf}(x)",
            "inf",
            r"1 - \frac{e^{-x^2}}{\sqrt{\pi}x} + q",
            r"\frac{e^{-x^2}}{x^3}",
            "",
        ),
    ],
)
def test_right_terms(f: str, at: str, terms: str, order: str, where: str) -> None:
    assert status(f, at, terms, order, where) in GOOD


@pytest.mark.parametrize(
    ("f", "at", "terms", "order", "where"),
    [
        # a wrong coefficient
        (r"\frac{1}{\sin x}", "0", r"\frac{1}{x} + \frac{x}{3} + q", "x^3", ""),
        (r"\sqrt{x^2+x}", "inf", r"x + \frac13 + q", r"\frac{1}{x}", ""),
        (r"\ln(\sin x)", "0", r"\ln x + \frac{x^2}{6} + q", "x^4", "x > 0"),
        (r"\arccos x", "1", r"\sqrt{3(1-x)} + q", r"(1-x)^{\frac32}", "x < 1"),
        (
            r"\Gamma(x)",
            "inf",
            r"\sqrt{\frac{2\pi}{x}}(\frac{x}{e})^x(1 + \frac{1}{10x} + q)",
            r"\frac{1}{x^2}",
            "",
        ),
        # a term is missing, so O is too small
        (r"\frac{1}{\sin x}", "0", r"\frac{1}{x} + q", "x^3", ""),
        (r"\sqrt{\sin x}", "0", r"\sqrt{x} + q", "x^{9/2}", "x > 0"),
        (r"\tanh x", "inf", "1 + q", "e^{-4x}", ""),
        (r"x^{1/x}", "inf", r"1 + \frac{\ln x}{x} + q", r"\frac{\ln x}{x^2}", ""),
        # the terms of the other side
        (r"\sqrt{x^2+x}", "-inf", r"x + \frac12 - \frac{1}{8x} + q", r"\frac{1}{x^2}", ""),
        (r"\frac{|\sin x|}{x}", "0", r"1 - \frac{x^2}{6} + q", "x^4", ""),
        (r"\frac{|\sin x|}{x}", "0", r"1 - \frac{x^2}{6} + q", "x^4", "x < 0"),
        (r"\frac{1}{\sin x}", "0-", r"\frac{1}{x} + q", "x", "x > 0"),
        # the degree is not reached
        (r"\frac{1}{\sin x}", "0,3", r"\frac{1}{x} + \frac{x}{6} + q", "x^3", ""),
        # a sum is not a term; the terms are not sorted; O is not smaller than the last term
        (r"\frac{1}{\sin x}", "0", r"\frac{1}{\sin x} + q", "x^3", ""),
        (r"\frac{1}{\sin x}", "0", r"\frac{x}{6} + \frac{1}{x} + q", "x^3", ""),
        (r"\frac{1}{\sin x}", "0", r"\frac{1}{x} + \frac{x}{6} + q", "x", ""),
    ],
)
def test_wrong_terms(f: str, at: str, terms: str, order: str, where: str) -> None:
    assert status(f, at, terms, order, where) not in GOOD


# -- series with a general term --------------------------------------------------------------------
EXP = (r"\frac{e^x}{x^2}", "0", r"\sum_{n=0}^{\infty} \frac{x^{n-2}}{n!}")
GEOMETRIC = (r"\frac{1}{x(1-x)}", "0", r"\sum_{n=0}^{\infty} x^{n-1}")
FAR = (r"\frac{x}{x-1}", "inf", r"\sum_{n=0}^{\infty} \frac{1}{x^n}")
LOG = (r"\ln(x+1)", "inf", r"\ln x + \sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{nx^n}")
SMALL = (r"\sin\frac{1}{x}", "0", r"\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n+1)!x^{2n+1}}")
ABSOLUTE = (r"e^{-|x|}", "0+", r"\sum_{n=0}^{\infty} \frac{(-1)^nx^n}{n!}")
FOLDED = (r"|x-1|e^x", "0", r"-\sum_{n=0}^{\infty} \frac{(n-1)x^n}{n!}")


@pytest.mark.parametrize(
    ("series", "shown", "where"),
    [
        (EXP, r"\frac{1}{x^2} + \frac{1}{x} + \frac12 + \frac{x}{6}", r"x \neq 0"),
        (GEOMETRIC, r"\frac{1}{x} + 1 + x + x^2", r"-1 < x < 1, x \neq 0"),
        (FAR, r"1 + \frac{1}{x} + \frac{1}{x^2}", "x < -1 or x > 1"),
        (LOG, r"\ln x + \frac{1}{x} - \frac{1}{2x^2}", r"x \ge 1"),
        (SMALL, r"\frac{1}{x} - \frac{1}{6x^3}", r"x \neq 0"),
        (ABSOLUTE, r"1 - x + \frac{x^2}{2}", r"x \ge 0"),
        (FOLDED, r"1 - \frac{x^2}{2} - \frac{x^3}{3}", r"x \le 1"),
    ],
)
def test_right_series(series: tuple[str, str, str], shown: str, where: str) -> None:
    assert full_status(*series, shown, where) in GOOD


@pytest.mark.parametrize(
    ("series", "shown", "where"),
    [
        # a wrong set: too large, too small, without the hole, another side
        (EXP, r"\frac{1}{x^2} + \frac{1}{x}", "all"),
        (EXP, r"\frac{1}{x^2} + \frac{1}{x}", r"-1 < x < 1, x \neq 0"),
        (GEOMETRIC, r"\frac{1}{x} + 1 + x", "-1 < x < 1"),
        (GEOMETRIC, r"\frac{1}{x} + 1 + x", r"-1 \le x < 1, x \neq 0"),
        (GEOMETRIC, r"\frac{1}{x} + 1 + x", r"-2 < x < 1, x \neq 0"),
        (GEOMETRIC, r"\frac{1}{x} + 1 + x", r"-1 < x < 1, x \neq 0, x \neq \frac12"),
        (FAR, r"1 + \frac{1}{x}", "x > 0"),
        (FAR, r"1 + \frac{1}{x}", r"x \le -1 or x > 1"),
        (FAR, r"1 + \frac{1}{x}", "-1 < x < 1"),
        (LOG, r"\ln x + \frac{1}{x}", "x > 0"),
        # wrong first terms
        (EXP, r"\frac{1}{x^2} + \frac{1}{2x}", r"x \neq 0"),
        (LOG, r"\ln x + \frac{1}{x} + \frac{1}{2x^2}", r"x \ge 1"),
        (SMALL, r"\frac{1}{x} - \frac{1}{3x^3}", r"x \neq 0"),
        # right close to the point only
        (ABSOLUTE, r"1 - x + \frac{x^2}{2}", "all"),
        (ABSOLUTE, r"1 - x + \frac{x^2}{2}", r"x \ge -\frac{1}{100}"),
        (FOLDED, r"1 - \frac{x^2}{2} - \frac{x^3}{3}", "all"),
        (FOLDED, r"1 - \frac{x^2}{2} - \frac{x^3}{3}", r"x \le \frac{101}{100}"),
    ],
)
def test_wrong_sets_and_first_terms(series: tuple[str, str, str], shown: str, where: str) -> None:
    assert full_status(*series, shown, where) not in GOOD


@pytest.mark.parametrize(
    ("f", "at", "series", "shown", "where"),
    [
        (
            *EXP[:2],
            r"\sum_{n=0}^{\infty} \frac{x^{n-2}}{(n+1)!}",
            r"\frac{1}{x^2} + \frac{1}{2x}",
            r"x \neq 0",
        ),
        (
            *EXP[:2],
            r"\sum_{n=1}^{\infty} \frac{x^{n-2}}{n!}",
            r"\frac{1}{x} + \frac12",
            r"x \neq 0",
        ),
        (
            *GEOMETRIC[:2],
            r"\sum_{n=0}^{\infty} (-1)^nx^{n-1}",
            r"\frac{1}{x} - 1",
            r"-1 < x < 1, x \neq 0",
        ),
        (*FAR[:2], r"\sum_{n=1}^{\infty} \frac{1}{x^n}", r"\frac{1}{x}", "x < -1 or x > 1"),
        (*LOG[:2], r"\sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{nx^n}", r"\frac{1}{x}", r"x \ge 1"),
        # equal at first, and different later
        (
            *GEOMETRIC[:2],
            r"\sum_{n=0}^{\infty} \left(x^{n-1} + \frac{x^{n+40}}{10^{30}}\right)",
            r"\frac{1}{x} + 1",
            r"-1 < x < 1, x \neq 0",
        ),
        # another formula from \pi on
        (
            r"|\sin x|\cos x",
            "0+",
            r"\sum_{n=0}^{\infty} \frac{(-1)^n4^nx^{2n+1}}{(2n+1)!}",
            r"x - \frac{2x^3}{3}",
            r"x \ge 0",
        ),
    ],
)
def test_wrong_series(f: str, at: str, series: str, shown: str, where: str) -> None:
    assert full_status(f, at, series, shown, where) not in GOOD


# -- finitely many terms ---------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("f", "at", "terms", "where", "is_right"),
    [
        (r"\frac{x+1}{x^2}", "0", r"\frac{1}{x^2} + \frac{1}{x}", r"x \neq 0", True),
        (r"\frac{x+1}{x^2}", "0", r"\frac{1}{x^2} + \frac{1}{x}", "all", False),
        (r"\frac{x+1}{x^2}", "0", r"\frac{1}{x^2} + \frac{2}{x}", r"x \neq 0", False),
        (r"\frac{x+1}{x^2}", "0", r"\frac{x+1}{x^2}", r"x \neq 0", False),
        (r"|x|", "0", "x", "x > 0", True),
        (r"|x|", "0", "x", "all", False),
        (r"|x-1|", "1", "x-1", "x > 1", True),
        (r"\frac{\Gamma(x+1)}{\Gamma(x)}", "inf", "x", "x > 0", True),
        (r"\frac{\Gamma(x+1)}{\Gamma(x)}", "inf", "x", "all", False),
        (r"e^{\ln x}", "0", "x", "x > 0", True),
        (r"e^{\ln x}", "0", "x", r"x \neq 0", False),
        (r"\cosh x", "inf", r"\frac{e^x}{2} + \frac{e^{-x}}{2}", "all", True),
        (r"\cosh x", "inf", r"\frac{e^x}{2}", "all", False),
        # right close to the point, and wrong or not everywhere right far from it
        (r"|x^2-1|", "1+", "2(x-1) + (x-1)^2", r"x \le -1 or x \ge 1", True),
        (r"|x^2-1|", "1+", "2(x-1) + (x-1)^2", "all", False),
        (r"|x^2-1|", "0", "1 - x^2", r"-1 \le x \le 1", True),
        (r"|x^2-1|", "0", "1 - x^2", "all", False),
        (r"|x^2-1|", "0", "1 - x^2", r"-1 \le x \le \frac{11}{10}", False),
        (r"\frac{|x-3|}{x}", "0", r"\frac{3}{x} - 1", r"x \le 3, x \neq 0", True),
        (r"\frac{|x-3|}{x}", "0", r"\frac{3}{x} - 1", r"x \neq 0", False),
        (r"\sqrt{x^2-2x+1}", "0", "1 - x", r"x \le 1", True),
        (r"\sqrt{x^2-2x+1}", "0", "1 - x", "all", False),
        (r"|x|+x", "0-", "0", r"x \le 0", True),
        (r"|x|+x", "0-", "0", "all", False),
        (r"|x|+x", "0-", "x", r"x \le 0", False),
        (r"|x^2+x||x|", "-1+", "(x+1) - 2(x+1)^2 + (x+1)^3", r"x \ge -1", True),
        (r"|x^2+x||x|", "-1+", "(x+1) - 2(x+1)^2 + (x+1)^3", "all", False),
    ],
)
def test_finitely_many_terms(f: str, at: str, terms: str, where: str, *, is_right: bool) -> None:
    assert (finite_status(f, at, terms, where) in GOOD) is is_right


# -- the steps -------------------------------------------------------------------------------------
def derivation(source: str) -> tuple[Asked, Derivation, bool]:
    """The solution that the pipeline uses, and whether it has first terms and
    ``O`` only."""
    f, _, at = source.partition(" @ ")
    q = asked(f, at)
    side = q.sides[0]
    for full in full_series(q, side, Context(variable=X)):
        if verify_full(full.d, q)[1].status in GOOD:
            return q, full.d, False
    d = first_terms(q, side, one_sided=q.side is not None)
    assert d is not None
    return q, d, True


def changed(e: Expr) -> Expr | None:
    """The statement with a small mistake, or ``None`` for another kind. A
    factor, because ``\\frac{1}{977}`` more may be hidden in ``O``."""
    if isinstance(e, Eq):
        return Eq(e.lhs, Mul((Frac(Int(978), Int(977)), e.rhs)))
    if isinstance(e, Tuple) and isinstance(e.items[0], Eq):
        first = changed(e.items[0])
        assert first is not None
        return replace(e, items=(first, *e.items[1:]))
    if isinstance(e, (Tuple, Claim, Table, And, Or, In, Lt, Gt)):
        return None
    return Mul((Frac(Int(978), Int(977)), e))


def step_status(s: Step) -> VStatus:
    assert s.verification is not None
    return s.verification.status


@pytest.mark.parametrize(
    "source",
    [
        # first terms
        r"\frac{1}{\sin x} @ 0",
        r"\sqrt{x^2+x} @ inf",
        r"\sqrt{x^2+x} @ -inf",
        r"\sqrt{\sin x} @ 0+",
        r"\ln(\sin x) @ 0+",
        r"\arccos x @ 1-",
        r"\tan x @ \frac{\pi}{2}",
        r"x^{1/x} @ inf",
        r"\tanh x @ inf",
        r"\Gamma(x) @ inf",
        r"(1+x)^{1/x} @ 0",
        r"\frac{|\sin x|}{x} @ 0-",
        r"e^{\sqrt{x^2+1}} @ inf",
        # a general term
        r"\frac{e^x}{x^3} @ 0",
        r"\frac{1}{x(1-x)} @ 0",
        r"\frac{x}{x-1} @ inf",
        r"\ln(x+1) @ inf",
        r"\frac{\sin\sqrt{x}}{x} @ 0+",
        r"\arctan x @ inf",
        r"\frac{1}{e^x+1} @ inf",
        r"\operatorname{arccot} x @ 0-",
    ],
)
def test_every_step_with_a_mistake_is_refused(source: str) -> None:
    q, d, is_cut = derivation(source)
    verify = verify_expansion if is_cut else verify_full
    clean, status_ = verify(d, q)
    assert status_.status in GOOD
    assert len(clean.steps) == len(d.steps)
    looked = 0
    for i, step in enumerate(d.steps):
        assert step_status(clean.steps[i]) in GOOD, step.rule_id
        bad_after = changed(step.after)
        if bad_after is None:
            continue
        bad = replace(step, after=bad_after)
        steps = (*d.steps[:i], bad, *d.steps[i + 1 :])
        again, answer = verify(replace(d, steps=steps), q)
        refused = step_status(again.steps[i]) not in GOOD
        if i == len(d.steps) - 1:
            refused = refused or answer.status not in GOOD
        assert refused, step.rule_id
        looked += 1
    assert looked >= 1


def test_every_step_has_a_text() -> None:
    names = load_bundle("en").messages
    for source in (r"\Gamma(x) @ inf", r"\tanh x @ inf", r"\frac{e^x}{x^3} @ 0"):
        for step in derivation(source)[1].steps:
            assert step.explanation is not None
            assert step.explanation.key in names


# -- where the function can be expanded ------------------------------------------------------------
@pytest.mark.parametrize(
    ("f", "at", "reason"),
    [
        (r"\frac{1}{\sin x}", "0", None),
        (r"\sin x", "inf", "oscillates"),
        (r"\frac{\sin x}{x}", "-inf", "oscillates"),
        (r"\ln x", "0+", None),
        (r"\ln x", "0-", "undefined"),
        (r"\sqrt{1-x}", "1+", "undefined"),
        (r"\sqrt{x^2}", "0-", None),
        (r"e^{-1/x^2}", "0", None),
    ],
)
def test_a_side_with_or_without_an_expansion(f: str, at: str, reason: str | None) -> None:
    found = missing(read(f), asked(f, at).sides[0])
    assert (None if found is None else found.reason) == reason


@pytest.mark.parametrize(
    ("f", "same"),
    [
        (r"\frac{1}{\sin x}", True),
        (r"\frac{|x|}{x}", False),
        (r"\sqrt{x^2+x^3}", False),
        (r"\sqrt{x^2+x^4}", False),
        (r"\sqrt{x^4+x^6}", True),
        (r"\ln(x^2)", False),
        (r"\operatorname{arccot} x", False),
        (r"\operatorname{arccot}\frac{1}{x}", True),
    ],
)
def test_the_two_sides_are_compared(f: str, same: bool) -> None:
    right, left = asked(f, "0").sides
    assert same_on_both_sides(read(f), right, left) is same


# -- the forms -------------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "rules"),
    [
        (r"x^x @ 0+", ["base_e"]),
        (r"\frac{|x|}{x^2} @ 0-", ["absolute"]),
        (r"\arctan x @ inf", ["large"]),
        (r"\arctan x @ -inf", ["large"]),
        (r"\tanh x @ inf", ["large"]),
        (r"\coth x @ -inf", ["large"]),
        (r"\operatorname{arsinh} x @ -inf", ["large"]),
        (r"\operatorname{arcosh} x @ inf", ["large"]),
        (r"\operatorname{arccot} x @ 0-", ["other_names"]),
        (r"\arcsin x @ 1-", ["near_one"]),
        (r"\arccos x @ -1+", ["near_one"]),
        (r"\frac{x^3+1}{x^2-1} @ inf", ["reduce"]),
        (r"\tan x @ \frac{\pi}{2}+", ["quotients"]),
    ],
)
def test_the_function_is_written_with_known_ones(source: str, rules: list[str]) -> None:
    """Equal values close to the point, on its side."""
    f, _, at = source.partition(" @ ")
    q = asked(f, at)
    side = q.sides[0]
    place = Place.of(side)
    chain = Chain(q.f)
    rewritten(chain, X, side)
    used = [s.rule_id.removeprefix("series.") for s in chain.steps]
    assert set(rules) <= set(used), used
    with mpmath.workdps(40):
        for size in (Fraction(1, 50), Fraction(1, 900)):
            for v in side.near(size):
                one, other = (mp_value(e, {X: v}) for e in (q.f, chain.current))
                assert one is not None and other is not None
                assert abs(one - other) <= 1e-30 * (1 + abs(one)), place.side.condition
