"""The oracle portfolio (docs/13 §3.4–3.6): verification of every
candidate, agreement and divergence for definite integrals, ranking and
the stop rule, with in-process fake engines; the portfolio's numeric
checks; and SymPy as an engine.

The fake engines answer with fixed expressions: correct ones are standard
results (``∫dx/x = ln|x|``, ``∫_0^∞ cos x² dx = ½√(π/2)``, the Weierstrass
form of ``∫dx/(2+cos x)``, Giac's recorded continuous form) and the wrong
ones deliberate perturbations. The portfolio's verdicts are what is tested.
"""

from __future__ import annotations

from fractions import Fraction

import pytest

from incal.core.steps import VStatus
from incal.ir.build import INF, PI, sym
from incal.ir.nodes import (
    Apply,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Gt,
    Int,
    Limit,
    Lt,
    Mul,
    Ne,
    Neg,
    Rat,
    Root,
)
from incal.oracle import answers, errors
from incal.oracle.answers import limit_task
from incal.oracle.engine import TASK_IDS, Candidate, Case, NoAnswer, NoAnswerReason, Task, TaskId
from incal.oracle.engines import portfolio as pf
from incal.oracle.engines import sympy_engine
from incal.oracle.engines.checks import (
    abs_logs,
    abs_repair_text,
    jump,
    nonintegrable_singularity,
    parameter_conditions,
)
from incal.oracle.engines.maxima import DIALECT as MAXIMA_DIALECT
from incal.oracle.engines.portfolio import Portfolio, PortfolioResult, leaf_count
from incal.oracle.engines.sympy_engine import SympyEngine
from incal.oracle.engines.syntax import Reader
from incal.parse import parse_latex
from incal.verify import conditions_hold

x = sym("x")
NEG_INF = Const(ConstKind.NEG_INF)


def p(latex: str) -> Expr:
    return parse_latex(latex).expr


def gt(latex: str) -> Expr:
    """``latex > 0`` (the parser does not read inequalities yet)."""
    return Gt(p(latex), Int(0))


Answer = Expr | tuple[NoAnswerReason, str] | Exception


class Fixed:
    """A fake in-process engine with a fixed answer."""

    def __init__(
        self,
        name: str,
        answer: Answer,
        version: str | None = "1.0",
        alternatives: tuple[Case, ...] = (),
        conditions: tuple[Expr, ...] = (),
    ) -> None:
        self.name = name
        self.answer = answer
        self.alternatives = alternatives
        self.conditions = conditions
        self._version = version
        self.calls = 0
        self.closed = False

    def version(self) -> str | None:
        return self._version

    def capabilities(self) -> frozenset[TaskId]:
        return frozenset(TASK_IDS)

    def solve(self, task: Task, seconds: float) -> Candidate | NoAnswer:
        self.calls += 1
        if isinstance(self.answer, Exception):
            raise self.answer
        if isinstance(self.answer, tuple):
            reason, detail = self.answer
            return NoAnswer(self.name, reason, detail)
        return Candidate(
            self.name,
            self.answer,
            seconds=0.01,
            raw=str(self.answer),
            conditions=self.conditions,
            alternatives=self.alternatives,
        )

    def close(self) -> None:
        self.closed = True


def run(task: Task, *engines: Fixed, complete: bool = True) -> PortfolioResult:
    return Portfolio(engines, seconds=5.0).run(task, complete=complete)


def indefinite(latex: str) -> Task:
    return Task("integral.indefinite", p(latex), x)


def definite(latex: str, lo: Expr | str, hi: Expr | str) -> Task:
    lower = p(lo) if isinstance(lo, str) else lo
    upper = p(hi) if isinstance(hi, str) else hi
    return Task("integral.definite", p(latex), x, lower, upper)


def names(items: tuple[object, ...]) -> list[str]:
    return [i.engine for i in items]  # type: ignore[attr-defined]


# -- antiderivatives -------------------------------------------------------------------------------
def test_every_candidate_is_verified_and_logs_are_repaired() -> None:
    r = run(
        indefinite(r"\frac{1}{x}"),
        Fixed("fricas", p(r"\ln x")),  # not real for x < 0: repaired to ln|x|
        Fixed("giac", p(r"\ln|x|")),
        Fixed("maxima", p(r"\ln|x| + x")),  # wrong
        Fixed("sympy", ("unevaluated", "no")),
    )
    assert r.chosen is not None and r.chosen.engine == "fricas"
    assert r.chosen.answer == p(r"\ln|x|") and r.chosen.repairs == ("ln-abs",)
    assert "ln u → ln|u|" in r.chosen.verification.method
    assert names(r.verified) == ["fricas", "giac"]
    assert names(r.rejected) == ["maxima"]
    assert r.rejected[0].reason.startswith("failed verification")
    assert names(r.no_answers) == ["sympy"]
    assert r.engines_answered == ("fricas", "giac", "maxima")
    assert r.versions == (("fricas", "1.0"), ("giac", "1.0"), ("maxima", "1.0"), ("sympy", "1.0"))
    assert r.complete and not r.divergent
    assert r.alternates() == ()  # the same form twice is one answer


def test_ci_of_a_negative_argument_is_repaired_like_a_logarithm() -> None:
    # FriCAS 1.3.10 and Giac 1.9.0 both answer Ci(2x) (recorded 2026-12-20)
    r = run(indefinite(r"\frac{\cos(2x)}{x}"), Fixed("fricas", p(r"\operatorname{Ci}(2x)")))
    assert r.chosen is not None and r.chosen.answer == p(r"\operatorname{Ci}(|2x|)")
    assert r.chosen.repairs == ("ln-abs",)
    assert "after Ci u → Ci|u|" in r.chosen.verification.method


# FriCAS's two cases of ∫dx/(a + b x²) (recorded; see test_engine_readers.CASES)
LOG_CASE = r"\frac{\ln\left(\frac{(bx^2-a)\sqrt{-ab}+2abx}{bx^2+a}\right)}{2\sqrt{-ab}}"
ATAN_CASE = r"\frac{\arctan\left(\frac{x\sqrt{ab}}{a}\right)}{\sqrt{ab}}"


def test_an_answer_real_for_some_parameters_holds_where_it_is_real() -> None:
    r = run(indefinite(r"\frac{1}{a+bx^2}"), Fixed("giac", p(ATAN_CASE)))
    assert r.chosen is not None and r.chosen.answer == p(ATAN_CASE)
    assert r.chosen.conditions == (gt("ab"),)
    assert "where a*b > 0" in r.chosen.verification.method
    assert ("conditions on the parameters", pf.PENALTY_CONDITION) in r.chosen.penalties
    # under the same condition a wrong answer is still wrong
    r = run(indefinite(r"\frac{1}{a+bx^2}"), Fixed("giac", p("2" + ATAN_CASE)))
    assert r.chosen is None and names(r.rejected) == ["giac"]


def test_cases_on_the_parameters() -> None:
    # each case is real for one sign of ab; the one for positive parameters wins
    fricas = Fixed("fricas", p(LOG_CASE), alternatives=(Case(p(ATAN_CASE)),))
    r = run(indefinite(r"\frac{1}{a+bx^2}"), fricas)
    assert r.chosen is not None and r.chosen.answer == p(ATAN_CASE)
    assert r.chosen.conditions == (gt("ab"),) and r.chosen.repairs == ("case-2",)
    assert "case 2 of 2" in r.chosen.verification.method
    # the log case alone: verified for ab < 0 with ln|·| (its argument changes sign)
    r = run(indefinite(r"\frac{1}{a+bx^2}"), Fixed("fricas", p(LOG_CASE)))
    assert r.chosen is not None and r.chosen.conditions == (gt("-ab"),)
    assert r.chosen.repairs == ("ln-abs",)
    assert ("not for positive parameters", pf.PENALTY_UNUSUAL_CASE) in r.chosen.penalties
    # no case verifies: rejected, with the first case's reason
    wrong = Fixed("fricas", p("2" + LOG_CASE), alternatives=(Case(p("2" + ATAN_CASE)),))
    r = run(indefinite(r"\frac{1}{a+bx^2}"), wrong)
    assert r.chosen is None and "none of the 2 cases verifies" in r.rejected[0].reason


# Maxima 5.46 on ∫dx/(a + b x²) (a = incalr0, b = incalr1, x = incalr2), told
# that a b is positive, then that it is negative
MAXIMA_POSITIVE = "atan((incalr1*incalr2)/sqrt(incalr0*incalr1))/sqrt(incalr0*incalr1)"
MAXIMA_NEGATIVE = (
    "log(abs(2*incalr1*incalr2-2*sqrt(-incalr0*incalr1))"
    "/abs(2*incalr1*incalr2+2*sqrt(-incalr0*incalr1)))/(2*sqrt(-incalr0*incalr1))"
)


def maxima(text: str, *symbols: str) -> Expr:
    """Maxima output read by the adapter's own reader (``incalr0`` is the
    first of ``symbols``, and so on)."""
    names = {f"incalr{k}": sym(s) for k, s in enumerate(symbols)}
    return Reader(MAXIMA_DIALECT, names).read(text)


def test_cases_are_verified_under_the_conditions_they_were_given() -> None:
    task = indefinite(r"\frac{1}{a+bx^2}")
    positive = maxima(MAXIMA_POSITIVE, "a", "b", "x")
    negative = maxima(MAXIMA_NEGATIVE, "a", "b", "x")
    above, below = gt("ab"), Lt(p("ab"), Int(0))
    # one case per sign of ab; the one for positive parameters wins, in either order
    for first, second in (
        ((positive, above), (negative, below)),
        ((negative, below), (positive, above)),
    ):
        other = Case(second[0], (second[1],))
        engine = Fixed("maxima", first[0], conditions=(first[1],), alternatives=(other,))
        r = run(task, engine)
        assert r.chosen is not None and r.chosen.answer == positive
        assert r.chosen.conditions == (above,)  # given, and derived from √(ab): said once
        assert "where a*b > 0" in r.chosen.verification.method
    # the other case alone holds where it was given, and is shown with it
    r = run(task, Fixed("maxima", negative, conditions=(below,)))
    assert r.chosen is not None and r.chosen.conditions == (below,)
    assert ("not for positive parameters", pf.PENALTY_UNUSUAL_CASE) in r.chosen.penalties
    # told the wrong sign, a right formula is not verified: the engine's
    # conditions always count
    r = run(task, Fixed("maxima", positive, conditions=(below,)))
    assert r.chosen is None and names(r.rejected) == ["maxima"]
    # the same answer with and without conditions is verified for each
    r = run(task, Fixed("giac", positive), Fixed("maxima", positive, conditions=(below,)))
    assert names(r.verified) == ["giac"] and names(r.rejected) == ["maxima"]


def test_conditions_that_no_point_satisfies_verify_nothing() -> None:
    a = p("a")
    never = (Gt(a, Int(0)), Lt(a, Int(0)))
    r = run(indefinite("a"), Fixed("maxima", p("ax"), conditions=never))
    assert r.chosen is None and "valid sample points" in r.rejected[0].reason


def test_unequal_conditions() -> None:
    n = sym("n")
    task = Task("integral.indefinite", p("x^n"), x)
    answer = maxima("incalr1^(incalr0+1)/(incalr0+1)", "n", "x")  # Maxima 5.46, told n ≠ -1
    unequal = Ne(n, Neg(Int(1)))
    r = run(task, Fixed("maxima", answer, conditions=(unequal,)))
    assert r.chosen is not None and r.chosen.conditions == (unequal,)
    assert "where n != -1" in r.chosen.verification.method
    assert r.chosen.penalties == (("conditions on the parameters", pf.PENALTY_CONDITION),)
    assert conditions_hold((unequal,), {n: Fraction(2)})
    assert not conditions_hold((unequal,), {n: Fraction(-1)})
    b = sym("b")
    ratio = Ne(Frac(n, b), Neg(Int(1)))
    assert conditions_hold((ratio, gt("b")), {n: Fraction(1), b: Fraction(2)})
    assert not conditions_hold((ratio,), {n: Fraction(1), b: Fraction(0)})  # undefined
    assert not conditions_hold((ratio, gt("b")), {n: Fraction(-2), b: Fraction(2)})


def test_identical_answers_are_verified_once() -> None:
    r = run(indefinite("2x"), Fixed("fricas", p("x^2")), Fixed("giac", p("x^2")))
    assert names(r.verified) == ["fricas", "giac"]
    assert r.verified[0].verification == r.verified[1].verification


def test_infinite_or_undefined_antiderivative_is_rejected() -> None:
    r = run(indefinite("x"), Fixed("giac", INF), Fixed("maxima", Const(ConstKind.UNDEFINED)))
    assert r.chosen is None
    assert all("not a function" in j.reason for j in r.rejected)


def test_adapter_errors_become_no_answers() -> None:
    r = run(indefinite("x"), Fixed("sympy", RuntimeError("boom")))
    assert r.chosen is None
    assert r.no_answers[0].reason == "error" and "boom" in r.no_answers[0].detail


# -- ranking ---------------------------------------------------------------------------------------
def test_shorter_answer_wins_then_priority() -> None:
    long_form = p(r"\frac{x^2}{2} + \frac{x^2}{2}")
    r = run(indefinite("2x"), Fixed("fricas", long_form), Fixed("maxima", p("x^2")))
    assert names(r.verified) == ["maxima", "fricas"]
    assert r.verified[0].score < r.verified[1].score
    assert r.alternates() == (r.verified[1],)
    r = run(indefinite("2x"), Fixed("maxima", p("x^2")), Fixed("giac", p("x^2")))
    assert names(r.verified) == ["giac", "maxima"]  # a tie goes to the priority


def test_complex_answer_of_a_real_problem_is_penalized() -> None:
    # arctan x = (i/2)(ln(1 - ix) - ln(1 + ix)) for real x
    complex_form = p(r"\frac{i}{2}(\ln(1-ix) - \ln(1+ix))")
    r = run(
        indefinite(r"\frac{1}{1+x^2}"),
        Fixed("fricas", complex_form),
        Fixed("sympy", p(r"\arctan x")),
    )
    assert names(r.verified) == ["sympy", "fricas"]
    assert ("complex", pf.PENALTY_COMPLEX) in r.verified[1].penalties


def test_special_functions_are_penalized_when_an_elementary_answer_exists() -> None:
    special = Frac(Apply("Gamma", (p("x+1"),)), Apply("Gamma", (x,)))  # = x
    r = run(indefinite("1"), Fixed("fricas", special), Fixed("sympy", x))
    assert names(r.verified) == ["sympy", "fricas"]
    assert r.verified[1].penalties == (("special functions: Gamma", pf.PENALTY_SPECIAL),)
    # without an elementary alternative there is no penalty
    r = run(indefinite("1"), Fixed("fricas", special))
    assert r.chosen is not None and r.chosen.penalties == ()


def test_nested_radicals_and_sign_pieces_are_penalized() -> None:
    nested = Mul((Root(p(r"3+2\sqrt{2}"), Int(2)), x))  # √(3+2√2) = 1+√2
    r = run(indefinite(r"1+\sqrt{2}"), Fixed("fricas", nested), Fixed("sympy", p(r"(1+\sqrt{2})x")))
    assert names(r.verified) == ["sympy", "fricas"]
    assert ("nested radicals", pf.PENALTY_NESTED_RADICAL) in r.verified[1].penalties
    signed = Mul((Frac(x, Apply("abs", (x,))), Frac(Mul((x, Apply("abs", (x,)))), Int(2))))
    r = run(indefinite("x"), Fixed("fricas", signed), Fixed("sympy", p(r"\frac{x^2}{2}")))
    assert ("piecewise sign", pf.PENALTY_PIECEWISE) in r.verified[1].penalties


def test_jumping_antiderivative_is_penalized() -> None:
    weierstrass = p(r"\frac{2}{\sqrt{3}}\arctan\left(\frac{\tan(x/2)}{\sqrt{3}}\right)")
    continuous = p(  # Giac 1.9's answer
        r"\frac{2}{\sqrt{3}}\left(\arctan\left(\frac{-\sqrt{3}\sin x + \sin x}"
        r"{\sqrt{3}\cos x + \sqrt{3} - \cos x + 1}\right) + \frac{x}{2}\right)"
    )
    r = run(
        indefinite(r"\frac{1}{2+\cos x}"), Fixed("fricas", weierstrass), Fixed("giac", continuous)
    )
    assert r.chosen is not None and r.chosen.engine == "giac"
    (label, cost), *_ = r.verified[1].penalties
    assert label.startswith("jumps at x ≈ -3.14159") and cost == pf.PENALTY_DISCONTINUOUS


def test_leaf_count() -> None:
    assert leaf_count(Int(5)) == 1
    assert leaf_count(Int(123_456)) == 2
    assert leaf_count(Int(1_234_567)) == 2
    assert leaf_count(Int(1_234_567_890)) == 3
    assert leaf_count(Rat(1, 2)) == 3
    assert leaf_count(Root(x, Int(2))) == 2  # the index of a square root is free
    assert leaf_count(Root(x, Int(3))) == 3
    assert leaf_count(p(r"\ln|x|")) == 3


# -- definite integrals ----------------------------------------------------------------------------
def test_definite_values_are_verified_by_quadrature() -> None:
    r = run(
        definite("x^2", "0", "1"),
        Fixed("fricas", Frac(Int(1), Int(3))),
        Fixed("giac", Frac(Int(1), Int(2))),  # wrong
        Fixed("maxima", Const(ConstKind.UNDEFINED)),
        Fixed("sympy", INF),  # a finite value is verified: ∞ is rejected
    )
    assert r.chosen is not None and r.chosen.answer == Frac(Int(1), Int(3))
    assert r.chosen.verification.status in (VStatus.PASSED, VStatus.NUMERIC)
    reasons = {j.engine: j.reason for j in r.rejected}
    assert reasons["giac"].startswith("failed verification")
    assert "not a number" in reasons["maxima"]
    assert reasons["sympy"].startswith("a finite value is verified")
    assert not r.divergent


def test_the_spike_wrong_fricas_value_is_rejected() -> None:
    task = definite(r"\frac{1}{\cos x+2}", "0", r"2\pi")
    pi_root3 = Frac(PI, Root(Int(3), Int(2)))  # FriCAS 1.3.10 with "noPole"
    r = run(task, Fixed("fricas", pi_root3), Fixed("giac", Mul((Int(2), pi_root3))))
    assert r.chosen is not None and r.chosen.engine == "giac"
    assert names(r.rejected) == ["fricas"]


def test_uncertified_value_needs_two_engines_that_agree() -> None:
    task = definite(r"\cos(x^2)", "0", r"\infty")  # quadrature cannot certify it
    half = p(r"\frac{1}{2}\sqrt{\frac{\pi}{2}}")
    r = run(
        task,
        Fixed("fricas", half),
        Fixed("giac", p(r"\frac{\sqrt{2\pi}}{4}")),  # the same value, another form
        Fixed("maxima", p(r"\sqrt{\frac{\pi}{2}}")),  # wrong, and alone
    )
    assert sorted(names(r.verified)) == ["fricas", "giac"]
    assert all("agrees with" in v.verification.method for v in r.verified)
    assert r.verified[0].verification.status is VStatus.NUMERIC
    assert names(r.rejected) == ["maxima"]
    assert "no engine agrees" in r.rejected[0].reason
    r = run(task, Fixed("fricas", half))
    assert r.chosen is None and "no engine agrees" in r.rejected[0].reason


def test_principal_values_do_not_count_as_agreement() -> None:
    # Giac and Maxima both answer the principal value 0 of a divergent integral
    task = definite(r"\frac{1}{x}", "-1", "1")
    r = run(task, Fixed("giac", Int(0)), Fixed("maxima", Int(0)))
    assert r.chosen is None and not r.divergent
    assert names(r.rejected) == ["giac", "maxima"]
    r = run(task, Fixed("giac", Int(0)), Fixed("sympy", ("divergent", "nan")))
    assert r.chosen is None and r.divergent  # one claim plus the singularity


def test_divergence_by_votes() -> None:
    task = definite(r"\frac{1}{x}", "1", r"\infty")
    r = run(task, Fixed("fricas", INF), Fixed("giac", INF), Fixed("maxima", ("divergent", "")))
    assert r.divergent and r.chosen is not None and r.chosen.answer == INF
    assert "divergent: fricas, giac, maxima" in r.chosen.verification.method
    r = run(task, Fixed("fricas", INF), Fixed("giac", NEG_INF))
    assert r.divergent and r.chosen is None
    assert all("sign" in j.reason for j in r.rejected)
    r = run(task, Fixed("fricas", INF))  # one claim, no singularity to back it
    assert not r.divergent and r.chosen is None
    assert "no other evidence" in r.rejected[0].reason
    r = run(task, Fixed("maxima", ("divergent", "")), Fixed("sympy", ("divergent", "")))
    assert r.divergent and r.chosen is None


def test_one_infinite_answer_and_a_pole() -> None:
    task = definite(r"\frac{1}{x^2}", "-1", "1")
    r = run(task, Fixed("giac", INF), Fixed("fricas", ("unevaluated", "pole")))
    assert r.divergent and r.chosen is not None and r.chosen.engine == "giac"
    assert r.chosen.verification.method.endswith("integrand not integrable at x ≈ 0.0")


def test_minus_infinity_bounds() -> None:
    task = Task("integral.definite", p(r"e^{-x^2}"), x, Neg(INF), INF)
    r = run(task, Fixed("fricas", p(r"\sqrt{\pi}")), Fixed("giac", Int(2)))
    assert r.chosen is not None and r.chosen.engine == "fricas"
    assert names(r.rejected) == ["giac"]


# -- limits ----------------------------------------------------------------------------------------
def limit(latex: str) -> Task:
    r"""The portfolio task of a ``\lim`` problem."""
    lim = p(latex)
    assert isinstance(lim, Limit)
    return limit_task(lim.expr, lim.var, lim.point, lim.side)


SLOW_ZERO = r"\lim_{x\to 0^{+}}\frac{\ln(-\ln x)}{\ln x}"
"""A limit whose value the numeric evaluation cannot decide (it converges
too slowly); SymPy, Giac, Maxima and FriCAS all answer 0. (For ``x \\to
\\infty`` the verifier proves such a value by the growth of the parts.)"""

SIDES = (
    r"\lim_{x\to 0}\left(\frac{x+|x|}{2x}\cdot\frac{\ln\ln\frac{1}{|x|}}{\ln\frac{1}{|x|}}"
    r" + 5\cdot\frac{x-|x|}{2x}\right)"
)
"""``5`` from the left, the slow zero of :data:`SLOW_ZERO` (in ``1/|x|``)
from the right: the two-sided value cannot be decided numerically, the
left-hand limit can."""


def test_limit_tasks() -> None:
    task = limit(r"\lim_{x\to 0^{-}}\frac{1}{x}")
    assert (task.id, task.point, task.side) == ("limit", Int(0), "-")
    with pytest.raises(ValueError, match="a limit task has a point"):
        Task("limit", x, x)
    with pytest.raises(ValueError, match="a limit task has a point"):
        Task("integral.indefinite", x, x, point=Int(0))
    with pytest.raises(ValueError, match="only a limit task has a side"):
        Task("limit", x, x, point=Int(0), side="up")  # type: ignore[arg-type]
    with pytest.raises(ValueError, match="side"):
        limit_task(x, x, Int(0), "left")


def test_a_limit_value_is_checked_numerically() -> None:
    task = limit(r"\lim_{x\to 0}\frac{\sin x}{x}")
    r = run(task, Fixed("sympy", Int(1)), Fixed("giac", Int(2)), Fixed("maxima", Int(1)))
    assert names(r.verified) == ["sympy", "maxima"]
    assert r.chosen is not None and r.chosen.verification.status is VStatus.NUMERIC
    assert r.chosen.agreed == () and not r.divergent
    assert names(r.rejected) == ["giac"]
    assert r.rejected[0].reason.startswith("failed verification")


def test_limit_values_must_be_real_numbers() -> None:
    task = limit(r"\lim_{x\to 0}\frac{\sin x}{x}")
    r = run(
        task,
        Fixed("giac", p(r"1+\infty")),
        Fixed("maxima", x),
        Fixed("fricas", p(r"\sqrt{-1}")),
    )
    assert r.chosen is None
    reasons = {j.engine: j.reason for j in r.rejected}
    assert reasons["giac"].endswith("not a number")
    assert reasons["maxima"].endswith("depends on the variable")
    assert reasons["fricas"].endswith("not a real number")


def test_infinite_limits() -> None:
    task = limit(r"\lim_{x\to 0^{-}}\frac{1}{x}")
    r = run(task, Fixed("giac", INF), Fixed("fricas", NEG_INF))
    assert r.chosen is not None and r.chosen.engine == "fricas" and r.chosen.answer == NEG_INF
    assert names(r.rejected) == ["giac"]
    assert not r.divergent  # an infinite limit is a value, not a divergent integral


def test_limits_rank_by_priority_before_size() -> None:
    task = limit(r"\lim_{x\to\infty}\left(1+\frac{1}{x}\right)^{x}")
    r = run(task, Fixed("fricas", p("e")), Fixed("giac", p(r"\frac{e^{2}}{e}")))
    assert names(r.verified) == ["giac", "fricas"]


def test_a_value_the_numeric_check_cannot_decide_needs_two_engines() -> None:
    task = limit(SLOW_ZERO)
    r = run(task, Fixed("sympy", Int(0)), Fixed("giac", Int(0)), Fixed("maxima", Int(0)))
    assert r.chosen is not None and r.chosen.engine == "sympy" and r.chosen.answer == Int(0)
    assert r.chosen.agreed == ("giac", "maxima")
    assert r.chosen.verification.status is VStatus.NUMERIC
    assert "agrees with giac, maxima" in r.chosen.verification.method
    r = run(task, Fixed("sympy", Int(0)))
    assert r.chosen is None and "no other engine gives it" in r.rejected[0].reason


@pytest.mark.parametrize(
    ("others", "why"),
    [
        ((Fixed("giac", Int(1)),), "sympy and giac differ"),
        ((Fixed("giac", Int(0)), Fixed("maxima", x)), "maxima's value is ruled out"),
        ((Fixed("giac", Int(0)), Fixed("fricas", ("no_limit", "failed"))), "fricas says"),
        ((Fixed("giac", Int(0)), Fixed("fricas", ("sides_differ", "sides"))), "fricas says"),
        ((Fixed("giac", Int(0)), Fixed("maxima", ("divergent", "infinity"))), "maxima says"),
    ],
)
def test_agreement_is_vetoed(others: tuple[Fixed, ...], why: str) -> None:
    r = run(limit(SLOW_ZERO), Fixed("sympy", Int(0)), *others)
    assert r.chosen is None
    assert all(why in j.reason for j in r.rejected if j.engine in ("sympy", "giac"))


def test_a_one_sided_limit_refutes_agreement() -> None:
    r = run(limit(SIDES), Fixed("sympy", Int(0)), Fixed("giac", Int(0)))
    assert r.chosen is None
    assert all("the limit from the left" in j.reason for j in r.rejected)


def test_agreement_does_not_stop_the_run() -> None:
    sympy_, giac, maxima = (Fixed(n, Int(0)) for n in ("sympy", "giac", "maxima"))
    r = run(limit(SLOW_ZERO), sympy_, giac, maxima, complete=False)
    assert (sympy_.calls, giac.calls, maxima.calls) == (1, 1, 1)
    assert r.chosen is not None and r.chosen.agreed == ("giac", "maxima")
    # a value that passes the numeric check stops it at SymPy
    sympy_ = Fixed("sympy", Int(1))
    giac = Fixed("giac", Int(1))
    r = run(limit(r"\lim_{x\to 0}\frac{\sin x}{x}"), sympy_, giac, complete=False)
    assert (sympy_.calls, giac.calls) == (1, 0)
    assert [(n.engine, n.reason) for n in r.no_answers] == [("giac", "timeout")]


def test_limit_verdicts_name_the_engines_that_say_there_is_no_limit(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    engines = (
        Fixed("sympy", ("no_limit", "sympy: the limit has no value")),
        Fixed("giac", ("divergent", "giac: unsigned infinity")),
        Fixed("maxima", ("error", "maxima: boom")),
        Fixed("fricas", ("sides_differ", "fricas: the one-sided limits differ")),
    )
    monkeypatch.setattr(pf, "default_engines", lambda: engines)
    pf.close()
    try:
        verdict = answers.limit_verdict(p(r"\frac{1}{x}"), x, Int(0), complete=True)
        assert verdict.answer is None and verdict.no_limit == ("SymPy", "FriCAS")
        assert answers.limit(p(r"\frac{1}{x}"), x, Int(0), complete=True) is None
        monkeypatch.setattr(pf, "default_engines", lambda: (Fixed("sympy", Int(1)),))
        pf.close()
        verdict = answers.limit_verdict(p(r"\frac{\sin x}{x}"), x, Int(0))
        assert verdict.answer is not None and verdict.answer.engine == "SymPy"
        assert verdict.answer.value == Int(1) and verdict.no_limit == ()
        assert not verdict.answer.divergent
    finally:
        pf.close()


# -- scheduling ------------------------------------------------------------------------------------
def test_stop_rule_skips_lower_priority_engines() -> None:
    fricas, giac, sympy_ = Fixed("fricas", p("x^2")), Fixed("giac", p("x^2")), Fixed("sympy", x)
    r = run(indefinite("2x"), sympy_, giac, fricas, complete=False)
    assert r.chosen is not None and r.chosen.engine == "fricas"
    assert (fricas.calls, giac.calls, sympy_.calls) == (1, 0, 0)
    assert [(n.engine, n.reason) for n in r.no_answers] == [
        ("giac", "timeout"),
        ("sympy", "timeout"),
    ]
    assert not r.complete
    # a rejected top answer lets the next engine answer
    fricas.answer = p("x^3")
    r = run(indefinite("2x"), sympy_, giac, fricas, complete=False)
    assert r.chosen is not None and r.chosen.engine == "giac"
    assert sympy_.calls == 0


def test_unavailable_engines_are_not_asked() -> None:
    missing = Fixed("giac", x, version=None)
    r = run(indefinite("1"), Fixed("fricas", x), missing)
    assert missing.calls == 0 and r.versions == (("fricas", "1.0"),)
    assert Portfolio([missing]).available("integral.indefinite") == ()
    with pytest.raises(ValueError, match="unique"):
        Portfolio([Fixed("giac", x), Fixed("giac", x)])


def test_order_and_unknown_engines() -> None:
    engines = [Fixed("zeta", x), Fixed("sympy", x), Fixed("alpha", x), Fixed("fricas", x)]
    portfolio = Portfolio(engines)
    assert [e.name for e in portfolio.ordered("integral.definite")] == [
        "fricas",
        "sympy",
        "alpha",
        "zeta",
    ]
    portfolio.close()
    assert all(e.closed for e in engines)


def test_default_portfolio(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv(pf.ENGINES_ENV, "sympy, giac")
    assert [e.name for e in pf.default_engines()] == ["giac", "sympy"]
    monkeypatch.delenv(pf.ENGINES_ENV)
    assert [e.name for e in pf.default_engines()] == ["fricas", "giac", "maxima", "sympy"]
    fake = Fixed("sympy", p("x^2"))
    monkeypatch.setattr(pf, "default_engines", lambda: (fake,))
    pf.close()
    try:
        assert pf.default_portfolio() is pf.default_portfolio()
        r = pf.solve(indefinite("2x"), seconds=3.0)
        assert r.chosen is not None and r.chosen.engine == "sympy"
    finally:
        pf.close()
    assert fake.closed
    pf.close()  # closing twice is harmless


# -- the portfolio's own checks --------------------------------------------------------------------
@pytest.mark.parametrize(
    ("before", "after"),
    [
        (r"\ln x", r"\ln|x|"),
        (r"\ln|x|", r"\ln|x|"),
        (r"\ln(x^2+1)", r"\ln(x^2+1)"),  # never negative: left alone
        (r"\frac{x \ln x - \ln(x^2+1)}{x}", r"\frac{x \ln|x| - \ln(x^2+1)}{x}"),
        (r"\sin(\ln(x-1))", r"\sin(\ln|x-1|)"),
        (r"\ln 2 + x", r"\ln 2 + x"),
        # Ci and Chi are not real for negative arguments either (Si is odd, real)
        (r"\operatorname{Ci}(2x)", r"\operatorname{Ci}(|2x|)"),
        (r"\operatorname{Chi}(x-1)", r"\operatorname{Chi}(|x-1|)"),
        (r"\operatorname{Ci}(x^2+1)", r"\operatorname{Ci}(x^2+1)"),
        (r"\operatorname{Si}(x)", r"\operatorname{Si}(x)"),
    ],
)
def test_abs_logs(before: str, after: str) -> None:
    assert abs_logs(p(before), x) == p(after)


def test_abs_repair_text() -> None:
    before = p(r"\ln x + \operatorname{Ci}(2x) + \ln|x+1|")
    after = abs_logs(before, x)
    assert abs_repair_text(before, after) == "Ci u → Ci|u|, ln u → ln|u|"


def test_abs_logs_in_every_sign_pattern_of_the_parameters() -> None:
    e = p(r"\ln(a+bx^2)")
    assert abs_logs(e, x) == p(r"\ln|a+bx^2|")  # negative somewhere when a, b < 0
    assert abs_logs(e, x, (gt("a"), gt("b"))) == e  # never, where a, b > 0


@pytest.mark.parametrize(
    ("answer", "conditions"),
    [
        (ATAN_CASE, ["ab"]),
        (r"\sqrt{x+a}", []),  # depends on x: where the integrand is real is the verifier's
        (r"x\sqrt[3]{a}", []),  # an odd root is real
        (r"x\ln a + a^{\frac{3}{2}}", ["a"]),  # once
        (r"x\sqrt{2} + \log_{b}(x)", []),
        (r"\frac{\ln|x|}{\sqrt{c}} + \sqrt{-a}", ["-a", "c"]),
    ],
)
def test_parameter_conditions(answer: str, conditions: list[str]) -> None:
    found = parameter_conditions(p(answer), x)
    assert sorted(found, key=str) == sorted((gt(c) for c in conditions), key=str)


def test_abs_logs_with_a_parameter_and_a_base() -> None:
    a = sym("a", Domain.POSITIVE)
    assert abs_logs(Apply("ln", (p("x-a"),)), x) == Apply("ln", (Apply("abs", (p("x-a"),)),))
    log2 = Apply("log", (Int(2), x))
    assert abs_logs(log2, x) == Apply("log", (Int(2), Apply("abs", (x,))))
    assert a.domain is Domain.POSITIVE


def test_jump() -> None:
    f = p(r"\frac{1}{2+\cos x}")
    weierstrass = p(r"\frac{2}{\sqrt{3}}\arctan\left(\frac{\tan(x/2)}{\sqrt{3}}\right)")
    found = jump(f, weierstrass, x)
    assert found is not None and found.startswith("x ≈ -3.14159")
    assert jump(p(r"\tan x"), p(r"-\ln|\cos x|"), x) is None  # poles of f are not jumps
    assert jump(p(r"\frac{1}{x}"), p(r"\ln|x|"), x) is None
    assert jump(p("2x"), p("x^2"), x) is None


@pytest.mark.parametrize(
    ("f", "lo", "hi", "where"),
    [
        (r"\frac{1}{x}", "-1", "1", "x ≈ "),
        (r"\frac{1}{x-1}", "0", "2", "x ≈ 1"),
        (r"\tan x", "0", r"\pi", "x ≈ 1.5707963"),
        (r"\frac{1}{x}", "0", "1", "x = 0"),
        (r"\frac{1}{(x-1)^2}", "0", "1", "x = 1"),
        (r"\frac{1}{\sqrt{x}}", "0", "1", None),
        (r"\ln x", "0", "1", None),
        (r"\frac{1}{x^2}", "1", r"\infty", None),
        (r"e^{-x^2}", r"-\infty", r"\infty", None),
        (r"\frac{1}{\sqrt{|x|}}", "-1", "1", None),
        (r"\frac{\sin x}{x}", "0", r"\infty", None),
        ("x", "1", "0", None),
    ],
)
def test_nonintegrable_singularity(f: str, lo: str, hi: str, where: str | None) -> None:
    found = nonintegrable_singularity(p(f), x, p(lo), p(hi))
    if where is None:
        assert found is None
    else:
        assert found is not None and found.startswith(where), found


# -- SymPy as an engine ----------------------------------------------------------------------------
def test_sympy_engine() -> None:
    e = SympyEngine()
    assert e.name == "sympy" and (e.version() or "").startswith("sympy ")
    assert e.capabilities() == frozenset(TASK_IDS)
    out = e.solve(indefinite(r"\frac{1}{x}"), 10.0)
    assert isinstance(out, Candidate) and out.answer == p(r"\ln x")
    out = e.solve(indefinite("x^x"), 10.0)
    assert isinstance(out, NoAnswer) and out.reason == "unevaluated"
    out = e.solve(definite(r"\frac{1}{x}", "-1", "1"), 10.0)
    assert isinstance(out, NoAnswer) and out.reason == "divergent"
    out = e.solve(definite("x", "0", "1"), 10.0)
    assert isinstance(out, Candidate) and out.answer == Frac(Int(1), Int(2))
    e.close()


@pytest.mark.parametrize(
    ("error", "reason"),
    [
        (errors.OracleTimeoutError("slow"), "timeout"),
        (errors.OracleError("SymPy answers with cases"), "unsupported"),
        (RecursionError(), "error"),
        (NotImplementedError("no"), "error"),
    ],
)
def test_sympy_engine_failures(
    monkeypatch: pytest.MonkeyPatch, error: BaseException, reason: str
) -> None:
    def fail(*_args: object) -> Expr:
        raise error

    monkeypatch.setattr(sympy_engine, "integrate", fail)
    out = SympyEngine().solve(indefinite("x"), 1.0)
    assert isinstance(out, NoAnswer) and out.reason == reason


def test_sympy_engine_limits() -> None:
    # values and refusals from SymPy 1.14 itself
    e = SympyEngine()
    out = e.solve(limit(r"\lim_{x\to 0}\frac{\sin x}{x}"), 10.0)
    assert isinstance(out, Candidate) and out.answer == Int(1)
    out = e.solve(limit(r"\lim_{x\to 0^{-}}\frac{1}{x}"), 10.0)
    assert isinstance(out, Candidate) and out.answer == NEG_INF
    for latex in (r"\lim_{x\to 0}\sin\frac{1}{x}", r"\lim_{x\to 0}\frac{1}{x}"):
        out = e.solve(limit(latex), 10.0)
        assert isinstance(out, NoAnswer) and out.reason == "no_limit", out


@pytest.mark.parametrize(
    ("error", "reason"),
    [
        (errors.NoLimitError("SymPy finds no limit (the values oscillate)"), "no_limit"),
        (errors.NoLimitError("The limit does not exist since left hand limit = -1"), "no_limit"),
        (errors.OracleError("SymPy finds no limit"), "unsupported"),  # an unevaluated Limit
        (errors.OracleError("SymPy answers with cases"), "unsupported"),
        (errors.OracleTimeoutError("slow"), "timeout"),
    ],
)
def test_sympy_engine_limit_failures(
    monkeypatch: pytest.MonkeyPatch, error: BaseException, reason: str
) -> None:
    def fail(*_args: object) -> Expr:
        raise error

    monkeypatch.setattr(sympy_engine, "limit", fail)
    out = SympyEngine().solve(limit(r"\lim_{x\to 0}\frac{\sin x}{x}"), 1.0)
    assert isinstance(out, NoAnswer) and out.reason == reason
