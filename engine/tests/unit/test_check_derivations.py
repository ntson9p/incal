"""Check derivations (L1, docs/13 §3.7): an engine's antiderivative,
differentiated step by step back to the integrand."""

from __future__ import annotations

from dataclasses import replace

import pytest

from incal.core.rules import Context
from incal.core.steps import Level, Msg, Step, StepKind, Verification, VStatus
from incal.ir.nodes import Expr, Gt, Int, Sym
from incal.ir.normal import canonical_key
from incal.parse import parse_latex
from incal.solvers.check import CHECK_MAX_SIZE, antiderivative_check, common_denominator
from incal.verify import verify_step, worst_status
from incal.verify.check import derivation_conditions

x = Sym("x")


def p(latex: str) -> Expr:
    return parse_latex(latex).expr


def _verified(step: Step, conditions: tuple[Expr, ...] = ()) -> Step:
    return verify_step(step, None, conditions)


def _statuses(step: Step) -> set[VStatus]:
    return {s.verification.status for s in step.walk() if s.verification is not None}


# Answers recorded from the engines (FriCAS, Maxima) for these integrands.
@pytest.mark.parametrize(
    ("integrand", "answer", "last_rule"),
    [
        (r"x e^{x}", r"(x-1)e^{x}", None),
        (r"\sqrt{1-x^2}", r"\frac{\arcsin x}{2} + \frac{x\sqrt{1-x^2}}{2}", None),
        (
            r"\sec^3 x",
            r"\frac{\ln(\sin x + 1)}{4} - \frac{\ln(1 - \sin x)}{4}"
            r" - \frac{\sin x}{2\sin^2 x - 2}",
            "core.check_integrand",
        ),
        (
            r"\frac{1}{x^3+1}",
            r"-\frac{\ln|x^2-x+1|}{6} + \frac{\ln|x+1|}{3}"
            r" + \frac{\arctan\left(\frac{2x-1}{\sqrt{3}}\right)}{\sqrt{3}}",
            "core.check_common_denominator",
        ),
    ],
)
def test_the_derivative_of_the_answer_is_the_integrand(
    integrand: str, answer: str, last_rule: str | None
) -> None:
    f, big_f = p(integrand), p(answer)
    check = antiderivative_check(big_f, f, x, Context(variable=x))
    assert check is not None
    assert check.kind is StepKind.CHECK and check.rule_id == "core.check"
    assert check.after == f and check.children[-1].after == f
    assert check.children[0].rule_id.startswith("diff.")
    if last_rule is not None:
        assert check.children[-1].rule_id == last_rule
    done = _verified(check)
    assert _statuses(done) <= {VStatus.PASSED, VStatus.NUMERIC}
    assert len(done.walk()) == len(check.walk())  # nothing dropped


def test_a_result_written_in_another_order_ends_with_a_reorder_step() -> None:
    # FriCAS's arctan case of ∫dx/(a + b x²): real where ab > 0
    answer = p(r"\frac{\arctan\left(\frac{x\sqrt{ab}}{a}\right)}{\sqrt{ab}}")
    f = p(r"\frac{1}{a+bx^2}")
    check = antiderivative_check(answer, f, x, Context(variable=x))
    assert check is not None and check.children[-1].rule_id == "core.check_reorder"
    where = (Gt(p("ab"), Int(0)),)
    assert _statuses(_verified(check, where)) <= {VStatus.PASSED, VStatus.NUMERIC}


@pytest.mark.parametrize(
    ("latex", "expected"),
    [
        (r"\frac{1}{3(x+1)} - \frac{x-2}{3(x^2-x+1)}", r"\frac{1}{x^3+1}"),
        (r"\frac{1}{x} + \frac{1}{2x}", r"\frac{3}{2x}"),
        (r"\frac{x}{x+1} + \frac{1}{x+1}", "1"),
        (r"\frac{1}{x+1} - \frac{1}{x+1}", "0"),
        (r"\frac{\sqrt{2}}{x+1} + \frac{1}{x}", None),  # a surd coefficient
        (r"\frac{a}{x+1} + \frac{1}{x}", None),  # a parameter
        (r"\frac{1}{x+1}", None),  # nothing to combine
    ],
)
def test_common_denominator(latex: str, expected: str | None) -> None:
    got = common_denominator(p(latex), x)
    if expected is None:
        assert got is None
    else:
        assert got is not None and canonical_key(got) == canonical_key(p(expected))


def test_no_check_for_an_answer_too_large() -> None:
    big = p(" + ".join(f"x^{{{k}}}" for k in range(1, CHECK_MAX_SIZE // 2)))
    assert big.size() > CHECK_MAX_SIZE
    assert antiderivative_check(big, p("1"), x, Context(variable=x)) is None


def _step(before: Expr, after: Expr, kind: StepKind = StepKind.REWRITE, **kw: object) -> Step:
    return Step(
        rule_id="test.step",
        kind=kind,
        level=Level.MINOR,
        title=Msg.of("simplify.title"),
        before=before,
        after=after,
        **kw,  # type: ignore[arg-type]
    )


def test_a_check_that_does_not_verify_is_dropped() -> None:
    gap = _step(p(r"\int 2x\,dx"), p("x^2"), StepKind.GAP)
    wrong = _step(p(r"\frac{d}{dx}x^2"), p("3x"), StepKind.CHECK)
    right = _step(p(r"\frac{d}{dx}x^2"), p("2x"), StepKind.CHECK)
    assert _verified(replace(gap, children=(wrong,))).children == ()
    kept = _verified(replace(gap, children=(right,)))
    assert [c.kind for c in kept.children] == [StepKind.CHECK]
    assert kept.verification is not None
    assert kept.verification.status in (VStatus.PASSED, VStatus.NUMERIC)


def test_a_check_is_not_part_of_the_solution() -> None:
    """Its conditions are not the solution's, its steps do not chain the
    parent, and its status does not weaken the solution's."""
    check = replace(
        _step(p(r"\frac{d}{dx}\ln|x|"), p(r"\frac{1}{x}"), StepKind.CHECK),
        conditions_added=(Gt(x, Int(0)),),
        verification=Verification(VStatus.UNKNOWN, "test"),
    )
    gap = replace(
        _step(p(r"\int \frac{1}{x}\,dx"), p(r"\ln|x|"), StepKind.GAP),
        children=(check,),
        verification=Verification(VStatus.PASSED, "test"),
    )
    assert derivation_conditions((gap,)) == ()
    assert gap.walk_solution() == [gap] and gap.walk() == [gap, check]
    assert worst_status((gap,)) is VStatus.PASSED
