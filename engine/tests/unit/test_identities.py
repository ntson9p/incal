"""Identity proofs end to end (ADR-0018 §7).

Whether each equation is an identity comes from SymPy (its trigonometric
rewrites and ``simplify``, confirmed at seeded random points); a
counterexample's values are recomputed by SymPy. The proofs are checked by
the engine's verifier, and these tests also check that the verifier
rejects wrong steps and wrong answers.
"""

from __future__ import annotations

import json
import random
import re
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
import sympy

import incal
from incal import pipeline_identities
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, VStatus
from incal.ir.nodes import Add, Apply, Claim, Eq, Expr, Int, Meta, Ne, Neg, Pow, Sym, Tuple
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.messages import load_bundle
from incal.solvers.analysis.common import fact
from incal.solvers.identity import counter, prove, stages
from incal.solvers.identity.counter import counterexample
from incal.verify import equivalent
from incal.verify.identities import answer_check, verify_identity

X = Sym("x")
SEED = 20261222
OK = ("passed", "numeric")

TRUE = [
    r"\sin^2 x+\cos^2 x=1",
    r"\tan x + \cot x = \sec x\csc x",
    r"\frac{\cos x}{1+\sin x}+\frac{1+\sin x}{\cos x}=2\sec x",
    r"\sec^2 x+\csc^2 x=\sec^2 x\csc^2 x",
    r"(1-\cos^2 x)(1+\cot^2 x)=1",
    r"\frac{1+\tan^2 x}{\tan^2 x}=\csc^2 x",
    r"\sin^4 x-\cos^4 x=\sin^2 x-\cos^2 x",
    r"\frac{\sin x}{1+\cos x}+\frac{1+\cos x}{\sin x}=2\csc x",
    r"\cot x\sec x=\csc x",
    r"\frac{\sec x-1}{\sec x+1}=\frac{1-\cos x}{1+\cos x}",
    r"\cos 2x=\frac{1-\tan^2 x}{1+\tan^2 x}",
    r"\sin 2x=\frac{2\tan x}{1+\tan^2 x}",
    r"\tan 2x=\frac{2\tan x}{1-\tan^2 x}",
    r"\cos 3x=4\cos^3 x-3\cos x",
    r"\sin 3x=3\sin x-4\sin^3 x",
    r"\frac{\sin 2x}{1+\cos 2x}=\tan x",
    r"\frac{1-\cos 2x}{\sin 2x}=\tan x",
    r"\sin(x+\frac{\pi}{2})=\cos x",
    r"\cos(\pi - x)=-\cos x",
    r"\tan(x+\frac{\pi}{4})=\frac{1+\tan x}{1-\tan x}",
    r"\cos^2 x - \sin^2 x = 1 - 2\sin^2 x",
    r"\frac{1}{\sec x - \tan x} = \sec x + \tan x",
    r"\csc x - \sin x = \cos x\cot x",
    r"\frac{\tan x - \sin x}{\sin^3 x} = \frac{\sec x}{1+\cos x}",
    r"\sin^2 x \cos^2 x = \frac{1 - \cos 4x}{8}",
    r"\cos^4 x = \frac{3 + 4\cos 2x + \cos 4x}{8}",
    r"\frac{\cos x - \cos 3x}{\sin 3x - \sin x}=\tan 2x",
    r"\sec x\csc x - \cot x = \tan x",
    r"\frac{1-\sin x}{\cos x}=\frac{\cos x}{1+\sin x}",
    r"\sin x\cos x \cdot (\tan x+\cot x)=1",
    r"\sec x-\cos x=\sin x\tan x",
    r"(\sin x+\cos x)^2=1+\sin 2x",
    r"\frac{1}{1-\sin x}+\frac{1}{1+\sin x}=2\sec^2 x",
    r"\sin 2x = 2\sin x\cos x",
    r"\cos 2x \equiv \cos^2 x-\sin^2 x",
    r"\frac{\sin x}{2}+\frac{\cos x}{2}=\frac{1}{2}(\sin x+\cos x)",
    # outside the exact class: each step is checked numerically
    r"\sin(x+\frac{\pi}{6})+\cos(x+\frac{\pi}{3})=\cos x",
    r"\sin(x+\frac{\pi}{4})=\frac{\sqrt{2}}{2}(\sin x+\cos x)",
    r"\cos(x+\frac{\pi}{4})=\frac{\sqrt{2}}{2}(\cos x-\sin x)",
    r"\sin x+\cos x=\sqrt{2}\sin(x+\frac{\pi}{4})",
    r"\sqrt{3}\sin x+\cos x=2\sin(x+\frac{\pi}{6})",
    r"\tan(x+\frac{\pi}{3})=\frac{\tan x+\sqrt{3}}{1-\sqrt{3}\tan x}",
    r"(x-1)(x+1)=x^2-1",
    r"e^{2x}=(e^x)^2",
]
FALSE = [
    r"\sin 2x = 2\sin x",
    r"\cos 2x = 2\cos x",
    r"\tan x = \frac{1}{\cos x}",
    r"\sin^2 x - \cos^2 x = 1",
    r"(\sin x + \cos x)^2 = 1",
    r"\sec x = \frac{1}{\sin x}",
    r"\sin x = \sqrt{1-\cos^2 x}",
    r"\sin(x+\frac{\pi}{3}) = \sin x + \frac{\sqrt{3}}{2}",
    r"\sin x = x",
    r"\sqrt{x^2}=x",
]


def _sides(latex: str) -> tuple[Expr, Expr]:
    e = parse_latex(latex).expr
    if isinstance(e, Claim):
        return e.items[0], e.items[1]
    assert isinstance(e, Eq)
    return e.lhs, e.rhs


def _oracle_identity(lhs: Expr, rhs: Expr) -> bool:
    """SymPy: the difference simplifies to 0 (after one of its trigonometric
    rewrites), and SymPy finds it 0 at random points exactly when it does."""
    d = to_sympy(lhs) - to_sympy(rhs)
    if d == 0:
        return True
    (t,) = d.free_symbols
    expanded = sympy.expand_trig(d)
    forms = (d, expanded, expanded.rewrite(sympy.sin), expanded.rewrite(sympy.tan))
    zero = any(sympy.simplify(f) == 0 for f in forms)
    rng = random.Random(SEED)
    values = []
    for _ in range(10):
        v = d.subs(t, sympy.Rational(rng.randint(-3000, 3000), 1000)).evalf(40)
        if v.is_finite and v.is_real is not False:
            values.append(abs(complex(v)))
    assert len(values) >= 6
    assert zero == all(v < 1e-30 for v in values)
    return bool(zero)


def _all_steps(steps: list[Any]) -> list[Any]:
    out = []
    for s in steps:
        out.append(s)
        out.extend(_all_steps(s["children"]))
    return out


@pytest.mark.parametrize("latex", TRUE)
def test_an_identity_is_proved_with_verified_steps(latex: str) -> None:
    lhs, rhs = _sides(latex)
    assert _oracle_identity(lhs, rhs)
    doc = solve(latex, "prove")
    assert doc["status"] == "full_steps", doc.get("error_key")
    answer = doc["answer"]
    assert answer is not None
    assert r"\equiv" in answer["latex"] and r"\not" not in answer["latex"]
    assert doc["verification"]["status"] in OK
    steps = _all_steps(doc["steps"])
    assert steps and all(s["verification"]["status"] in OK for s in steps)
    assert doc["steps"][-1]["rule_id"] == "id.proved"
    assert doc["steps"][-1]["explanation_key"] in pipeline_identities.METHODS.values()
    assert all(s["explanation"] and s["title"] for s in steps)


@pytest.mark.parametrize("latex", FALSE)
def test_a_false_identity_has_a_counterexample(latex: str) -> None:
    lhs, rhs = _sides(latex)
    assert not _oracle_identity(lhs, rhs)
    doc = solve(latex, "prove")
    assert doc["status"] == "full_steps", doc.get("error_key")
    answer = doc["answer"]
    assert answer is not None
    assert r"\not\equiv" in answer["latex"] and r"\text{counterexample: }" in answer["latex"]
    assert doc["verification"]["status"] in OK
    assert all(s["verification"]["status"] in OK for s in _all_steps(doc["steps"]))
    assert doc["steps"][-1]["rule_id"] == "id.counterexample"


@pytest.mark.parametrize("latex", FALSE)
def test_the_counterexample_values_agree_with_sympy(latex: str) -> None:
    lhs, rhs = _sides(latex)
    claim = counterexample(lhs, rhs, X, Context(variable=X))
    assert isinstance(claim, Claim) and claim.kind == "counterexample"
    point, values = claim.items
    assert isinstance(point, Eq) and isinstance(values, Ne)
    at = to_sympy(point.rhs)
    for side, claimed in ((lhs, values.lhs), (rhs, values.rhs)):
        e = to_sympy(side)
        exact = e.subs({s: at for s in e.free_symbols})
        assert exact.is_finite
        difference = exact - to_sympy(claimed)
        assert sympy.simplify(difference) == 0
        assert abs(complex(difference.evalf(40))) < 1e-30
    gap = to_sympy(values.lhs) - to_sympy(values.rhs)
    assert abs(complex(gap.evalf(40))) > 1e-6


def test_the_proofs_read_well() -> None:
    """Some proofs, step by step (the rules and the side the chain starts from)."""

    def rules(latex: str) -> list[str]:
        return [s["rule_id"] for s in solve(latex, "prove")["steps"]]

    assert rules(r"\tan x + \cot x = \sec x\csc x") == [
        "id.sin-cos",
        "id.one-fraction",
        "id.pythagorean",
        "id.sin-cos",
        "id.proved",
    ]
    assert rules(r"\frac{1-\sin x}{\cos x}=\frac{\cos x}{1+\sin x}") == [
        "id.conjugate",
        "id.pythagorean",
        "id.cancel",
        "id.proved",
    ]
    # the double-angle formula itself is not proved by citing it
    assert "id.double-angle" not in rules(r"\sin 2x = 2\sin x\cos x")
    # no named identity joins the sides: the difference of the sides
    doc = solve(r"\frac{\cos x - \cos 3x}{\sin 3x - \sin x}=\tan 2x", "prove")
    assert [s["rule_id"] for s in doc["steps"]] == ["id.difference", "id.proved"]
    assert doc["steps"][-1]["explanation_key"] == "id-proved-difference"
    assert doc["steps"][0]["children"][-1]["after"] == "0"
    # a fraction over a number, split on one side and one fraction on the other
    assert rules(r"\frac{\sin x}{2}+\frac{\cos x}{2}=\frac{1}{2}(\sin x+\cos x)") == [
        "id.one-fraction",
        "id.simplify",
        "id.proved",
    ]
    assert "id.one-fraction" in rules(r"\sin(x+\frac{\pi}{4})=\frac{\sqrt{2}}{2}(\sin x+\cos x)")
    # the more complicated side is rewritten
    doc = solve(r"\tan x = \frac{\sin 2x}{1+\cos 2x}", "prove")
    assert doc["steps"][0]["before"] == r"\frac{\sin(2x)}{1 + \cos(2x)}"
    assert doc["steps"][-2]["after"] == r"\tan x"


def test_an_identity_written_with_equiv_is_proved() -> None:
    doc = solve(r"\tan x \equiv \frac{\sin x}{\cos x}")
    assert doc["status"] == "full_steps"
    assert doc["problem"]["task"] == "prove"
    assert (
        doc["answer"] is not None
        and doc["answer"]["latex"] == r"\tan x \equiv \frac{\sin x}{\cos x}"
    )


def test_what_is_not_proved_is_not_answered() -> None:
    doc = solve(r"\cosh^2 x - \sinh^2 x = 1", "prove")  # hyperbolic identities are not covered yet
    assert doc["status"] == "unsolved" and doc["error_key"] == "id-not-proved"
    assert doc["answer"] is None and doc["error"]


def test_solutions_are_deterministic() -> None:
    for latex in (TRUE[2], TRUE[26], FALSE[0], FALSE[8]):
        first = json.dumps(solve(latex, "prove"), sort_keys=True)
        assert json.dumps(solve(latex, "prove"), sort_keys=True) == first


# -- the verifier rejects what is wrong -------------------------------------------------------
def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)


def _sin2() -> Expr:
    return Pow(Apply("sin", (X,)), Int(2))


def _cos2() -> Expr:
    return Pow(Apply("cos", (X,)), Int(2))


def test_a_wrong_step_fails() -> None:
    lhs, rhs = Add((_sin2(), _cos2())), Int(1)
    wrong = fact("id.pythagorean", "id-pythagorean", lhs, Int(2))
    then = fact("id.simplify", "id-simplify", Int(2), Int(1))
    claim = Claim("identity", (lhs, rhs))
    proved = fact("id.proved", "id-proved", Eq(lhs, rhs), claim)
    out = verify_identity(
        Derivation(Eq(lhs, rhs), claim, (wrong, then, proved), 3.0), lhs, rhs, X, _compare
    )
    assert out.steps[0].verification is not None
    assert out.steps[0].verification.status is VStatus.FAILED
    assert out.steps[1].verification is not None
    assert out.steps[1].verification.status is VStatus.FAILED


def test_a_wrong_step_outside_the_exact_class_fails() -> None:
    lhs, rhs = parse_latex(r"e^{2x}").expr, parse_latex(r"(e^x)^2").expr
    wrong = fact("id.simplify", "id-simplify", rhs, parse_latex(r"e^{x^2}").expr)
    out = verify_identity(Derivation(Eq(lhs, rhs), lhs, (wrong,), 1.0), lhs, rhs, X, _compare)
    assert out.steps[0].verification is not None
    assert out.steps[0].verification.status is VStatus.FAILED


def test_an_unconnected_chain_proves_nothing() -> None:
    lhs, rhs = parse_latex(r"e^{2x}").expr, parse_latex(r"(e^x)^2").expr
    middle = parse_latex(r"e^x e^x").expr
    step = fact("id.simplify", "id-simplify", rhs, middle)  # true, but it stops short of e^{2x}
    out = verify_identity(Derivation(Eq(lhs, rhs), lhs, (step,), 1.0), lhs, rhs, X, _compare)
    v = answer_check(Claim("identity", (lhs, rhs)), lhs, rhs, X, steps=out.steps, compare=_compare)
    assert v.status is VStatus.UNKNOWN


def test_wrong_answers_fail() -> None:
    lhs, rhs = Add((_sin2(), _cos2())), Int(1)
    assert answer_check(Claim("identity", (lhs, Int(2))), lhs, rhs, X).status is VStatus.FAILED
    witness = Claim("counterexample", (Eq(X, Int(0)), Ne(Int(1), Int(2))))
    false_claim = Tuple((Claim("not_identity", (lhs, rhs)), witness), Meta(hints=("parts",)))
    assert answer_check(false_claim, lhs, rhs, X).status is VStatus.FAILED
    # a false identity claimed to hold
    a, b = _sides(r"\sin 2x = 2\sin x")
    assert answer_check(Claim("identity", (a, b)), a, b, X).status is VStatus.FAILED
    # a counterexample whose value is wrong
    witness = Claim("counterexample", (Eq(X, Int(0)), Ne(Int(0), Int(1))))
    claim = Tuple((Claim("not_identity", (a, b)), witness), Meta(hints=("parts",)))
    assert answer_check(claim, a, b, X).status is VStatus.FAILED


def test_the_last_resort_reduces_the_numerator_to_zero() -> None:
    lhs, rhs = _sides(r"\sin 3x=3\sin x-4\sin^3 x")
    proof = prove.difference(lhs, rhs, X, Context(variable=X))
    assert proof is not None and proof.method == "difference"
    (group,) = proof.steps
    assert group.before == Add((lhs, Neg(rhs))) and group.after == Int(0)
    assert [c.rule_id for c in group.children][-2:] == ["id.substitute", "id.expand"]
    # it fails on what is not an identity
    lhs, rhs = _sides(r"\sin 2x = 2\sin x")
    assert prove.difference(lhs, rhs, X, Context(variable=X)) is None


def test_a_fraction_over_a_number_is_the_same_split() -> None:
    joined = parse_latex(r"\frac{\sqrt{2}\sin x - \sqrt{2}\cos x}{2}").expr
    split = parse_latex(r"\frac{\sqrt{2}\sin x}{2} - \frac{\sqrt{2}\cos x}{2}").expr
    assert stages.key(joined) != stages.key(split)
    assert stages.meet_key(joined) == stages.meet_key(split)
    # not over a number: these are different forms
    over_x = parse_latex(r"\frac{\sin x + \cos x}{\cos x}").expr
    split_x = parse_latex(r"\frac{\sin x}{\cos x} + \frac{\cos x}{\cos x}").expr
    assert stages.meet_key(over_x) != stages.meet_key(split_x)


def test_the_reduced_polynomial() -> None:
    # s^2 c + s^3 → (1 - c^2) c + s (1 - c^2)
    p = {(2, 1): Fraction(1), (3, 0): Fraction(1)}
    assert prove._reduced(p) == {
        (0, 1): Fraction(1),
        (0, 3): Fraction(-1),
        (1, 0): Fraction(1),
        (1, 2): Fraction(-1),
    }
    assert prove._reduced({(2, 0): Fraction(1), (0, 2): Fraction(1), (0, 0): Fraction(-1)}) == {}


# -- messages -----------------------------------------------------------------------------------
def test_every_identity_message_exists() -> None:
    sources = [Path(m.__file__).read_text() for m in (stages, prove, counter, pipeline_identities)]
    keys = set()
    for source in sources:
        keys |= set(re.findall(r'"(id-[a-z-]+)"', source))
    # the keys built with f-strings
    keys |= {"id-left-side", "id-right-side", "id-value-left", "id-value-right"}
    bundle = load_bundle("en")
    missing = sorted(k for k in keys if not bundle.has(k))
    assert not missing
    titled = sorted(k for k in keys if k != "id-not-proved" and not bundle.has(f"{k}.title"))
    assert not titled
    assert Level.MINOR  # simplification steps are minor


def test_the_identity_messages_have_no_stray_braces() -> None:
    text = (Path(incal.__file__).parent / "locales/en/identities.ftl").read_text()
    for line in text.splitlines():
        stripped = re.sub(r"\{ \$[a-z]+ \}", "", line)
        assert "{" not in stripped and "}" not in stripped, line
