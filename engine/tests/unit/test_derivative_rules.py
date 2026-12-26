"""Every derivative rule, end to end: it applies, its steps verify, the
answer agrees with the oracle and every message renders.

Expected answers come from the SymPy oracle (CLAUDE.md), never from here.
"""

from __future__ import annotations

import pytest

from incal import oracle
from incal.algebra.simplify import registry as simplify_rules
from incal.core.rules import Context
from incal.core.steps import Derivation, VStatus
from incal.ir.build import E, add, deriv, frac, mul, power, sin, sqrt, sym
from incal.ir.nodes import Apply, Derivative, Expr, Int, Meta, Neg, Pow, Root
from incal.present.document import format_msg
from incal.present.messages import load_bundle
from incal.solvers.derivative import registry, solve_derivative
from incal.solvers.derivative.table import FUNCTION_TABLE
from incal.verify import equivalent, verify_derivation, worst_status

x, y = sym("x"), sym("y")
CTX = Context(variable=x)
INNER = add(power(x, 2), Int(1))  # u = x^2 + 1


def _solve(p: Expr, ctx: Context = CTX) -> Derivation:
    d = solve_derivative(p, ctx)
    assert d is not None, f"no complete derivation for {p}"
    return verify_derivation(d, oracle.symbolic_equal)


def _check(p: Derivative, ctx: Context = CTX) -> Derivation:
    d = _solve(p, ctx)
    assert worst_status(d.steps) != VStatus.FAILED
    expected = oracle.differentiate(p.expr, p.var, p.order)
    agree = equivalent(d.result, expected, oracle.symbolic_equal)
    assert agree.status != VStatus.FAILED, agree.method
    return d


@pytest.mark.parametrize("fn", sorted(FUNCTION_TABLE))
def test_table_entry_for_x(fn: str) -> None:
    d = _check(deriv(Apply(fn, (x,)), x))
    assert d.rule_ids()[0] == f"diff.{fn}"


@pytest.mark.parametrize("fn", sorted(FUNCTION_TABLE))
def test_table_entry_with_the_chain_rule(fn: str) -> None:
    d = _check(deriv(Apply(fn, (INNER,)), x))
    assert d.rule_ids()[0] == "diff.chain"
    assert f"diff.{fn}" not in d.rule_ids()  # the table entry is used inside the chain rule


PROBLEMS: list[Derivative] = [
    deriv(add(mul(Int(3), power(x, 2)), mul(Int(5), x), Neg(Int(7))), x),
    deriv(mul(power(x, 2), sin(x)), x),  # product
    deriv(mul(x, Apply("exp", (x,)), Apply("ln", (x,))), x),  # product of three
    deriv(frac(add(power(x, 2), Int(1)), add(x, Neg(Int(1)))), x),  # quotient
    deriv(frac(Int(3), add(power(x, 2), Int(1))), x),  # reciprocal as power
    deriv(frac(Int(2), sqrt(x)), x),
    deriv(frac(Int(1), mul(x, sin(x))), x),
    deriv(frac(power(x, 3), Int(4)), x),  # constant divisor
    deriv(Neg(power(x, 4)), x),
    deriv(sqrt(INNER), x),  # root as power + chain
    deriv(Root(x, Int(3)), x),  # odd root
    deriv(Root(INNER, Int(3)), x),
    deriv(power(INNER, 5), x),  # generalized power rule
    deriv(Pow(E, mul(Int(2), x)), x),  # e^u
    deriv(Pow(E, x), x),
    deriv(Pow(Int(2), x), x),  # a^x
    deriv(Pow(Int(2), mul(Int(3), x)), x),
    deriv(Apply("log", (Int(2), x)), x),  # log_b x
    deriv(Apply("log", (Int(10), INNER)), x),
    deriv(Apply("log", (x, Int(5))), x),  # variable base
    deriv(Apply("ln", (Apply("abs", (x,)),)), x),  # ln|x|
    deriv(Apply("ln", (Apply("abs", (INNER,)),)), x),  # ln|u|, chain rule
    deriv(Pow(x, x), x),  # logarithmic differentiation
    deriv(Pow(sin(x), x), x),
    deriv(Pow(sin(x), Int(2), Meta(hints=("fn_power",))), x),
    deriv(sin(sin(power(x, 2))), x),  # nested chain
    Derivative(mul(power(x, 3), Apply("ln", (x,))), x, 3),  # higher order
    deriv(Int(7), x),
    deriv(x, x),
]


@pytest.mark.parametrize("p", PROBLEMS, ids=lambda p: str(p.expr)[:40])
def test_problem(p: Derivative) -> None:
    _check(p)


def test_partial_derivative_treats_other_variables_as_constants() -> None:
    p = Derivative(add(mul(power(x, 2), y), power(y, 3)), x, 1, Meta(hints=("partial",)))
    ctx = Context(variable=x, notation=("partial",))
    d = _check(p, ctx)
    subgoals = [s.before for top in d.steps for s in top.walk() if isinstance(s.before, Derivative)]
    assert all("partial" in g.hints() for g in subgoals)


def test_dependent_variable_stays_as_dy_dx() -> None:
    yx = Apply("y", (x,), Meta(hints=("dependent",)))
    d = solve_derivative(deriv(power(yx, 2), x), CTX)
    assert d is not None
    assert d.result.contains(Derivative(yx, x))


_HALF, _THIRD = frac(Int(1), Int(2)), frac(Int(1), Int(3))
SPECIAL: list[Expr] = [
    Apply("Gamma", (x,)),
    Apply("digamma", (x,)),
    Apply("polygamma", (Int(1), x)),
    Apply("EllipticF", (x, _HALF)),
    Apply("EllipticE", (x, _HALF)),
    Apply("EllipticPi", (_THIRD, x, _HALF)),
    Apply("EllipticK", (x,)),
    Apply("EllipticE", (x,)),
    Apply("hyp2f1", (_HALF, _THIRD, Int(2), x)),
    Apply("uppergamma", (_HALF, x)),
    Apply("expint", (Int(2), x)),
    Apply("besselj", (Int(2), x)),
]
"""One problem for each special-function entry (tested in depth in
test_special_functions.py)."""


def test_every_rule_is_used_and_renders() -> None:
    bundle = load_bundle("en")
    used: set[str] = set()
    problems = [
        *PROBLEMS,
        *(deriv(Apply(fn, (x,)), x) for fn in FUNCTION_TABLE),
        *(deriv(Apply(fn, (INNER,)), x) for fn in FUNCTION_TABLE),
        *(deriv(f, x) for f in SPECIAL),
    ]
    for p in problems:
        d = _solve(p)
        for top in d.steps:
            for s in top.walk():
                used.add(s.rule_id)
                assert format_msg(bundle, s.title)
                if s.explanation is not None:
                    assert format_msg(bundle, s.explanation, text=True)
    missing = [r for r in registry.ids() if r not in used]
    assert not missing
    assert {"alg.simplify_terms", "alg.combine_like_terms"} <= used
    assert all(bundle.has(m) and bundle.has(f"{m}.title") for m in simplify_rules.messages())
