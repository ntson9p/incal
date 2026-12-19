"""Exit criterion (docs/10 Phase 0): the verifier catches 100% of a set of
deliberately wrong steps.

Two sets:

* hand-written wrong steps (typical student mistakes; a human says they are
  wrong);
* mutations of every real step the derivative solver takes on a problem set
  (a literal changed, a sign flipped, a term added). Each mutation is
  confirmed wrong independently, by SymPy evaluating both sides at a
  rational point, before we require our verifier to fail it.
"""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction

import pytest

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import add, apply, cos, deriv, exp, frac, ln, mul, power, sin, sqrt, sub, sym
from incal.ir.nodes import Derivative, Expr, Int, Neg
from incal.present.text import to_text
from incal.solvers.derivative import solve_derivative
from incal.verify import equivalent

x = sym("x")
h = frac(Int(1), Int(2))

WRONG_STEPS: list[tuple[Expr, Expr]] = [
    (deriv(power(x, 3), x), mul(Int(3), power(x, 3))),
    (deriv(power(x, 3), x), mul(Int(2), power(x, 3))),
    (deriv(Int(5), x), Int(5)),
    (deriv(mul(Int(5), x), x), mul(Int(5), x)),
    (deriv(add(power(x, 2), x), x), mul(Int(2), x)),
    (deriv(mul(Int(3), power(x, 2)), x), mul(Int(6), power(x, 2))),
    (deriv(frac(Int(1), x), x), frac(Int(1), power(x, 2))),
    (deriv(sqrt(x), x), frac(Int(1), sqrt(x))),
    (deriv(power(x, -2), x), mul(Neg(Int(2)), power(x, -1))),
    (Derivative(power(x, 5), x, 2), mul(Int(20), power(x, 4))),
    (deriv(sin(x), x), Neg(cos(x))),
    (power(add(x, Int(1)), 2), add(power(x, 2), Int(1))),
    (mul(Int(2), add(x, Int(3))), add(mul(Int(2), x), Int(3))),
    (mul(Int(6), power(x, sub(Int(2), Int(1)))), mul(Int(6), power(x, 2))),
    (mul(Int(3), mul(Int(2), x)), mul(Int(5), x)),
    (power(x, 1), Int(1)),
    (Neg(sub(x, Int(1))), sub(Neg(x), Int(1))),
    (sqrt(power(x, 2)), x),
    (mul(h, power(x, Neg(h))), mul(h, power(x, h))),
    (sin(mul(Int(2), x)), mul(Int(2), sin(x))),
    (exp(add(x, Int(1))), add(exp(x), apply("exp", Int(1)))),
    (ln(power(x, 2)), mul(Int(2), ln(x))),
    (frac(add(x, Int(2)), Int(2)), add(x, Int(1))),
    (sub(Int(6), Int(1)), Int(7)),
]


@pytest.mark.parametrize(("before", "after"), WRONG_STEPS, ids=to_text)
def test_hand_written_wrong_steps_fail(before: Expr, after: Expr) -> None:
    assert equivalent(before, after).status == VStatus.FAILED


PROBLEMS: list[Expr] = [
    deriv(add(mul(Int(3), power(x, 2)), mul(Int(5), x), Neg(Int(7))), x),
    deriv(sub(power(x, 3), mul(Int(4), power(x, 2))), x),
    deriv(frac(Int(3), power(x, 2)), x),
    deriv(frac(power(x, 2), Int(2)), x),
    deriv(sqrt(x), x),
    deriv(Neg(power(x, 4)), x),
    Derivative(power(x, 5), x, 2),
]


def _mutations(e: Expr) -> Iterator[Expr]:
    """Small edits of ``e``: each integer literal ±1, a sign flip, +1, ×2."""
    for path, node in e.walk():
        if isinstance(node, Int):
            yield e.replace_at(path, Int(node.value + 1))
            if node.value > 1:
                yield e.replace_at(path, Int(node.value - 1))
    yield Neg(e)
    yield add(e, Int(1))
    yield mul(Int(2), e)


def _really_different(a: Expr, b: Expr) -> bool:
    """Independent check through SymPy: the two sides differ at some
    rational point (our own evaluator is not involved)."""
    sa, sb = oracle.to_sympy(a).doit(), oracle.to_sympy(b).doit()
    diff = sa - sb
    symbols = sorted(diff.free_symbols, key=str)
    for p in (Fraction(7, 3), Fraction(5, 2), Fraction(11, 7)):
        value = diff.subs(
            {s: oracle.to_sympy(frac(Int(p.numerator), Int(p.denominator))) for s in symbols}
        ).evalf(30)
        if value.is_number and value.is_finite and abs(complex(value)) > 1e-20:
            return True
    return False


def _real_steps() -> list[tuple[str, Expr, Expr]]:
    out: list[tuple[str, Expr, Expr]] = []
    for p in PROBLEMS:
        d = solve_derivative(p, Context(variable=x))
        assert d is not None
        for top in d.steps:
            for s in top.walk():
                if s.before != s.after:
                    out.append((s.rule_id, s.before, s.after))
    return out


def test_mutated_steps_fail() -> None:
    caught = total = 0
    missed: list[str] = []
    for rule_id, before, after in _real_steps():
        for wrong in _mutations(after):
            if not _really_different(before, wrong):
                continue
            total += 1
            if equivalent(before, wrong).status == VStatus.FAILED:
                caught += 1
            else:
                missed.append(f"{rule_id}: {to_text(before)} -> {to_text(wrong)}")
    assert total >= 100, f"too few mutations ({total})"
    assert not missed, f"verifier missed {len(missed)}/{total}: {missed[:5]}"
    assert caught == total
