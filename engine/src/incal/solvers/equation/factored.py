r"""A product or a fraction equal to 0, whatever its factors (P4.9c).

The polynomial and rational methods handle factors that are polynomials;
this method is for the others, as derivatives give them:
``e^{-x}(1 - x) = 0``, ``\frac{1 - \ln x}{x^2} = 0``,
``\frac{4 - 2x^2}{\sqrt{4 - x^2}} = 0``. It is tried last, after every
other method, so the equations they solve keep their steps.

1. a number factor goes first (``eq.divide``, ``eq.multiply``);
2. a fraction is 0 exactly when its numerator is 0 and its denominator is
   not (``eq.zero_fraction``); with a number other than 0 on top it is
   never 0 (``eq.fraction_never_zero``): ``\frac{N}{D} = 0`` becomes
   ``N = 0 \text{ and } D \neq 0``, then ``N = 0`` is solved and the
   candidates are checked against ``D \neq 0`` (:mod:`.conditions`);
3. a power ``u^q`` with ``q > 0`` is 0 exactly when ``u`` is
   (``eq.zero_product``, as for polynomials);
4. a product is 0 exactly when one of its factors is
   (``eq.zero_product``); where a factor is not defined for every ``x``,
   the conditions under which the product is defined are stated first
   (``eq.state_domain``), and the candidates are checked against them.

The verifier checks these steps with its certificates "same domain,
scaled", "zero product", "domain stated" and "candidates checked"
(:mod:`incal.verify.relations`).
"""

from __future__ import annotations

from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.ir.build import mul, num
from incal.ir.nodes import EMPTY_SET, And, Eq, Expr, Frac, In, Int, Mul, Ne, Neg, Or, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.equation.common import Steps
from incal.solvers.equation.conditions import Solver, finish, solve_statement, under
from incal.verify.relations import domain_conditions
from incal.verify.signs import number_sign


def solve_factored(goal: Eq, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """``A = 0`` for a product or a fraction ``A`` (see the module)."""
    if goal.rhs != Int(0) or goal.lhs.free_of(x):
        return None
    if not isinstance(_unsigned(goal.lhs), (Mul, Frac, Pow)):
        return None
    s = Steps(goal)
    side = _without_number(s, goal.lhs, x)
    if isinstance(side, Frac) and not side.den.free_of(x):
        return _fraction(s, side, x, ctx, solve)
    if isinstance(side, Mul):
        return _product(s, side, x, ctx, solve)
    if isinstance(side, Pow) and _positive_power(side, x):
        s.go(Eq(side.base, Int(0)), "eq.zero_product", "eq-zero-power")
        side = side.base
    if side is goal.lhs:
        return None
    found = solve(Eq(side, Int(0)), x, ctx)
    if found is None:
        return None
    s.steps.extend(found.steps)
    s.current = found.result
    return s.derivation()


def _positive_power(e: Pow, x: Sym) -> bool:
    """``u^q`` with a positive rational ``q``: 0 exactly when ``u`` is, where
    it is defined (a principal power needs ``u \\ge 0``, and ``u = 0`` is
    allowed)."""
    q = rational_value(e.exp)
    return q is not None and q > 0 and not e.base.free_of(x)


def _unsigned(e: Expr) -> Expr:
    return e.arg if isinstance(e, Neg) else e


def _nonzero_number(e: Expr, x: Sym) -> bool:
    """A number that is not 0: rational, or a constant such as ``\\ln 2``
    or ``\\pi`` whose sign is decided."""
    if not e.free_of(x):
        return False
    if rational_value(e) is not None:
        return True
    found = number_sign(e)
    return found is not None and found[0] != 0


def _without_number(s: Steps, side: Expr, x: Sym) -> Expr:
    """``side`` without a sign or a number factor in front, each removed by
    a step (both sides divided or multiplied by the number)."""
    if isinstance(side, Neg):
        side = side.arg
        s.go(Eq(side, Int(0)), "eq.divide", "eq-divide", {"c": num(-1)})
    if isinstance(side, Frac) and side.den.free_of(x) and rational_value(side.den) is not None:
        c = side.den
        side = side.num
        s.go(Eq(side, Int(0)), "eq.multiply", "eq-multiply", {"c": c})
    if isinstance(side, Mul):
        numbers = [f for f in side.factors if _nonzero_number(f, x)]
        rest = [f for f in side.factors if not _nonzero_number(f, x)]
        if numbers and rest:
            c = mul(*numbers)
            side = mul(*rest)
            s.go(Eq(side, Int(0)), "eq.divide", "eq-divide", {"c": c})
    if isinstance(side, Neg):
        side = side.arg
        s.go(Eq(side, Int(0)), "eq.divide", "eq-divide", {"c": num(-1)})
    return side


def _fraction(s: Steps, side: Frac, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """``\\frac{N}{D} = 0`` becomes ``N = 0`` and ``D \\neq 0``."""
    if side.num.free_of(x):
        value = rational_value(side.num)
        if value is None or value == 0:
            return None
        s.go(
            In(x, EMPTY_SET),
            "eq.fraction_never_zero",
            "eq-fraction-never-zero",
            {"value": side.num},
        )
        return s.derivation()
    top, nonzero = Eq(side.num, Int(0)), Ne(side.den, Int(0))
    s.go(And((top, nonzero)), "eq.zero_fraction", "eq-zero-fraction")
    if not finish(s, top, (nonzero,), x, ctx, solve=solve_statement(solve)):
        return None
    return s.derivation()


def _product(s: Steps, side: Mul, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """``A_1 A_2 \\cdots = 0`` becomes ``A_1 = 0`` or …, where every factor is
    defined."""
    factors = [f for f in side.factors if not f.free_of(x)]
    if len(factors) < 2 or len(factors) != len(side.factors):
        return None
    conditions = domain_conditions(side, x)
    if conditions is None:
        return None
    items = Or(tuple(Eq(f, Int(0)) for f in factors))
    if conditions:
        condition = conditions[0] if len(conditions) == 1 else And(conditions)
        s.go(
            under(conditions, s.current),
            "eq.state_domain",
            "eq-state-domain-factors",
            {"condition": condition},
        )
    s.go(under(conditions, items), "eq.zero_product", "eq-zero-product")
    if not finish(s, items, conditions, x, ctx, solve=solve_statement(solve)):
        return None
    return s.derivation()


__all__ = ["solve_factored"]
