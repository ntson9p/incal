r"""Exponential and logarithmic inequalities (docs/06 §4), as in
``2^{x} > 8``, ``(1/2)^{x - 1} \le 4``, ``e^{x} < 5``, ``\ln x \ge 1``
or ``\log_{2}(x - 1) < 3``.

A power ``a^t`` and a logarithm ``\log_a t`` (``a > 0``, ``a ≠ 1``) are
increasing for ``a > 1`` and decreasing for ``0 < a < 1``, so they can be
taken off both sides, turning the inequality around for a decreasing one:

1. two powers of one base, or two logarithms of one base: compare the
   exponents, or the arguments (``ineq.exp``, ``ineq.log``); a logarithm
   is defined for positive numbers only, so the smaller argument stays
   above 0;
2. otherwise isolate the power or the logarithm (``ineq.isolate``,
   ``ineq.divide``) and take it off against the number ``c`` left:

   * ``a^u kind c``: a power is always positive, so for ``c \le 0`` the
     inequality holds for every ``x`` (``>``, ``\ge``) or for none
     (``<``, ``\le``); otherwise ``u kind \log_a c``, a rational number
     when ``c`` is a power of ``a``;
   * ``\log_a u kind c``: ``u kind a^c``, with ``0 < u`` kept when ``u``
     is below ``a^c`` (above it ``u`` is positive anyway);

3. solve what is left by the other methods.

``≠`` is left to the other methods. Each step is checked by the monotone
function certificate (:mod:`incal.verify.monotone`).
"""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Param
from incal.ir.build import E, num
from incal.ir.nodes import EMPTY_SET, REALS, And, Expr, Ge, Gt, In, Int, Le, Lt, Ne, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.equation.common import Steps, is_polynomial
from incal.solvers.equation.exponential import exponent_of
from incal.solvers.equation.logarithmic import power_value
from incal.solvers.inequality.common import (
    TURNED,
    Relation,
    Solver,
    is_inequality,
    isolate,
    then_solve,
)
from incal.verify.relations import (
    any_logarithm,
    any_power,
    exponential_parts,
    log_of,
    logarithm_parts,
)

Parts = Callable[[Expr], tuple[Expr, Expr] | None]


def solve_exponential(goal: Expr, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for ``a^u kind c`` or ``a^u kind a^w``, or ``None``."""
    if not is_inequality(goal) or isinstance(goal, Ne):
        return None
    assert isinstance(goal, (Lt, Le, Gt, Ge))
    s = Steps(goal)
    two = _two(goal, x, _power)
    if two is not None:
        base, u, w = two
        kind = _through(type(goal), base)
        key = "ineq-exp-compare" + ("" if kind is type(goal) else "-decreasing")
        s.go(kind(u, w), "ineq.exp", key, {"base": base})
        return then_solve(s, x, ctx, solve)
    found = isolate(s, goal, x, lambda e: exponential_parts(e, x) is not None, "power")
    if found is None or poly.degree(found[1]) > 0:
        return None
    t, b, kind = found
    parts = exponential_parts(t, x)
    assert parts is not None
    base, u = parts
    c = b[0] if b else Fraction(0)
    params: dict[str, Param] = {"base": base, "power": t, "c": num(c), "x": x}
    if c <= 0:
        if kind in (Lt, Le):
            s.go(In(x, EMPTY_SET), "ineq.exp", "ineq-exp-never", params)
            return s.derivation()
        if not is_polynomial(u, x):  # true where u is defined, which is not read here
            return None
        s.go(In(x, REALS), "ineq.exp", "ineq-exp-always", params)
        return s.derivation()
    turned = _through(kind, base)
    suffix = "" if turned is kind else "-decreasing"
    k = exponent_of(base, c)
    if k is not None:
        params["k"], params["written"] = num(k), Pow(base, num(k))
        s.go(turned(u, num(k)), "ineq.exp", "ineq-exp-power" + suffix, params)
    else:
        log = log_of(base, num(c))
        params["log"] = log
        s.go(turned(u, log), "ineq.exp", "ineq-exp-log" + suffix, params)
    return then_solve(s, x, ctx, solve)


def solve_logarithmic(goal: Expr, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for ``\\log_a u kind c`` or ``\\log_a u kind \\log_a w``, or
    ``None``."""
    if not is_inequality(goal) or isinstance(goal, Ne):
        return None
    assert isinstance(goal, (Lt, Le, Gt, Ge))
    s = Steps(goal)
    two = _two(goal, x, any_logarithm)
    if two is not None:
        base, u, w = two
        kind = _through(type(goal), base)
        key = "ineq-log-compare" + ("" if kind is type(goal) else "-decreasing")
        if kind in (Lt, Le):  # 0 < u < w
            new: Expr = And((Lt(Int(0), u), kind(u, w)))
            smaller = u
        else:  # u > w > 0
            new, smaller = And((kind(u, w), Gt(w, Int(0)))), w
        s.go(new, "ineq.log", key, {"base": base, "smaller": smaller})
        return then_solve(s, x, ctx, solve)
    found = isolate(s, goal, x, lambda e: logarithm_parts(e, x) is not None, "log")
    if found is None or poly.degree(found[1]) > 0:
        return None
    t, b, kind = found
    parts = logarithm_parts(t, x)
    assert parts is not None
    base, u = parts
    c = b[0] if b else Fraction(0)
    value = power_value(base, c)
    turned = _through(kind, base)
    params: dict[str, Param] = {"base": base, "log": t, "c": num(c), "value": value, "u": u}
    if turned in (Lt, Le):  # u below a^c is not positive by itself
        new, key = And((Lt(Int(0), u), turned(u, value))), "ineq-log-below"
    else:
        new, key = turned(u, value), "ineq-log-above"
    s.go(new, "ineq.log", key + ("" if turned is kind else "-decreasing"), params)
    return then_solve(s, x, ctx, solve)


# -- reading the sides -----------------------------------------------------------------------
def _power(e: Expr) -> tuple[Expr, Expr] | None:
    """``(a, u)`` for ``a^u`` or ``\\exp u`` (a usable base), and ``(e, 1)``
    for ``e`` itself."""
    if e == E:
        return E, Int(1)
    return any_power(e)


def _two(goal: Relation, x: Sym, parts: Parts) -> tuple[Expr, Expr, Expr] | None:
    """``(a, u, w)`` when both sides are read by ``parts`` with one base and
    ``x`` is in at least one of them."""
    left, right = parts(goal.lhs), parts(goal.rhs)
    if left is None or right is None or goal.free_of(x):
        return None
    if not _same_base(left[0], right[0]):
        return None
    return left[0], left[1], right[1]


def _same_base(a: Expr, b: Expr) -> bool:
    if a == b:
        return True
    qa, qb = rational_value(a), rational_value(b)
    return qa is not None and qa == qb


def _through(kind: type[Relation], base: Expr) -> type[Relation]:
    """The relation after taking off a power or a logarithm of this base:
    the same for an increasing one (``a > 1``), turned around for a
    decreasing one."""
    if base == E:
        return kind
    q = rational_value(base)
    assert q is not None
    return kind if q > 1 else TURNED[kind]
