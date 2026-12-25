r"""Checking steps on statements: same real solutions (ADR-0017 §3).

A statement is an equation or a condition (``=``, ``≠``, ``<``, ``≤``, ``>``,
``≥``), membership (``x \in S``), or ``and``/``or`` of statements. Its
**solutions** are the real values of the unknown ``x`` where it holds; an
equation or condition holds only where both of its sides are defined.

Random points cannot show that two equations have the same solutions (a
random point solves neither), so a step is checked by a **certificate**:
an identity or a finite computation that implies it. :func:`same_solutions`
tries them in turn; it does not know which rule made the step.

* **Same domain, scaled.** The two equations are defined at the same ``x``
  (their *domain*: denominators nonzero, radicands of even roots at least
  0, arguments of logarithms positive, and the conditions stated next to
  them), and ``lhs − rhs`` after is ``c·M·(lhs − rhs)`` before, ``c`` a
  nonzero constant and ``M`` 1 or a product of denominators (nonzero on
  that domain). This covers moving terms, multiplying out, dividing by a
  number and clearing denominators. The identity is checked like any
  other (exact rational points, then 50 digits).
* **Polynomials, Sturm.** Equations ``P = 0`` with rational polynomials
  ``P`` (read by interpolation, :mod:`.polynomial`) have the same real
  solutions when ``P_1``, ``P_2`` and their GCD have as many distinct real
  roots each (Sturm's theorem, exact). An ``or`` of such equations is the
  product of the polynomials. This also proves a wrong step wrong.
* **Roots.** ``P = 0`` becomes ``x = a_1 or … or x = a_k``: every ``a_i`` is
  real and a root, they are distinct, and Sturm counts ``k`` real roots.
  ``k = 0`` (``x \in \varnothing``) is "no real root".
* **Zero product.** ``A_1 A_2 \cdots = 0`` becomes ``A_1 = 0 or A_2 = 0 or …``
  with each ``A_i`` defined where the product is.
* **Zero fraction.** ``\\frac{N}{D} = 0`` becomes ``N = 0 and D ≠ 0``;
  ``u^q = 0`` becomes ``u = 0`` for a rational ``q > 0``.
* **Members of a family.** In a bounded interval, ``x \\ne a + bk`` becomes
  ``x \\ne m_1, …``, the members inside (:func:`incal.verify.chart.members_check`).
* **Every real number.** ``lhs − rhs ≡ 0`` on a domain that is all of ℝ.
* **Times a polynomial.** As "scaled", with ``M`` a polynomial (rational
  coefficients, found by interpolation) whose real zeros the domain
  excludes (Sturm): clearing a least common denominator.
* **Raised to a power.** ``\sqrt[n]{A} = B`` becomes an equation
  ``c·(A − B^n) = 0``: for odd ``n`` alone (an odd root takes each real
  value once), for even ``n`` with the condition ``B ≥ 0`` stated (or ``B``
  a number at least 0; a negative number gives no solution);
  ``\sqrt[n]{A} = \sqrt[n]{C}`` becomes ``c·(A − C) = 0``, for even ``n``
  with ``A ≥ 0`` or ``C ≥ 0`` stated. ``A`` and ``B`` are defined on the
  same set as the new equation.
* **Absolute value split.** ``|u| = B`` becomes ``u = B or u = −B`` (each
  equation up to a nonzero factor) with ``B ≥ 0`` stated, or ``B`` a
  positive number; ``|u| = 0`` becomes ``u = 0``, ``|u| = `` a negative
  number has no solution; ``|u| = |w|`` becomes ``u = w or u = −w``.
* **Exponentials.** ``a^u = a^v`` becomes ``c·(u − v) = 0`` and
  ``a^u = k`` becomes ``c·(u − \\log_a k) = 0`` for a number ``k > 0``
  (``a > 0``, ``a ≠ 1``: ``a^t`` takes each positive value once); for
  ``k ≤ 0`` there is no solution.
* **Logarithms.** ``\\log_a u = k`` becomes ``c·(u − a^k) = 0``;
  ``\\log_a u = \\log_a w`` becomes ``c·(u − w) = 0`` with ``u > 0`` (or
  ``w > 0``) stated, implied by the context, or a positive number.
* **Both defined where stated.** Two equations whose domains differ
  (``2\\ln x`` and ``\\ln x^2``) but are both defined wherever the
  conditions in the context hold (``x > 0``): scaled, as above, on that set.
* **In terms of one expression.** Both statements depend on ``x`` only
  through one expression ``t(x)`` (a function value or a power with ``x``
  in the exponent) that both contain: with a new unknown for ``t(x)``,
  statements with the same real solutions say the same at every ``x``
  (``(\\ln x)^2 = 4`` and ``\\ln x = 2 or \\ln x = -2``).
* **General solution.** ``f(u) = c`` (``f`` trigonometric, ``c`` a
  number) becomes ``u = a_1 + p_1 k or …`` (``k`` any integer): in a
  common period of ``f`` and the ``p_i`` the angles ``a_i + j p_i`` are
  distinct, each solves ``f(u) = c``, and there are as many as ``f`` takes
  that value there (``\\sin`` takes a value in ``(−1, 1)`` twice in each
  ``2π``, ``±1`` once, others never; ``\\tan`` each value once in each
  ``π``). Then no solution is missing.
* **Divided by a power of the cosine.** ``a``, a polynomial in ``\\sin u``
  and ``\\cos u``, becomes ``b``, a polynomial of degree ``n`` in
  ``\\tan u``, when ``lhs − rhs`` of ``a`` is a number times ``\\cos^n u``
  times that of ``b`` and is not 0 where ``\\cos u = 0``.
* **Families.** ``x = a + p k or …`` for an integer ``k`` and periods
  ``p`` that are rational multiples of π: two such statements (with
  numbers too) are compared through their residues in a common period,
  each pair of residues shown congruent by an identity. Statements with
  an integer parameter are solved by ``x`` when they hold for some ``k``;
  a step that is the same for each ``k`` (moving terms, dividing by a
  number) keeps the solutions, and is checked as above with ``k`` a
  symbol: the constant factor is found at ``k = 1`` and the identity is
  checked at several integers ``k``.
* **Candidates checked.** ``(x = a_1 or …) and C`` becomes the ``a_i`` that
  satisfy ``C``, each found by evaluating ``C`` at that number.
* **No solution in a part.** ``A and C`` becomes ``x \in \varnothing``
  when ``A`` has no solution where ``C`` holds.
* **Domain stated.** ``E`` becomes ``E and C`` (or back), each condition
  of ``C`` true wherever ``E`` is defined.
* **Structure.** Repeated, nested and empty items do not count; items
  that are the same on both sides are kept, and the others are compared
  (inside ``and``, under the conditions of the kept items).
* **Set form.** ``x = a or x = b`` and ``x \in \{a, b\}`` are the same.
* **Signs** (inequalities, P4.6). Statements on the signs of rational
  functions are decided exactly cell by cell (:mod:`.signs`).
* **Without a monotone function.** An inequality whose side has a power,
  a logarithm, a root or an absolute value outside is rewritten without
  it (:mod:`.monotone`) and compared again.
* **Inequalities scaled.** ``f kind 0`` becomes ``g kind' 0`` with ``g =
  c·f`` for a number ``c ≠ 0`` (an identity, as in "scaled") on the same
  domain: ``kind' = kind`` for ``c > 0`` and turned around for ``c < 0``
  (``≠`` either way). This covers moving terms and dividing by a number
  when the sides are not rational functions (``\sqrt{x} + 1 > 3``).

A step with no certificate is ``unknown``. Where a certificate's
computation shows the statements differ (a listed number that is not a
root, a count that does not match), the step ``failed``.
"""

from __future__ import annotations

import random
from collections.abc import Callable
from fractions import Fraction
from math import lcm
from typing import Any, Literal

import mpmath

from incal.algebra import poly
from incal.core.steps import Verification, VStatus
from incal.ir.build import mul, num, sub
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Dec,
    Domain,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Interval,
    Le,
    Lt,
    Mul,
    NamedSet,
    Ne,
    Neg,
    Or,
    Pow,
    Rat,
    Root,
    SetKind,
    Sym,
    Union,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import substitute
from incal.verify.evaluate import exact_value, mp_value
from incal.verify.monotone import reduce_statement
from incal.verify.numeric import has_approx, numeric_certificate, numeric_shape
from incal.verify.parametric import parametric_certificate
from incal.verify.polynomial import degree_bound, interpolate, read_polynomial
from incal.verify.signs import FLIPPED, decide, number_sign
from incal.verify.signs import RELATIONS as SIGN_RELATIONS

SymbolicCheck = Callable[[Expr, Expr], bool | None]
Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]
"""``compare(a, b, conditions)``: are the expressions ``a`` and ``b`` equal
where the ``conditions`` hold (:func:`incal.verify.check.equivalent`)?"""

CONDITIONS = (Ne, Lt, Le, Gt, Ge)
STATEMENTS = (Eq, *CONDITIONS, And, Or, In)

DPS = 50
ZERO_TOL = mpmath.mpf(10) ** -30
"""A difference smaller than this at 50 digits is taken as zero only when
an exact or symbolic check confirms it."""

_ORDER = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)

PARAMETER_VALUE = 1
"""The integer an integer parameter is fixed at to find a constant factor."""

MAX_RESIDUES = 48
"""Families are compared through at most this many residues each."""

TRIG_PERIODS = {"sin": 2, "cos": 2, "sec": 2, "csc": 2, "tan": 1, "cot": 1}
"""The period of each trigonometric function, as a multiple of π."""


def has_inequality(s: Expr) -> bool:
    """``s`` is a statement of P4.6, checked also by the sign and
    monotone-function certificates: it has an order relation (``<``, ``≤``,
    ``>``, ``≥``) or an interval, or it has ``≠`` and no equation.
    Equations, with or without conditions such as ``x ≠ 1``, keep the
    certificates of P4.1 to P4.5."""
    nodes = [n for _, n in s.walk()]
    if any(
        isinstance(n, (Lt, Le, Gt, Ge))
        or (isinstance(n, In) and isinstance(n.set, (Interval, Union)))
        for n in nodes
    ):
        return True
    return any(isinstance(n, Ne) for n in nodes) and not any(isinstance(n, Eq) for n in nodes)


def is_statement(e: Expr) -> bool:
    """True for equations, conditions, membership and ``and``/``or``."""
    return isinstance(e, STATEMENTS)


def same_solutions(
    a: Expr,
    b: Expr,
    x: Sym,
    compare: Compare,
    conditions: tuple[Expr, ...] = (),
) -> Verification:
    """Do the statements ``a`` and ``b`` have the same real solutions in
    ``x``, where the ``conditions`` on other symbols hold? Last, when no
    exact certificate decides, interval arithmetic (ADR-0017 §7) for an
    equation said to have no solution (``e^x = x`` and ``x \\in
    \\varnothing``) or bracketed in intervals. Before that, for statements
    with parameters, the certificates of :mod:`incal.verify.parametric`
    (ADR-0017 §8)."""
    found = _Checker(x, compare, conditions).same(a, b, ())
    if found.status is not VStatus.UNKNOWN:
        return found
    na, nb = normal(a, x), normal(b, x)
    with_parameters = parametric_certificate(na, nb, x, compare, conditions)
    if with_parameters is not None:
        return with_parameters
    if not (numeric_shape(na, x) or numeric_shape(nb, x)):
        return found
    last = numeric_certificate(na, nb, x, compare, conditions)
    return last if last is not None and last.status is not VStatus.UNKNOWN else found


def _weakest(*statuses: VStatus) -> VStatus:
    return min(statuses, key=_ORDER.index)


# -- shapes ------------------------------------------------------------------------------
def normal(s: Expr, x: Sym) -> Expr:
    """``s`` without nesting, repeats or empty cases: ``or`` inside ``or``
    is flattened (also ``and`` inside ``and``), repeated items are kept
    once, ``x \\in \\varnothing`` is dropped from an ``or``; an ``or`` with
    one item left is that item, and with none ``x \\in \\varnothing``."""
    if not isinstance(s, (And, Or)):
        return s
    items: dict[Expr, None] = {}
    for item in s.items:
        n = normal(item, x)
        parts = n.items if isinstance(n, (And, Or)) and type(n) is type(s) else (n,)
        for part in parts:
            if isinstance(s, Or) and _is_empty(part, x):
                continue
            items[part] = None
    found = tuple(items)
    if not found:
        return In(x, EMPTY_SET)
    if len(found) == 1:
        return found[0]
    return type(s)(found)


def _is_empty(s: Expr, x: Sym) -> bool:
    return isinstance(s, In) and s.element == x and s.set == EMPTY_SET


def _zero_fraction(a: Expr, b: Expr) -> Verification | None:
    """``\\frac{N}{D} = 0`` and ``N = 0 \\text{ and } D \\neq 0`` (either way
    round): the fraction is defined and 0 exactly where ``N`` and ``D`` are
    defined, ``D`` is not 0 and ``N`` is 0, which is where both conditions
    on the right hold. With a number other than 0 on top, the fraction is
    never 0."""
    for p, q in ((a, b), (b, a)):
        if not isinstance(p, Eq):
            continue
        frac = p.lhs if p.rhs == Int(0) else p.rhs if p.lhs == Int(0) else None
        if not isinstance(frac, Frac):
            continue
        top = rational_value(frac.num)
        if isinstance(q, In) and q.set == EMPTY_SET and top is not None and top != 0:
            return Verification(VStatus.PASSED, "a fraction with a nonzero number on top")
        if not isinstance(q, And) or len(q.items) != 2:
            continue
        if set(q.items) == {Eq(frac.num, Int(0)), Ne(frac.den, Int(0))}:
            return Verification(
                VStatus.PASSED,
                "a fraction is 0 exactly when its numerator is 0 and its denominator is not",
            )
    return None


def _zero_power(a: Expr, b: Expr) -> Verification | None:
    """``u^q = 0`` and ``u = 0`` for a rational ``q > 0`` (either way round), also
    ``\\sqrt[n]{u} = 0``: the power is defined and 0 exactly where ``u = 0`` (``0^q = 0``;
    a principal power is defined at 0)."""
    for p, q in ((a, b), (b, a)):
        if not (isinstance(p, Eq) and isinstance(q, Eq) and Int(0) in (p.lhs, p.rhs)):
            continue
        power = p.lhs if p.rhs == Int(0) else p.rhs
        if not isinstance(power, (Pow, Root)):
            continue
        is_power = isinstance(power, Pow)
        exponent = rational_value(power.exp if isinstance(power, Pow) else power.index)
        if exponent is None or exponent <= 0 or (exponent.denominator > 1 and not is_power):
            continue
        base = power.base if isinstance(power, Pow) else power.radicand
        if {q.lhs, q.rhs} == {base, Int(0)}:
            return Verification(VStatus.PASSED, "a positive power is 0 exactly when its base is")
    return None


def finite_values(s: Expr, x: Sym) -> tuple[Expr, ...] | None:
    """The numbers ``a_i`` of ``x = a_1 or … or x = a_k`` (also
    ``x \\in \\{a_1, …\\}``; none for ``x \\in \\varnothing``), or ``None``
    for any other statement."""
    if isinstance(s, Eq) and s.lhs == x and s.rhs.free_of(x):
        return None if integer_parameters(s.rhs) else (s.rhs,)
    if isinstance(s, In) and s.element == x and isinstance(s.set, FiniteSet):
        items = s.set.items
        if any(not v.free_of(x) or integer_parameters(v) for v in items):
            return None
        return items
    if isinstance(s, Or):
        out: list[Expr] = []
        for item in s.items:
            values = finite_values(item, x)
            if values is None:
                return None
            out.extend(values)
        return tuple(out)
    return None


def integer_parameters(e: Expr) -> tuple[Sym, ...]:
    """The symbols of ``e`` that stand for any integer (``k``), sorted."""
    return tuple(s for s in e.free_symbols() if s.domain is Domain.INTEGER)


Family = tuple[Expr, Expr]
"""``(a, p)`` for the solutions ``x = a + p k``, ``k`` any integer."""


def solution_families(s: Expr, x: Sym) -> tuple[tuple[Expr, ...], tuple[Family, ...]] | None:
    """The numbers and the families of ``x = a_1 or … or x = b + p k or …``
    (``k`` an integer parameter, written so that ``x`` is linear in it);
    ``None`` for any other statement. A statement with a family is solved
    by ``x`` when one of its items holds for some integer ``k``."""
    if _is_empty(s, x):
        return (), ()
    values = finite_values(s, x)
    if values is not None:
        return values, ()
    found_values: list[Expr] = []
    families: list[Family] = []
    for item in s.items if isinstance(s, Or) else (s,):
        if not (isinstance(item, Eq) and item.lhs == x and item.rhs.free_of(x)):
            return None
        params = integer_parameters(item.rhs)
        if not params:
            found_values.append(item.rhs)
            continue
        if len(params) != 1 or not linear_in(item.rhs, params[0]):
            return None
        k = params[0]
        families.append((_constant_part(item.rhs, k), _coefficient_of(item.rhs, k)))
    return tuple(found_values), tuple(families)


def _constant_part(e: Expr, k: Sym) -> Expr:
    """``e`` at ``k = 0`` (linear in ``k``, as written), read structurally:
    the terms with ``k`` are left out rather than multiplied by 0."""
    if e.free_of(k):
        return e
    if e == k:
        return Int(0)
    if isinstance(e, Add):
        parts = [p for p in (_constant_part(t, k) for t in e.terms) if p != Int(0)]
        return Int(0) if not parts else parts[0] if len(parts) == 1 else Add(tuple(parts))
    if isinstance(e, Neg):
        inner = _constant_part(e.arg, k)
        return Int(0) if inner == Int(0) else Neg(inner)
    if isinstance(e, Mul):
        others = [f for f in e.factors if f.free_of(k)]
        inner = _constant_part(next(f for f in e.factors if not f.free_of(k)), k)
        return Int(0) if inner == Int(0) else mul(*others, inner)
    assert isinstance(e, Frac)
    inner = _constant_part(e.num, k)
    return Int(0) if inner == Int(0) else Frac(inner, e.den)


def _coefficient_of(e: Expr, k: Sym) -> Expr:
    """The coefficient of ``k`` in ``e`` (linear in ``k``, as written)."""
    if e == k:
        return Int(1)
    if e.free_of(k):
        return Int(0)
    if isinstance(e, Add):
        parts = [_coefficient_of(t, k) for t in e.terms if not t.free_of(k)]
        return parts[0] if len(parts) == 1 else Add(tuple(parts))
    if isinstance(e, Neg):
        return Neg(_coefficient_of(e.arg, k))
    if isinstance(e, Mul):
        others = [f for f in e.factors if f.free_of(k)]
        inner = _coefficient_of(next(f for f in e.factors if not f.free_of(k)), k)
        if inner == Int(1):
            return mul(*others) if others else Int(1)
        return mul(*others, inner)
    assert isinstance(e, Frac)
    return Frac(_coefficient_of(e.num, k), e.den)


def exact_square(e: Expr) -> Fraction | None:
    """``e^2`` when it is rational and ``e`` is a product or quotient of
    rationals and square roots of rationals (``\\frac{\\sqrt{3}}{2}``)."""
    q = rational_value(e)
    if q is not None:
        return q * q
    if isinstance(e, Neg):
        return exact_square(e.arg)
    if isinstance(e, Mul):
        out = Fraction(1)
        for f in e.factors:
            v = exact_square(f)
            if v is None:
                return None
            out *= v
        return out
    if isinstance(e, Frac):
        a, b = exact_square(e.num), exact_square(e.den)
        return None if a is None or not b else a / b
    if isinstance(e, Root) and rational_value(e.index) == 2:
        r = rational_value(e.radicand)
        return r if r is not None and r >= 0 else None
    if isinstance(e, Pow) and rational_value(e.exp) == Fraction(1, 2):
        r = rational_value(e.base)
        return r if r is not None and r >= 0 else None
    return None


def linear_in(e: Expr, k: Sym) -> bool:
    """``e`` is written as a polynomial of degree at most 1 in ``k``."""
    if e.free_of(k) or e == k:
        return True
    if isinstance(e, Add):
        return all(linear_in(t, k) for t in e.terms)
    if isinstance(e, Neg):
        return linear_in(e.arg, k)
    if isinstance(e, Mul):
        with_k = [f for f in e.factors if not f.free_of(k)]
        return len(with_k) == 1 and linear_in(with_k[0], k)
    if isinstance(e, Frac):
        return e.den.free_of(k) and linear_in(e.num, k)
    return False


PI = Const(ConstKind.PI)
_PI_SYMBOL = Sym("π")


def pi_multiple(e: Expr) -> Fraction | None:
    """``q`` when the number ``e`` is exactly ``q π`` for a rational ``q``
    (read as a polynomial in π, exactly), else ``None``."""
    if e.free_symbols():
        return None
    p = read_polynomial(substitute(e, {PI: _PI_SYMBOL}), _PI_SYMBOL)
    if p is None or len(p) > 2 or (p and p[0] != 0):
        return None
    return p[1] if len(p) == 2 else Fraction(0)


def _is_everything(s: Expr, x: Sym) -> bool:
    return (
        isinstance(s, In)
        and s.element == x
        and isinstance(s.set, NamedSet)
        and s.set.kind is SetKind.REALS
    )


def difference(s: Eq) -> Expr:
    """``lhs − rhs``."""
    return s.lhs if s.rhs == Int(0) else sub(s.lhs, s.rhs)


# -- domains -----------------------------------------------------------------------------
_ENTIRE = frozenset(
    {
        "sin",
        "cos",
        "exp",
        "sinh",
        "cosh",
        "tanh",
        "arctan",
        "arccot",
        "arsinh",
        "abs",
        "erf",
        "erfc",
        "erfi",
        "Si",
        "Shi",
    }
)
"""Functions defined for every real argument."""


def domain_conditions(e: Expr, x: Sym) -> tuple[Expr, ...] | None:
    """Conditions on ``x`` that say where ``e`` is defined (``d ≠ 0`` for a
    denominator ``d``, ``r ≥ 0`` for the radicand of an even root, ``u > 0``
    for a logarithm), each once; ``None`` when ``e`` uses something whose
    domain is not modelled here (``\\tan``, ``x^x``, …)."""
    found: dict[Expr, None] = {}
    for _, n in e.walk():
        if n.free_of(x):
            continue
        cond = _condition_of(n, x)
        if cond is None:
            return None
        for c in cond:
            found[c] = None
    return tuple(found)


def _condition_of(n: Expr, x: Sym) -> tuple[Expr, ...] | None:
    if isinstance(n, (Sym, Int, Rat, Dec, Const, Add, Mul, Neg, Eq, *CONDITIONS, And, Or)):
        return ()
    if isinstance(n, In):
        return () if isinstance(n.set, (FiniteSet, NamedSet)) else None
    if isinstance(n, Frac):
        return () if n.den.free_of(x) else (Ne(n.den, Int(0)),)
    if isinstance(n, Pow):
        if not n.exp.free_of(x):
            base = rational_value(n.base)
            constant = n.base.free_of(x) and (
                (base is not None and base > 0) or isinstance(n.base, Const)
            )
            return () if constant else None
        q = rational_value(n.exp)
        if q is None:
            return (Ge(n.base, Int(0)),)
        if q.denominator == 1:
            return (Ne(n.base, Int(0)),) if q < 0 else ()
        # a fractional power is the principal value: real for a base ≥ 0
        return (Gt(n.base, Int(0)),) if q < 0 else (Ge(n.base, Int(0)),)
    if isinstance(n, Root):
        index = rational_value(n.index)
        if index is None or index.denominator != 1 or index < 2:
            return None
        return (Ge(n.radicand, Int(0)),) if index % 2 == 0 else ()
    if isinstance(n, Apply):
        if n.fn in _ENTIRE and len(n.args) == 1:
            return ()
        if n.fn in ("tan", "sec") and len(n.args) == 1:
            return (Ne(Apply("cos", n.args), Int(0)),)
        if n.fn in ("cot", "csc") and len(n.args) == 1:
            return (Ne(Apply("sin", n.args), Int(0)),)
        if n.fn == "ln" and len(n.args) == 1:
            return (Gt(n.args[0], Int(0)),)
        if n.fn == "log" and len(n.args) == 2 and n.args[0].free_of(x):
            return (Gt(n.args[1], Int(0)),)
    return None


def _as_condition(s: Expr, x: Sym) -> tuple[str, Expr] | None:
    """``(kind, d)`` for a condition ``d ≠ 0``, ``d ≥ 0`` or ``d > 0`` on
    ``x`` with ``d`` free of other unknowns, or ``None``."""
    if isinstance(s, Ne):
        return "ne", _minus(s.lhs, s.rhs)
    if isinstance(s, (Ge, Gt)):
        return ("ge" if isinstance(s, Ge) else "gt"), _minus(s.lhs, s.rhs)
    if isinstance(s, (Le, Lt)):
        return ("ge" if isinstance(s, Le) else "gt"), _minus(s.rhs, s.lhs)
    return None


def _minus(a: Expr, b: Expr) -> Expr:
    """``a − b``, or ``a`` itself when ``b`` is 0."""
    return a if rational_value(b) == 0 else sub(a, b)


class _Domain:
    """A set of conditions on ``x``, compared exactly where they are
    polynomial (``x ≠ 1`` and ``x - 1 ≠ 0`` are one condition)."""

    def __init__(self, conditions: tuple[Expr, ...], x: Sym) -> None:
        self.excluded: poly.Poly = (Fraction(1),)  # its real roots are excluded
        self.others: set[str] = set()
        for c in conditions:
            found = _as_condition(c, x)
            if found is None:
                self.others.add(canonical_key(c))
                continue
            kind, d = found
            p = read_polynomial(d, x)
            if kind == "ne" and p is not None:
                if p:
                    self.excluded = poly.squarefree(poly.mul(self.excluded, p))
                else:
                    self.others.add("never")  # 0 ≠ 0: nowhere
            elif p is not None:
                lead = abs(p[-1]) if p else Fraction(1)
                coefficients = ",".join(str(v / lead) for v in p)
                self.others.add(f"{kind}:{coefficients}")
            else:
                self.others.add(f"{kind}:{canonical_key(d)}")

    def same_as(self, other: _Domain) -> bool:
        if self.others != other.others:
            return False
        return _same_real_roots(self.excluded, other.excluded)

    def excludes_roots_of(self, p: poly.Poly) -> bool:
        """Every real root of ``p`` is excluded."""
        if not p:
            return False
        roots = poly.count_real_roots(p)
        return roots == 0 or poly.count_real_roots(poly.gcd(p, self.excluded)) == roots


def _same_real_roots(p: poly.Poly, q: poly.Poly) -> bool:
    """``p`` and ``q`` (nonzero) have the same real roots."""
    n = poly.count_real_roots(p)
    return n == poly.count_real_roots(q) and poly.count_real_roots(poly.gcd(p, q)) == n


# -- the checker ---------------------------------------------------------------------------
class _Checker:
    def __init__(self, x: Sym, compare: Compare, conditions: tuple[Expr, ...]) -> None:
        self.x = x
        self.compare = compare
        self.conditions = conditions

    def same(self, a: Expr, b: Expr, context: tuple[Expr, ...]) -> Verification:
        found = self._same(a, b, context)
        if found.status is VStatus.UNKNOWN:
            through = self._in_terms_of(normal(a, self.x), normal(b, self.x))
            if through is not None:
                return through
        return found

    def _same(self, a: Expr, b: Expr, context: tuple[Expr, ...]) -> Verification:
        x = self.x
        if a == b:
            return Verification(VStatus.PASSED, "identical")
        na, nb = normal(a, x), normal(b, x)
        if na == nb:
            return Verification(VStatus.PASSED, "the same statement")
        where = (*self.conditions, *context)
        if has_approx(na) or has_approx(nb):
            numeric = numeric_certificate(na, nb, x, self.compare, where)
            return numeric or Verification(VStatus.UNKNOWN, "no certificate for these values")
        fa, fb = finite_values(na, x), finite_values(nb, x)
        if fa is not None and fb is not None:
            return self._same_numbers(fa, fb, context)
        sa, sb = solution_families(na, x), solution_families(nb, x)
        if sa is not None and sb is not None:
            return self._same_families(sa, sb)
        fraction = _zero_fraction(a, b) or _zero_power(a, b)
        if fraction is not None:
            return fraction
        from incal.verify.chart import members_check  # noqa: PLC0415 - imports this module

        listed = members_check(a, b, self.x, self.compare)
        if listed is not None and listed.status is not VStatus.UNKNOWN:
            return listed
        for found in (self._structure(na, nb, context), self._specific(na, nb, fb, context)):
            if found is not None:
                return found
        if fa is not None and fb is None:
            reverse = self._specific(nb, na, fa, context)
            if reverse is not None:
                return reverse
        cases = self._polynomials(_cases(na), _cases(nb))
        if cases is not None:
            return cases
        if has_inequality(na) or has_inequality(nb):
            for method in (self._signs, self._reduced, self._scaled_inequality):
                last = method(na, nb, context)
                if last is not None:
                    return last
        return Verification(VStatus.UNKNOWN, "no certificate for this step")

    # signs, monotone functions (P4.6) -------------------------------------------------
    def _signs(self, a: Expr, b: Expr, context: tuple[Expr, ...]) -> Verification | None:
        """Statements on signs of rational functions, decided exactly
        (:mod:`.signs`)."""

        def equal(p: Expr, q: Expr) -> VStatus:
            return self.compare(p, q, ()).status

        return decide(a, b, self.x, equal, (*self.conditions, *context))

    def _reduced(self, a: Expr, b: Expr, context: tuple[Expr, ...]) -> Verification | None:
        """One statement without an outer monotone function in its
        inequalities (:mod:`.monotone`), compared again."""
        for first in (True, False):
            found = reduce_statement(a if first else b, self.x)
            if found is None:
                continue
            new, numeric = found
            inner = self.same(new, b, context) if first else self.same(a, new, context)
            if inner.status in (VStatus.PASSED, VStatus.NUMERIC):
                status = VStatus.NUMERIC if numeric else inner.status
                return Verification(status, f"without a monotone function: {inner.method}")
            if inner.status is VStatus.FAILED and not numeric:
                return Verification(VStatus.FAILED, f"without a monotone function: {inner.method}")
        return None

    def _scaled_inequality(
        self, a: Expr, b: Expr, context: tuple[Expr, ...]
    ) -> Verification | None:
        """``f kind 0`` and ``g kind' 0`` with ``g = c·f`` for a number
        ``c ≠ 0`` (checked as an identity) on the same domain: the same
        relation for ``c > 0``, turned around for ``c < 0``."""
        ka, kb = SIGN_RELATIONS.get(type(a)), SIGN_RELATIONS.get(type(b))
        if ka is None or kb is None or "eq" in (ka, kb):
            return None
        assert isinstance(a, (Ne, Lt, Le, Gt, Ge)) and isinstance(b, (Ne, Lt, Le, Gt, Ge))
        da, db = self._domain(a, context), self._domain(b, context)
        if da is None or db is None or not da.same_as(db):
            return None
        f, g = _minus(a.lhs, a.rhs), _minus(b.lhs, b.rhs)
        point = self._point(f, g)
        if point is None:
            return None
        fp, gp = self._at(f, point), self._at(g, point)
        sf, sg = number_sign(fp), number_sign(gp)
        if sf is None or sg is None or 0 in (sf[0], sg[0]):
            return None
        expected = ka if sf[0] == sg[0] else FLIPPED[ka]
        if kb != expected:
            return None  # f > 0 and f ≥ 0 may still agree: other certificates
        check = self.compare(mul(g, fp), mul(f, gp), self._where(context))
        if check.status not in (VStatus.PASSED, VStatus.NUMERIC):
            return None
        numeric = VStatus.NUMERIC if sf[1] or sg[1] else VStatus.PASSED
        status = _weakest(check.status, numeric)
        return Verification(status, f"same domain; a nonzero multiple: {check.method}")

    # -- in terms of one expression ----------------------------------------------------
    def _in_terms_of(self, a: Expr, b: Expr) -> Verification | None:
        """Both statements depend on ``x`` only through one expression
        ``t(x)`` (a function value or a power with ``x`` in the exponent)
        that both contain, or one of them is ``x \\in \\varnothing``. Written
        with a new unknown ``T`` for ``t(x)``, they have the same real
        solutions; so at each ``x`` where ``t`` is defined they say the same
        about ``t(x)``, and neither is defined elsewhere. (The context only
        narrows the set compared, so it is not needed.)"""
        x = self.x
        used = {s.name for e in (a, b, *self.conditions) for s in e.free_symbols()}
        name = next((n for n in _FRESH if n not in used), None)
        if name is None:
            return None
        t_sym = Sym(name)
        seen: set[Expr] = set()
        for _, n in a.walk():
            if n in seen or n.free_of(x) or not _through(n, x):
                continue
            seen.add(n)
            mapping: dict[Expr, Expr] = {n: t_sym, In(x, EMPTY_SET): In(t_sym, EMPTY_SET)}
            sa, sb = substitute(a, mapping), substitute(b, mapping)
            if not (sa.free_of(x) and sb.free_of(x)):
                continue
            empty = In(t_sym, EMPTY_SET)
            if (sa == a or sb == b) and empty not in (sa, sb):
                continue  # t must occur in both (or one has no solution)
            inner = _Checker(t_sym, self.compare, self.conditions).same(sa, sb, ())
            if inner.status in (VStatus.PASSED, VStatus.NUMERIC):
                return Verification(inner.status, f"in terms of one expression: {inner.method}")
            return None
        return None

    # -- structure ---------------------------------------------------------------------
    def _structure(self, a: Expr, b: Expr, context: tuple[Expr, ...]) -> Verification | None:
        """``and``/``or`` on both sides with some items in common. One side
        may be a single item of the other, or the statement an empty
        ``or`` (``x \\in \\varnothing``) or ``and`` (``x \\in \\mathbb{R}``)
        stands for: items that are dropped must then have no solution
        (``or``) or hold for every number (``and``)."""
        kind: type[And] | type[Or]
        if isinstance(a, (And, Or)):
            kind = type(a)
        elif isinstance(b, (And, Or)):
            kind = type(b)
        else:
            return None
        items_a, wrapped_a = self._items(a, kind)
        items_b, wrapped_b = self._items(b, kind)
        common = [i for i in items_a if i in items_b]
        if (wrapped_a or wrapped_b) and not common and items_a and items_b:
            return None  # one statement against a list: other certificates
        ra = [i for i in items_a if i not in common]
        rb = [i for i in items_b if i not in common]
        if not ra and not rb:
            return Verification(VStatus.PASSED, "the same items")
        inner = context
        if kind is And:
            inner = (*context, *common)
        neutral = In(self.x, REALS) if kind is And else In(self.x, EMPTY_SET)
        results: list[Verification] | None
        if len(ra) == len(rb) and len(ra) > 0:
            results = self._matched(ra, rb, inner)
        elif len(ra) == 1 and rb:
            results = [self.same(ra[0], _join(kind, rb, self.x), inner)]
        elif len(rb) == 1 and ra:
            results = [self.same(_join(kind, ra, self.x), rb[0], inner)]
        elif not rb:
            results = [self._dropped(item, neutral, common, inner) for item in ra]
        elif not ra:
            results = [self._dropped(item, neutral, common, inner) for item in rb]
        else:
            return None
        if results is None:
            return None
        worst = _weakest(*(r.status for r in results))
        if worst in (VStatus.FAILED, VStatus.UNKNOWN):
            return None  # other certificates may still hold for the whole
        return Verification(worst, "item by item: " + "; ".join(r.method for r in results))

    def _dropped(
        self, item: Expr, neutral: Expr, kept: list[Expr], context: tuple[Expr, ...]
    ) -> Verification:
        """An item one side has and the other has not: it stands for
        nothing (no solution in an ``or``, every number in an ``and``), or
        has the same solutions as an item both sides keep (``p`` or ``q``
        is ``q`` when ``p`` and ``q`` have the same solutions; so is
        ``p`` and ``q``)."""
        found = self.same(item, neutral, context)
        if found.status in (VStatus.PASSED, VStatus.NUMERIC):
            return found
        for k in kept:
            same = self.same(item, k, context)
            if same.status in (VStatus.PASSED, VStatus.NUMERIC):
                return Verification(same.status, f"the same as an item kept: {same.method}")
        return found

    def _items(self, s: Expr, kind: type[And] | type[Or]) -> tuple[tuple[Expr, ...], bool]:
        """The items of ``s`` read as a ``kind`` statement, and whether it
        had to be wrapped: ``x \\in \\varnothing`` is an ``or`` of no
        items, ``x \\in \\mathbb{R}`` an ``and`` of none, any other
        statement a list of one."""
        if isinstance(s, kind):
            return s.items, False
        if s == In(self.x, REALS if kind is And else EMPTY_SET):
            return (), True
        return (s,), True

    def _matched(
        self, ra: list[Expr], rb: list[Expr], context: tuple[Expr, ...]
    ) -> list[Verification] | None:
        """Each item of ``ra`` paired with an item of ``rb`` that has the
        same solutions (in order first, then any free one)."""
        free = list(range(len(rb)))
        results: list[Verification] = []
        for i, item in enumerate(ra):
            order = [i, *(j for j in free if j != i)] if i in free else list(free)
            for j in order:
                check = self.same(item, rb[j], context)
                if check.status in (VStatus.PASSED, VStatus.NUMERIC):
                    results.append(check)
                    free.remove(j)
                    break
            else:
                return None
        return results

    # -- certificates for one statement ------------------------------------------------
    def _specific(
        self,
        a: Expr,
        b: Expr,
        fb: tuple[Expr, ...] | None,
        context: tuple[Expr, ...],
    ) -> Verification | None:
        x = self.x
        if isinstance(a, And) and fb is not None:
            checked = self._candidates(a, fb, context)
            if checked is not None or fb:
                return checked
            return self._empty_part(a, context)
        stated = self._domain_stated(a, b, context) or self._domain_stated(b, a, context)
        if stated is not None:
            return stated
        if isinstance(a, Eq):
            transformed = self._transformed(a, b, context)
            if transformed is not None:
                return transformed
            if isinstance(b, Eq):
                found = self._equations(a, b, context) or self._divided_by_cos(a, b)
                if found is not None:
                    return found
            if fb is not None:
                return self._roots(a, fb, context)
            if _is_everything(b, x):
                return self._everything(a, context)
            if isinstance(b, Or) and all(isinstance(i, Eq) for i in b.items):
                return self._zero_product(a, b, context)
        return None

    def _domain(self, s: Expr, context: tuple[Expr, ...]) -> _Domain | None:
        own = domain_conditions(s, self.x)
        if own is None:
            return None
        return _Domain((*own, *self._usable(context)), self.x)

    def _usable(self, context: tuple[Expr, ...]) -> tuple[Expr, ...]:
        """The context items that are conditions on ``x`` alone with sides
        defined everywhere: they restrict the set that is compared."""
        return tuple(
            c
            for c in context
            if isinstance(c, CONDITIONS)
            and set(c.free_symbols()) <= {self.x}
            and domain_conditions(c, self.x) == ()
        )

    def _where(self, context: tuple[Expr, ...]) -> tuple[Expr, ...]:
        return (*self.conditions, *self._usable(context))

    # same domain, scaled -------------------------------------------------------------
    def _equations(self, a: Eq, b: Eq, context: tuple[Expr, ...]) -> Verification | None:
        da, db = self._domain(a, context), self._domain(b, context)
        if da is not None and db is not None and da.same_as(db):
            scaled = self._scaled(a, b, context) or self._times_polynomial(a, b, context, da)
            if scaled is not None:
                return scaled
        usable = self._usable(context)
        if usable and self._defined_where(a, usable) and self._defined_where(b, usable):
            scaled = self._scaled(a, b, context)
            if scaled is not None:
                method = scaled.method.replace("same domain", "both defined where stated", 1)
                return Verification(scaled.status, method)
        return self._polynomials((a,), (b,))

    def _scaled(self, a: Eq, b: Eq, context: tuple[Expr, ...]) -> Verification | None:
        x = self.x
        ga, gb = difference(a), difference(b)
        where = self._where(context)
        tries: list[tuple[Expr, Expr, str]] = [(ga, gb, "")]
        ma, mb = _denominator_product(ga, x), _denominator_product(gb, x)
        if ma is not None:
            tries.append((mul(ma, ga), gb, " (times the denominators)"))
        if mb is not None:
            tries.append((ga, mul(mb, gb), " (times the denominators)"))
        for f, g, how in tries:
            point = self._point(f, g)
            if point is None:
                continue
            fp, gp = self._at(f, point), self._at(g, point)
            # g(x)·f(p) ≡ f(x)·g(p): g is a constant multiple of f
            check = self.compare(mul(g, fp), mul(f, gp), where)
            if check.status in (VStatus.PASSED, VStatus.NUMERIC):
                return Verification(
                    check.status, f"same domain; a nonzero multiple{how}: {check.method}"
                )
        za, zb = self.compare(ga, Int(0), where), self.compare(gb, Int(0), where)
        ok = (VStatus.PASSED, VStatus.NUMERIC)
        if za.status in ok and zb.status in ok:
            return Verification(
                _weakest(za.status, zb.status), "same domain; both hold wherever defined"
            )
        return None

    def _times_polynomial(
        self, a: Eq, b: Eq, context: tuple[Expr, ...], domain: _Domain
    ) -> Verification | None:
        """One side's ``lhs − rhs`` is ``M`` times the other's, ``M`` a
        polynomial whose real zeros ``domain`` excludes."""
        where = self._where(context)
        ga, gb = difference(a), difference(b)
        for f, g in ((ga, gb), (gb, ga)):
            m = self._multiplier(f, g)
            if m is None or not domain.excludes_roots_of(m):
                continue
            check = self.compare(g, mul(_poly_ir(m, self.x), f), where)
            if check.status in (VStatus.PASSED, VStatus.NUMERIC):
                return Verification(
                    check.status,
                    f"same domain; times a polynomial with no zero there: {check.method}",
                )
        return None

    def _multiplier(self, f: Expr, g: Expr) -> poly.Poly | None:
        """The polynomial ``M`` with ``g = M·f`` if ``g`` is a polynomial and
        ``f`` has denominators (interpolated from exact values; the caller
        checks the identity), else ``None``."""
        x = self.x
        gp = read_polynomial(g, x)
        denominators = _denominator_product(f, x)
        if not gp or denominators is None:
            return None
        bound = degree_bound(denominators, x)
        if bound is None:
            return None
        bound += len(gp) - 1
        xs: list[Fraction] = []
        ys: list[Fraction] = []
        candidates = (
            Fraction(k // 2 if k % 2 == 0 else -(k // 2) - 1) for k in range(4 * bound + 24)
        )
        for t in candidates:
            fv = exact_value(f, {x: t})
            if fv is None or fv == 0:
                continue
            xs.append(t)
            ys.append(poly.value(gp, t) / fv)
            if len(xs) == bound + 1:
                m = poly.trim(list(interpolate(xs, ys)))
                return m or None
        return None

    def _point(self, f: Expr, g: Expr) -> Fraction | None:
        """A rational point where ``f`` and ``g`` are defined, real and
        nonzero (so ``g = c·f`` has ``c ≠ 0``), with each integer parameter
        at :data:`PARAMETER_VALUE` (see :meth:`_at`)."""
        rng = random.Random(f"{canonical_key(f)}|{canonical_key(g)}")
        fixed = {
            k: mpmath.mpf(PARAMETER_VALUE) for k in (*integer_parameters(f), *integer_parameters(g))
        }
        with mpmath.workdps(DPS):
            # wider ranges only after 40 usual draws: a domain such as x > 20
            for scale in (1,) * 40 + (10, 100) * 20:
                p = Fraction(rng.randint(-40, 40) * scale, rng.randint(3, 17))
                env = {self.x: mpmath.mpf(p.numerator) / p.denominator, **fixed}
                vf, vg = mp_value(f, env), mp_value(g, env)
                if vf is None or vg is None or not (_real(vf) and _real(vg)):
                    continue
                if abs(vf) > ZERO_TOL and abs(vg) > ZERO_TOL:
                    return p
        return None

    def _at(self, e: Expr, point: Fraction) -> Expr:
        """``e`` at ``x = point`` and each integer parameter at
        :data:`PARAMETER_VALUE`: ``g(x, k)·f(p, 1) ≡ f(x, k)·g(p, 1)`` makes
        ``g`` a multiple of ``f`` by a number that does not depend on ``k``."""
        mapping: dict[Expr, Expr] = {self.x: num(point)}
        mapping.update({k: Int(PARAMETER_VALUE) for k in integer_parameters(e)})
        return substitute(e, mapping)

    # polynomials ---------------------------------------------------------------------
    def _polynomials(self, a: tuple[Expr, ...], b: tuple[Expr, ...]) -> Verification | None:
        """``or`` of polynomial equations on both sides: same real roots."""
        pa, pb = self._product(a), self._product(b)
        if pa is None or pb is None:
            return None
        if not pa or not pb:
            if not pa and not pb:
                return Verification(VStatus.PASSED, "both hold for every real number")
            return Verification(VStatus.FAILED, "one side holds for every real number")
        if _same_real_roots(pa, pb):
            return Verification(VStatus.PASSED, "the same real roots (Sturm)")
        return Verification(
            VStatus.FAILED,
            f"different real roots (Sturm): {poly.count_real_roots(pa)} and "
            f"{poly.count_real_roots(pb)}, {poly.count_real_roots(poly.gcd(pa, pb))} in common",
        )

    def _product(self, items: tuple[Expr, ...]) -> poly.Poly | None:
        """The product of the polynomials ``lhs − rhs`` (zero polynomial if
        one of them is zero), or ``None`` when one is not polynomial."""
        out: poly.Poly = (Fraction(1),)
        for s in items:
            if not isinstance(s, Eq):
                return None
            p = read_polynomial(difference(s), self.x)
            if p is None:
                return None
            if not p:
                return ()
            out = poly.mul(out, p)
        return out

    # roots ---------------------------------------------------------------------------
    def _roots(self, a: Eq, values: tuple[Expr, ...], context: tuple[Expr, ...]) -> Verification:
        x = self.x
        g = difference(a)
        if not values and g.free_of(x):
            # no unknown left (\pi = 3): no solution when the sides differ
            sign = number_sign(g)
            if sign is not None and sign[0] != 0:
                status = VStatus.NUMERIC if sign[1] else VStatus.PASSED
                return Verification(status, "no unknown left, and the two sides differ")
        p = read_polynomial(g, x)
        if p is None:
            power = self._power_of_number(a, values)
            if power is not None:
                return power
            return Verification(
                VStatus.UNKNOWN, "not a polynomial equation with rational coefficients"
            )
        if not p:
            return Verification(VStatus.FAILED, "every real number solves it")
        statuses: list[VStatus] = []
        for v in values:
            if not self._real_number(v):
                return Verification(VStatus.UNKNOWN, "a listed value is not a real number")
            root = self.compare(substitute(g, {x: v}), Int(0), self.conditions)
            if root.status == VStatus.FAILED:
                return Verification(VStatus.FAILED, f"a listed value is not a root: {root.method}")
            if root.status == VStatus.UNKNOWN:
                return Verification(VStatus.UNKNOWN, "a listed value could not be checked")
            statuses.append(root.status)
        if not _distinct(values):
            return Verification(VStatus.UNKNOWN, "the listed values are not distinct")
        count = poly.count_real_roots(p)
        if count != len(values):
            return Verification(
                VStatus.FAILED,
                f"{count} real roots (Sturm), {len(values)} listed",
            )
        status = _weakest(VStatus.PASSED, *statuses)
        what = (
            "no real root (Sturm)"
            if not values
            else f"each value a root; {count} real roots (Sturm)"
        )
        return Verification(status, what)

    def _power_of_number(self, a: Eq, values: tuple[Expr, ...]) -> Verification | None:
        """``x^n = k`` for a real number ``k``: two real roots, one or none,
        by the parity of ``n`` and the sign of ``k``; each listed value a
        root, and as many as there are. ``None`` when ``a`` is not of this
        form or the sign of ``k`` is not clear."""
        x = self.x
        power, k = (a.lhs, a.rhs) if isinstance(a.lhs, Pow) else (a.rhs, a.lhs)
        if not (isinstance(power, Pow) and power.base == x) or not k.free_of(x):
            return None
        n = rational_value(power.exp)
        if n is None or n.denominator != 1 or n < 1 or k.free_symbols():
            return None
        sign = self._sign(k)
        if sign is None:
            return None
        count = 1 if n % 2 or sign == 0 else 2 if sign > 0 else 0
        if len(values) != count:
            return Verification(
                VStatus.FAILED, f"x^{n} = k has {count} real roots here, {len(values)} listed"
            )
        statuses: list[VStatus] = [
            VStatus.PASSED if exact_value(k, {}) is not None else VStatus.NUMERIC
        ]
        for v in values:
            if not self._real_number(v):
                return Verification(VStatus.UNKNOWN, "a listed value is not a real number")
            root = self.compare(substitute(difference(a), {x: v}), Int(0), self.conditions)
            if root.status == VStatus.FAILED:
                return Verification(VStatus.FAILED, f"a listed value is not a root: {root.method}")
            if root.status == VStatus.UNKNOWN:
                return None
            statuses.append(root.status)
        if not _distinct(values):
            return Verification(VStatus.UNKNOWN, "the listed values are not distinct")
        return Verification(
            _weakest(*statuses), f"each value a root; {count} real roots of a power equal to k"
        )

    def _real_number(self, v: Expr) -> bool:
        if not v.free_of(self.x) or v.free_symbols():
            return False
        if exact_value(v, {}) is not None:
            return True
        with mpmath.workdps(DPS):
            value = mp_value(v, {})
        return value is not None and _real(value) and bool(mpmath.isfinite(value))

    # every real number -----------------------------------------------------------------
    def _everything(self, a: Eq, context: tuple[Expr, ...]) -> Verification | None:
        own = domain_conditions(a, self.x)
        if own is None:
            return None  # not known where it is defined
        if own:
            outside = self._outside(own)
            if outside is not None:
                return Verification(VStatus.FAILED, f"not defined at every real number: {outside}")
            return None  # defined only on part of ℝ, perhaps
        check = self.compare(difference(a), Int(0), self.conditions)
        if check.status == VStatus.FAILED:
            return Verification(VStatus.FAILED, f"not an identity: {check.method}")
        if check.status == VStatus.UNKNOWN:
            return None
        return Verification(check.status, f"an identity on ℝ: {check.method}")

    def _outside(self, conditions: tuple[Expr, ...]) -> str | None:
        """A reason some real number breaks one of the polynomial
        ``conditions`` (a real root of ``d`` for ``d ≠ 0``; an exact rational
        point where ``d < 0`` for ``d ≥ 0``, or ``d ≤ 0`` for ``d > 0``)."""
        for c in conditions:
            found = _as_condition(c, self.x)
            if found is None:
                continue
            kind, d = found
            p = read_polynomial(d, self.x)
            if p is None or not p:
                continue
            if kind == "ne" and poly.count_real_roots(p) > 0:
                return "a denominator has a real root"
            if kind in ("ge", "gt"):
                for t in (Fraction(k, 2) for k in range(-40, 41)):
                    v = poly.value(p, t)
                    if v < 0 or (kind == "gt" and v == 0):
                        return f"the condition {kind} 0 fails at x = {t}"
        return None

    # zero product ----------------------------------------------------------------------
    def _zero_product(self, a: Eq, b: Or, context: tuple[Expr, ...]) -> Verification | None:
        polynomials = self._polynomials((a,), b.items)
        if polynomials is not None:
            return polynomials
        whole = self._domain(a, context)
        if whole is None:
            return None
        factors: list[Expr] = []
        for item in b.items:
            assert isinstance(item, Eq)
            d = self._domain(item, context)
            if d is None or not d.same_as(whole):
                return None
            factors.append(difference(item))
        product = mul(*factors)
        g = difference(a)
        point = self._point(g, product)
        if point is None:
            return None
        check = self.compare(
            mul(product, self._at(g, point)),
            mul(g, self._at(product, point)),
            self._where(context),
        )
        if check.status not in (VStatus.PASSED, VStatus.NUMERIC):
            return None
        return Verification(check.status, f"zero product, same domain: {check.method}")

    # raised to a power, absolute value split ----------------------------------------------
    def _transformed(self, a: Eq, b: Expr, context: tuple[Expr, ...]) -> Verification | None:
        r"""``\sqrt[n]{A} = B`` raised to the power ``n``, or ``|u| = B``
        split into its two cases (either side of ``a``)."""
        x = self.x
        for left, right in ((a.lhs, a.rhs), (a.rhs, a.lhs)):
            if left.free_of(x):
                continue
            found: Verification | None = None
            if isinstance(left, Root):
                n = _index(left)
                if n is not None:
                    found = self._raised(left.radicand, right, n, b, context)
            elif isinstance(left, Apply) and left.fn == "abs" and len(left.args) == 1:
                found = self._split(left.args[0], right, b, context)
            elif (power := exponential_parts(left, x)) is not None:
                found = self._exponent(power, right, b, context)
            elif (logarithm := logarithm_parts(left, x)) is not None:
                found = self._logarithm(logarithm, right, b, context)
            elif (trig := trig_parts(left, x)) is not None:
                found = self._general_solution(trig, right, b) or self._reciprocal(trig, right, b)
            if found is not None:
                return found
        return None

    def _raised(
        self, radicand: Expr, other: Expr, n: int, b: Expr, context: tuple[Expr, ...]
    ) -> Verification | None:
        x = self.x
        both = isinstance(other, Root) and _index(other) == n and not other.free_of(x)
        if both:
            assert isinstance(other, Root)
            target = sub(radicand, other.radicand)
            parts = (radicand, other.radicand)
            needed: tuple[Expr, ...] = parts
        else:
            target = sub(radicand, Pow(other, Int(n)))
            parts = (radicand, other)
            needed = (other,)
        domain = self._parts_domain(parts, context)
        if domain is None:
            return None
        why = (
            "an odd root takes each real value once" if n % 2 else "an even root is never negative"
        )
        if n % 2 == 1:
            return (
                self._equation_multiple(target, b, domain, context, why=why)
                if isinstance(b, Eq)
                else None
            )
        if not both and other.free_of(x):
            sign = self._sign(other) if not other.free_symbols() else None
            if sign is None:
                return None
            if sign < 0:
                if _is_empty(b, x):
                    return Verification(VStatus.PASSED, f"no solution: {why}")
                return None
            return (
                self._equation_multiple(target, b, domain, context, why=why)
                if isinstance(b, Eq)
                else None
            )
        found = self._with_condition(b, needed, context)
        if found is None:
            return None
        equation, condition = found
        if not isinstance(equation, Eq):
            return None
        return self._equation_multiple(
            target, equation, domain, context, why=why, condition=condition
        )

    def _split(
        self, u: Expr, other: Expr, b: Expr, context: tuple[Expr, ...]
    ) -> Verification | None:
        x = self.x
        both = isinstance(other, Apply) and other.fn == "abs" and len(other.args) == 1
        w = other.args[0] if both and isinstance(other, Apply) else other
        domain = self._parts_domain((u, w), context)
        if domain is None:
            return None
        targets = (sub(u, w), add_(u, w))
        why = (
            "|u| = |w| exactly when u = w or u = −w" if both else "|u| = B ≥ 0 exactly when u = ±B"
        )
        if both:
            return self._cases_multiple(targets, b, domain, context, why=why)
        if other.free_of(x):
            sign = self._sign(other) if not other.free_symbols() else None
            if sign is None:
                return None
            if sign < 0:
                if _is_empty(b, x):
                    return Verification(
                        VStatus.PASSED, "no solution: an absolute value is never negative"
                    )
                return None
            if sign == 0:
                return (
                    self._equation_multiple(u, b, domain, context, why="|u| = 0 exactly when u = 0")
                    if isinstance(b, Eq)
                    else None
                )
            return self._cases_multiple(targets, b, domain, context, why=why)
        found = self._with_condition(b, (other,), context)
        if found is None:
            return None
        cases, condition = found
        return self._cases_multiple(targets, cases, domain, context, why=why, condition=condition)

    def _parts_domain(self, parts: tuple[Expr, ...], context: tuple[Expr, ...]) -> _Domain | None:
        """Where all of ``parts`` are defined (and the context's conditions hold)."""
        conditions: list[Expr] = []
        for e in parts:
            found = domain_conditions(e, self.x)
            if found is None:
                return None
            conditions.extend(found)
        return _Domain((*conditions, *self._usable(context)), self.x)

    def _with_condition(
        self, b: Expr, needed: tuple[Expr, ...], context: tuple[Expr, ...], kind: str = "ge"
    ) -> tuple[Expr, Expr | None] | None:
        """``b`` as ``S and d ≥ 0`` (``d > 0`` for ``kind`` ``gt``) with ``d``
        one of ``needed``, or ``S`` with that condition in the context, or
        implied by it: ``(S, the condition or None)``."""
        if isinstance(b, And):
            if len(b.items) != 2:
                return None
            for statement, condition in ((b.items[0], b.items[1]), (b.items[1], b.items[0])):
                if self._is_bound(condition, needed, kind):
                    return statement, condition
            return None
        usable = self._usable(context)
        if any(self._is_bound(c, needed, kind) for c in usable):
            return b, None
        if kind == "gt" and any(self._positive(d, usable) for d in needed):
            return b, None
        return None

    def _is_bound(self, condition: Expr, needed: tuple[Expr, ...], kind: str) -> bool:
        """``condition`` says ``d ≥ 0`` (or ``d > 0``) for one ``d`` of ``needed``."""
        found = _as_condition(condition, self.x)
        if found is None or found[0] != kind:
            return False
        return any(
            self.compare(found[1], d, self.conditions).status is VStatus.PASSED for d in needed
        )

    # exponentials and logarithms -------------------------------------------------------
    def _exponent(
        self, power: tuple[Expr, Expr], other: Expr, b: Expr, context: tuple[Expr, ...]
    ) -> Verification | None:
        """``a^u = a^v`` becomes ``u = v``; ``a^u = k`` becomes ``u = \\log_a k``
        for a number ``k > 0`` and has no solution for ``k ≤ 0`` (``a > 0``,
        ``a ≠ 1``: ``a^t`` takes each positive value once)."""
        x = self.x
        base, u = power
        why = "a power of a positive base other than 1 takes each positive value once"
        same = any_power(other)
        if same is not None:
            if not _same_number(same[0], base):
                return None
            domain = self._parts_domain((u, same[1]), context)
            if domain is None or not isinstance(b, Eq):
                return None
            return self._equation_multiple(sub(u, same[1]), b, domain, context, why=why)
        if not other.free_of(x) or other.free_symbols():
            return None
        sign = self._sign(other)
        if sign is None:
            return None
        if sign <= 0:
            if _is_empty(b, x):
                return Verification(
                    VStatus.PASSED, "no solution: a power of a positive base is positive"
                )
            return None
        domain = self._parts_domain((u,), context)
        if domain is None or not isinstance(b, Eq):
            return None
        return self._equation_multiple(sub(u, log_of(base, other)), b, domain, context, why=why)

    def _logarithm(
        self, logarithm: tuple[Expr, Expr], other: Expr, b: Expr, context: tuple[Expr, ...]
    ) -> Verification | None:
        """``\\log_a u = k`` (a number) becomes ``u = a^k``, which is positive;
        ``\\log_a u = \\log_a w`` becomes ``u = w`` with ``u > 0`` (or ``w > 0``)
        stated or implied by the context."""
        x = self.x
        base, u = logarithm
        why = "a logarithm takes each real value once, at a positive argument"
        same = any_logarithm(other)
        if same is not None:
            if not _same_number(same[0], base):
                return None
            domain = self._parts_domain((u, same[1]), context)
            found = self._with_condition(b, (u, same[1]), context, "gt")
            if domain is None or found is None:
                return None
            equation, condition = found
            return self._equation_multiple(
                sub(u, same[1]), equation, domain, context, why=why, condition=condition
            )
        if not other.free_of(x) or other.free_symbols():
            return None
        domain = self._parts_domain((u,), context)
        if domain is None or not isinstance(b, Eq):
            return None
        return self._equation_multiple(sub(u, Pow(base, other)), b, domain, context, why=why)

    # defined where the stated conditions hold -------------------------------------------
    def _defined_where(self, s: Expr, usable: tuple[Expr, ...]) -> bool:
        """Every condition of the domain of ``s`` follows from ``usable``."""
        own = domain_conditions(s, self.x)
        return own is not None and all(self._implied(c, usable) for c in own)

    def _implied(self, c: Expr, usable: tuple[Expr, ...]) -> bool:
        if canonical_key(c) in {canonical_key(u) for u in usable}:
            return True
        found = _as_condition(c, self.x)
        if found is None:
            return False
        kind, d = found
        if self._positive(d, usable):
            return True
        if kind == "gt":
            return False
        if kind == "ge":
            return any(self._is_bound(u, (d,), "ge") for u in usable)
        p = read_polynomial(d, self.x)
        return p is not None and _Domain(usable, self.x).excludes_roots_of(p)

    def _positive(self, d: Expr, usable: tuple[Expr, ...]) -> bool:
        """``d > 0`` wherever ``usable`` holds: a positive number, a stated
        ``d > 0`` (up to a positive factor), or a product, quotient or whole
        power of such."""
        x = self.x
        if d.free_of(x):
            return not d.free_symbols() and self._sign(d) == 1
        for c in usable:
            found = _as_condition(c, x)
            if found is not None and found[0] == "gt" and self._positive_multiple(found[1], d):
                return True
        if isinstance(d, Mul):
            return all(self._positive(f, usable) for f in d.factors)
        if isinstance(d, Frac):
            return self._positive(d.num, usable) and self._positive(d.den, usable)
        if isinstance(d, Pow):
            n = rational_value(d.exp)
            return n is not None and n.denominator == 1 and self._positive(d.base, usable)
        return False

    def _positive_multiple(self, a: Expr, b: Expr) -> bool:
        """``b = c·a`` for a number ``c > 0``."""
        pa, pb = read_polynomial(a, self.x), read_polynomial(b, self.x)
        if pa is not None and pb is not None and pa and len(pa) == len(pb):
            ratio = pb[-1] / pa[-1]
            return ratio > 0 and poly.scale(pa, ratio) == pb
        return self.compare(a, b, self.conditions).status is VStatus.PASSED

    def _equation_multiple(
        self,
        target: Expr,
        b: Expr,
        domain: _Domain,
        context: tuple[Expr, ...],
        *,
        why: str,
        condition: Expr | None = None,
    ) -> Verification | None:
        """``b`` is an equation ``c·target = 0`` (``c ≠ 0`` a constant),
        defined (with ``condition``) where the parts were."""
        if not isinstance(b, Eq):
            return None
        own = [b] if condition is None else [b, condition]
        other = self._parts_domain(tuple(own), context)
        if other is None or not other.same_as(domain):
            return None
        check = self._multiple(target, difference(b), context)
        if check is None:
            return None
        return Verification(check.status, f"{why}; {check.method}")

    def _cases_multiple(
        self,
        targets: tuple[Expr, Expr],
        b: Expr,
        domain: _Domain,
        context: tuple[Expr, ...],
        *,
        why: str,
        condition: Expr | None = None,
    ) -> Verification | None:
        """``b`` is ``c_1·t_1 = 0 or c_2·t_2 = 0`` (in either order), each
        equation defined (with ``condition``) where the parts were."""
        if not (isinstance(b, Or) and len(b.items) == 2):
            return None
        first, second = b.items
        if not (isinstance(first, Eq) and isinstance(second, Eq)):
            return None
        for item in (first, second):
            own = (item,) if condition is None else (item, condition)
            d = self._parts_domain(own, context)
            if d is None or not d.same_as(domain):
                return None
        for e1, e2 in ((first, second), (second, first)):
            c1 = self._multiple(targets[0], difference(e1), context)
            c2 = self._multiple(targets[1], difference(e2), context) if c1 is not None else None
            if c1 is not None and c2 is not None:
                return Verification(_weakest(c1.status, c2.status), f"{why}; {c1.method}")
        return None

    def _multiple(self, f: Expr, g: Expr, context: tuple[Expr, ...]) -> Verification | None:
        """``g = c·f`` for a constant ``c ≠ 0`` (checked as an identity)."""
        point = self._point(f, g)
        if point is None:
            return None
        fp, gp = self._at(f, point), self._at(g, point)
        check = self.compare(mul(g, fp), mul(f, gp), self._where(context))
        if check.status not in (VStatus.PASSED, VStatus.NUMERIC):
            return None
        return Verification(check.status, f"a nonzero multiple: {check.method}")

    # candidates checked ----------------------------------------------------------------
    def _candidates(
        self, a: And, kept: tuple[Expr, ...], context: tuple[Expr, ...]
    ) -> Verification | None:
        x = self.x
        lists = [(i, finite_values(item, x)) for i, item in enumerate(a.items)]
        found = [(i, v) for i, v in lists if v is not None]
        if len(found) != 1:
            return None
        index, candidates = found[0]
        assert candidates is not None
        conditions = [c for i, c in enumerate(a.items) if i != index]
        if not all(isinstance(c, (*CONDITIONS, Eq)) for c in conditions):
            return None
        survivors: list[Expr] = []
        for v in candidates:
            holds = [self._holds(c, v) for c in conditions]
            if any(h is None for h in holds):
                return Verification(VStatus.UNKNOWN, "a condition could not be decided")
            if all(holds):
                survivors.append(v)
        same = self._same_numbers(tuple(survivors), kept, context)
        if same.status == VStatus.FAILED:
            return Verification(
                VStatus.FAILED, f"the values that satisfy the conditions differ: {same.method}"
            )
        return Verification(
            same.status, f"each value checked against the conditions; {same.method}"
        )

    def _empty_part(self, a: And, context: tuple[Expr, ...]) -> Verification | None:
        """``A and C`` has no solution when one item has none where the
        others hold."""
        empty = In(self.x, EMPTY_SET)
        for i, item in enumerate(a.items):
            others = tuple(j for k, j in enumerate(a.items) if k != i)
            check = self.same(item, empty, (*context, *others))
            if check.status in (VStatus.PASSED, VStatus.NUMERIC):
                return Verification(check.status, f"one part has no solution: {check.method}")
        return None

    def _holds(self, c: Expr, v: Expr) -> bool | None:
        """Is the condition (or equation) ``c`` true at ``x = v``?"""
        assert isinstance(c, (Eq, *CONDITIONS))
        lhs, rhs = substitute(c.lhs, {self.x: v}), substitute(c.rhs, {self.x: v})
        sign = self._sign(sub(lhs, rhs))
        if sign is None:
            return None if self._defined(lhs) and self._defined(rhs) else False
        return {
            Eq: sign == 0,
            Ne: sign != 0,
            Lt: sign < 0,
            Le: sign <= 0,
            Gt: sign > 0,
            Ge: sign >= 0,
        }[type(c)]

    def _defined(self, e: Expr) -> bool:
        with mpmath.workdps(DPS):
            value = mp_value(e, {})
        return value is not None and _real(value)

    def _sign(self, d: Expr) -> int | None:
        """The sign of the number ``d``: exact, or at 50 digits when clearly
        away from 0, or 0 when the comparison proves it; ``None`` if
        undefined or undecided."""
        q = exact_value(d, {})
        if q is not None:
            return (q > 0) - (q < 0)
        with mpmath.workdps(DPS):
            value = mp_value(d, {})
        if value is None or not _real(value):
            return None
        value = mpmath.re(value)
        if abs(value) > ZERO_TOL:
            return 1 if value > 0 else -1
        zero = self.compare(d, Int(0), self.conditions)
        return 0 if zero.status == VStatus.PASSED else None

    # domain stated ---------------------------------------------------------------------
    def _domain_stated(self, a: Expr, b: Expr, context: tuple[Expr, ...]) -> Verification | None:
        """``b`` is ``a and C`` with each condition of ``C`` true wherever
        ``a`` is defined."""
        if not isinstance(b, And):
            return None
        own = a.items if isinstance(a, And) else (a,)
        if not all(i in b.items for i in own):
            return None
        added = [i for i in b.items if i not in own]
        if not added:
            return None
        domain_a = domain_conditions(a, self.x)
        if domain_a is None:
            return None
        domain = _Domain((*domain_a, *self._usable(context)), self.x)
        stated = self._usable((*context, *own))
        for c in added:
            if self._implied(c, stated):
                continue  # already follows from the conditions it states
            found = _as_condition(c, self.x)
            if found is None or found[0] != "ne":
                if canonical_key(c) not in {canonical_key(d) for d in domain_a}:
                    return None
                continue
            p = read_polynomial(found[1], self.x)
            if p is None or not domain.excludes_roots_of(p):
                return None
        return Verification(VStatus.PASSED, "states where it is defined")

    # trigonometric equations -----------------------------------------------------------
    def _general_solution(self, trig: tuple[str, Expr], c: Expr, b: Expr) -> Verification | None:
        """``f(u) = c`` for a number ``c`` becomes ``u = a_1 + p_1 k or …``:
        in a common period ``L`` of ``f`` and the ``p_i``, the angles
        ``a_i + j p_i`` are distinct, each solves ``f(u) = c``, and there
        are as many as ``f`` takes the value ``c`` in ``L`` (two, one or
        none in each period of ``sin``, ``cos``, ``sec``, ``csc``; one
        of ``tan``, ``cot``). So the families hold every solution."""
        x = self.x
        fn, u = trig
        if not c.free_of(x) or c.free_symbols():
            return None
        counted = self._trig_count(fn, c)
        if counted is None:
            return None
        count, status = counted
        name = f"\\{fn}"
        if count == 0:
            if _is_empty(b, x):
                return Verification(status, f"no solution: {name} never takes this value")
            return None
        families: list[Family] = []
        for item in _cases(b):
            if not (isinstance(item, Eq) and item.lhs == u and item.rhs.free_of(x)):
                return None
            found = solution_families(Eq(x, item.rhs), x)
            if found is None or found[0]:
                return None
            families.extend(found[1])
        periods = self._periods(families)
        if periods is None:
            return None
        period = _lcm(Fraction(TRIG_PERIODS[fn]), *periods)
        angles = self._residues(families, period)
        if angles is None:
            return None
        statuses = [status]
        for r in angles:
            check = self.compare(Apply(fn, (r,)), c, ())
            if check.status == VStatus.FAILED:
                return Verification(
                    VStatus.FAILED, f"a listed angle does not solve the equation: {check.method}"
                )
            if check.status == VStatus.UNKNOWN:
                return None
            statuses.append(check.status)
        if not _distinct_modulo(angles, period):
            return Verification(VStatus.UNKNOWN, "an angle is listed twice")
        expected = count * int(period / TRIG_PERIODS[fn])
        if len(angles) != expected:
            return Verification(
                VStatus.FAILED,
                f"{name} takes this value {expected} times in a period of {period}π; "
                f"{len(angles)} listed",
            )
        return Verification(
            _weakest(*statuses),
            f"general solution: each angle solves it, {expected} in a period of {period}π",
        )

    def _reciprocal(self, trig: tuple[str, Expr], c: Expr, b: Expr) -> Verification | None:
        """``\\sec u = c`` becomes ``\\cos u = \\frac{1}{c}`` (``\\csc`` and
        ``\\sin``, ``\\cot`` and ``\\tan`` alike) for a number ``c ≠ 0``;
        ``\\cot u = 0`` becomes ``\\cos u = 0``. Where the function on the
        left is defined, it is one over the other (and the cotangent is 0
        exactly where the cosine is)."""
        fn, u = trig
        other = {"sec": "cos", "csc": "sin", "cot": "tan"}.get(fn)
        if other is None or not isinstance(b, Eq) or c.free_symbols():
            return None
        found = trig_parts(b.lhs, self.x)
        if found is None or found[1] != u or not b.rhs.free_of(self.x):
            return None
        d = b.rhs
        if fn == "cot" and self._sign(c) == 0:
            if found[0] != "cos" or self._sign(d) != 0:
                return None
            return Verification(VStatus.PASSED, "the cotangent is 0 exactly where the cosine is")
        if found[0] != other or self._sign(c) in (None, 0):
            return None
        check = self.compare(mul(c, d), Int(1), ())
        if check.status not in (VStatus.PASSED, VStatus.NUMERIC):
            return None
        return Verification(check.status, f"one over the other function: {check.method}")

    def _trig_count(self, fn: str, c: Expr) -> tuple[int, VStatus] | None:
        """How often ``f`` takes the value ``c`` in one period, with the
        status of that count (``passed`` when ``c^2`` is rational)."""
        if fn in ("tan", "cot"):
            return 1, VStatus.PASSED
        square = exact_square(c)
        status = VStatus.PASSED if square is not None else VStatus.NUMERIC
        sign = self._sign(sub(mul(c, c), Int(1))) if square is None else (square > 1) - (square < 1)
        if sign is None:
            return None
        if fn in ("sin", "cos"):
            return {1: 0, 0: 1, -1: 2}[sign], status
        if square == 0 or (square is None and self._sign(c) == 0):
            return 0, status
        return {1: 2, 0: 1, -1: 0}[sign], status

    def _periods(self, families: tuple[Family, ...] | list[Family]) -> list[Fraction] | None:
        """Each family's period as a positive multiple of π (exact)."""
        out: list[Fraction] = []
        for _, p in families:
            q = pi_multiple(p)
            if q is None or q == 0:
                return None
            out.append(abs(q))
        return out

    def _residues(
        self, families: tuple[Family, ...] | list[Family], period: Fraction
    ) -> list[Expr] | None:
        """The angles ``a + j p`` of the families in ``[a, a + L)`` for the
        common period ``L = period·π`` (a multiple of every ``p``)."""
        periods = self._periods(families)
        if periods is None:
            return None
        angles: list[Expr] = []
        for (a, _), q in zip(families, periods, strict=True):
            n = period / q
            if n.denominator != 1 or len(angles) + int(n) > MAX_RESIDUES:
                return None
            angles.extend(a if j == 0 else Add((a, mul(num(j * q), PI))) for j in range(int(n)))
        return angles

    def _same_families(
        self,
        a: tuple[tuple[Expr, ...], tuple[Family, ...]],
        b: tuple[tuple[Expr, ...], tuple[Family, ...]],
    ) -> Verification:
        """Two lists of numbers and families of solutions are the same set:
        in a common period ``L`` of all the families, each residue of one
        side is a residue of the other, and each number of one side is a
        number of the other or lies in one of its families."""
        (va, fa), (vb, fb) = a, b
        if not fa and not fb:
            return self._same_numbers(va, vb, ())
        if not (fa and fb):
            return Verification(VStatus.FAILED, "only one side has infinitely many solutions")
        qa, qb = self._periods(fa), self._periods(fb)
        if qa is None or qb is None:
            return Verification(VStatus.UNKNOWN, "a period is not a rational multiple of π")
        period = _lcm(*qa, *qb)
        ra, rb = self._residues(fa, period), self._residues(fb, period)
        if ra is None or rb is None:
            return Verification(VStatus.UNKNOWN, "too many residues to compare")
        statuses: list[VStatus] = []
        for left, right in ((ra, rb), (rb, ra)):
            for r in left:
                found = self._match(r, [(t, period) for t in right])
                if found is None:
                    return Verification(VStatus.UNKNOWN, "a residue could not be compared")
                if found is False:
                    return Verification(
                        VStatus.FAILED, "the families differ: a residue has no match"
                    )
                statuses.append(found)
        for values, numbers, families, periods in ((va, vb, fb, qb), (vb, va, fa, qa)):
            for v in values:
                found = self._match(v, [(f[0], q) for f, q in zip(families, periods, strict=True)])
                if found is False:
                    same = self._same_numbers((v,), numbers, ()) if numbers else None
                    if same is None or same.status == VStatus.FAILED:
                        return Verification(
                            VStatus.FAILED, "a solution of one side is not one of the other"
                        )
                    found = same.status
                if found is None or found == VStatus.UNKNOWN:
                    return Verification(VStatus.UNKNOWN, "a solution could not be compared")
                statuses.append(found)
        return Verification(
            _weakest(VStatus.PASSED, *statuses), f"the same solutions modulo {period}π"
        )

    def _match(
        self, r: Expr, candidates: list[tuple[Expr, Fraction]]
    ) -> VStatus | Literal[False] | None:
        """The status of ``r ≡ s (mod p π)`` for the first candidate ``(s, p)``
        that it is congruent to at 50 digits, confirmed by ``compare``;
        ``False`` when it is clearly congruent to none; ``None`` when that
        cannot be told."""
        with mpmath.workdps(DPS):
            value = mp_value(r, {})
            if value is None or not _real(value):
                return None
            for s, p in candidates:
                other = mp_value(s, {})
                if other is None or not _real(other) or p == 0:
                    return None
                step = mpmath.mpf(p.numerator) / p.denominator * mpmath.pi
                quotient = mpmath.re(value - other) / step
                n = int(mpmath.nint(quotient))
                if abs(quotient - n) > ZERO_TOL:
                    continue
                check = self.compare(sub(r, s), mul(num(n * p), PI), ())
                if check.status in (VStatus.PASSED, VStatus.NUMERIC):
                    return check.status
                return None
        return False

    def _divided_by_cos(self, a: Eq, b: Eq) -> Verification | None:
        """``a``, a polynomial in ``sin u`` and ``cos u``, becomes ``b``, a
        polynomial of degree ``n`` in ``tan u``: ``lhs − rhs`` of ``a`` is
        a constant times ``cos^n u`` times that of ``b``, and it is not 0
        where ``cos u = 0`` (``sin u = ±1`` there), where ``b`` is not
        defined."""
        x = self.x
        tangents = {n for _, n in b.walk() if trig_parts(n, x) is not None}
        if len(tangents) != 1:
            return None
        tangent = tangents.pop()
        assert isinstance(tangent, Apply)
        if tangent.fn != "tan":
            return None
        u = tangent.args[0]
        h = difference(b)
        n = _degree_in(h, tangent)
        if n is None or domain_conditions(a, x) != ():
            return None
        sine, cosine = Apply("sin", (u,)), Apply("cos", (u,))
        g = difference(a)
        for s in (Int(1), Int(-1)):
            at_zero = substitute(g, {cosine: Int(0), sine: s})
            if not at_zero.free_of(x) or self._sign(at_zero) in (None, 0):
                return None
        check = self._multiple(mul(Pow(cosine, Int(n)), h), g, ())
        if check is None:
            return None
        return Verification(
            check.status,
            f"divided by a power of cos u, which is not 0 at any solution: {check.method}",
        )

    # set form ------------------------------------------------------------------------
    def _same_numbers(
        self, a: tuple[Expr, ...], b: tuple[Expr, ...], context: tuple[Expr, ...]
    ) -> Verification:
        """The same set of numbers (each one of ``a`` equals one of ``b``
        and back)."""
        statuses: list[VStatus] = []
        for left, right in ((a, b), (b, a)):
            for u in left:
                best: Verification | None = None
                for v in right:
                    check = self.compare(u, v, self.conditions)
                    if check.status in (VStatus.PASSED, VStatus.NUMERIC):
                        best = check
                        break
                if best is None:
                    return Verification(
                        VStatus.FAILED, "the solutions differ: a value has no match"
                    )
                statuses.append(best.status)
        return Verification(_weakest(VStatus.PASSED, *statuses), "the same values")


_FRESH = ("t", "u", "w", "z")
"""Names for the unknown that stands for ``t(x)`` (the first one unused)."""


def _through(n: Expr, x: Sym) -> bool:
    """``n`` can stand for ``t(x)``: a function value, or a power with
    ``x`` in the exponent."""
    if isinstance(n, Apply):
        return True
    return isinstance(n, Pow) and not n.exp.free_of(x)


def holds_at(c: Expr, x: Sym, v: Expr) -> bool | None:
    """Is the condition ``c`` true at ``x = v``? Exact for rational values,
    else at 50 digits when the sign is clear; ``None`` otherwise."""
    if not isinstance(c, (Ne, Ge, Gt, Le, Lt, Eq)):
        return None
    d = substitute(sub(c.lhs, c.rhs), {x: v})
    sign = _number_sign(d)
    if sign is None:
        return None
    return {
        Eq: sign == 0,
        Ne: sign != 0,
        Ge: sign >= 0,
        Gt: sign > 0,
        Le: sign <= 0,
        Lt: sign < 0,
    }[type(c)]


def _number_sign(d: Expr) -> int | None:
    q = exact_value(d, {})
    if q is not None:
        return (q > 0) - (q < 0)
    with mpmath.workdps(DPS):
        value = mp_value(d, {})
        if value is None or abs(mpmath.im(value)) > ZERO_TOL:
            return None
        re = mpmath.re(value)
        if abs(re) <= ZERO_TOL:
            return None  # too close to 0 to tell; the caller gives up
        return 1 if re > 0 else -1


def exponential_parts(e: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``(a, u)`` for ``a^u`` with ``u`` depending on ``x`` and a constant base
    ``a > 0``, ``a ≠ 1`` (a rational number or ``e``)."""
    if isinstance(e, Pow) and e.base.free_of(x) and not e.exp.free_of(x) and _usable_base(e.base):
        return e.base, e.exp
    if isinstance(e, Apply) and e.fn == "exp" and len(e.args) == 1 and not e.args[0].free_of(x):
        return Const(ConstKind.E), e.args[0]
    return None


def logarithm_parts(e: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``(a, u)`` for ``\\ln u`` (``a = e``) or ``\\log_a u`` with ``u``
    depending on ``x`` and a constant base ``a > 0``, ``a ≠ 1``."""
    if not isinstance(e, Apply):
        return None
    if e.fn == "ln" and len(e.args) == 1 and not e.args[0].free_of(x):
        return Const(ConstKind.E), e.args[0]
    usable = len(e.args) == 2 and e.args[0].free_of(x) and _usable_base(e.args[0])
    if e.fn == "log" and usable and not e.args[1].free_of(x):
        return e.args[0], e.args[1]
    return None


def any_power(e: Expr) -> tuple[Expr, Expr] | None:
    """``(a, u)`` for a power ``a^u`` (or ``\\exp u``) of a constant base
    ``a > 0``, ``a ≠ 1``, whatever the exponent."""
    if isinstance(e, Pow) and not e.base.free_symbols() and _usable_base(e.base):
        return e.base, e.exp
    if isinstance(e, Apply) and e.fn == "exp" and len(e.args) == 1:
        return Const(ConstKind.E), e.args[0]
    return None


def any_logarithm(e: Expr) -> tuple[Expr, Expr] | None:
    """``(a, u)`` for ``\\ln u`` or ``\\log_a u`` with a constant base
    ``a > 0``, ``a ≠ 1``, whatever the argument."""
    if not isinstance(e, Apply):
        return None
    if e.fn == "ln" and len(e.args) == 1:
        return Const(ConstKind.E), e.args[0]
    usable = len(e.args) == 2 and not e.args[0].free_symbols() and _usable_base(e.args[0])
    if e.fn == "log" and usable:
        return e.args[0], e.args[1]
    return None


def log_of(base: Expr, value: Expr) -> Expr:
    """``\\ln value`` for base ``e``, else ``\\log_{base} value``."""
    if base == Const(ConstKind.E):
        return Apply("ln", (value,))
    return Apply("log", (base, value))


def trig_parts(e: Expr, x: Sym) -> tuple[str, Expr] | None:
    """``(f, u)`` for ``f(u)``, ``f`` one of the six trigonometric functions
    and ``u`` depending on ``x``; ``None`` otherwise."""
    if isinstance(e, Apply) and e.fn in TRIG_PERIODS and len(e.args) == 1:
        u = e.args[0]
        if not u.free_of(x):
            return e.fn, u
    return None


def _degree_in(h: Expr, t: Expr) -> int | None:
    """The highest power of ``t`` in ``h`` when ``t`` appears only bare or
    raised to whole positive powers (the shape of a polynomial in ``t``;
    the identity that uses it checks the rest), else ``None``."""
    found = 0
    for path, n in h.walk():
        if n != t:
            continue
        parent = h.at(path[:-1]) if path else None
        if isinstance(parent, Pow) and path[-1] == 0:
            q = rational_value(parent.exp)
            if q is None or q.denominator != 1 or q < 1:
                return None
            found = max(found, int(q))
        else:
            found = max(found, 1)
    return found or None


def _lcm(*values: Fraction) -> Fraction:
    """The least common multiple of positive rationals."""
    out = values[0]
    for v in values[1:]:
        out = Fraction(
            lcm(out.numerator, v.numerator),
            _gcd(out.denominator, v.denominator),
        )
    return out


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def _distinct_modulo(angles: list[Expr], period: Fraction) -> bool:
    """No two angles differ by a multiple of ``period``·π (at 50 digits,
    clearly)."""
    with mpmath.workdps(DPS):
        step = mpmath.mpf(period.numerator) / period.denominator * mpmath.pi
        values: list[Any] = [mp_value(a, {}) for a in angles]
        if any(v is None for v in values):
            return False
        reduced = [mpmath.re(v) / step for v in values]
        for i in range(len(reduced)):
            for j in range(i + 1, len(reduced)):
                d = reduced[i] - reduced[j]
                if abs(d - mpmath.nint(d)) <= ZERO_TOL:
                    return False
        return True


def _usable_base(a: Expr) -> bool:
    q = rational_value(a)
    return (q is not None and q > 0 and q != 1) or a == Const(ConstKind.E)


def _same_number(a: Expr, b: Expr) -> bool:
    if a == b:
        return True
    qa, qb = rational_value(a), rational_value(b)
    return qa is not None and qa == qb


def _cases(s: Expr) -> tuple[Expr, ...]:
    """The items of an ``or``, or the statement itself."""
    return s.items if isinstance(s, Or) else (s,)


def _join(kind: type[And] | type[Or], items: list[Expr], x: Sym) -> Expr:
    if len(items) == 1:
        return items[0]
    if not items:
        return In(x, REALS) if kind is And else In(x, EMPTY_SET)
    return kind(tuple(items))


def _denominator_product(g: Expr, x: Sym) -> Expr | None:
    """The product of the distinct denominators of ``g`` that depend on
    ``x`` (of fractions and negative powers), or ``None`` if there are none."""
    found: dict[str, Expr] = {}
    for _, n in g.walk():
        if isinstance(n, Frac) and not n.den.free_of(x):
            found.setdefault(canonical_key(n.den), n.den)
        elif isinstance(n, Pow) and not n.base.free_of(x):
            q = rational_value(n.exp)
            if q is not None and q < 0 and q.denominator == 1:
                power = n.base if q == -1 else Pow(n.base, Int(int(-q)))
                found.setdefault(canonical_key(power), power)
    if not found:
        return None
    return mul(*(found[k] for k in sorted(found)))


def _index(r: Root) -> int | None:
    """The index of a root as an integer from 2, or ``None``."""
    n = rational_value(r.index)
    if n is None or n.denominator != 1 or n < 2:
        return None
    return int(n)


def add_(a: Expr, b: Expr) -> Expr:
    """``a + b``."""
    return Add((a, b))


def _poly_ir(p: poly.Poly, x: Sym) -> Expr:
    """``p`` as an expression (for checking an identity)."""
    terms: list[Expr] = []
    for i, c in enumerate(p):
        if c == 0:
            continue
        power: Expr = Int(1) if i == 0 else x if i == 1 else Pow(x, Int(i))
        terms.append(mul(num(c), power))
    if not terms:
        return Int(0)
    return terms[0] if len(terms) == 1 else Add(tuple(terms))


def _distinct(values: tuple[Expr, ...]) -> bool:
    """The numbers differ pairwise (at 50 digits, clearly)."""
    with mpmath.workdps(DPS):
        nums: list[Any] = [mp_value(v, {}) for v in values]
        if any(n is None for n in nums):
            return False
        return all(
            abs(nums[i] - nums[j]) > ZERO_TOL
            for i in range(len(nums))
            for j in range(i + 1, len(nums))
        )


def _real(v: Any) -> bool:
    return bool(abs(mpmath.im(v)) <= ZERO_TOL * max(mpmath.mpf(1), abs(v)))


__all__ = [
    "STATEMENTS",
    "TRIG_PERIODS",
    "difference",
    "domain_conditions",
    "exact_square",
    "finite_values",
    "has_inequality",
    "integer_parameters",
    "is_statement",
    "linear_in",
    "normal",
    "pi_multiple",
    "same_solutions",
    "solution_families",
    "trig_parts",
]
