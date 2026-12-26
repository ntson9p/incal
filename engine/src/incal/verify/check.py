r"""Checking that two expressions are equal, and verifying derivations
(docs/07 §1).

Layers, cheapest first:

1. exact evaluation at random rational points (Schwartz–Zippel) → ``passed``;
2. 50-digit evaluation at random points → ``numeric``;
3. an optional symbolic check (from :mod:`incal.oracle`) can upgrade a
   numeric agreement to ``passed``. It is never the only check.

Points are **exact rationals** chosen by a generator seeded from the two
expressions, so results are deterministic and independent of check order.
Points where either side is undefined or non-real (for real symbols) are
skipped and re-drawn. So are points where a denominator is exactly zero:
50-digit rounding would turn ``1/(9k^2 - b^2)`` at ``b = 4, k = 4/3`` into a
huge, meaningless number instead of "undefined".

**Equations** are equal when their sides are equal one by one, when
``lhs − rhs`` is the same expression (moving terms across), or, for a step
that solves for an unknown ``u`` (``… = … → u = R``), when the first
equation is linear in ``u`` with a coefficient that is not zero and ``u = R``
satisfies it.

**Indefinite integrals** (docs/07 §1.1, docs/13 §3.5): ``\int f\,dx``
stands for any antiderivative of ``f``, so two expressions with indefinite
integrals in them are equal *up to a constant* when their derivatives are
equal. :func:`equivalent_up_to_constant` compares the derivatives
(``\frac{d}{dx}\int f\,dx = f``; everything else differentiated
numerically), only at points where the integrand side is real, and requires
an integral-free side (an antiderivative) to be real there too: ``\ln x``
is not accepted for ``\int \frac{dx}{x}``. An integrand written with the
imaginary unit that is real nowhere (``\int \frac{dx}{a + ia\tan x}``; a
wide search finds no real value) leaves nothing to keep real: the
derivatives are compared as complex values (principal branches). Without
``i`` in the integrand this is not done: sampling cannot rule out a narrow
interval where it is real, as ``\sqrt{1/100 - x^2}`` is. A step whose ``bindings`` name
a new variable (``u = x^2`` in a substitution) is checked with ``u``
replaced by its value; an indefinite integral in ``u`` becomes the
antiderivative evaluated at ``u = x^2`` (differentiated by the chain rule).

**Limits and improper integrals**: a limit is evaluated numerically along
a sequence towards its point (:mod:`incal.verify.evaluate`); ``∞`` equals
only ``∞``. Where values cannot decide (a divergent improper integral has
none), :func:`incal.verify.limits.structural_check` compares the sides
place by place: the same limit of two bodies (the bodies are compared near
the limit point), the definition of an improper integral as a limit,
additivity over intervals. A step whose own check is inconclusive holds
when its sub-steps lead from its left side to its right side and are all
verified (equality is transitive).

**Unknown functions** (a dependent ``y(x)``): where only ``y`` and its
derivatives ``\frac{dy}{dx}`` occur, they are independent symbols (at one
point ``y`` and ``y'`` can take any values, so this checks the identity for
every function). Where a derivative of an expression containing ``y`` is
left (``\frac{d}{dx}y^2``), ``y`` is replaced by a seeded random smooth test
function and derivatives are computed numerically.
"""

from __future__ import annotations

import hashlib
import random
from collections.abc import Callable, Iterator, Mapping
from dataclasses import replace
from fractions import Fraction
from itertools import pairwise
from typing import Final

import mpmath

from incal.core.steps import Derivation, Step, StepKind, Verification, VStatus
from incal.ir.build import add, mul, neg, sub
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    BigOperator,
    Bounds,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Domain,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Integral,
    Le,
    Limit,
    Lt,
    Mul,
    Ne,
    Neg,
    Pow,
    Rat,
    Root,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import substitute
from incal.verify.both_sides import BothSides, insides
from incal.verify.convergence import sequence_check
from incal.verify.evaluate import (
    KNOWN_FUNCTIONS,
    Functions,
    Mpc,
    exact_value,
    mp_value,
    remembered_terms,
)
from incal.verify.iteration import value_step
from incal.verify.limits import is_no_limit, structural_check, witnessed_no_limit
from incal.verify.relations import is_statement, same_solutions
from incal.verify.series_values import check_values
from incal.verify.sums import compared, has_open_sum, proven, with_open_bounds
from incal.verify.systems import same_system_solutions

SAMPLES = 6
MAX_DRAWS = 80
DPS = 50
HIGH_DPS = 150
REL_TOL = mpmath.mpf(10) ** -25
IMAG_TOL = mpmath.mpf(10) ** -30

_ORDER = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
"""Verification statuses from weakest to strongest."""

SymbolicCheck = Callable[[Expr, Expr], bool | None]
"""Returns True if proven equal, None if unknown (never 'not equal')."""


def seed_for(a: Expr, b: Expr) -> int:
    """Deterministic seed for checking ``a ≡ b``."""
    digest = hashlib.sha256(f"{canonical_key(a)}|{canonical_key(b)}".encode()).hexdigest()
    return int(digest[:16], 16)


def _draw(rng: random.Random, sym: Sym) -> Fraction:
    q = rng.randint(2, 9)
    p = rng.randint(1, 4 * q)
    if sym.domain is Domain.POSITIVE:
        return Fraction(p, q)
    if sym.domain is Domain.NEGATIVE:
        return Fraction(-p, q)
    if sym.domain in (Domain.INTEGER, Domain.NATURAL):
        return Fraction(rng.randint(1, 12))
    return Fraction(p if rng.random() < 0.6 else -p, q)


CONDITION_SCALES = (8, 32, 128)
"""Where the conditions leave fewer than 3 of the usual points (all in
``[-4, 4]``), a second round draws from ``[-32, 32]``, ``[-128, 128]`` and
``[-512, 512]`` in turn: a domain such as ``x > 4`` has no usual point."""


SUM_SCALES = (2, 4)
"""The same for sums: their letters are up to 12 already."""


def _scales(conditions: tuple[Expr, ...], *sides: Expr, wider: bool = False) -> list[int]:
    """The scale of each draw: :data:`MAX_DRAWS` usual ones, then as many
    wider ones when there are conditions, or where a side can have values
    only far out, ``\\sqrt{2u - 9}`` (used only if the usual draws give
    fewer than 3 points); smaller ones for sums, whose bounds they are."""
    has_sums = any(isinstance(n, BigOperator) for e in sides for _, n in e.walk())
    scales = SUM_SCALES if has_sums else CONDITION_SCALES
    second = [scales[i % len(scales)] for i in range(MAX_DRAWS)]
    return [1] * MAX_DRAWS + (second if conditions or wider else [])


def _symbols(a: Expr, b: Expr) -> tuple[Sym, ...]:
    found = {s for e in (a, b) for s in _sampled_symbols(e)}
    return tuple(sorted(found, key=lambda s: (s.name, s.domain.value)))


def _sampled_symbols(e: Expr) -> set[Sym]:
    """The symbols to draw values for: the variable of a definite integral
    is bound (its value does not change the integral), so it is not drawn
    unless it also occurs outside the integral."""
    if isinstance(e, Integral) and e.lower is not None and e.upper is not None:
        inner = _sampled_symbols(e.expr) - {e.var}
        return inner | _sampled_symbols(e.lower) | _sampled_symbols(e.upper)
    if isinstance(e, Limit):
        return (_sampled_symbols(e.expr) - {e.var}) | _sampled_symbols(e.point)
    if isinstance(e, BigOperator):
        inner = _sampled_symbols(e.expr) - {e.var}
        return inner | _sampled_symbols(e.lower) | _sampled_symbols(e.upper)
    if isinstance(e, Sym):
        return {e}
    out: set[Sym] = set()
    for child in e.children():
        out |= _sampled_symbols(child)
    return out


def _has_definite_integral(e: Expr) -> bool:
    return any(isinstance(n, Integral) and n.lower is not None for _, n in e.walk())


def equivalent(
    a: Expr,
    b: Expr,
    symbolic: SymbolicCheck | None = None,
    conditions: tuple[Expr, ...] = (),
) -> Verification:
    """Check ``a ≡ b`` as functions of their free symbols (for equations:
    that they have the same solutions, see the module docstring), at points
    where the ``conditions`` (``a > 0``) hold."""
    if a == b:
        return Verification(VStatus.PASSED, "identical")
    if isinstance(a, Eq) and isinstance(b, Eq):
        return _equations(a, b, symbolic, conditions)
    if isinstance(a, Eq) or isinstance(b, Eq):
        return Verification(VStatus.FAILED, "an equation cannot equal an expression")
    exact = sequence_check(a, b)
    if exact is not None:
        return exact
    series = check_values(a, b, lambda x, y: equivalent(x, y, symbolic, conditions))
    if series is not None:
        return series
    with remembered_terms():
        return _equal_values(a, b, symbolic, conditions)


def _equal_values(
    a: Expr, b: Expr, symbolic: SymbolicCheck | None, conditions: tuple[Expr, ...]
) -> Verification:
    found = _expressions(a, b, symbolic, conditions)
    if found.status is VStatus.UNKNOWN:
        # Values cannot decide (a limit without a numerical value, a
        # divergent integral): compare place by place.
        def compare(x: Expr, y: Expr) -> Verification:
            return _expressions(x, y, symbolic, conditions)

        general = with_open_bounds(a, b)
        if general is not None:
            proof = proven(*general, compare)
            if proof is not None:
                return proof
        structural = structural_check(a, b, compare)
        if structural is not None and structural.status is not VStatus.UNKNOWN:
            return structural
    if found.status is not VStatus.FAILED and (has_open_sum(a) or has_open_sum(b)):
        # Some values of n agree; only an induction covers them all.
        proof = proven(a, b, lambda x, y: equivalent(x, y, symbolic, conditions), conditions)
        return proof if proof is not None else compared(a, b, conditions)
    return found


def _expressions(
    a: Expr, b: Expr, symbolic: SymbolicCheck | None, conditions: tuple[Expr, ...] = ()
) -> Verification:
    functions: Functions = {}
    if _needs_test_functions(a) or _needs_test_functions(b):
        # A derivative of an expression with y in it is left: keep y a
        # function and give it a concrete value.
        names = sorted(_unknown_functions(a) | _unknown_functions(b))
        functions = _test_functions(names, random.Random(seed_for(a, b) + 1))
    else:
        a, b = algebraic_view(a), algebraic_view(b)
    if a == b:
        return Verification(VStatus.PASSED, "identical")
    syms = _symbols(a, b)
    rng = random.Random(seed_for(a, b))
    conditions = _relevant(conditions, syms)

    if not functions:
        exact = _exact_check(a, b, syms, rng, conditions)
        if exact is not None:
            return exact

    with mpmath.workdps(DPS):
        agreed, failure = _numeric_check(a, b, syms, rng, functions, conditions)
    if failure is not None:
        return Verification(VStatus.FAILED, failure)
    if agreed < 3:
        return Verification(VStatus.UNKNOWN, f"only {agreed} valid sample points")
    method = f"{DPS}-digit evaluation at {agreed} points"
    if functions:
        method += " with test functions for " + ", ".join(sorted(functions))
    # SymPy cannot stand in for the test functions, so the numeric check is
    # the verdict there.
    if symbolic is not None and not functions and symbolic(a, b):
        return Verification(VStatus.PASSED, f"{method}; symbolic check")
    return Verification(VStatus.NUMERIC, method)


# -- equations -----------------------------------------------------------------
def _equations(
    a: Eq, b: Eq, symbolic: SymbolicCheck | None, conditions: tuple[Expr, ...] = ()
) -> Verification:
    lhs = equivalent(a.lhs, b.lhs, symbolic, conditions)
    if lhs.status != VStatus.FAILED:
        rhs = equivalent(a.rhs, b.rhs, symbolic, conditions)
        if rhs.status != VStatus.FAILED:
            worst = min(lhs.status, rhs.status, key=_ORDER.index)
            return Verification(worst, f"each side: {lhs.method}; {rhs.method}")
    ra, rb = sub(a.lhs, a.rhs), sub(b.lhs, b.rhs)
    diff = _expressions(ra, rb, symbolic, conditions)
    if diff.status != VStatus.FAILED:
        return Verification(diff.status, f"same difference of the sides; {diff.method}")
    swapped = _expressions(ra, neg(rb), symbolic, conditions)
    if swapped.status != VStatus.FAILED:
        return Verification(swapped.status, f"sides swapped; {swapped.method}")
    solved = _solved_for_unknown(a, b, symbolic, conditions)
    if solved is not None:
        return solved
    return Verification(VStatus.FAILED, f"the equations are not equivalent: {diff.method}")


def _solved_for_unknown(
    a: Eq, b: Eq, symbolic: SymbolicCheck | None, conditions: tuple[Expr, ...] = ()
) -> Verification | None:
    """``a`` is linear in ``u`` with a nonzero coefficient and ``b`` is
    ``u = R`` with ``R`` free of ``u``, where ``u = R`` satisfies ``a``."""
    u, value = algebraic_view(b.lhs), algebraic_view(b.rhs)
    if not isinstance(u, Sym) or value.contains(u):
        return None
    r = algebraic_view(sub(a.lhs, a.rhs))
    at0, at1 = substitute(r, {u: Int(0)}), substitute(r, {u: Int(1)})
    # Linear: r(t) = r(0) + t (r(1) - r(0)) for every t, with t a fresh
    # symbol the numeric check samples (a few fixed points would let a
    # cubic through).
    t = Sym(f"t({u.name})")
    line = add(at0, mul(t, sub(at1, at0)))
    linear = _expressions(substitute(r, {u: t}), line, symbolic, conditions)
    if linear.status == VStatus.FAILED:
        return None
    if _expressions(sub(at1, at0), Int(0), symbolic, conditions).status != VStatus.FAILED:
        return None  # the coefficient of u is zero: nothing to solve
    satisfied = _expressions(substitute(r, {u: value}), Int(0), symbolic, conditions)
    if satisfied.status == VStatus.FAILED:
        return Verification(
            VStatus.FAILED, f"the value does not satisfy the equation: {satisfied.method}"
        )
    worst = min(linear.status, satisfied.status, key=_ORDER.index)
    return Verification(worst, f"linear in {u.name}, solved for it; {satisfied.method}")


# -- unknown functions -----------------------------------------------------------
def algebraic_view(e: Expr) -> Expr:
    """``e`` with ``y(x)`` and its derivatives ``\frac{d^k y}{dx^k}`` as
    plain symbols named ``y(x)``, ``y'(x)``, ``y''(x)`` (names a user cannot
    write, so they never clash)."""
    atoms: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if isinstance(n, Derivative) and _is_atom(n.expr) and n.var in n.expr.children():
            atoms.setdefault(n, Sym(_atom_name(n.expr, n.order)))
        elif _is_atom(n):
            atoms.setdefault(n, Sym(_atom_name(n, 0)))
    return substitute(e, atoms)


def _needs_test_functions(e: Expr) -> bool:
    """True if a derivative (other than ``\\frac{d^k y}{dx^k}`` itself), an
    evaluation bar or a non-symbol argument involves an unknown function."""
    for _, n in e.walk():
        if isinstance(n, Derivative) and _is_atom(n.expr):
            continue
        if isinstance(n, (Derivative, At)) and _unknown_functions(n.expr):
            return True
        if isinstance(n, Apply) and n.fn not in KNOWN_FUNCTIONS and not _is_atom(n):
            return True
    return False


def _is_atom(n: Expr) -> bool:
    return (
        isinstance(n, Apply)
        and n.fn not in KNOWN_FUNCTIONS
        and bool(n.args)
        and all(isinstance(a, Sym) for a in n.args)
    )


def _atom_name(n: Expr, order: int) -> str:
    assert isinstance(n, Apply)
    args = ", ".join(a.name for a in n.args if isinstance(a, Sym))
    return f"{n.fn}{"'" * order}({args})"


def _unknown_functions(e: Expr) -> set[str]:
    return {n.fn for _, n in e.walk() if isinstance(n, Apply) and n.fn not in KNOWN_FUNCTIONS}


def _test_functions(names: list[str], rng: random.Random) -> Functions:
    """A smooth real function ``a + b t + c sin(d t + p)`` with seeded random
    rational coefficients for each name."""
    out: dict[str, Callable[[Mpc], Mpc]] = {}
    for name in names:
        a = Fraction(rng.randint(-8, 8), 4)
        b = Fraction(rng.choice([-1, 1]) * rng.randint(1, 8), 4)
        c = Fraction(rng.randint(2, 8), 4)
        d = Fraction(rng.randint(2, 8), 4)
        p = Fraction(rng.randint(0, 12), 4)
        out[name] = _smooth(a, b, c, d, p)
    return out


def _smooth(
    a: Fraction, b: Fraction, c: Fraction, d: Fraction, p: Fraction
) -> Callable[[Mpc], Mpc]:
    def f(t: Mpc) -> Mpc:
        return _mpq(a) + _mpq(b) * t + _mpq(c) * mpmath.sin(_mpq(d) * t + _mpq(p))

    return f


def _mpq(v: Fraction) -> Mpc:
    return mpmath.mpf(v.numerator) / v.denominator


def _exact_check(
    a: Expr,
    b: Expr,
    syms: tuple[Sym, ...],
    rng: random.Random,
    conditions: tuple[Expr, ...] = (),
) -> Verification | None:
    if _has_definite_integral(a) or _has_definite_integral(b):
        return None  # an integral has no exact value: quadrature decides
    points = 0
    both = BothSides(insides((a, b), syms))
    for i, scale in enumerate(_scales(conditions, a, b)):
        if i == MAX_DRAWS and points >= 3:
            break  # the usual points were enough
        if points >= SAMPLES and both.is_enough():
            break
        env = {s: _draw(rng, s) * scale for s in syms}
        if not _admissible(conditions, env):
            continue
        if points >= SAMPLES and not both.is_new(_as_mp(env)):
            continue
        va, vb = exact_value(a, env), exact_value(b, env)
        if va is None or vb is None:
            if points == 0 and _not_rational(a, b, env):
                return None  # not a rational function: use numeric evaluation
            continue
        if va != vb:
            pt = ", ".join(f"{s.name}={env[s]}" for s in syms)
            return Verification(
                VStatus.FAILED, f"exact values differ at {pt}: {_shown(va)} ≠ {_shown(vb)}"
            )
        points += 1
        if both.parts:
            both.add(_as_mp(env))
    return (
        None
        if points < 3
        else Verification(VStatus.PASSED, f"exact rational evaluation at {points} points")
    )


def _as_mp(env: Mapping[Sym, Fraction]) -> dict[Sym, mpmath.mpf]:
    return {s: mpmath.mpf(v.numerator) / v.denominator for s, v in env.items()}


def _shown(v: Fraction) -> str:
    """``v`` in a message; a number with very many digits by its size."""
    if max(v.numerator.bit_length(), v.denominator.bit_length()) <= 256:
        return str(v)
    return str(mpmath.nstr(mpmath.mpf(v.numerator) / v.denominator, 15))


def _not_rational(a: Expr, b: Expr, env: dict[Sym, Fraction]) -> bool:
    """True if a side cannot be evaluated exactly for structural reasons
    (functions, derivatives, roots) rather than a pole at this point."""
    with mpmath.workdps(30):
        mp_env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in env.items()}
        for e in (a, b):
            if exact_value(e, env) is None and mp_value(e, mp_env) is not None:
                return True
    return False


def _numeric_check(  # noqa: PLR0917 - one sampling loop
    a: Expr,
    b: Expr,
    syms: tuple[Sym, ...],
    rng: random.Random,
    functions: Functions,
    conditions: tuple[Expr, ...] = (),
) -> tuple[int, str | None]:
    agreed = 0
    real_problem = any(s.domain is not Domain.COMPLEX for s in syms)
    constant: tuple[Mpc | None, Mpc | None] | None = None
    # a quadrature value is certified to its tolerance already; repeating it
    # with more digits costs seconds and cannot turn a difference around
    recheck = not (_has_definite_integral(a) or _has_definite_integral(b))
    poles = _denominators(a, b)
    both = BothSides(insides((a, b), syms), syms)
    for i, scale in enumerate(_scales(conditions, a, b)):
        if i == MAX_DRAWS and agreed >= 3:
            break  # the usual points were enough
        if agreed >= SAMPLES and both.is_enough():
            break
        env_q = {s: _draw(rng, s) * scale for s in syms}
        if not _admissible(conditions, env_q) or _at_pole(poles, env_q):
            continue
        env = _as_mp(env_q)
        if agreed >= SAMPLES and not both.is_new(env):
            continue
        if syms or constant is None:
            va, vb = mp_value(a, env, functions), mp_value(b, env, functions)
            if not syms:
                constant = (va, vb)  # no symbols: every draw is the same point
        else:
            va, vb = constant
        if va is None or vb is None:
            if not syms:
                break
            continue
        pt = " at " + ", ".join(f"{s.name}={env_q[s]}" for s in syms) if syms else ""
        if real_problem and _is_real(va) != _is_real(vb):
            if _derivative_at_edge(a, b, env):
                continue
            # On a real problem a side that is real where the other is not
            # describes a different function there (docs/07 §1.4:
            # ln(x^2) is not 2 ln x for x < 0). Steps that restrict the
            # domain must state it as a condition.
            return agreed, f"one side is real and the other is not{pt}"
        if not _close(va, vb) and not (
            recheck and _close_at_higher_precision(a, b, env_q, functions)
        ):
            return agreed, (f"values differ{pt}: {mpmath.nstr(va, 15)} ≠ {mpmath.nstr(vb, 15)}")
        agreed += 1
        both.add(env)
    return agreed, None


def _denominators(*exprs: Expr) -> tuple[Expr, ...]:
    """The denominators in ``exprs`` (of fractions and negative powers)
    that are rational functions of the symbols, so exactly zero at some
    rational points; each once, in a fixed order."""
    found: dict[str, Expr] = {}
    for e in exprs:
        for _, n in e.walk():
            if isinstance(n, Frac):
                den = n.den
            elif isinstance(n, Pow) and (q := rational_value(n.exp)) is not None and q < 0:
                den = n.base
            else:
                continue
            for part in den.factors if isinstance(den, Mul) else (den,):
                inside = part.radicand if isinstance(part, Root) else part
                if rational_value(inside) is None and _rational_function(inside):
                    found.setdefault(canonical_key(inside), inside)
    return tuple(found[k] for k in sorted(found))


_RATIONAL_NODES = (Add, Mul, Neg, Frac, Pow, Int, Rat, Dec, Sym)


def _rational_function(e: Expr) -> bool:
    nodes = [n for _, n in e.walk()]
    return all(isinstance(n, _RATIONAL_NODES) for n in nodes) and all(
        rational_value(n.exp) is not None for n in nodes if isinstance(n, Pow)
    )


def _at_pole(denominators: tuple[Expr, ...], env_q: Mapping[Sym, Fraction]) -> bool:
    """True when one of ``denominators`` is exactly zero at the point."""
    return any(exact_value(d, env_q) == 0 for d in denominators)


def _derivative_at_edge(a: Expr, b: Expr, env: dict[Sym, mpmath.mpf]) -> bool:
    """A side differentiated numerically, at an endpoint of its real domain
    (``x = 1`` for ``\\frac{d}{dx}\\sqrt{1 - x^2}``): the difference
    quotient reaches outside the domain, so the point says nothing."""
    return any(
        any(isinstance(n, Derivative) for _, n in e.walk()) and _on_boundary(e, env) for e in (a, b)
    )


def _close(va: Mpc, vb: Mpc) -> bool:
    if mpmath.isinf(va) or mpmath.isinf(vb):
        return bool(va == vb)  # ∞ equals only ∞ (limits, divergent sums)
    scale = max(mpmath.mpf(1), abs(va), abs(vb))
    return bool(abs(va - vb) <= REL_TOL * scale)


def _close_at_higher_precision(
    a: Expr, b: Expr, env_q: dict[Sym, Fraction], functions: Functions
) -> bool:
    """Re-check a disagreement with more digits: rounding in huge values
    (``e^{e^{60}}``) shrinks as the precision grows, a real difference
    does not."""
    with mpmath.workdps(HIGH_DPS):
        env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in env_q.items()}
        va, vb = mp_value(a, env, functions), mp_value(b, env, functions)
        return va is not None and vb is not None and _close(va, vb)


def _is_real(v: Mpc) -> bool:
    return bool(abs(mpmath.im(v)) <= IMAG_TOL * max(mpmath.mpf(1), abs(v)))


# -- indefinite integrals ------------------------------------------------------------
def has_indefinite_integral(e: Expr) -> bool:
    """True if an indefinite ``Integral`` occurs anywhere in ``e``."""
    return any(isinstance(n, Integral) and n.lower is None for _, n in e.walk())


def derivative_view(e: Expr, x: Sym) -> Expr | None:
    r"""``\frac{d}{dx} e`` with every indefinite integral differentiated by
    the fundamental theorem (``\frac{d}{dx}\int f\,dx = f``) and the rest
    left as ``Derivative`` nodes, which the evaluator differentiates
    numerically. ``None`` where an indefinite integral sits somewhere this
    cannot see through (inside a function, times another factor that
    depends on ``x``)."""
    if not has_indefinite_integral(e):
        return Int(0) if e.free_of(x) else _without_open_integrals(e, x) or Derivative(e, x)
    if isinstance(e, Integral):
        return e.expr if e.lower is None and e.var == x else None
    if isinstance(e, Add):
        parts = [derivative_view(t, x) for t in e.terms]
        return None if any(p is None for p in parts) else add(*(p for p in parts if p is not None))
    if isinstance(e, Neg):
        inner = derivative_view(e.arg, x)
        return None if inner is None else neg(inner)
    if isinstance(e, Mul):
        moving = [i for i, f in enumerate(e.factors) if _depends(f, x)]
        if len(moving) != 1:
            return None
        i = moving[0]
        inner = derivative_view(e.factors[i], x)
        if inner is None:
            return None
        return mul(*e.factors[:i], inner, *e.factors[i + 1 :])
    if isinstance(e, Frac) and not _depends(e.den, x):
        inner = derivative_view(e.num, x)
        return None if inner is None else Frac(inner, e.den)
    if isinstance(e, At) and not has_indefinite_integral(e.point):
        # \frac{d}{dx} G(g(x)) = G'(g(x)) g'(x), with G' by this view in G's variable
        outer = derivative_view(e.expr, e.var)
        if outer is None:
            return None
        if e.point.free_of(x):
            return Int(0)
        return mul(At(outer, e.var, e.point), Derivative(e.point, x))
    return None


def _opened(e: Expr, x: Sym) -> Expr:
    from incal.verify.open_integrals import opened  # noqa: PLC0415 - imports this module

    return opened(e, x)


def _without_open_integrals(e: Expr, x: Sym) -> Expr | None:
    """The derivative of ``\\int_a^x f(t)\\,dt`` is ``f(x)``; numbers would need the value
    of the integral at many places."""
    if any(isinstance(n, Integral) and n.upper == x for _, n in e.walk()):
        from incal.verify.intervals import (  # noqa: PLC0415 - not needed for most answers
            UnsupportedError,
            derivative,
        )

        try:
            return derivative(e, x)
        except UnsupportedError:
            return None
    return None


def _depends(e: Expr, x: Sym) -> bool:
    return not e.free_of(x) or has_indefinite_integral(e)


def equivalent_up_to_constant(
    a: Expr,
    b: Expr,
    x: Sym,
    symbolic: SymbolicCheck | None = None,
    conditions: tuple[Expr, ...] = (),
) -> Verification:
    """Check that ``a`` and ``b`` differ by a constant (in ``x``): their
    derivatives agree wherever the derivative of ``a`` is real, and a side
    without indefinite integrals is real there too (see the module
    docstring)."""
    if a == b:
        return Verification(VStatus.PASSED, "identical")
    da, db = derivative_view(a, x), derivative_view(b, x)
    if da is None or db is None:
        return Verification(VStatus.UNKNOWN, "cannot differentiate an indefinite integral here")
    sides = tuple(_opened(e, x) for e in (a, b) if not has_indefinite_integral(e))
    syms = tuple(
        sorted(
            {*_symbols(da, db), *(s for e in sides for s in e.free_symbols())},
            key=lambda s: (s.name, s.domain.value),
        )
    )
    seed = seed_for(a, b)
    relevant = _relevant(conditions, syms)
    complex_values = False
    with mpmath.workdps(DPS):
        # with i in it, the wide search comes first: it settles most cases in fewer places
        nowhere = _nowhere_real(da, syms, seed, relevant)
        agreed, failure = _derivative_check(
            da, db, sides, syms, random.Random(seed), relevant, few=nowhere
        )
        if failure is None and agreed == 0 and nowhere:
            complex_values = True
            agreed, failure = _derivative_check(
                da, db, sides, syms, random.Random(seed), relevant, complex_values=True
            )
    if failure is not None:
        return Verification(VStatus.FAILED, failure)
    if agreed < 3:
        return Verification(VStatus.UNKNOWN, f"only {agreed} valid sample points")
    method = f"derivatives agree: {DPS}-digit evaluation at {agreed} points"
    if complex_values:
        method += " (complex values: the integrand is real nowhere)"
    if symbolic is not None and symbolic(da, db):
        return Verification(VStatus.PASSED, f"{method}; symbolic check")
    return Verification(VStatus.NUMERIC, method)


def antiderivative(
    integrand: Expr,
    candidate: Expr,
    x: Sym,
    symbolic: SymbolicCheck | None = None,
    conditions: tuple[Expr, ...] = (),
) -> Verification:
    """Check that ``candidate`` is an antiderivative of ``integrand`` in
    ``x`` (real wherever the integrand is real; docs/13 §3.5)."""
    return equivalent_up_to_constant(Integral(integrand, x), candidate, x, symbolic, conditions)


def _derivative_check(  # noqa: PLR0917 - one sampling loop
    da: Expr,
    db: Expr,
    sides: tuple[Expr, ...],
    syms: tuple[Sym, ...],
    rng: random.Random,
    conditions: tuple[Expr, ...] = (),
    *,
    complex_values: bool = False,
    few: bool = False,
) -> tuple[int, str | None]:
    """``few``: a wide search found no real value; look at :data:`FEW_DRAWS` usual places,
    and at all of them only when one of these is real"""
    agreed = 0
    real_problem = not complex_values and any(s.domain is not Domain.COMPLEX for s in syms)
    edges = may_have_edges(da)
    poles = _denominators(da, db, *sides)
    both = BothSides(insides((da, db, *sides), syms), syms)
    for i, scale in enumerate(_scales(conditions, da, db, wider=real_problem)):
        if i == MAX_DRAWS and agreed >= 3:
            break  # the usual points were enough
        if agreed >= SAMPLES and both.is_enough():
            break
        env_q = {s: _draw(rng, s) * scale for s in syms}
        if not _admissible(conditions, env_q) or _at_pole(poles, env_q):
            continue
        env = _as_mp(env_q)
        if agreed >= SAMPLES and not both.is_new(env):
            continue
        va = mp_value(da, env)
        if va is None or (real_problem and not _is_real(va)):
            continue  # only where the integrand is real (docs/13 §3.5)
        if real_problem and edges and _on_boundary(da, env):
            continue  # x = -1 for \\sqrt{1 - x^2}: no real neighbourhood to differentiate in
        vb = mp_value(db, env)
        if vb is None:
            continue
        pt = ", ".join(f"{s.name}={env_q[s]}" for s in syms)
        if real_problem and not _is_real(vb):
            return agreed, f"the derivative is not real at {pt}, where the integrand is"
        for side in sides:
            v = mp_value(side, env)
            if real_problem and v is not None and not _is_real(v):
                return agreed, f"the antiderivative is not real at {pt}, where the integrand is"
        if not _close(va, vb) and not _close_at_higher_precision(da, db, env_q, {}):
            return agreed, (
                f"derivatives differ at {pt}: {mpmath.nstr(va, 15)} ≠ {mpmath.nstr(vb, 15)}"
            )
        agreed += 1
        both.add(env)
    if real_problem and sides and agreed:
        failure = _realness_sweep(da, sides, syms, rng, conditions)
        if failure is not None:
            return agreed, failure
    return agreed, None


FEW_DRAWS = 24

NOWHERE_REAL_POINTS = 12
"""An integrand with ``i`` in it counts as real nowhere when it has a
value at this many points of a wide search, and is real at none."""

_TOO_LARGE_TO_JUDGE = mpmath.mpf(10) ** 15
"""Above this size the search skips a value: next to its real part its
imaginary part can fall below the relative tolerance of :func:`_is_real`
(``(1 + i\\sinh 88)^2`` is about ``-6.8\\cdot 10^{75} + 1.7\\cdot 10^{38} i``)."""


def _nowhere_real(da: Expr, syms: tuple[Sym, ...], seed: int, conditions: tuple[Expr, ...]) -> bool:
    if not any(s.domain is not Domain.COMPLEX for s in syms):
        return False
    if not any(isinstance(n, Const) and n.kind is ConstKind.I for _, n in da.walk()):
        return False  # without i, a narrow real interval could be missed
    rng = random.Random(seed ^ 0x5EA4C4)  # its own points: the check's stay as they were
    valued = 0
    for i in range(MAX_DRAWS):
        scale = WIDE_SCALES[i % len(WIDE_SCALES)]
        env_q = {s: _draw(rng, s) * scale for s in syms}
        if not _admissible(conditions, env_q):
            continue
        env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in env_q.items()}
        va = mp_value(da, env)
        if va is None or abs(va) > _TOO_LARGE_TO_JUDGE:
            continue
        if _is_real(va) and not _on_boundary(da, env):
            return False  # real here and next to here
        valued += 1
    return valued >= NOWHERE_REAL_POINTS


REALNESS_SWEEP = 24
"""Extra points where only realness is checked: an answer such as
``\\ln(x - 1) - \\ln(x + 2)`` is real for ``x > 1`` and ``x < -2`` but not
in between, and a few sample points can miss that interval."""


WIDE_SCALES = (1, 4, 16)
"""The realness sweep also draws from ``[-16, 16]`` and ``[-64, 64]``: an
answer can stop being real far from the derivative check's points
(``(x + 4)^{1/3}`` below ``-4``, where ``x\\sqrt[3]{x + 4}`` is real)."""


def _realness_sweep(
    da: Expr,
    sides: tuple[Expr, ...],
    syms: tuple[Sym, ...],
    rng: random.Random,
    conditions: tuple[Expr, ...],
) -> str | None:
    checked = 0
    edges = may_have_edges(da)
    for i in range(MAX_DRAWS):
        scale = WIDE_SCALES[i % len(WIDE_SCALES)]
        env_q = {s: _draw(rng, s) * scale for s in syms}
        if not _admissible(conditions, env_q):
            continue
        env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in env_q.items()}
        va = mp_value(da, env)
        if va is None or not _is_real(va) or (edges and _on_boundary(da, env)):
            continue
        for side in sides:
            v = mp_value(side, env)
            if v is not None and not _is_real(v):
                pt = ", ".join(f"{s.name}={env_q[s]}" for s in syms)
                return f"the antiderivative is not real at {pt}, where the integrand is"
        checked += 1
        if checked == REALNESS_SWEEP:
            break
    return None


_NEIGHBOUR = mpmath.mpf(10) ** -12


def _positive_constant(e: Expr) -> bool:
    """``e``, ``π`` or a positive rational: real to every real power."""
    if isinstance(e, Const):
        return e.kind in (ConstKind.E, ConstKind.PI, ConstKind.EULER)
    value = rational_value(e)
    return value is not None and value > 0


def _log_of_abs(n: Apply) -> bool:
    """``\\ln|u|`` or ``\\log_b|u|`` with a number ``b``."""
    if n.fn not in ("ln", "log"):
        return False
    u = n.args[-1]
    base_ok = n.fn == "ln" or rational_value(n.args[0]) is not None
    return base_ok and isinstance(u, Apply) and u.fn == "abs"


REAL_WHERE_DEFINED = frozenset(
    {
        "sin", "cos", "tan", "cot", "sec", "csc", "arctan", "arccot",
        "sinh", "cosh", "tanh", "coth", "sech", "csch", "arsinh", "exp", "abs",
        "digamma", "zeta",
    }
)  # fmt: skip
"""Functions that are real at every real point where they are defined
(``ψ`` has poles at ``0, -1, -2, …`` and is real everywhere else).

Every other special function can stop being real next to a real point
where it is real, so it is not listed: ``F(φ|m)``, ``E(φ|m)`` and
``Π(n; φ|m)`` where ``m\\sin^2 φ`` (or ``n\\sin^2 φ``) passes 1, ``K(m)``
and ``E(m)`` at ``m = 1``, ``{}_2F_1(a, b; c; z)`` at ``z = 1``,
``Γ(a, x)`` and ``E_n(x)`` at ``x = 0`` (non-integer ``a`` or ``n``).
``ψ^{(n)}(x)`` is left out because its order can be any expression."""


def may_have_edges(e: Expr) -> bool:
    """Whether ``e`` may stop being real right next to a real point where it
    is real (an endpoint of its real domain, as ``x = -1`` for
    ``\\sqrt{1 - x^2}``, or an isolated real point, as ``x = 0`` for
    ``\\frac{1}{1 + i\\tan x}``). Without even roots, non-integer or symbolic
    powers, logarithms (but ``\\ln|u|``), other inverse functions, the
    imaginary unit, integrals or limits it cannot: it is then real wherever
    it is defined, and :func:`_on_boundary` (numeric derivatives at every
    sample point) is skipped."""
    for _, n in e.walk():
        if isinstance(n, Const) and n.kind is ConstKind.I:
            return True
        if isinstance(n, Apply) and n.fn not in REAL_WHERE_DEFINED and not _log_of_abs(n):
            return True
        if isinstance(n, Root):
            index = rational_value(n.index)
            if index is None or index.denominator != 1 or index.numerator % 2 == 0:
                return True
        if isinstance(n, Pow) and not _positive_constant(n.base):
            q = rational_value(n.exp)
            if q is None or q.denominator != 1:
                return True
        if isinstance(n, (Integral, Limit, At, Bounds)):
            return True
    return False


def _on_boundary(e: Expr, env: dict[Sym, mpmath.mpf]) -> bool:
    """True when ``e`` is not real (or undefined) arbitrarily close to the
    point on one side: an endpoint of its real domain."""
    for s, value in env.items():
        for sign in (1, -1):
            moved = dict(env)
            moved[s] = value + sign * _NEIGHBOUR * max(1, abs(value))
            v = mp_value(e, moved)
            if v is None or not _is_real(v) or _is_small_but_not_real(v):
                return True
    return False


def _is_small_but_not_real(v: Mpc) -> bool:
    """``(-10^{-12})^{\\frac{5}{2}} = 10^{-30}i``: compared with 1 the part with ``i`` is
    nothing, compared with the value it is all of it."""
    part = abs(mpmath.im(v))
    return bool(part > IMAG_TOL * abs(v) and part > mpmath.mpf(10) ** (5 - DPS))


# -- steps -----------------------------------------------------------------------------
def step_equivalence(
    step: Step,
    symbolic: SymbolicCheck | None = None,
    conditions: tuple[Expr, ...] = (),
    unknown: Sym | None = None,
    unknowns: tuple[Sym, ...] = (),
) -> Verification:
    """The check a step states: ``before ≡ after`` (up to a constant where
    indefinite integrals occur), with the step's new variables replaced by
    their values, where the step's conditions (and ``conditions``) hold.
    A step that says a limit does not exist and names sequences in its
    bindings is checked along them (:func:`.limits.witnessed_no_limit`).
    With an ``unknown``, a step on statements (equations, ``and``/``or``)
    states that both sides have the same real solutions in it
    (:mod:`.relations`, ADR-0017); with the ``unknowns`` of a system, the
    same real solutions in all of them (:mod:`.systems`)."""
    if isinstance(step.before, Limit) and is_no_limit(step.after) and step.bindings:
        return witnessed_no_limit(step.before, step.bindings)
    before = _with_bindings(step.before, step.bindings)
    after = _with_bindings(step.after, step.bindings)
    where = (*conditions, *step.conditions_added)
    values = value_step(before, after, (*unknowns, *([unknown] if unknown else [])))
    if values is not None:
        return values  # the arithmetic of a numerical method (ADR-0017 §9)
    if (unknown is not None or unknowns) and (is_statement(before) or is_statement(after)):

        def compare(a: Expr, b: Expr, at: tuple[Expr, ...]) -> Verification:
            return equivalent(a, b, symbolic, at)

        if unknowns:
            return same_system_solutions(before, after, unknowns, compare, where)
        assert unknown is not None
        return same_solutions(before, after, unknown, compare, where)
    x = _integration_variable(step.before, step.after, step.bindings)
    if x is not None:
        return equivalent_up_to_constant(before, after, x, symbolic, where)
    return equivalent(before, after, symbolic, where)


def _with_bindings(e: Expr, bindings: tuple[tuple[str, Expr], ...]) -> Expr:
    """``e`` with each bound name ``u`` that occurs in it evaluated at its
    value: ``At(e, u, value)``."""
    for name, value in bindings:
        for s in e.free_symbols():
            if s.name == name:
                e = At(e, s, value)
    return e


def _integration_variable(
    before: Expr, after: Expr, bindings: tuple[tuple[str, Expr], ...]
) -> Sym | None:
    """The variable of the indefinite integrals of a step (not one of its
    new variables), or ``None`` when there are none."""
    names = {name for name, _ in bindings}
    found = False
    for side in (before, after):
        for _, n in side.walk():
            if isinstance(n, Integral) and n.lower is None:
                found = True
                if n.var.name not in names:
                    return n.var
    if not found:
        return None
    values = [s for _, v in bindings for s in v.free_symbols()]
    return values[0] if values else None


_BY_RECURRENCE: Final = "sum.recurrence"
"""A step with its own checks (:mod:`~.telescoping_steps`)."""


def verify_step(
    step: Step,
    symbolic: SymbolicCheck | None = None,
    conditions: tuple[Expr, ...] = (),
    unknown: Sym | None = None,
    unknowns: tuple[Sym, ...] = (),
) -> Step:
    """Attach verification to a step and, recursively, to its children,
    checking only where ``conditions`` hold. A check derivation (a child of
    kind ``check``) that does not verify in full is dropped: the step it
    checks stands on its own verification. Steps on statements are checked
    for the same solutions in ``unknown``, or in the ``unknowns`` of a
    system (:func:`step_equivalence`)."""
    if step.rule_id == _BY_RECURRENCE:
        from incal.verify.telescoping_steps import verify_sum_step  # noqa: PLC0415 - cycle

        return verify_sum_step(step, conditions, symbolic)
    verified = (verify_step(c, symbolic, conditions, unknown, unknowns) for c in step.children)
    children = tuple(c for c in verified if c.kind is not StepKind.CHECK or _all_verified(c))
    v = step_equivalence(step, symbolic, conditions, unknown, unknowns)
    if v.status is VStatus.UNKNOWN:
        v = _by_its_steps(step, children) or v
    return replace(step, children=children, verification=v)


def _all_verified(step: Step) -> bool:
    """Every step of the subtree passed or agrees numerically."""
    ok = (VStatus.PASSED, VStatus.NUMERIC)
    return all(s.verification is not None and s.verification.status in ok for s in step.walk())


def _by_its_steps(step: Step, children: tuple[Step, ...]) -> Verification | None:
    """The step holds when its sub-steps lead from its left side to its
    right side (where the step is shown inside a larger expression: from
    the part it changes) and every one of them is verified."""
    if not children:
        return None
    ends = [(step.before, step.after)]
    if len(step.focus_before) == 1 and step.focus_before == step.focus_after:
        (path,) = step.focus_before
        try:
            local = (step.before.at(path), step.after.at(path))
        except IndexError:
            local = None
        if local is not None and step.before.replace_at(path, local[1]) == step.after:
            ends.append(local)
    children = tuple(c for c in children if c.kind is not StepKind.CHECK)
    if not children:
        return None
    chained = all(c.after == d.before for c, d in pairwise(children))
    if not chained or (children[0].before, children[-1].after) not in ends:
        return None
    statuses = [c.verification.status if c.verification else VStatus.UNKNOWN for c in children]
    if any(st not in (VStatus.PASSED, VStatus.NUMERIC) for st in statuses):
        return None
    worst = min(statuses, key=_ORDER.index)
    return Verification(worst, "follows from its steps, each verified")


def verify_derivation(
    d: Derivation,
    symbolic: SymbolicCheck | None = None,
    unknown: Sym | None = None,
    unknowns: tuple[Sym, ...] = (),
    given: tuple[Expr, ...] = (),
) -> Derivation:
    """Verify every step of a derivation. The solution holds under the
    conditions its steps state (docs/05 §7), so every step is checked where
    all of them hold. ``unknown`` is the unknown of an equation, and
    ``unknowns`` those of a system. ``given`` are conditions on the letters that
    the question or its answer states."""
    where = tuple(dict.fromkeys((*given, *derivation_conditions(d.steps))))
    return replace(
        d, steps=tuple(verify_step(s, symbolic, where, unknown, unknowns) for s in d.steps)
    )


def derivation_conditions(steps: tuple[Step, ...]) -> tuple[Expr, ...]:
    """The conditions stated by any step, without repeats, in order. A sum that is
    found by its recurrence states what it needs itself: ``n \\ge 1`` for a
    product in its steps is not a condition for the sum."""
    return tuple(dict.fromkeys(c for top in steps for c in _stated_in(top)))


def _stated_in(step: Step) -> Iterator[Expr]:
    yield from step.conditions_added
    if step.rule_id != _BY_RECURRENCE:
        for c in step.children:
            if c.kind is not StepKind.CHECK:
                yield from _stated_in(c)


# -- conditions ------------------------------------------------------------------------
_RELATIONS = (Gt, Ge, Lt, Le)
"""Conditions that restrict sample points (``x ≠ 0`` excludes a set of
measure zero, which random points miss anyway)."""


def _relevant(conditions: tuple[Expr, ...], syms: tuple[Sym, ...]) -> tuple[Expr, ...]:
    """The inequalities among ``conditions`` that only involve ``syms`` and
    can be evaluated (no unknown functions or derivatives)."""
    names = set(syms)
    return tuple(
        c
        for c in conditions
        if isinstance(c, _RELATIONS)
        and c.free_symbols()
        and set(c.free_symbols()) <= names
        and not _unknown_functions(c)
        and not any(isinstance(n, (Derivative, Integral, At, Bounds)) for _, n in c.walk())
    )


def conditions_hold(conditions: tuple[Expr, ...], point: Mapping[Sym, Fraction]) -> bool:
    """True if every condition holds at the exact ``point``: inequalities
    strictly, ``u ≠ v`` where both sides are real and differ (a condition
    that cannot be evaluated there fails)."""
    env = dict(point)
    unequal = [c for c in conditions if isinstance(c, Ne)]
    others = tuple(c for c in conditions if not isinstance(c, Ne))
    return _admissible(others, env) and all(_differ(c, env) for c in unequal)


def _differ(c: Ne, env_q: dict[Sym, Fraction]) -> bool:
    """``c.lhs ≠ c.rhs`` at the exact point (exactly for rational values)."""
    lq, rq = exact_value(c.lhs, env_q), exact_value(c.rhs, env_q)
    if lq is not None and rq is not None:
        return lq != rq
    with mpmath.workdps(30):
        env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in env_q.items()}
        lhs, rhs = mp_value(c.lhs, env), mp_value(c.rhs, env)
        if lhs is None or rhs is None or not _is_real(lhs) or not _is_real(rhs):
            return False
        return bool(mpmath.re(lhs) != mpmath.re(rhs))


def _admissible(conditions: tuple[Expr, ...], env_q: dict[Sym, Fraction]) -> bool:
    """True if every condition holds at the point (strictly, with real
    values on both sides)."""
    if not conditions:
        return True
    with mpmath.workdps(30):
        env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in env_q.items()}
        for c in conditions:
            assert isinstance(c, _RELATIONS)
            lhs, rhs = mp_value(c.lhs, env), mp_value(c.rhs, env)
            if lhs is None or rhs is None or not _is_real(lhs) or not _is_real(rhs):
                return False
            lv, rv = mpmath.re(lhs), mpmath.re(rhs)
            holds = {Gt: lv > rv, Ge: lv >= rv, Lt: lv < rv, Le: lv <= rv}[type(c)]
            if not holds:
                return False
    return True


def worst_status(steps: tuple[Step, ...]) -> VStatus:
    """The weakest status among all steps of the solution (failed < unknown
    < numeric < passed; check derivations are kept only where they verify)."""
    worst = VStatus.PASSED
    for top in steps:
        for s in top.walk_solution():
            st = s.verification.status if s.verification else VStatus.UNKNOWN
            if _ORDER.index(st) < _ORDER.index(worst):
                worst = st
    return worst
