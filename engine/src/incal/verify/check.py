"""Checking that two expressions are equal, and verifying derivations
(docs/07 §1).

Layers, cheapest first:

1. exact evaluation at random rational points (Schwartz–Zippel) → ``passed``;
2. 50-digit evaluation at random points → ``numeric``;
3. an optional symbolic check (from :mod:`incal.oracle`) can upgrade a
   numeric agreement to ``passed``. It is never the only check.

Points are **exact rationals** chosen by a generator seeded from the two
expressions, so results are deterministic and independent of check order.
Points where either side is undefined or non-real (for real symbols) are
skipped and re-drawn.

**Equations** are equal when their sides are equal one by one, when
``lhs − rhs`` is the same expression (moving terms across), or, for a step
that solves for an unknown ``u`` (``… = … → u = R``), when the first
equation is linear in ``u`` with a coefficient that is not zero and ``u = R``
satisfies it.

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
from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, mul, neg, sub
from incal.ir.nodes import Apply, At, Derivative, Domain, Eq, Expr, Int, Sym
from incal.ir.normal import canonical_key
from incal.ir.subst import substitute
from incal.verify.evaluate import KNOWN_FUNCTIONS, Functions, Mpc, exact_value, mp_value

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
    if sym.domain in (Domain.POSITIVE,):
        return Fraction(p, q)
    if sym.domain in (Domain.INTEGER, Domain.NATURAL):
        return Fraction(rng.randint(1, 12))
    return Fraction(p if rng.random() < 0.6 else -p, q)


def _symbols(a: Expr, b: Expr) -> tuple[Sym, ...]:
    found = {s for e in (a, b) for s in e.free_symbols()}
    return tuple(sorted(found, key=lambda s: (s.name, s.domain.value)))


def equivalent(a: Expr, b: Expr, symbolic: SymbolicCheck | None = None) -> Verification:
    """Check ``a ≡ b`` as functions of their free symbols (for equations:
    that they have the same solutions, see the module docstring)."""
    if a == b:
        return Verification(VStatus.PASSED, "identical")
    if isinstance(a, Eq) and isinstance(b, Eq):
        return _equations(a, b, symbolic)
    if isinstance(a, Eq) or isinstance(b, Eq):
        return Verification(VStatus.FAILED, "an equation cannot equal an expression")
    return _expressions(a, b, symbolic)


def _expressions(a: Expr, b: Expr, symbolic: SymbolicCheck | None) -> Verification:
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

    if not functions:
        exact = _exact_check(a, b, syms, rng)
        if exact is not None:
            return exact

    with mpmath.workdps(DPS):
        agreed, failure = _numeric_check(a, b, syms, rng, functions)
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
def _equations(a: Eq, b: Eq, symbolic: SymbolicCheck | None) -> Verification:
    lhs = equivalent(a.lhs, b.lhs, symbolic)
    if lhs.status != VStatus.FAILED:
        rhs = equivalent(a.rhs, b.rhs, symbolic)
        if rhs.status != VStatus.FAILED:
            worst = min(lhs.status, rhs.status, key=_ORDER.index)
            return Verification(worst, f"each side: {lhs.method}; {rhs.method}")
    ra, rb = sub(a.lhs, a.rhs), sub(b.lhs, b.rhs)
    diff = _expressions(ra, rb, symbolic)
    if diff.status != VStatus.FAILED:
        return Verification(diff.status, f"same difference of the sides; {diff.method}")
    swapped = _expressions(ra, neg(rb), symbolic)
    if swapped.status != VStatus.FAILED:
        return Verification(swapped.status, f"sides swapped; {swapped.method}")
    solved = _solved_for_unknown(a, b, symbolic)
    if solved is not None:
        return solved
    return Verification(VStatus.FAILED, f"the equations are not equivalent: {diff.method}")


def _solved_for_unknown(a: Eq, b: Eq, symbolic: SymbolicCheck | None) -> Verification | None:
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
    linear = _expressions(substitute(r, {u: t}), line, symbolic)
    if linear.status == VStatus.FAILED:
        return None
    if _expressions(sub(at1, at0), Int(0), symbolic).status != VStatus.FAILED:
        return None  # the coefficient of u is zero: nothing to solve
    satisfied = _expressions(substitute(r, {u: value}), Int(0), symbolic)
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
    a: Expr, b: Expr, syms: tuple[Sym, ...], rng: random.Random
) -> Verification | None:
    points = 0
    for _ in range(MAX_DRAWS):
        env = {s: _draw(rng, s) for s in syms}
        va, vb = exact_value(a, env), exact_value(b, env)
        if va is None or vb is None:
            if points == 0 and _not_rational(a, b, env):
                return None  # not a rational function: use numeric evaluation
            continue
        if va != vb:
            pt = ", ".join(f"{s.name}={env[s]}" for s in syms)
            return Verification(VStatus.FAILED, f"exact values differ at {pt}: {va} ≠ {vb}")
        points += 1
        if points == SAMPLES:
            return Verification(VStatus.PASSED, f"exact rational evaluation at {points} points")
    return (
        None
        if points < 3
        else Verification(VStatus.PASSED, f"exact rational evaluation at {points} points")
    )


def _not_rational(a: Expr, b: Expr, env: dict[Sym, Fraction]) -> bool:
    """True if a side cannot be evaluated exactly for structural reasons
    (functions, derivatives, roots) rather than a pole at this point."""
    with mpmath.workdps(30):
        mp_env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in env.items()}
        for e in (a, b):
            if exact_value(e, env) is None and mp_value(e, mp_env) is not None:
                return True
    return False


def _numeric_check(
    a: Expr, b: Expr, syms: tuple[Sym, ...], rng: random.Random, functions: Functions
) -> tuple[int, str | None]:
    agreed = 0
    real_problem = any(s.domain is not Domain.COMPLEX for s in syms)
    for _ in range(MAX_DRAWS):
        env_q = {s: _draw(rng, s) for s in syms}
        env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in env_q.items()}
        va, vb = mp_value(a, env, functions), mp_value(b, env, functions)
        if va is None or vb is None:
            continue
        pt = ", ".join(f"{s.name}={env_q[s]}" for s in syms)
        if real_problem and _is_real(va) != _is_real(vb):
            # On a real problem a side that is real where the other is not
            # describes a different function there (docs/07 §1.4:
            # ln(x^2) is not 2 ln x for x < 0). Steps that restrict the
            # domain must state it as a condition.
            return agreed, f"one side is real and the other is not at {pt}"
        if not _close(va, vb) and not _close_at_higher_precision(a, b, env_q, functions):
            return agreed, (f"values differ at {pt}: {mpmath.nstr(va, 15)} ≠ {mpmath.nstr(vb, 15)}")
        agreed += 1
        if agreed == SAMPLES:
            break
    return agreed, None


def _close(va: Mpc, vb: Mpc) -> bool:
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


def verify_step(step: Step, symbolic: SymbolicCheck | None = None) -> Step:
    """Attach verification to a step and, recursively, to its children."""
    children = tuple(verify_step(c, symbolic) for c in step.children)
    v = equivalent(step.before, step.after, symbolic)
    return replace(step, children=children, verification=v)


def verify_derivation(d: Derivation, symbolic: SymbolicCheck | None = None) -> Derivation:
    """Verify every step of a derivation (and the derivation as a whole is
    the chain of its steps)."""
    return replace(d, steps=tuple(verify_step(s, symbolic) for s in d.steps))


def worst_status(steps: tuple[Step, ...]) -> VStatus:
    """The weakest status among all steps (failed < unknown < numeric < passed)."""
    worst = VStatus.PASSED
    for top in steps:
        for s in top.walk():
            st = s.verification.status if s.verification else VStatus.UNKNOWN
            if _ORDER.index(st) < _ORDER.index(worst):
                worst = st
    return worst
