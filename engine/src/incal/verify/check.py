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
"""

from __future__ import annotations

import hashlib
import random
from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.nodes import Domain, Expr, Sym
from incal.ir.normal import canonical_key
from incal.verify.evaluate import Mpc, exact_value, mp_value

SAMPLES = 6
MAX_DRAWS = 80
DPS = 50
HIGH_DPS = 150
REL_TOL = mpmath.mpf(10) ** -25
IMAG_TOL = mpmath.mpf(10) ** -30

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
    """Check ``a ≡ b`` as functions of their free symbols."""
    if a == b:
        return Verification(VStatus.PASSED, "identical")
    syms = _symbols(a, b)
    rng = random.Random(seed_for(a, b))

    exact = _exact_check(a, b, syms, rng)
    if exact is not None:
        return exact

    with mpmath.workdps(DPS):
        agreed, failure = _numeric_check(a, b, syms, rng)
    if failure is not None:
        return Verification(VStatus.FAILED, failure)
    if agreed < 3:
        return Verification(VStatus.UNKNOWN, f"only {agreed} valid sample points")
    method = f"{DPS}-digit evaluation at {agreed} points"
    if symbolic is not None and symbolic(a, b):
        return Verification(VStatus.PASSED, f"{method}; symbolic check")
    return Verification(VStatus.NUMERIC, method)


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
    a: Expr, b: Expr, syms: tuple[Sym, ...], rng: random.Random
) -> tuple[int, str | None]:
    agreed = 0
    real_problem = any(s.domain is not Domain.COMPLEX for s in syms)
    for _ in range(MAX_DRAWS):
        env_q = {s: _draw(rng, s) for s in syms}
        env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in env_q.items()}
        va, vb = mp_value(a, env), mp_value(b, env)
        if va is None or vb is None:
            continue
        pt = ", ".join(f"{s.name}={env_q[s]}" for s in syms)
        if real_problem and _is_real(va) != _is_real(vb):
            # On a real problem a side that is real where the other is not
            # describes a different function there (docs/07 §1.4:
            # ln(x^2) is not 2 ln x for x < 0). Steps that restrict the
            # domain must state it as a condition.
            return agreed, f"one side is real and the other is not at {pt}"
        if not _close(va, vb) and not _close_at_higher_precision(a, b, env_q):
            return agreed, (f"values differ at {pt}: {mpmath.nstr(va, 15)} ≠ {mpmath.nstr(vb, 15)}")
        agreed += 1
        if agreed == SAMPLES:
            break
    return agreed, None


def _close(va: Mpc, vb: Mpc) -> bool:
    scale = max(mpmath.mpf(1), abs(va), abs(vb))
    return bool(abs(va - vb) <= REL_TOL * scale)


def _close_at_higher_precision(a: Expr, b: Expr, env_q: dict[Sym, Fraction]) -> bool:
    """Re-check a disagreement with more digits: rounding in huge values
    (``e^{e^{60}}``) shrinks as the precision grows, a real difference
    does not."""
    with mpmath.workdps(HIGH_DPS):
        env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in env_q.items()}
        va, vb = mp_value(a, env), mp_value(b, env)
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
    order = [VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED]
    worst = VStatus.PASSED
    for top in steps:
        for s in top.walk():
            st = s.verification.status if s.verification else VStatus.UNKNOWN
            if order.index(st) < order.index(worst):
                worst = st
    return worst
