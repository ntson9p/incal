r"""``T(n) = 2T(\frac{n}{2}) + n`` for ``n = 2^m`` (P5.7): the running time of an
algorithm that divides its input.

``t_m = T(2^m)`` has the recurrence ``t_m = 2t_{m-1} + 2^m`` with constant
coefficients. Its formula is written in ``n`` again: ``2^m = n``, ``m = \log_2 n``
and ``3^m = n^{\log_2 3}``.
"""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
from math import gcd
from typing import Final

from incal.algebra.factorials import shifted
from incal.core.rules import Context
from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Domain, Eq, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.sequences import elements
from incal.ir.subst import substitute
from incal.solvers.recurrences.common import (
    Names,
    RecurrenceError,
    Solution,
    Solve,
    fact,
    flat,
    formula,
    inner_problem,
    problem_of,
    times,
    worked,
)
from incal.solvers.recurrences.exact import expression
from incal.verify.constants import UndecidedError, UnsupportedError, inverse, logarithm, of
from incal.verify.exponential_polynomials import ExpPoly, read
from incal.verify.recurrences import Initial, Recurrence, product

MAX_DEPTH: Final = 20


def solve_halving(rec: Recurrence, names: Names, ctx: Context, solve: Solve) -> Solution | None:
    """Steps to the formula for the powers of the base, or ``None``."""
    (eq,) = rec.equations
    (name,) = rec.names
    b = rec.base
    first = _exponent(Fraction(rec.start), b)
    if first is None:
        raise RecurrenceError("recurrence-power-start", base=Int(b))
    m = Sym(names.new("m k j"), Domain.INTEGER)
    new = names.new("t u s v")
    here = replace(rec, n=m, base=1, call=False, start=first)
    put: dict[Expr, Expr] = {}
    for e in elements(eq):
        depth = _depth(e.args[0], rec.n, b)
        if depth is None:
            return None
        put[e] = here.element(new, shifted(m, -depth))
    if min(_depth(e.args[0], rec.n, b) or 0 for e in elements(eq)) != 0:
        return None
    sides = []
    for side in (eq.lhs, eq.rhs):
        found = in_powers(substitute(side, put), rec.n, m, b)
        if found is None:
            return None
        sides.append(found)
    given = [Initial(new, first, i.value) for i in rec.initial]
    inner = inner_problem(here, [Eq(sides[0], sides[1])], given)
    solved = solve(inner, names, ctx)
    if solved is None:
        return None
    n = Eq(rec.n, Pow(Int(b), m))
    value = formula(here, new, solved.formulas[new])
    back = in_n(solved.formulas[new], rec.n, m, b)
    if back is None:
        return None
    meaning = rec.element(name, Pow(Int(b), m))
    params = {"n": n, "new": Eq(here.element(new, m), meaning)}
    problem = problem_of(inner)
    first_step = fact("rec.powers", "rec-powers", problem_of(rec), problem, params)
    logarithm = Eq(m, Apply("log", (Int(b), rec.n)))
    last = fact(
        "rec.back-powers",
        "rec-back-powers",
        value,
        formula(rec, name, back),
        {"n": n, "logarithm": logarithm},
    )
    steps = (
        replace(first_step, bindings=((new, meaning),)),
        fact("rec.inner", "rec-inner", problem, value, children=solved.steps),
        last,
    )
    return Solution({name: back}, steps, solved.constants, solved.conditions)


def _exponent(q: Fraction, b: int) -> int | None:
    """``j`` for ``b^j``."""
    for j in range(MAX_DEPTH):
        if q == b**j:
            return j
    return None


def _depth(index: Expr, n: Sym, b: int) -> int | None:
    """``j`` for ``\\frac{n}{b^j}``."""
    q = rational_value(substitute(index, {n: Int(1)}))
    return None if q is None or not q else _exponent(1 / q, b)


def in_powers(e: Expr, n: Sym, m: Sym, b: int) -> Expr | None:
    """``e`` for ``n = b^m``: ``n^2`` is ``(b^2)^m`` and ``\\log_b n`` is ``m``."""
    if e.free_of(n):
        return e
    if e == n:
        return Pow(Int(b), m)
    if isinstance(e, Apply) and e.fn in ("ln", "log") and e.args[-1] == n:
        if e.fn == "log" and e.args[0] == Int(b):
            return m
        return times(Apply(e.fn, (*e.args[:-1], Int(b))), m)
    if isinstance(e, Pow) and e.base == n and e.exp.free_of(n):
        q = rational_value(e.exp)
        if q is not None and q.denominator == 1:
            return Pow(num(Fraction(b) ** int(q)), m)
        return Pow(worked(Pow(Int(b), e.exp)), m)
    if isinstance(e, Root) and e.radicand == n and isinstance(e.index, Int):
        return Pow(Root(Int(b), e.index), m)
    if not isinstance(e, (Add, Mul, Neg, Frac, Pow)):
        return None
    kids = [in_powers(c, n, m, b) for c in e.children()]
    if any(k is None for k in kids):
        return None
    return e.rebuild(tuple(k for k in kids if k is not None))


def in_n(e: Expr, n: Sym, m: Sym, b: int) -> Expr | None:
    """``n \\log_2 n + n`` for ``m 2^m + 2^m``."""
    try:
        value = read(e, m)
    except (UndecidedError, UnsupportedError):
        return _direct(e, n, m, b)
    return _written(value, n, m, b)


def _direct(e: Expr, n: Sym, m: Sym, b: int) -> Expr | None:
    """With ``\\log_b n`` for ``m`` in a formula of another kind (a sum up to
    ``m``)."""
    whole = substitute(e, {Pow(Int(b), m): n})
    return substitute(whole, {m: Apply("log", (Int(b), n))})


def _written(value: ExpPoly, n: Sym, m: Sym, b: int) -> Expr | None:
    log = Apply("log", (Int(b), n))
    terms: list[tuple[float, int, Expr]] = []
    for (rho, letters), c in value.parts.items():
        if rho.im.sign() != 0 or rho.re.sign() <= 0 or c.im.sign() != 0:
            return None
        powers = dict(letters)
        k = int(powers.pop(m, Fraction(0)))
        size, front = c.re, Fraction(1)
        logs: Expr = Int(1) if not k else log if k == 1 else Pow(log, Int(k))
        natural = (size * inverse(logarithm(of(b)))).rational if k == 1 else None
        if natural is not None:  # \\ln 2 \\log_2 n = \\ln n
            size, logs = of(natural), Apply("ln", (n,))
        if len(size.parts) == 1:
            front = size.parts[0][1]
            size = size.scaled(1 / front)
        others = [s if j == 1 else Pow(s, num(j)) for s, j in powers.items()]
        value_ = expression(size)
        plain = product(*others, _power_of_n(rho.re.rational, expression(rho.re), n, b))
        functions = any(isinstance(x, Apply) for _, x in value_.walk())
        factors = (plain, value_, logs) if functions else (value_, plain, logs)
        terms.append((float(rho.re.value()), k, times(num(front), _flat_product(*factors))))
    terms.sort(key=lambda t: (-t[0], -t[1]))
    return flat(*(t for _, _, t in terms))


def _flat_product(*factors: Expr) -> Expr:
    if isinstance(factors[0], Add) and all(isinstance(t, Neg) for t in factors[0].terms):
        return times(factors[0], product(*factors[1:]))
    return product(*(x for f in factors for x in (f.factors if isinstance(f, Mul) else (f,))))


def _power_of_n(q: Fraction | None, e: Expr, n: Sym, b: int) -> Expr:
    """``3^m = n^{\\log_2 3}``, ``4^m = n^2``, ``(\\sqrt{2})^m = \\sqrt{n}``"""
    if q == 1:
        return Int(1)
    found = None if q is None else _rational_logarithm(q, b)
    if found is not None:
        power = _rational_power(n, abs(found))
        return power if found > 0 else Frac(Int(1), power)
    if e == Root(Int(b), Int(2)):
        return Root(n, Int(2))
    return Pow(n, Apply("log", (Int(b), e)))


def _rational_logarithm(q: Fraction, b: int) -> Fraction | None:
    """``\\frac{j}{k}`` for ``q = b^{j/k}``."""
    for k in range(1, 5):
        for j in range(1, MAX_DEPTH):
            if gcd(j, k) == 1 and q**k in (b**j, Fraction(1, b**j)):
                return Fraction(j if q > 1 else -j, k)
    return None


def _rational_power(n: Sym, k: Fraction) -> Expr:
    return n if k == 1 else Root(n, Int(2)) if k == Fraction(1, 2) else Pow(n, num(k))


__all__ = ["solve_halving"]
