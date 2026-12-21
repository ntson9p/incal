r"""Logarithmic equations (docs/06 §4): the unknown inside a logarithm, as in
``\ln x = 2``, ``\log_3(x+1) = 2``, ``\ln(x+3) = \ln(2x)`` or
``\ln x - \ln(x-2) = \ln 3``. A base is a positive number other than 1
or ``e``; ``\log_a t`` is defined for ``t > 0`` and takes each real value
exactly once there, which every step below rests on.

1. One logarithm on each side, ``\log_a u = \log_a w``: ``u = w`` where
   both are defined, that is ``u = w`` with ``u > 0`` kept as a condition
   (``eq.equate_logs``); the candidates are checked against it.
2. One logarithm, isolated as ``\log_a u = k`` for a number ``k``
   (``eq.isolate``, ``eq.divide``): by the definition of the logarithm
   ``u = a^k`` (``eq.log_definition``). ``a^k > 0``, so no condition is
   needed.
3. Logarithms to one base with whole coefficients, and numbers: when
   they must be combined, first keep the conditions under which every
   logarithm is defined (``eq.state_domain``). Then gather the
   logarithms with positive coefficients on each side
   (``eq.log_arrange``), write a number beside logarithms as a logarithm
   (``eq.log_number``), and combine each side into one logarithm with the
   product and power rules (``eq.log_combine``), which hold where the
   conditions do. Case 1 or 2 then removes the logarithms, and the
   candidates are checked against the conditions.

The equation left for the arguments is solved by the other methods
(:func:`incal.solvers.equation.solve_equation`).
"""

from __future__ import annotations

from collections import Counter
from dataclasses import replace
from fractions import Fraction

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Msg, Param, Step
from incal.ir.build import E, add, mul, num
from incal.ir.nodes import EMPTY_SET, Add, And, Eq, Expr, Gt, In, Int, Mul, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.equation.common import Steps, sides
from incal.solvers.equation.conditions import (
    Solve,
    Solver,
    alone,
    finish,
    isolate_term,
    solve_statement,
    under,
    wrap,
)
from incal.solvers.equation.exponential import signed_terms, solve_rest
from incal.solvers.equation.isolate import solve_constant
from incal.solvers.equation.polynomial import solve_each
from incal.solvers.integral.common import as_poly
from incal.verify.relations import (
    any_logarithm,
    domain_conditions,
    finite_values,
    log_of,
    logarithm_parts,
)

MAX_DIGITS = 12
"""``a^k`` is written as a number only up to this many digits."""


def solve_logarithmic(goal: Eq, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for a logarithmic equation, or ``None``."""
    left, right = logarithm_parts(goal.lhs, x), logarithm_parts(goal.rhs, x)
    if left is not None and right is not None:
        return _two_logs(goal, left, right, x=x, ctx=ctx, solve=solve)
    constant = alone(goal, x, lambda e: logarithm_parts(e, x), "log")
    if constant is not None and not any(any_logarithm(n) for _, n in constant[2].walk()):
        # a constant such as 1 + \\ln 2 is combined with the logarithm below
        _definition(*constant)
        return solve_rest(constant[0], x, ctx, solve)
    s = Steps(goal)
    found = isolate_term(s, goal, x, lambda e: logarithm_parts(e, x) is not None, "log")
    if found is not None and poly.degree(found[1]) <= 0:
        t, b = found
        parts = logarithm_parts(t, x)
        assert parts is not None
        _definition(s, parts, num(b[0] if b else Fraction(0)))
        return solve_rest(s, x, ctx, solve)
    return _combined(goal, x, ctx, solve) or _polynomial_in_log(goal, x, ctx, solve)


# -- log_a u = k -----------------------------------------------------------------------------
def _definition(s: Steps, parts: tuple[Expr, Expr], k: Expr) -> None:
    base, u = parts
    q = rational_value(k)
    value = power_value(base, q) if q is not None else Pow(base, k)
    key = "eq-ln-definition" if base == E else "eq-log-definition"
    params: dict[str, Param] = {"base": base, "value": k, "power": value}
    s.go(Eq(u, value), "eq.log_definition", key, params)


def power_value(base: Expr, k: Fraction) -> Expr:
    """``base^k``, as a number when it is a rational one of a few digits."""
    if k == 0:
        return Int(1)
    if k == 1:
        return base
    q = rational_value(base)
    if q is not None and k.denominator == 1:
        value = q ** int(k)
        if max(len(str(value.numerator)), len(str(value.denominator))) <= MAX_DIGITS:
            return num(value)
    return Pow(base, num(k))


# -- log_a u = log_a w -----------------------------------------------------------------------
def _two_logs(
    goal: Eq,
    left: tuple[Expr, Expr],
    right: tuple[Expr, Expr],
    *,
    x: Sym,
    ctx: Context,
    solve: Solver,
) -> Derivation | None:
    (a, u), (b, w) = left, right
    if not _same_base(a, b):
        return None
    s = Steps(goal)
    return _equate(s, u, w, x=x, ctx=ctx, solve=solve)


def _equate(
    s: Steps, u: Expr, w: Expr, *, x: Sym, ctx: Context, solve: Solver
) -> Derivation | None:
    """From ``\\log_a u = \\log_a w`` (no conditions stated) to ``u = w``
    with ``u > 0`` (or ``w > 0``, the simpler), then the candidates."""
    equation = Eq(u, w)
    if w.free_of(x) or u.free_of(x):
        s.go(equation, "eq.equate_logs", "eq-equate-logs-number")
        return solve_rest(s, x, ctx, solve)
    condition = Gt(_simpler(u, w, x), Int(0))
    params: dict[str, Param] = {"condition": condition}
    s.go(under((condition,), equation), "eq.equate_logs", "eq-equate-logs", params)
    if not finish(s, equation, (condition,), x, ctx, solve=_statements(solve)):
        return None
    return s.derivation()


def _simpler(u: Expr, w: Expr, x: Sym) -> Expr:
    def size(e: Expr) -> tuple[int, int]:
        p = _degree(e, x)
        return (p if p is not None else 99, sum(1 for _ in e.walk()))

    return w if size(w) < size(u) else u


def _degree(e: Expr, x: Sym) -> int | None:
    p = as_poly(e, x)
    return None if p is None else poly.degree(p)


# -- sums of logarithms ----------------------------------------------------------------------
Entry = tuple[int, Expr]
"""A logarithm ``c \\log_a u`` as ``(c, u)``: a whole ``c > 0``."""


def _combined(goal: Eq, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    read = _read(goal, x)
    if read is None:
        return None
    base, logs, k = read
    first = next(c for c, u in logs if not u.free_of(x))
    o = 1 if first > 0 else -1
    left = [(o * c, u) for c, u in logs if o * c > 0]
    right = [(-o * c, u) for c, u in logs if o * c < 0]
    m = -o * k
    number = bool(right) and m != 0  # written as a logarithm, then combined
    combine = number or len(left) > 1 or len(right) > 1 or any(c != 1 for c, _ in (*left, *right))
    conditions: tuple[Expr, ...] = ()
    if combine:
        found = domain_conditions(goal, x)
        if not found or not all(isinstance(c, Gt) for c in found):
            return None
        conditions = found
    s = Steps(goal)
    if conditions:
        condition = conditions[0] if len(conditions) == 1 else And(conditions)
        s.go(
            under(conditions, goal),
            "eq.state_domain",
            "eq-state-domain-log",
            {"condition": condition},
        )
    inner = Steps(goal)
    arranged = Eq(_side(base, left, Fraction(0)), _side(base, right, m))
    if _reordered(arranged, goal):
        arranged = goal  # the same terms on each side: nothing to move
    else:
        inner.go(arranged, "eq.log_arrange", "eq-log-arrange")
    if number:
        written = power_value(base, m)
        right = [*right, (1, written)]
        params: dict[str, Param] = {"value": num(m), "log": log_of(base, written)}
        with_log = Eq(arranged.lhs, _side(base, right, Fraction(0)))
        inner.go(with_log, "eq.log_number", "eq-log-number", params)
        m = Fraction(0)
    if combine:
        p = _product(left, x)
        q = _product(right, x) if right else None
        combined = Eq(log_of(base, p), log_of(base, q) if q is not None else num(m))
        inner.go(combined, "eq.log_combine", "eq-log-combine")
    else:
        p = left[0][1]
        q = right[0][1] if right else None
    if q is None:
        _definition(inner, (base, p), num(m))
    elif conditions:
        inner.go(Eq(p, q), "eq.equate_logs", "eq-equate-logs-stated")
    for st in inner.steps:
        s.steps.append(wrap(st, conditions))
    s.current = under(conditions, inner.current)
    if q is not None and not conditions:
        return _equate(s, p, q, x=x, ctx=ctx, solve=solve)
    if not conditions:
        return solve_rest(s, x, ctx, solve)
    if not finish(s, inner.current, conditions, x, ctx, solve=_statements(solve)):
        return None
    return s.derivation()


def _read(goal: Eq, x: Sym) -> tuple[Expr, list[Entry], Fraction] | None:
    """``lhs - rhs`` as ``Σ c_i \\log_a u_i + k`` with whole ``c_i ≠ 0``,
    one base ``a``, a number ``k`` and some ``u_i`` with ``x``; the
    arguments free of ``x`` are positive numbers."""
    base: Expr | None = None
    logs: list[Entry] = []
    k = Fraction(0)
    for sign, t in signed_terms(goal):
        q = rational_value(t)
        if q is not None:
            k += sign * q
            continue
        found = _term(t)
        if found is None:
            return None
        c, b, u = found
        if base is None:
            base = b
        elif not _same_base(base, b):
            return None
        if c.denominator != 1:
            return None
        if u.free_of(x):
            value = rational_value(u)
            if value is None or value <= 0:
                return None
        logs.append((int(sign * c), u))
    if base is None or all(u.free_of(x) for _, u in logs):
        return None
    return base, logs, k


def _term(t: Expr) -> tuple[Fraction, Expr, Expr] | None:
    """``c \\log_a u`` as ``(c, a, u)``."""
    c = Fraction(1)
    if isinstance(t, Neg):
        c, t = Fraction(-1), t.arg
    if isinstance(t, Mul) and len(t.factors) == 2:
        q = rational_value(t.factors[0])
        if not q:
            return None
        c, t = c * q, t.factors[1]
    found = any_logarithm(t)
    if found is None:
        return None
    return c, found[0], found[1]


def _side(base: Expr, entries: list[Entry], m: Fraction) -> Expr:
    terms = [log_of(base, u) if c == 1 else mul(num(c), log_of(base, u)) for c, u in entries]
    if m != 0 or not terms:
        terms.append(num(m))
    return add(*terms)


def _product(entries: list[Entry], x: Sym) -> Expr:
    """``Π u_i^{c_i}``, numbers first, a repeated ``u`` once."""
    merged: dict[Expr, int] = {}
    for c, u in sorted(entries, key=lambda entry: not entry[1].free_of(x)):
        merged[u] = merged.get(u, 0) + c
    return mul(*(u if c == 1 else Pow(u, Int(c)) for u, c in merged.items()))


def _reordered(a: Eq, b: Eq) -> bool:
    """The same terms on each side, perhaps in another order."""

    def terms(e: Expr) -> Counter[Expr]:
        return Counter(e.terms if isinstance(e, Add) else (e,))

    return terms(a.lhs) == terms(b.lhs) and terms(a.rhs) == terms(b.rhs)


# -- a polynomial in one logarithm -----------------------------------------------------------
def _polynomial_in_log(goal: Eq, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """A polynomial equation of degree 2 or more in one logarithm ``t``
    (``\\ln^2 x - 3\\ln x + 2 = 0``): solved for ``t`` by the usual methods,
    each step shown with ``t`` in place, then each ``t = a`` on its own."""
    t = next((n for _, n in goal.walk() if logarithm_parts(n, x) is not None), None)
    if t is None:
        return None
    name = next(n for n in ("t", "u", "w") if n != x.name)
    t_sym = Sym(name)
    in_t = substitute(goal, {t: t_sym})
    assert isinstance(in_t, Eq)
    if not in_t.free_of(x):
        return None
    found = sides(in_t, t_sym)
    if found is None or poly.degree(poly.sub(*found)) < 2:
        return None
    inner = solve(in_t, t_sym, ctx)
    if inner is None or finite_values(inner.result, t_sym) is None:
        return None
    back: dict[Expr, Expr] = {t_sym: t, In(t_sym, EMPTY_SET): In(x, EMPTY_SET)}
    s = Steps(goal)
    steps = [_back(st, back) for st in inner.steps]
    s.current = substitute(inner.result, back)
    if steps and steps[-1].rule_id == "eq.solve_each":
        s.current = steps.pop().before  # each equation is solved for x at once below
    s.steps.extend(steps)
    if s.current == In(x, EMPTY_SET):
        return s.derivation()
    if not solve_each(s, x, ctx, solve):
        return None
    return s.derivation()


def _back(st: Step, back: dict[Expr, Expr]) -> Step:
    """``st`` with the logarithm in place of the new unknown."""

    def msg(m: Msg) -> Msg:
        return Msg(m.key, tuple((k, _put(v, back)) for k, v in m.params))

    return replace(
        st,
        before=substitute(st.before, back),
        after=substitute(st.after, back),
        title=msg(st.title),
        explanation=None if st.explanation is None else msg(st.explanation),
        bindings=tuple((k, substitute(v, back)) for k, v in st.bindings),
        conditions_added=tuple(substitute(c, back) for c in st.conditions_added),
        children=tuple(_back(c, back) for c in st.children),
    )


def _put(v: Param, back: dict[Expr, Expr]) -> Param:
    return substitute(v, back) if isinstance(v, Expr) else v


def _same_base(a: Expr, b: Expr) -> bool:
    if a == b:
        return True
    qa, qb = rational_value(a), rational_value(b)
    return qa is not None and qa == qb


def _statements(solve: Solver) -> Solve:
    """Solves the statement left under the conditions; a side may be a
    constant such as ``e^2``."""
    run = solve_statement(solve)

    def go(statement: Expr, x: Sym, ctx: Context) -> Derivation | None:
        found = run(statement, x, ctx)
        if found is None and isinstance(statement, Eq):
            found = solve_constant(statement, x, ctx)
        return found

    return go
