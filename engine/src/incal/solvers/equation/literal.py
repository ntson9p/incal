r"""Equations with parameters (ADR-0017 §8): letters other than the unknown
stand for numbers that are not known (``ax + b = 0``; ``A = \pi r^2``
solved for ``r``). The answer holds under conditions on them, and the
step that needs a condition states it: dividing by an expression that is
not a number needs it not to be 0 (``a \ne 0``), an even root needs a
number that is not negative (``a \ge 0``). The other cases are named, not
solved.

The equations, each a polynomial in the unknown whose coefficients are
free of it:

1. degree 1: collect like terms on each side (``eq.simplify_sides``),
   swap the sides when only the right one has the unknown
   (``eq.swap_sides``), move the terms with the unknown to the left
   (``eq.move_unknown``) and the others to the right (``eq.move_number``),
   factor the unknown out (``eq.factor_unknown``), and divide by its
   coefficient (``eq.divide``);
2. a pure power ``a x^n + b = c x^n + d``: the same steps with ``x^n`` in
   place of ``x``, then the root (``eq.root``): one value for an odd
   ``n``; for an even ``n``, ``\pm`` the root, under the condition that
   the number is not negative;
3. degree 2: every term moved to the left (``eq.move_all``), then the
   quadratic formula (``eq.quadratic_formula``) under ``a \ne 0`` (when
   ``a`` is not a number) and ``b^2 - 4ac \ge 0``.

Before them, a denominator, an even root or a logarithm that holds only
parameters needs a condition for the equation to be defined at all
(``b \ne 0`` for ``\frac{x}{b}``): the first step states it
(``eq.parameter_domain``).
"""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction

from incal.algebra.terms import Options, Term, expand, normalize, read_sum, write_sum
from incal.algebra.values import square_part
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param
from incal.ir.build import add, mul, neg, num, power, sub
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Interval,
    Le,
    Lt,
    Mul,
    Ne,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.solvers.equation.common import Steps, is_polynomial, one_fraction
from incal.solvers.equation.isolate import solve_linear
from incal.solvers.equation.polynomial import solve_each
from incal.solvers.equation.real_linear import bracketed, times_unknown
from incal.solvers.integral.common import EXPANDED, constant_coefficients
from incal.verify.parametric import Facts, common_factor, parameters_of

CANCEL = Options(combine=True, cancel=True)
"""A value written simply: like terms combined, common factors of a
numerator and a denominator cancelled (``\\frac{6}{2a} → \\frac{3}{a}``)."""
MAX_ROOT_INDEX = 12
"""The highest power ``x^n`` solved by a root here."""

Condition = Ne | Ge | Gt | Le | Lt


def solve_literal(goal: Eq, x: Sym, ctx: Context) -> Derivation | None:
    """Steps for an equation with parameters that is linear in ``x``, a
    pure power of it, or a quadratic; else ``None``. Equations without
    parameters are the other methods'."""
    if not parameters_of(goal, x):
        return None
    if not (is_polynomial(goal.lhs, x) and is_polynomial(goal.rhs, x)):
        return None
    left, right = constant_coefficients(goal.lhs, x), constant_coefficients(goal.rhs, x)
    if left is None or right is None:
        return None
    domain = parameter_domain(goal, x)
    if domain is None:
        return None
    s = Steps(goal)
    if domain:
        _go(s, goal, "eq.parameter_domain", "eq-parameter-domain", _stated(domain), domain)
    cleared = _clear_denominators(s, goal, x)
    if cleared is not None:
        left, right = constant_coefficients(cleared.lhs, x), constant_coefficients(cleared.rhs, x)
        if left is None or right is None:
            return None
    n = max(len(left), len(right)) - 1
    if n <= 1:
        found = _linear(s, _padded(left, 2), _padded(right, 2), x, x)
    elif _pure(left, n) and _pure(right, n) and n <= MAX_ROOT_INDEX:
        u = Pow(x, Int(n))
        found = _linear(s, _pure_pair(left, n), _pure_pair(right, n), u, x)
        if found:
            found = _root(s, x, n)
    elif n == 2:
        found = _quadratic(s, left, right, x, ctx)
    else:
        found = False
    return s.derivation() if found else None


def solve_literal_inequality(
    goal: Expr, x: Sym, ctx: Context, solve: object = None
) -> Derivation | None:
    """Steps for a linear inequality with parameters (``ax > b``), else
    ``None``: as for a linear equation, dividing by the coefficient in the
    main case where it is positive (``a > 0``), then the interval."""
    if not isinstance(goal, (Lt, Le, Gt, Ge)) or not parameters_of(goal, x):
        return None
    if not (is_polynomial(goal.lhs, x) and is_polynomial(goal.rhs, x)):
        return None
    left, right = constant_coefficients(goal.lhs, x), constant_coefficients(goal.rhs, x)
    if left is None or right is None or max(len(left), len(right)) > 2:
        return None
    domain = parameter_domain(goal, x)
    if domain is None:
        return None
    s = Steps(goal)
    if domain:
        key = "ineq-parameter-domain"
        _go(s, goal, "ineq.parameter_domain", key, _stated(domain), domain)
    found = _linear(s, _padded(left, 2), _padded(right, 2), x, x, type(goal))
    return s.derivation() if found else None


# -- shapes ---------------------------------------------------------------------------------------
def _padded(c: list[Expr], n: int) -> list[Expr]:
    return [*c, *(Int(0) for _ in range(n - len(c)))]


def _pure(c: list[Expr], n: int) -> bool:
    """Only the terms of degree 0 and ``n`` (or none of degree ``n``)."""
    return all(_is_zero(k) for k in c[1:n])


def _pure_pair(c: list[Expr], n: int) -> list[Expr]:
    """``[number, coefficient of x^n]``."""
    padded = _padded(c, n + 1)
    return [padded[0], padded[n]]


def _is_zero(e: Expr) -> bool:
    return rational_value(e) == 0


def _go(  # noqa: PLR0917 - a step and what it states
    s: Steps,
    new: Expr,
    rule_id: str,
    message: str,
    params: dict[str, Param] | None = None,
    conditions: tuple[Expr, ...] = (),
    level: Level = Level.MAJOR,
) -> None:
    s.go(new, rule_id, message, params, level=level)
    if conditions:
        s.steps[-1] = replace(s.steps[-1], conditions_added=conditions)


def _stated(conditions: tuple[Condition, ...]) -> dict[str, Param]:
    """The message parameters ``condition`` (all of them, joined by
    "and") and ``excluded`` (the other cases, joined by "or")."""
    joined: Expr = conditions[0] if len(conditions) == 1 else And(conditions)
    others = tuple(negated(c) for c in conditions)
    excluded: Expr = others[0] if len(others) == 1 else Or(others)
    return {"condition": joined, "excluded": excluded}


def negated(c: Expr) -> Expr:
    """The opposite case of a condition: ``a = 0`` for ``a \\ne 0``,
    ``a < 0`` for ``a \\ge 0``."""
    if isinstance(c, Ne):
        return Eq(c.lhs, c.rhs)
    if isinstance(c, Ge):
        return Lt(c.lhs, c.rhs)
    if isinstance(c, Gt):
        return Le(c.lhs, c.rhs)
    if isinstance(c, Le):
        return Gt(c.lhs, c.rhs)
    if isinstance(c, Lt):
        return Ge(c.lhs, c.rhs)
    raise ValueError(f"not a condition: {c!r}")


def _clear_denominators(s: Steps, goal: Eq, x: Sym) -> Eq | None:
    """Terms over parameters, in two terms or more (``\\frac{x}{a} +
    \\frac{x}{b} = 1``): both sides times the least common denominator
    (``ab``), which the domain step keeps from 0 (``eq.clear_denominators``).
    Only monomial denominators (``a``, ``2b``, ``a^2 c``)."""
    over = [
        t
        for side in (goal.lhs, goal.rhs)
        for t in (side.terms if isinstance(side, Add) else (side,))
        if any(_over_parameters(n, x) for _, n in t.walk())
    ]
    if len(over) < 2:
        return None
    exponents: dict[Expr, Fraction] = {}
    order: list[Expr] = []
    for _, n in goal.walk():
        if not _over_parameters(n, x):
            continue
        assert isinstance(n, Frac)
        terms = read_sum(n.den, EXPANDED)
        if len(terms) != 1:
            return None
        for base, exp in terms[0].factors:
            if not (isinstance(exp, Fraction) and exp.denominator == 1 and exp > 0):
                return None
            if base not in exponents:
                order.append(base)
            exponents[base] = max(exponents.get(base, Fraction(0)), exp)
    lcd = write_sum([Term(Fraction(1), tuple((b, exponents[b]) for b in order))], EXPANDED)
    new = Eq(
        expand(mul(lcd, bracketed(goal.lhs)), EXPANDED),
        expand(mul(lcd, bracketed(goal.rhs)), EXPANDED),
    )
    if any(_over_parameters(n, x) for _, n in new.walk()):
        return None
    s.go(new, "eq.clear_denominators", "eq-clear-denominators-parameter", {"lcd": lcd})
    return new


def _over_parameters(n: Expr, x: Sym) -> bool:
    return isinstance(n, Frac) and n.den.free_of(x) and bool(parameters_of(n.den, x))


# -- conditions -----------------------------------------------------------------------------------
def parameter_domain(goal: Expr, x: Sym) -> tuple[Condition, ...] | None:
    """The conditions for the parts of ``goal`` that hold only parameters
    to be real: denominators not 0, radicands of even roots not negative,
    arguments of logarithms positive; those that always hold are left out.
    ``None`` when a part needs a condition not written here (another
    function of the parameters)."""
    plain = Facts()
    found: dict[Expr, None] = {}

    def given(part: Expr) -> bool:
        return part.free_of(x) and bool(parameters_of(part, x))

    for _, n in goal.walk():
        if isinstance(n, Frac) and given(n.den) and not plain.nonzero(n.den):
            found.update(dict.fromkeys(nonzero_conditions(n.den)))
        elif isinstance(n, Root) and given(n.radicand):
            even = not (isinstance(n.index, Int) and n.index.value % 2 == 1)
            if even and not plain.nonnegative(n.radicand):
                found[nonnegative_condition(n.radicand)] = None
        elif isinstance(n, Pow) and given(n.base):
            k = rational_value(n.exp)
            if k is None:
                return None
            if k < 0 and not plain.nonzero(n.base):
                found.update(dict.fromkeys(nonzero_conditions(n.base)))
            if k.denominator % 2 == 0 and not plain.nonnegative(n.base):
                found[nonnegative_condition(n.base)] = None
        elif isinstance(n, Apply) and given(n):
            if n.fn in ("ln", "log"):
                if not plain.positive(n.args[-1]):
                    found[_signed(n.args[-1], strict=True)] = None
            elif n.fn not in ("sin", "cos", "exp", "abs", "arctan"):
                return None
    return tuple(c for c in found if isinstance(c, (Ne, Ge, Gt, Le, Lt)))


def nonzero_conditions(e: Expr) -> tuple[Ne, ...]:
    """The conditions for ``e`` not to be 0, simply written: a number or a
    positive factor needs none, a product needs each factor not 0
    (``ab \\ne 0`` is ``a \\ne 0`` and ``b \\ne 0``), a power its base,
    ``a - c \\ne 0`` is ``a \\ne c``."""
    plain = Facts()
    if plain.nonzero(e):
        return ()
    if isinstance(e, Neg):
        return nonzero_conditions(e.arg)
    if isinstance(e, Mul):
        return tuple(dict.fromkeys(c for f in e.factors for c in nonzero_conditions(f)))
    if isinstance(e, Frac):
        return nonzero_conditions(e.num)
    if isinstance(e, Pow) and (rational_value(e.exp) or 0) > 0:
        return nonzero_conditions(e.base)
    terms = read_sum(e, EXPANDED)
    if len(terms) == 1 and terms[0].factors:
        t = terms[0]
        if len(t.factors) > 1:
            parts = tuple(_factor(f) for f in t.factors)
            return tuple(dict.fromkeys(c for f in parts for c in nonzero_conditions(f)))
        base, exp = t.factors[0]
        if isinstance(exp, Fraction) and exp > 0 and (exp != 1 or t.coef != 1):
            return nonzero_conditions(base)
    split = common_factor(e)
    if split is not None:
        common, rest = split
        return tuple(dict.fromkeys((*nonzero_conditions(common), *nonzero_conditions(rest))))
    return (_unequal(e),)


def _unequal(e: Expr) -> Ne:
    """``e \\ne 0`` as ``a \\ne c`` for ``e = a - c`` (two terms, one a
    letter times a number): the letter alone on the left."""
    terms = read_sum(e, EXPANDED)
    if len(terms) == 2:
        for i in (0, 1):
            t, other = terms[i], terms[1 - i]
            if len(t.factors) == 1 and isinstance(t.factors[0][0], Sym) and t.factors[0][1] == 1:
                letter = t.factors[0][0]
                rest = write_sum([other])
                value = normalize(Frac(neg(rest), num(t.coef)), CANCEL)
                return Ne(letter, expand(value))
        first, second = terms
        if not first.factors and second.factors:  # the letters on the left: a^2 \ne 1
            first, second = second, first
        if first.coef < 0:
            first, second = Term(-first.coef, first.factors), Term(-second.coef, second.factors)
        return Ne(write_sum([first]), expand(neg(write_sum([second]))))
    return Ne(e, Int(0))


def positive_conditions(e: Expr) -> tuple[Condition, ...]:
    """Conditions for ``e > 0``, simply written: positive factors left out,
    an even power ``a^2`` as ``a \\ne 0``, a difference of two terms with
    letters as ``a > b``."""
    terms = read_sum(e, EXPANDED)
    if len(terms) == 1 and terms[0].factors:
        t = terms[0]
        plain = Facts()
        kept = [f for f in t.factors if not plain.positive(_factor(f))]
        even = [b for b, k in kept if isinstance(k, Fraction) and k.denominator == 1 and k % 2 == 0]
        # a power with a negative exponent is positive when the positive one is
        odd = [
            (b, -k if isinstance(k, Fraction) and k < 0 else k) for b, k in kept if b not in even
        ]
        found: list[Condition] = [_unequal(b) for b in even]
        if odd:
            core = write_sum([Term(Fraction(1 if t.coef > 0 else -1), tuple(odd))])
            found.append(_signed(core, strict=True))
        elif t.coef < 0:
            return (Lt(e, Int(0)),)
        return tuple(found) or (Gt(e, Int(0)),)
    if len(terms) == 2 and all(t.factors for t in terms):
        for i in (0, 1):
            t, other = terms[i], terms[1 - i]
            if len(t.factors) == 1 and isinstance(t.factors[0][0], Sym) and t.factors[0][1] == 1:
                letter = t.factors[0][0]
                value = expand(normalize(Frac(neg(write_sum([other])), num(t.coef)), CANCEL))
                return (Gt(letter, value) if t.coef > 0 else Lt(letter, value),)
    return (_signed(e, strict=True),)


def nonnegative_condition(e: Expr) -> Condition:
    """``e \\ge 0``, simply written: positive factors left out
    (``\\frac{A}{\\pi} \\ge 0`` is ``A \\ge 0``), a negative number turning
    it to ``\\le``."""
    return _signed(e, strict=False)


def _factor(f: tuple[Expr, Fraction | Expr]) -> Expr:
    return write_sum([Term(Fraction(1), (f,))])


def _signed(e: Expr, *, strict: bool) -> Condition:
    """``e > 0`` (``strict``) or ``e \\ge 0``, simply written."""
    terms = read_sum(e, EXPANDED)
    if len(terms) == 1 and terms[0].factors:
        t = terms[0]
        plain = Facts()
        kept = tuple(f for f in t.factors if not plain.positive(_factor(f)))
        if kept and (len(kept) < len(t.factors) or t.coef != 1):
            core = write_sum([Term(Fraction(1), kept)])
            if t.coef < 0:
                return Lt(core, Int(0)) if strict else Le(core, Int(0))
            return Gt(core, Int(0)) if strict else Ge(core, Int(0))
    return Gt(e, Int(0)) if strict else Ge(e, Int(0))


# -- degree 1 (in x, or in a power of x) ----------------------------------------------------------
class _Side:
    """A side ``k_1 u + … + k_m u + r`` as written: the coefficients
    ``k_i`` of the terms with ``u`` and the rest ``r`` (free of ``x``)."""

    def __init__(self, coefficients: list[Expr], rest: Expr) -> None:
        self.coefficients = coefficients
        self.rest = rest

    def expr(self, u: Expr) -> Expr:
        if not self.coefficients:
            return self.rest
        return _plus(_terms(self.coefficients, u), self.rest)


def _read_side(side: Expr, u: Expr, x: Sym) -> _Side | None:
    """``side`` as written, when nothing on it needs collecting: the terms
    with ``u`` each a coefficient times ``u`` (several only when their
    coefficients are not all numbers), the others not combining."""
    terms = side.terms if isinstance(side, Add) else (side,)
    coefficients: list[Expr] = []
    rest: list[Expr] = []
    for t in terms:
        if t.free_of(x):
            rest.append(t)
            continue
        k = _written_coefficient(t, u, x)
        if k is None:
            return None
        coefficients.append(k)
    if len(coefficients) > 1 and all(rational_value(k) is not None for k in coefficients):
        return None
    if len(rest) > 1 and len(read_sum(expand(add(*rest)), EXPANDED)) < len(rest):
        return None
    return _Side(coefficients, add(*rest) if rest else Int(0))


def _written_coefficient(t: Expr, u: Expr, x: Sym) -> Expr | None:
    """``k`` for a term written ``k u`` (``u``, ``-u``, ``2\\pi u``,
    ``\\frac{u}{b}``, ``\\frac{a u}{2}``), the order of its factors kept."""
    if t == u:
        return Int(1)
    if isinstance(t, Neg):
        k = _written_coefficient(t.arg, u, x)
        return None if k is None else _negate(k)
    if isinstance(t, Mul):
        rest = [f for f in t.factors if f != u]
        if len(rest) != len(t.factors) - 1 or not all(f.free_of(x) for f in rest):
            return None
        return rest[0] if len(rest) == 1 else Mul(tuple(rest))
    if isinstance(t, Frac) and t.den.free_of(x):
        k = _written_coefficient(t.num, u, x)
        return None if k is None else Frac(k, t.den)
    return None


def _negate(k: Expr) -> Expr:
    """``-k`` as written: ``a`` for ``-a``, ``-2`` for ``2``."""
    q = rational_value(k)
    if q is not None:
        return num(-q)
    return k.arg if isinstance(k, Neg) else Neg(k)


def _looks_negative(k: Expr) -> bool:
    q = rational_value(k)
    return q < 0 if q is not None else isinstance(k, Neg)


def _linear(  # noqa: PLR0917 - the steps, the two sides, the unknown and the relation
    s: Steps,
    left: list[Expr],
    right: list[Expr],
    u: Expr,
    x: Sym,
    kind: type[Eq | Lt | Le | Gt | Ge] = Eq,
) -> bool:
    """Steps from ``a u + b = c u + d`` (or ``<``, ``\\le``, ``>``,
    ``\\ge``) to ``u = v``, each side as written when nothing on it needs
    collecting; ``False`` when ``u`` cancels and the rest depends on the
    parameters (two cases)."""
    p = "eq" if kind is Eq else "ineq"
    current = s.current
    assert isinstance(current, (Eq, Lt, Le, Gt, Ge))
    lhs, rhs = _read_side(current.lhs, u, x), _read_side(current.rhs, u, x)
    if lhs is None or rhs is None:
        (b, a), (d, c) = left, right
        lhs = _Side([a] if not _is_zero(a) else [], b)
        rhs = _Side([c] if not _is_zero(c) else [], d)
        s.go(
            kind(lhs.expr(u), rhs.expr(u)),
            f"{p}.simplify_sides",
            "eq-simplify-sides",
            level=Level.MINOR,
        )
    if not lhs.coefficients and rhs.coefficients:
        lhs, rhs = rhs, lhs
        kind = _TURNED[kind]
        s.go(
            kind(lhs.expr(u), rhs.expr(u)), f"{p}.swap_sides", f"{p}-swap-sides", level=Level.MINOR
        )
    if not lhs.coefficients:
        return False
    if rhs.coefficients:
        moving = rhs.coefficients
        subtract = not all(_looks_negative(k) for k in moving)
        term = _terms(moving if subtract else [_negate(k) for k in moving], u)
        message = "eq-subtract" if subtract else "eq-add"
        coefficients = [*lhs.coefficients, *(_negate(k) for k in moving)]
        total = expand(add(*coefficients))
        if _is_zero(total):
            s.go(kind(lhs.rest, rhs.rest), f"{p}.move_unknown", message, {"term": term})
            return _cancelled(s, kind, lhs.rest, rhs.rest, x)
        if all(rational_value(k) is not None for k in coefficients):
            coefficients = [total]
        lhs, rhs = _Side(coefficients, lhs.rest), _Side([], rhs.rest)
        s.go(kind(lhs.expr(u), rhs.rest), f"{p}.move_unknown", message, {"term": term})
    if not _is_zero(lhs.rest):
        moved, message = _moved(lhs.rest)
        rest = _difference(rhs.rest, lhs.rest)
        lhs, rhs = _Side(lhs.coefficients, Int(0)), _Side([], rest)
        s.go(kind(lhs.expr(u), rest), f"{p}.move_number", message, {"term": moved})
    a = lhs.coefficients[0] if len(lhs.coefficients) == 1 else add(*lhs.coefficients)
    if len(lhs.coefficients) > 1:
        factored = kind(times_unknown(a, u), rhs.rest)
        s.go(factored, f"{p}.factor_unknown", "eq-factor-unknown", {"x": u})
    if kind is Eq:
        _divide(s, a, rhs.rest, u)
        return True
    assert issubclass(kind, (Lt, Le, Gt, Ge))
    return _divide_inequality(s, kind, a, rhs.rest, x)


_TURNED: dict[type[Expr], type[Eq | Lt | Le | Gt | Ge]] = {
    Eq: Eq,
    Lt: Gt,
    Gt: Lt,
    Le: Ge,
    Ge: Le,
}
"""The relation read from right to left, or after both sides are
multiplied by a negative number."""


def _difference(d: Expr, b: Expr) -> Expr:
    """``d - b`` as written, its terms combined only when they combine."""
    terms = b.terms if isinstance(b, Add) else (b,)
    shown = [*(() if _is_zero(d) else (d,)), *(_negate(t) for t in terms)]
    written = add(*shown) if len(shown) > 1 else shown[0]
    combined = expand(written)
    if (
        len(read_sum(combined, EXPANDED)) < len(read_sum(written, EXPANDED))
        or rational_value(combined) is not None
    ):
        return one_fraction(combined)
    return written


def _cancelled(
    s: Steps, kind: type[Eq | Lt | Le | Gt | Ge], left: Expr, right: Expr, x: Sym
) -> bool:
    """The unknown cancelled, leaving ``left kind right``: true or false
    for every ``x`` when it is a statement about numbers."""
    rest = expand(sub(left, right))
    q = rational_value(rest)
    if q is None:
        return False
    if kind is Eq:
        if q == 0:
            s.go(In(x, REALS), "eq.identity", "eq-identity", {"x": x})
        else:
            s.go(In(x, EMPTY_SET), "eq.contradiction", "eq-contradiction", {"x": x})
        return True
    params: dict[str, Param] = {"x": x, "statement": kind(num(q), Int(0))}
    if _holds(kind, q):
        s.go(In(x, REALS), "ineq.identity", "ineq-identity", params)
    else:
        s.go(In(x, EMPTY_SET), "ineq.contradiction", "ineq-contradiction", params)
    return True


def _holds(kind: type[Expr], q: Fraction) -> bool:
    """``q kind 0``."""
    if kind is Lt:
        return q < 0
    if kind is Le:
        return q <= 0
    if kind is Gt:
        return q > 0
    return q >= 0


def _divide_inequality(s: Steps, kind: type[Lt | Le | Gt | Ge], a: Expr, d: Expr, x: Sym) -> bool:
    """``a x kind d`` to ``x kind' v``, then the interval. A number or an
    expression whose sign is plain turns the inequality around when it is
    negative; another expression is taken positive, the main case, which
    the step states (``a > 0``)."""
    q = rational_value(a)
    if q is not None:
        if q != 1:
            turned, key, c = _scaled(kind, q)
            value = one_fraction(expand(mul(num(1 / q), d)))
            s.go(turned(x, value), "ineq.divide", key, {"c": c})
    else:
        sign = Facts().sign(a)
        reciprocal = isinstance(a, Frac) or _rational_part(a).denominator > 1
        verb = "multiply" if reciprocal else "divide"
        by: Expr = _simpler(Frac(Int(1), a)) if reciprocal else a
        value = _simpler(mul(by, d)) if reciprocal else quotient(d, a)
        if sign == -1:
            s.go(_TURNED[kind](x, value), "ineq.divide", f"ineq-{verb}-negative", {"c": by})
        elif sign == 1:
            s.go(kind(x, value), "ineq.divide", f"ineq-{verb}-positive", {"c": by})
        else:
            # take the letters positive: -a x < b is divided by -a, negative for a > 0
            negative = _looks_negative(a)
            conditions = positive_conditions(_negate(a) if negative else a)
            params: dict[str, Param] = {"c": by, **_stated(conditions)}
            relation = _TURNED[kind] if negative else kind
            key = f"ineq-{verb}-parameter{'-negative' if negative else ''}"
            _go(s, relation(x, value), "ineq.divide", key, params, conditions)
    return _interval(s, x)


def _scaled(
    kind: type[Lt | Le | Gt | Ge], q: Fraction
) -> tuple[type[Eq | Lt | Le | Gt | Ge], str, Param]:
    verb, c = ("divide", q) if q.denominator == 1 and q != -1 else ("multiply", 1 / q)
    if q < 0:
        return _TURNED[kind], f"ineq-{verb}-negative", num(c)
    return kind, f"ineq-{verb}-positive", num(c)


def _interval(s: Steps, x: Sym) -> bool:
    """``x > v`` as ``x \\in (v, \\infty)`` (and the like)."""
    current = s.current
    if not isinstance(current, (Lt, Le, Gt, Ge)) or current.lhs != x:
        return False
    v = current.rhs
    up, down = Const(ConstKind.INF), Const(ConstKind.NEG_INF)
    if isinstance(current, (Gt, Ge)):
        found = Interval(v, up, isinstance(current, Gt), True)
    else:
        found = Interval(down, v, True, isinstance(current, Lt))
    s.go(In(x, found), "ineq.interval", "ineq-interval", level=Level.MINOR)
    return True


def _divide(s: Steps, a: Expr, d: Expr, u: Expr) -> None:
    """``a u = d`` to ``u = \\frac{d}{a}`` (times the reciprocal for a
    fraction ``a``), stating ``a \\ne 0`` when it is not a number or plainly
    not 0."""
    q = rational_value(a)
    if q == 1:
        return
    if q is not None:
        reciprocal = Fraction(1) / q
        value = one_fraction(expand(mul(num(reciprocal), d)))
        if q.denominator == 1 and q != -1:
            s.go(Eq(u, value), "eq.divide", "eq-divide", {"c": num(q)})
        else:
            s.go(Eq(u, value), "eq.divide", "eq-multiply", {"c": num(reciprocal)})
        return
    stated = {c for st in s.steps for c in st.conditions_added}
    conditions = tuple(c for c in nonzero_conditions(a) if c not in stated)
    if isinstance(a, Frac) or _rational_part(a).denominator > 1:
        by: Expr = _simpler(Frac(Int(1), a))
        value = _simpler(mul(by, bracketed(d) if isinstance(d, Add) else d))
        key = "eq-multiply-parameter" if conditions else "eq-multiply"
    else:
        by, value = a, quotient(d, a)
        key = "eq-divide-parameter" if conditions else "eq-divide"
    params: dict[str, Param] = {"c": by, **(_stated(conditions) if conditions else {})}
    _go(s, Eq(u, value), "eq.divide", key, params, conditions)


def _rational_part(a: Expr) -> Fraction:
    """The number in front of a one-term ``a`` (``\\frac{1}{2}`` for
    ``\\frac{1}{2}b``), else 1."""
    terms = read_sum(a, EXPANDED)
    return terms[0].coef if len(terms) == 1 else Fraction(1)


def quotient(top: Expr, bottom: Expr) -> Expr:
    """``\\frac{top}{bottom}`` written simply: common factors cancelled, a
    minus sign of the bottom or of a one-term top in front
    (``-\\frac{b}{a}``), the order of the letters kept otherwise
    (``\\frac{PV}{nR}``)."""
    negative = False
    if isinstance(bottom, Neg):
        bottom = bottom.arg
        negative = not negative
    if isinstance(top, Neg):
        top = top.arg
        negative = not negative
    value = _simpler(Frac(top, bottom))
    if not negative:
        return value
    if isinstance(value, Frac) and isinstance(value.num, Add):
        return Frac(expand(neg(value.num)), value.den)
    return value.arg if isinstance(value, Neg) else Neg(value)


def _simpler(e: Expr) -> Expr:
    """``e`` with common factors cancelled and fractions in fractions
    cleared, else as written."""
    cancelled = normalize(e, CANCEL)
    nested = (
        any(isinstance(n, Frac) for f in (e.num, e.den) for _, n in f.walk())
        if isinstance(e, Frac)
        else False
    )
    if nested or _size(cancelled) < _size(e) or not isinstance(e, Frac):
        return cancelled
    return e


def _size(e: Expr) -> int:
    return sum(1 for _ in e.walk())


def _side(a: Expr, b: Expr, u: Expr) -> Expr:
    if _is_zero(a):
        return b
    if _is_zero(b):
        return times_unknown(a, u)
    return add(times_unknown(a, u), b)


def _terms(coefficients: list[Expr], u: Expr) -> Expr:
    return add(*(times_unknown(k, u) for k in coefficients))


def _plus(left: Expr, b: Expr) -> Expr:
    return left if _is_zero(b) else add(left, b)


def _moved(e: Expr) -> tuple[Expr, str]:
    """What is subtracted from both sides to move ``e`` (or added, when
    every term of ``e`` has a minus sign), and the message."""
    terms = read_sum(e, EXPANDED)
    if terms and all(t.coef < 0 for t in terms):
        return expand(neg(e)), "eq-add"
    return e, "eq-subtract"


# -- roots ----------------------------------------------------------------------------------------
def _root(s: Steps, x: Sym, n: int) -> bool:
    """``x^n = k`` to its real solutions."""
    current = s.current
    if not (isinstance(current, Eq) and current.lhs == Pow(x, Int(n))):
        return isinstance(current, In)  # the power cancelled: done
    k = current.rhs
    if _is_zero(k):
        s.go(Eq(x, Int(0)), "eq.root", "eq-root-zero", {"x": x, "power": current.lhs, "k": k})
        return True
    square = _square_base(k) if n == 2 else None
    r = square or (Root(k) if n == 2 else Root(k, Int(n)))
    params: dict[str, Param] = {"x": x, "power": current.lhs, "k": k, "n": n, "root": r}
    if n % 2 == 1:
        key = "eq-cube-root" if n == 3 else "eq-odd-root"
        s.go(Eq(x, r), "eq.root", key, params)
        return True
    both = Or((Eq(x, r), Eq(x, Neg(r))))
    if square is not None or Facts().nonnegative(k):
        s.go(both, "eq.root", "eq-square-root" if n == 2 else "eq-even-root", params)
        return True
    condition = nonnegative_condition(k)
    key = "eq-square-root-parameter" if n == 2 else "eq-even-root-parameter"
    _go(s, both, "eq.root", key, {**params, **_stated((condition,))}, (condition,))
    return True


def _square_base(k: Expr) -> Expr | None:
    """``2a`` for ``4a^2``, ``\\sqrt 2\\,a`` for ``2a^2``: the solutions of ``x^2 = 4a^2`` are
    ``\\pm 2a``, whatever the sign of ``a`` is."""
    if isinstance(k, Frac):
        above, below = _square_base(k.num), _square_base(k.den)
        return None if above is None or below is None else Frac(above, below)
    if isinstance(k, Mul):
        bases = [_square_base(f) for f in k.factors]
        found = [b for b in bases if b is not None]
        return mul(*found) if len(found) == len(bases) else None
    if isinstance(k, Int):
        if k.value <= 0:
            return None
        whole, rest = square_part(k.value)
        parts = [Int(whole)] * (whole != 1) + [Root(Int(rest))] * (rest != 1)
        return mul(*parts) if parts else Int(1)
    if isinstance(k, Pow) and isinstance(k.exp, Int) and k.exp.value > 0 and k.exp.value % 2 == 0:
        return k.base if k.exp.value == 2 else Pow(k.base, Int(k.exp.value // 2))
    return None


# -- degree 2 -------------------------------------------------------------------------------------
def _quadratic(s: Steps, left: list[Expr], right: list[Expr], x: Sym, ctx: Context) -> bool:
    """``a x^2 + b x + c = 0`` by the quadratic formula; with ``c = 0`` by
    taking out ``x``."""
    lp, rp = _padded(left, 3), _padded(right, 3)
    c, b, a = (expand(sub(lp[i], rp[i])) for i in range(3))
    if _is_zero(a):
        return False
    if any(not _is_zero(k) for k in rp):
        moved, message = _moved_side(s)
        s.go(Eq(_polynomial((c, b, a), x), Int(0)), "eq.move_all", message, {"term": moved})
    elif s.current != Eq(_polynomial((c, b, a), x), Int(0)):
        s.go(
            Eq(_polynomial((c, b, a), x), Int(0)),
            "eq.simplify_sides",
            "eq-simplify-sides",
            level=Level.MINOR,
        )
    if _is_zero(c):
        return _factor_out_unknown(s, a, b, x, ctx)
    d = expand(sub(power(b, 2), mul(Int(4), a, c)))
    plain = Facts()
    conditions: list[Condition] = list(nonzero_conditions(a))
    if _square_base(d) is None and not plain.nonnegative(d):
        conditions.append(nonnegative_condition(d))
    root = _square_base(d) or Root(d)
    top_plus = _top(b, root, 1)
    top_minus = _top(b, root, -1)
    bottom = expand(mul(Int(2), a))
    v1, v2 = _over(top_plus, bottom), _over(top_minus, bottom)
    params: dict[str, Param] = {"x": x, "a": a, "b": b, "c": c, "d": d}
    values = Or((Eq(x, v1), Eq(x, v2)))
    if conditions:
        stated = tuple(conditions)
        params.update(_stated(stated))
        _go(s, values, "eq.quadratic_formula", "eq-quadratic-formula-parameter", params, stated)
    else:
        s.go(values, "eq.quadratic_formula", "eq-quadratic-formula-parameter-real", params)
    if not isinstance(root, Root):
        shorter = Or((Eq(x, _reduced(v1)), Eq(x, _reduced(v2))))
        if shorter != values:
            s.go(shorter, "eq.simplify_roots", "eq-reduce-roots", level=Level.MINOR)
    return True


def _reduced(e: Expr) -> Expr:
    """``3a + b`` for ``\\frac{6a + 2b}{2}``"""
    return min((e, normalize(e, CANCEL), expand(e)), key=_size)


def _factor_out_unknown(s: Steps, a: Expr, b: Expr, x: Sym, ctx: Context) -> bool:
    """``a x^2 + b x = 0``: ``x (a x + b) = 0``, so ``x = 0`` or
    ``a x + b = 0``, solved in turn."""
    inner = _polynomial((b, a), x)
    s.go(Eq(mul(x, inner), Int(0)), "eq.factor_out", "eq-factor-out", {"factor": x})
    s.go(Or((Eq(x, Int(0)), Eq(inner, Int(0)))), "eq.zero_product", "eq-zero-product")
    return solve_each(s, x, ctx, _solve_case)


def _solve_case(goal: Eq, x: Sym, ctx: Context) -> Derivation | None:
    return solve_literal(goal, x, ctx) or solve_linear(goal, x, ctx)


def _moved_side(s: Steps) -> tuple[Expr, str]:
    current = s.current
    assert isinstance(current, Eq)
    if isinstance(current.rhs, Neg):
        return current.rhs.arg, "eq-add"
    return current.rhs, "eq-subtract"


def _polynomial(c: tuple[Expr, ...], x: Sym) -> Expr:
    """``a x^2 + b x + c``, highest degree first."""
    terms = []
    for k in range(len(c) - 1, -1, -1):
        if _is_zero(c[k]):
            continue
        u: Expr = Int(1) if k == 0 else x if k == 1 else Pow(x, Int(k))
        terms.append(c[k] if k == 0 else times_unknown(c[k], u))
    return add(*terms) if terms else Int(0)


def _top(b: Expr, root: Expr, sign: int) -> Expr:
    """``-b + \\sqrt{d}`` or ``-b - \\sqrt{d}``."""
    minus_b = expand(neg(b))
    signed = root if sign > 0 else Neg(root)
    return signed if _is_zero(minus_b) else add(minus_b, signed)


def _over(top: Expr, bottom: Expr) -> Expr:
    if rational_value(bottom) == 1:
        return top
    return Frac(top, bottom)


__all__ = [
    "negated",
    "nonnegative_condition",
    "nonzero_conditions",
    "parameter_domain",
    "positive_conditions",
    "solve_literal",
    "solve_literal_inequality",
]
