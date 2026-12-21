"""Helpers shared by the integral rules: reading an integrand (constant
factors, linear arguments, polynomials) and building steps.

Everything here is exact and deterministic. Results are checked by the
verifier like any other step, so a helper may refuse (return ``None``) but
must never guess.
"""

from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction

from incal.algebra import poly
from incal.algebra.terms import Options, Term, expand, normalize, read_sum, write_sum
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    Derivative,
    Expr,
    Frac,
    Int,
    Integral,
    Meta,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.solvers.derivative import has_derivative, solve_derivative

TIDY = Options()
"""Each term simplified on its own (no expanding)."""
EXPANDED = Options(factor=False, expand=True, combine=True)
"""Products of sums multiplied out and like terms combined."""
FULL = Options(factor=True, expand=True, combine=True, cancel=True, identities=True)

PAREN = Meta(hints=("paren",))
"""Print hint: always in brackets (``dv = (x + 1)\\,dx``)."""


def depends(e: Expr, x: Sym) -> bool:
    """True if ``e`` depends on ``x``."""
    return not e.free_of(x)


def integral(f: Expr, x: Sym) -> Integral:
    """``\\int f\\,dx``."""
    return Integral(f, x)


def is_indefinite(e: Expr) -> bool:
    """True for an indefinite integral node."""
    return isinstance(e, Integral) and e.lower is None


def has_integral(e: Expr) -> bool:
    """True if an indefinite integral is left anywhere in ``e``."""
    return any(is_indefinite(n) for _, n in e.walk())


def tidy(e: Expr) -> Expr:
    """``e`` with each term simplified on its own."""
    return normalize(e, TIDY)


def bracketed(e: Expr) -> Expr:
    """``e`` printed in brackets when it is a sum (for ``dv = (x+1)\\,dx``)."""
    if isinstance(e, Add):
        return Add(e.terms, PAREN)
    return e


# -- constant factors ------------------------------------------------------------------
def split_constant(f: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``f = c · g`` with ``c ≠ 1`` free of ``x``: returns ``(c, g)``.

    Reads products, minus signs are left to the negation rule, and
    fractions with a constant denominator (``\\frac{x^2}{3}`` → ``(\\frac{1}{3},
    x^2)``) or a constant factor in the numerator."""
    if isinstance(f, Mul):
        consts = [c for c in f.factors if not depends(c, x)]
        rest = [c for c in f.factors if depends(c, x)]
        if consts and rest:
            return mul(*consts), mul(*rest)
        return None
    if isinstance(f, Frac):
        if not depends(f.den, x) and depends(f.num, x):
            inner = split_constant(f.num, x)
            if inner is not None:
                c, g = inner
                return Frac(c, f.den), g
            return Frac(Int(1), f.den), f.num
        if depends(f.den, x):
            if not depends(f.num, x) and f.num != Int(1):
                return f.num, Frac(Int(1), f.den)
            if isinstance(f.num, Mul):
                consts = [c for c in f.num.factors if not depends(c, x)]
                rest = [c for c in f.num.factors if depends(c, x)]
                if consts and rest:
                    return mul(*consts), Frac(mul(*rest), f.den)
            if isinstance(f.den, Mul):
                consts = [c for c in f.den.factors if not depends(c, x)]
                rest = [c for c in f.den.factors if depends(c, x)]
                if consts and rest:
                    return Frac(Int(1), mul(*consts)), Frac(f.num, mul(*rest))
    return None


# -- linear arguments ----------------------------------------------------------------------
def linear_parts(u: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``u = a x + b`` with ``a ≠ 0`` and ``b`` free of ``x``: ``(a, b)``.

    ``a`` and ``b`` are in display form (``b`` is ``0`` when absent)."""
    if u == x:
        return Int(1), Int(0)
    if not depends(u, x):
        return None
    slope: list[Term] = []
    rest: list[Term] = []
    for t in read_sum(u, EXPANDED):
        moving = [i for i, (b, e) in enumerate(t.factors) if depends(b, x) or _exp_depends(e, x)]
        if not moving:
            rest.append(t)
            continue
        if len(moving) != 1 or t.factors[moving[0]] != (x, Fraction(1)):
            return None
        others = tuple(f for i, f in enumerate(t.factors) if i != moving[0])
        slope.append(Term(t.coef, others))
    if not slope:
        return None
    a = write_sum(slope, TIDY)
    if rational_value(a) == 0:
        return None
    return a, write_sum(rest, TIDY) if rest else Int(0)


def _exp_depends(e: object, x: Sym) -> bool:
    return isinstance(e, Expr) and depends(e, x)


# -- polynomials ---------------------------------------------------------------------------
def as_poly(e: Expr, x: Sym) -> poly.Poly | None:
    """The coefficients of ``e`` as a polynomial in ``x`` with rational
    coefficients (constant first), or ``None``."""
    coefficients: dict[int, Fraction] = {}
    for t in read_sum(expand(e), EXPANDED):
        degree = 0
        for base, exp in t.factors:
            if base != x or not isinstance(exp, Fraction) or exp.denominator != 1 or exp < 0:
                return None
            degree += int(exp)
        if degree > poly.MAX_DEGREE:
            return None
        coefficients[degree] = coefficients.get(degree, Fraction(0)) + t.coef
    if not coefficients:
        return ()
    top = max(coefficients)
    return poly.trim([coefficients.get(i, Fraction(0)) for i in range(top + 1)])


def constant_coefficients(e: Expr, x: Sym) -> list[Expr] | None:
    """The coefficients of ``e`` as a polynomial in ``x`` (constant first),
    each an expression free of ``x``: ``x^2 + \\sqrt{2}x + 1`` gives
    ``[1, \\sqrt{2}, 1]``. ``None`` when ``e`` is not a polynomial in ``x``."""
    for _, n in e.walk():  # cheap refusals before expanding
        if isinstance(n, Frac):
            if depends(n.den, x):
                return None
        elif (isinstance(n, (Apply, Root, Integral, Derivative)) and depends(n, x)) or (
            isinstance(n, Pow) and depends(n.exp, x)
        ):
            return None
    by_degree: dict[int, list[Term]] = {}
    for t in read_sum(expand(e), EXPANDED):
        degree = 0
        rest: list[tuple[Expr, Fraction | Expr]] = []
        for base, exp in t.factors:
            if base == x:
                if not isinstance(exp, Fraction) or exp.denominator != 1 or exp < 0:
                    return None
                degree += int(exp)
            elif depends(base, x) or _exp_depends(exp, x):
                return None
            else:
                rest.append((base, exp))
        if degree > poly.MAX_DEGREE:
            return None
        by_degree.setdefault(degree, []).append(Term(t.coef, tuple(rest)))
    if not by_degree:
        return []
    return [
        write_sum(by_degree[i], EXPANDED) if i in by_degree else Int(0)
        for i in range(max(by_degree) + 1)
    ]


def poly_expr(p: poly.Poly, x: Sym) -> Expr:
    """A polynomial in descending powers: ``3x^2 - x + 5``."""
    terms: list[Expr] = []
    for i in range(len(p) - 1, -1, -1):
        c = p[i]
        if c == 0:
            continue
        monomial: Expr | None = None if i == 0 else (x if i == 1 else Pow(x, Int(i)))
        magnitude = abs(c)
        if monomial is None:
            body: Expr = num(magnitude)
        elif magnitude == 1:
            body = monomial
        elif magnitude.denominator == 1:
            body = Mul((Int(magnitude.numerator), monomial))
        else:
            numer = (
                monomial if magnitude.numerator == 1 else Mul((Int(magnitude.numerator), monomial))
            )
            body = Frac(numer, Int(magnitude.denominator))
        terms.append(Neg(body) if c < 0 else body)
    if not terms:
        return Int(0)
    return add(*terms)


# -- steps -----------------------------------------------------------------------------------
def rewrite_step(
    rule_id: str,
    message: str,
    before: Expr,
    after: Expr,
    params: Mapping[str, Param] | None = None,
    *,
    cost: float = 1.0,
    level: Level = Level.MAJOR,
    conditions: tuple[Expr, ...] = (),
    bindings: tuple[tuple[str, Expr], ...] = (),
    method_note: str | None = None,
) -> Step:
    """One rewrite step of the whole expression."""
    return Step(
        rule_id=rule_id,
        kind=StepKind.REWRITE,
        level=level,
        title=Msg.of(f"{message}.title", params),
        explanation=Msg.of(message, params),
        before=before,
        after=after,
        focus_before=((),),
        focus_after=((),),
        bindings=bindings,
        conditions_added=conditions,
        method_note=method_note,
        cost=cost,
    )


def subproblem(goal: Expr, d: Derivation) -> Step:
    """The solution of a sub-problem, shown as a collapsible step."""
    return Step(
        rule_id="core.subproblem",
        kind=StepKind.SUBPROBLEM,
        level=Level.MINOR,
        title=Msg.of("core-subproblem.title", {"problem": goal}),
        explanation=Msg.of("core-subproblem", {"problem": goal, "result": d.result}),
        before=goal,
        after=d.result,
        children=d.steps,
        cost=d.cost,
    )


def goal_step(  # noqa: PLR0917 - mirrors Step
    rule_id: str,
    message: str,
    before: Expr,
    after: Expr,
    children: tuple[Step, ...],
    params: Mapping[str, Param] | None = None,
    *,
    cost: float,
    conditions: tuple[Expr, ...] = (),
    bindings: tuple[tuple[str, Expr], ...] = (),
    method_note: str | None = None,
) -> Step:
    """A method applied to a whole integral: its steps are the children."""
    return Step(
        rule_id=rule_id,
        kind=StepKind.GOAL,
        level=Level.MAJOR,
        title=Msg.of(f"{message}.title", params),
        explanation=Msg.of(message, params),
        before=before,
        after=after,
        focus_before=((),),
        focus_after=((),),
        bindings=bindings,
        conditions_added=conditions,
        children=children,
        method_note=method_note,
        cost=cost,
    )


FN_POWER = Meta(hints=("fn_power",))


def power(base: Expr, exp: Expr) -> Expr:
    """``base^{exp}``, printed ``\\sin^2 x`` (not ``(\\sin x)^2``) when ``base``
    is a function of one argument and the exponent is not negative."""
    value = rational(exp)
    if (
        isinstance(base, Apply)
        and len(base.args) == 1
        and base.fn != "abs"
        and (value is None or value > 0)
    ):
        return Pow(base, exp, FN_POWER)
    return Pow(base, exp)


def fresh_symbol(avoid: Expr, preferred: tuple[str, ...] = ("u", "v", "w", "t", "s")) -> Sym:
    """A one-letter real symbol that does not occur in ``avoid``."""
    used = {s.name for s in avoid.free_symbols()}
    for name in preferred:
        if name not in used:
            return Sym(name)
    i = 1
    while f"u_{i}" in used:
        i += 1
    return Sym(f"u_{i}")


def derivative(g: Expr, x: Sym) -> Derivation | None:
    """The native derivative solver's derivation of ``\\frac{d}{dx} g``."""
    from incal.solvers.integral.search import remembered_derivative  # noqa: PLC0415 - cycle

    return remembered_derivative(g, x, _derivative)


def _derivative(g: Expr, x: Sym) -> Derivation | None:
    d = solve_derivative(Derivative(g, x), Context(variable=x))
    if d is None or has_derivative(d.result):
        return None
    return d


def rational(e: Expr) -> Fraction | None:
    """The exact value of a numeric expression (``None`` otherwise)."""
    return rational_value(e)
