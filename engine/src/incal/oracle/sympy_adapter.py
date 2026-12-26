"""SymPy behind an adapter (docs/03 §6, ADR-0003, ADR-0012).

This is the ONLY module that imports SymPy (CI policy check). SymPy objects
are built directly from IR nodes; strings are never parsed (no ``sympify``,
``parse_expr`` or ``eval``).

* :func:`to_sympy`: IR → SymPy (with evaluation: the oracle wants canonical
  math).
* :func:`from_sympy`: SymPy → IR in a readable form (``x**-1`` → ``1/x``,
  ``-1*a`` → ``-a``, terms by descending degree).
"""

from __future__ import annotations

import functools
from typing import Any

import sympy

from incal.ir.build import PI, E, I, add, mul, num, system_answer
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    And,
    Apply,
    At,
    BigOperator,
    Bounds,
    Claim,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Domain,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Integral,
    Interval,
    Le,
    Limit,
    Lt,
    Mul,
    Ne,
    Neg,
    Or,
    Piecewise,
    Pow,
    Product,
    Rat,
    Root,
    Sum,
    Sym,
    Transform,
    Union,
)
from incal.oracle.errors import NoLimitError, OracleError
from incal.oracle.limits import time_limit

SympyExpr = Any  # SymPy is untyped

_FUNCS: dict[str, Any] = {
    "sin": sympy.sin,
    "cos": sympy.cos,
    "tan": sympy.tan,
    "cot": sympy.cot,
    "sec": sympy.sec,
    "csc": sympy.csc,
    "arcsin": sympy.asin,
    "arccos": sympy.acos,
    "arctan": sympy.atan,
    "arccot": sympy.acot,
    "arcsec": sympy.asec,
    "arccsc": sympy.acsc,
    "sinh": sympy.sinh,
    "cosh": sympy.cosh,
    "tanh": sympy.tanh,
    "coth": sympy.coth,
    "sech": sympy.sech,
    "csch": sympy.csch,
    "arsinh": sympy.asinh,
    "arcosh": sympy.acosh,
    "artanh": sympy.atanh,
    "exp": sympy.exp,
    "ln": sympy.log,
    "abs": sympy.Abs,
    "erf": sympy.erf,
    "erfc": sympy.erfc,
    "erfi": sympy.erfi,
    "Si": sympy.Si,
    "Ci": sympy.Ci,
    "Shi": sympy.Shi,
    "Chi": sympy.Chi,
    "Ei": sympy.Ei,
    "li": sympy.li,
    "Gamma": sympy.gamma,
    "FresnelS": sympy.fresnels,
    "FresnelC": sympy.fresnelc,
    "factorial": sympy.factorial,
    "binomial": sympy.binomial,
    # the same arguments in the same order (parameter m = k^2 for the
    # elliptic integrals, as in IR; checked against mpmath in the tests)
    "EllipticF": sympy.elliptic_f,
    "EllipticE": sympy.elliptic_e,
    "EllipticPi": sympy.elliptic_pi,
    "EllipticK": sympy.elliptic_k,
    "uppergamma": sympy.uppergamma,
    "zeta": sympy.zeta,
    "expint": sympy.expint,
    "polygamma": sympy.polygamma,
    "besselj": sympy.besselj,
}
_BACK: dict[Any, str] = {v: k for k, v in _FUNCS.items() if k != "zeta"}
"""``\\zeta(3)`` is not an answer of an engine: the solver of Mellin transforms uses it."""

INTEGRATE_SECONDS = 8.0
SYMBOLIC_SECONDS = 3.0
"""Time for one symbolic zero test: ``simplify`` can run for minutes on a
true identity (the numeric check has decided already; this only upgrades
NUMERIC to PASSED)."""
"""Time limit of one SymPy integration (docs/13 §5: integrals 8 s sync)."""


def version() -> str:
    """Name and version of this oracle."""
    return f"sympy {sympy.__version__}"


def _symbol(s: Sym) -> SympyExpr:
    flags = {
        Domain.REAL: {"real": True},
        Domain.POSITIVE: {"positive": True},
        Domain.NEGATIVE: {"negative": True},
        Domain.INTEGER: {"integer": True},
        Domain.NATURAL: {"integer": True, "positive": True},
        Domain.COMPLEX: {},
    }[s.domain]
    return sympy.Symbol(s.name, **flags)


def to_sympy(e: Expr) -> SympyExpr:
    """Convert IR to an (evaluated) SymPy expression."""
    if isinstance(e, Int):
        return sympy.Integer(e.value)
    if isinstance(e, Rat):
        return sympy.Rational(e.p, e.q)
    if isinstance(e, Dec):
        return sympy.Rational(e.text)  # exact: "2.50" -> 5/2 (no float rounding)
    if isinstance(e, Sym):
        return _symbol(e)
    if isinstance(e, Const):
        table = {
            ConstKind.E: sympy.E,
            ConstKind.PI: sympy.pi,
            ConstKind.I: sympy.I,
            ConstKind.EULER: sympy.EulerGamma,
            ConstKind.INF: sympy.oo,
            ConstKind.NEG_INF: -sympy.oo,
            ConstKind.UNDEFINED: sympy.nan,
        }
        return table[e.kind]
    if isinstance(e, Add):
        return sympy.Add(*[to_sympy(t) for t in e.terms])
    if isinstance(e, Mul):
        return sympy.Mul(*[to_sympy(f) for f in e.factors])
    if isinstance(e, Neg):
        return -to_sympy(e.arg)
    if isinstance(e, Frac):
        return to_sympy(e.num) / to_sympy(e.den)
    if isinstance(e, Pow):
        return sympy.Pow(to_sympy(e.base), to_sympy(e.exp))
    if isinstance(e, Root):
        r, k = to_sympy(e.radicand), to_sympy(e.index)
        return sympy.real_root(r, k) if k.is_odd else sympy.root(r, k)
    if isinstance(e, Apply):
        args = [to_sympy(a) for a in e.args]
        if e.fn == "log":
            return sympy.log(args[1], args[0])
        if e.fn == "polylog":
            return sympy.polylog(args[0], args[1])
        if e.fn == "hyp2f1":
            a, b, c, z = args
            return sympy.hyper([a, b], [c], z)
        if e.fn == "step":
            return sympy.Heaviside(args[0], 1)
        if e.fn == "sgn":
            return sympy.sign(args[0])
        if e.fn == "rect":
            u = args[0]
            return sympy.Heaviside(u + sympy.Rational(1, 2)) - sympy.Heaviside(
                u - sympy.Rational(1, 2)
            )
        if e.fn == "tri":
            return sympy.Max(0, 1 - sympy.Abs(args[0]))
        if e.fn == "sinc":
            return sympy.sinc(sympy.pi * args[0])
        if e.fn == "impulse":
            return sympy.DiracDelta(*args)
        if e.fn == "digamma":
            return sympy.polygamma(0, args[0])  # SymPy's digamma is polygamma(0, ·)
        if e.fn == "tan" and any(s.domain is Domain.INTEGER for s in e.args[0].free_symbols()):
            # SymPy 1.14 evaluates tan(a + π k), k an integer symbol, wrongly
            # (tan(3π/4 + π k) to 1); its sin and cos are right.
            return sympy.sin(args[0]) / sympy.cos(args[0])
        fn = _FUNCS.get(e.fn)
        if fn is None:
            return sympy.Function(e.fn)(*args)
        return fn(*args)
    if isinstance(e, Derivative):
        return sympy.Derivative(to_sympy(e.expr), (_symbol(e.var), e.order))
    if isinstance(e, At):
        return sympy.Subs(to_sympy(e.expr), _symbol(e.var), to_sympy(e.point))
    if isinstance(e, Bounds):
        body, var = to_sympy(e.expr), _symbol(e.var)
        return sympy.Subs(body, var, to_sympy(e.upper)) - sympy.Subs(body, var, to_sympy(e.lower))
    if isinstance(e, Integral):
        f, x = to_sympy(e.expr), _symbol(e.var)
        if e.lower is None or e.upper is None:
            return sympy.Integral(f, x)
        return sympy.Integral(f, (x, to_sympy(e.lower), to_sympy(e.upper)))
    if isinstance(e, Transform):
        # SymPy's own Fourier transform has e^{-2πixk}; it has none with e^{-iωt}
        kind = {
            "laplace": sympy.LaplaceTransform,
            "inverse_laplace": sympy.InverseLaplaceTransform,
            "fourier_frequency": sympy.FourierTransform,
            "inverse_fourier_frequency": sympy.InverseFourierTransform,
            "mellin": sympy.MellinTransform,
        }.get(e.kind)
        if kind is None:
            raise OracleError(f"SymPy has no transform for the kind {e.kind}")
        args = [to_sympy(e.expr), _symbol(e.var), to_sympy(e.target)]
        return kind(*args, None) if e.kind == "inverse_laplace" else kind(*args)
    if isinstance(e, Piecewise):
        return sympy.Piecewise(*[(to_sympy(v), to_sympy(c)) for v, c in e.pieces])
    if isinstance(e, Claim) and e.kind == "otherwise":
        return sympy.true
    if isinstance(e, (And, Or)):
        joined = sympy.And if isinstance(e, And) else sympy.Or
        return joined(*[to_sympy(i) for i in e.items])
    if isinstance(e, BigOperator):
        make = sympy.Sum if isinstance(e, Sum) else sympy.Product
        return make(to_sympy(e.expr), (_symbol(e.var), to_sympy(e.lower), to_sympy(e.upper)))
    if isinstance(e, Eq):
        return sympy.Eq(to_sympy(e.lhs), to_sympy(e.rhs), evaluate=False)
    if isinstance(e, (Ne, Lt, Le, Gt, Ge)):
        relation = _RELATIONALS[type(e)]
        return relation(to_sympy(e.lhs), to_sympy(e.rhs), evaluate=False)
    raise OracleError(f"{type(e).__name__} is not supported by the SymPy adapter yet")


_PERIODIC = frozenset({"sin", "cos", "tan", "cot", "sec", "csc"})

_RELATIONALS: dict[type[Expr], Any] = {
    Ne: sympy.Ne,
    Lt: sympy.Lt,
    Le: sympy.Le,
    Gt: sympy.Gt,
    Ge: sympy.Ge,
}


def from_sympy(s: SympyExpr) -> Expr:
    """Convert SymPy to readable IR."""
    if s.is_Integer:
        return num(int(s))
    if s.is_Rational:
        return num(int(s.p)) if s.q == 1 else _signed_frac(int(s.p), int(s.q))
    if s.is_Symbol:
        return Sym(s.name, _domain(s))
    if s is sympy.E:
        return E
    if s is sympy.pi:
        return PI
    if s is sympy.I:
        return I
    if s is sympy.oo:
        return Const(ConstKind.INF)
    if s is sympy.S.NegativeInfinity:
        return Const(ConstKind.NEG_INF)
    if s.is_Add:
        terms = list(s.as_ordered_terms())
        out = [from_sympy(terms[0])]
        for t in terms[1:]:
            ir = from_sympy(t)
            out.append(ir)
        return add(*out)
    if s.is_Mul:
        return _from_mul(s)
    if s.is_Pow:
        base, exp = s.as_base_exp()
        if exp.is_Rational and exp < 0:
            den = from_sympy(sympy.Pow(base, -exp))
            return Frac(Int(1), den)
        if exp == sympy.Rational(1, 2):
            return Root(from_sympy(base), Int(2))
        if base is sympy.E:
            return Pow(E, from_sympy(exp))
        return Pow(from_sympy(base), from_sympy(exp))
    if isinstance(s, sympy.exp):
        return Pow(E, from_sympy(s.args[0]))
    if isinstance(s, sympy.log) and len(s.args) == 1:
        return Apply("ln", (from_sympy(s.args[0]),))
    if isinstance(s, sympy.sign):
        # sign(u) = u/|u| wherever u ≠ 0 (the real root is written with it)
        u = from_sympy(s.args[0])
        return Frac(u, Apply("abs", (u,)))
    if isinstance(s, sympy.DiracDelta):
        # A point mass from differentiating sign(u): zero wherever the
        # classical derivative exists.
        return Int(0)
    special = _special_from_sympy(s)
    if special is not None:
        return special
    fn = _BACK.get(s.func)
    if fn is not None:
        return Apply(fn, tuple(from_sympy(a) for a in s.args))
    if isinstance(s, sympy.Derivative):
        ((var, order),) = s.variable_count
        return Derivative(from_sympy(s.expr), Sym(var.name, _domain(var)), int(order))
    if isinstance(s, sympy.polylog):
        return Apply("polylog", (from_sympy(s.args[0]), from_sympy(s.args[1])))
    if isinstance(s, sympy.Integral) and len(s.limits) == 1:
        (limit,) = s.limits
        var = Sym(limit[0].name, _domain(limit[0]))
        if len(limit) == 3:
            return Integral(from_sympy(s.function), var, from_sympy(limit[1]), from_sympy(limit[2]))
        return Integral(from_sympy(s.function), var)
    if isinstance(s, (sympy.Sum, sympy.Product)) and len(s.limits) == 1:
        ((index, lo, hi),) = s.limits
        # the index is a whole number whatever SymPy assumed about it
        whole = sympy.Symbol(index.name, integer=True)
        kind = Sum if isinstance(s, sympy.Sum) else Product
        return kind(
            from_sympy(s.function.subs(index, whole)),
            Sym(index.name, Domain.INTEGER),
            from_sympy(lo),
            from_sympy(hi),
        )
    raise OracleError(f"cannot convert {type(s).__name__} from SymPy")


def _special_from_sympy(s: SympyExpr) -> Expr | None:
    """``hyper([a, b], [c], z)`` → ``hyp2f1``; ``polygamma(0, x)`` (SymPy's
    ``digamma``) → ``digamma``; ``lowergamma(a, x) = Γ(a) - Γ(a, x)``."""
    if isinstance(s, sympy.hyper):
        if len(s.ap) != 2 or len(s.bq) != 1:
            raise OracleError(f"cannot convert {len(s.ap)}F{len(s.bq)} from SymPy")
        a, b = (from_sympy(t) for t in s.ap)
        return Apply("hyp2f1", (a, b, from_sympy(s.bq[0]), from_sympy(s.argument)))
    if isinstance(s, sympy.polygamma) and s.args[0] == 0:
        return Apply("digamma", (from_sympy(s.args[1]),))
    if isinstance(s, sympy.lowergamma):
        a, x = (from_sympy(t) for t in s.args)
        return add(Apply("Gamma", (a,)), Neg(Apply("uppergamma", (a, x))))
    return None


def _signed_frac(p: int, q: int) -> Expr:
    node = Frac(Int(abs(p)), Int(q))
    return Neg(node) if p < 0 else node


def _domain(s: SympyExpr) -> Domain:
    if s.is_positive:
        return Domain.POSITIVE
    if s.is_negative:
        return Domain.NEGATIVE
    if s.is_integer:
        return Domain.INTEGER
    if s.is_real:
        return Domain.REAL
    return Domain.COMPLEX


def _from_mul(s: SympyExpr) -> Expr:
    coeff, rest = s.as_coeff_mul()
    numer: list[Expr] = []
    denom: list[Expr] = []
    for f in rest:
        base, exp = f.as_base_exp()
        if exp.is_Rational and exp < 0:
            denom.append(from_sympy(sympy.Pow(base, -exp)))
        else:
            numer.append(from_sympy(f))
    negative = coeff < 0
    c = abs(coeff)
    if c != 1:
        if c.is_Rational and c.q != 1:
            denom.insert(0, Int(int(c.q)))
            if c.p != 1:
                numer.insert(0, Int(int(c.p)))
        else:
            numer.insert(0, from_sympy(c))
    body: Expr = mul(*numer) if numer else Int(1)
    if denom:
        body = Frac(body, mul(*denom))
    return Neg(body) if negative else body


# -- oracle services ---------------------------------------------------------
def differentiate(expr: Expr, var: Sym, order: int = 1) -> Expr:
    """The oracle's derivative, in readable IR."""
    return from_sympy(sympy.diff(to_sympy(expr), _symbol(var), order))


def integrate(expr: Expr, var: Sym, seconds: float = INTEGRATE_SECONDS) -> Expr:
    """An antiderivative of ``expr`` in ``var`` (no constant), as readable IR.

    Raises :class:`OracleError` when SymPy leaves the integral unevaluated,
    answers piecewise (cases on parameters) or runs out of time."""
    f = to_sympy(expr)
    with time_limit(seconds):
        result = sympy.integrate(f, _symbol(var))
    if result.has(sympy.Integral):
        raise OracleError("SymPy cannot integrate this")
    if result.has(sympy.Piecewise):
        raise OracleError("SymPy answers with cases")
    return from_sympy(result)


def integrate_definite(
    expr: Expr, var: Sym, lower: Expr, upper: Expr, seconds: float = INTEGRATE_SECONDS
) -> Expr:
    """The value of ``\\int_lower^upper expr\\,d(var)`` (``∞`` or ``-∞`` when it
    diverges to it)."""
    f, x = to_sympy(expr), _symbol(var)
    with time_limit(seconds):
        result = sympy.integrate(f, (x, to_sympy(lower), to_sympy(upper)))
    if result.has(sympy.Integral) or result.has(sympy.Piecewise):
        raise OracleError("SymPy cannot integrate this")
    if result is sympy.nan or result is sympy.zoo:
        raise OracleError("the integral has no value")
    return from_sympy(result)


def limit(
    expr: Expr, var: Sym, point: Expr, side: str | None = None, seconds: float = INTEGRATE_SECONDS
) -> Expr:
    """The value of ``\\lim_{var \\to point} expr`` from the ``side``
    ``"+"`` or ``"-"`` (both sides for ``None``; towards ``±∞`` from inside):
    a number, ``∞`` or ``-∞``. Raises :class:`NoLimitError` when SymPy says
    there is none (the one-sided limits differ, it answers with an interval:
    the values oscillate, or with complex infinity from both sides of a
    finite point), :class:`OracleError` when it cannot find it."""
    f, x, p = to_sympy(expr), _symbol(var), to_sympy(point)
    if p is sympy.oo or p is -sympy.oo:
        direction = "-" if p is sympy.oo else "+"
    else:
        direction = "+-" if side is None else side
    with time_limit(seconds):
        try:
            result = sympy.limit(f, x, p, dir=direction)
        except ValueError as err:  # "The limit does not exist since left hand limit = ..."
            if str(err).startswith("The limit does not exist"):
                raise NoLimitError(str(err)) from err
            raise OracleError(str(err)) from err
    if _oscillates(result):
        raise NoLimitError("SymPy finds no limit (the values oscillate)")
    if result.has(sympy.Limit) or result.has(sympy.AccumBounds):
        raise OracleError("SymPy finds no limit")
    # A pole of odd order: ∞ on one side of the point, -∞ on the other.
    if result is sympy.zoo and direction == "+-":
        raise NoLimitError("the limit has no value (the one-sided limits are ∞ and -∞)")
    if result is sympy.nan or result is sympy.zoo:
        raise OracleError("the limit has no value")
    return from_sympy(result)


def _oscillates(result: sympy.Expr) -> bool:
    """SymPy's answer for values that oscillate: an interval, or ``±∞``
    times the sign of an interval around 0 (``x \\sin x`` at ``∞``)."""
    if isinstance(result, sympy.AccumBounds):
        return True
    if not isinstance(result, sympy.Mul) or len(result.args) != 2:
        return False
    infinite = [a for a in result.args if a in (sympy.oo, -sympy.oo)]
    signs = [a for a in result.args if isinstance(a, sympy.sign)]
    if len(infinite) != 1 or len(signs) != 1:
        return False
    bounds = signs[0].args[0]
    return isinstance(bounds, sympy.AccumBounds) and bool(bounds.min < 0) and bool(bounds.max > 0)


SOLVE_SECONDS = 8.0
"""Time limit of one ``solveset``."""


def solve_real(equation: Expr, var: Sym, seconds: float = SOLVE_SECONDS) -> Expr:
    """The real solutions of ``equation`` in ``var`` as a solved statement
    (ADR-0017 §4): ``x = a or x = b``, ``x = a + p k`` for a family
    (``k`` an integer symbol not used by the equation), ``x \\in
    \\varnothing`` or ``x \\in \\mathbb{R}``. An inequality (``<``, ``≤``,
    ``>``, ``≥``, ``≠``, or a chain of two as ``and``) is answered as
    ``x \\in S`` for an interval, a finite set or a union of them.

    Raises :class:`OracleError` when SymPy answers with something else
    (a condition set, a root it cannot write in radicals) or runs out of
    time."""
    if not isinstance(equation, Eq):
        return _solve_inequality(equation, var, seconds)
    x = _symbol(var)
    lhs, rhs = to_sympy(equation.lhs), to_sympy(equation.rhs)
    with time_limit(seconds):
        found = sympy.solveset(sympy.Eq(lhs, rhs), x, sympy.S.Reals)
        if isinstance(found, sympy.ConditionSet):
            found = _times_log_base(lhs - rhs, x, found)
    used = {s.name for s in equation.free_symbols()}
    k = next(Sym(n, Domain.INTEGER) for n in ("k", "m", "n", "j", "l") if n not in used)
    cases = _solution_cases(found, var, k)
    if cases is None:
        return In(var, REALS)
    if not cases:
        return In(var, EMPTY_SET)
    return cases[0] if len(cases) == 1 else Or(tuple(cases))


FACTOR_SECONDS = 2.0
"""Time limit of one factorization over the rationals (fast in practice)."""


def irreducible_degrees(expr: Expr, var: Sym, seconds: float = FACTOR_SECONDS) -> tuple[int, ...]:
    """The degrees of the factors of the polynomial ``expr`` in ``var`` that
    are irreducible over ℚ (SymPy's ``factor_list``), in increasing order.
    ADR-0017 §7: SymPy is not asked to solve an equation with such a factor
    of degree 4 or more. Raises :class:`OracleError` when ``expr`` is not a
    polynomial with rational coefficients."""
    x = _symbol(var)
    try:
        with time_limit(seconds):
            p = sympy.Poly(to_sympy(expr), x)
            if not p.domain.is_QQ and not p.domain.is_ZZ:
                raise OracleError(f"coefficients in {p.domain}")
            _, factors = sympy.factor_list(p)
    except sympy.PolynomialError as err:
        raise OracleError(f"not a polynomial: {err}") from err
    return tuple(sorted(int(f.degree()) for f, _ in factors))


MAX_SYSTEM_SOLUTIONS = 24
"""More real solutions than this are not read (the answer would not be
checked point by point in time)."""


def solve_system(system: Expr, unknowns: tuple[Sym, ...], seconds: float = SOLVE_SECONDS) -> Expr:
    """The real solutions of a system of equations in ``unknowns`` as a
    solved statement (ADR-0017 §6, :func:`incal.ir.build.system_answer`):
    ``x = a and y = b``, an ``or`` of such points, ``(x, y) \\in
    \\varnothing``, or the unknowns that are not free written in terms of
    the free ones (``x = 2 - y and y \\in \\mathbb{R}``).

    A linear system is solved by ``linsolve`` (its free unknowns are the
    later ones, as in row reduction); another one by ``solve`` over real
    symbols. Raises :class:`OracleError` when a value is not real or its
    reality is unknown, when a solution with free unknowns is not a
    polynomial in them (it would hold only for some of their values), and
    when SymPy finds no answer or runs out of time."""
    equations = system.items if isinstance(system, And) else (system,)
    if not all(isinstance(e, Eq) for e in equations):
        raise OracleError("a system of equations is expected")
    syms = [_symbol(u) for u in unknowns]
    diffs = [to_sympy(e.lhs) - to_sympy(e.rhs) for e in equations if isinstance(e, Eq)]
    with time_limit(seconds):
        if all(_degree_at_most_one(d, syms) for d in diffs):
            found = sympy.linsolve(diffs, syms)
            solutions = [dict(zip(syms, point, strict=True)) for point in found]
        else:
            solutions = sympy.solve(diffs, syms, dict=True)
        points = [p for p in (_real_point(sol, syms) for sol in solutions) if p is not None]
    if len(points) > MAX_SYSTEM_SOLUTIONS:
        raise OracleError("too many solutions")
    points.sort(key=_point_order)
    distinct = list(dict.fromkeys(tuple(points)))
    return system_answer([[_value_ir(v) for v in p] for p in distinct], unknowns)


def _degree_at_most_one(d: SympyExpr, syms: list[SympyExpr]) -> bool:
    """``d`` is a polynomial of degree at most 1 in ``syms`` (other symbols
    are not allowed: a system has no parameters yet)."""
    if d.free_symbols - set(syms):
        raise OracleError("the system has symbols that are not unknowns")
    try:
        p = sympy.Poly(d, *syms)
    except sympy.PolynomialError:
        return False
    return bool(p.total_degree() <= 1)


def _real_point(
    solution: dict[SympyExpr, SympyExpr], syms: list[SympyExpr]
) -> tuple[SympyExpr | None, ...] | None:
    """The values of one solution in the order of ``syms`` (``None`` for a
    free unknown), or ``None`` when it is not real."""
    free = [s for s in syms if solution.get(s, s) == s]
    values: list[SympyExpr | None] = []
    for s in syms:
        v: SympyExpr = solution.get(s, s)
        if v == s:
            values.append(None)
            continue
        if v.free_symbols - set(free):
            raise OracleError("a value depends on an unknown that is not free")
        if free and not (v.is_polynomial(*free) and v.is_real):
            raise OracleError("a solution with free unknowns holds only for some of their values")
        real = v.is_real
        if real is False:
            return None
        if real is None:
            raise OracleError(f"cannot tell whether {v} is real")
        values.append(v)
    return tuple(values)


def _point_order(point: tuple[SympyExpr | None, ...]) -> tuple[Any, ...]:
    """Points in increasing order of their coordinates (free ones first)."""
    keys: list[Any] = []
    for v in point:
        if v is None or v.free_symbols:
            keys.append((0, 0.0, str(v)))
        else:
            keys.append((1, float(sympy.N(v, 30)), sympy.srepr(v)))
    return tuple(keys)


def _value_ir(v: SympyExpr | None) -> Expr | None:
    return None if v is None else from_sympy(v)


def _solve_inequality(statement: Expr, var: Sym, seconds: float) -> Expr:
    """``var ∈ S`` for the real solutions of an inequality or a chain."""
    parts = statement.items if isinstance(statement, And) else (statement,)
    if not all(isinstance(p, (Ne, Lt, Le, Gt, Ge)) for p in parts):
        raise OracleError(f"{type(statement).__name__} is not an inequality")
    if any(isinstance(n, Apply) and n.fn in _PERIODIC for _, n in statement.walk()):
        # SymPy 1.14 answers sin(x) > 1/2 over the reals with (pi/6, 5pi/6) only
        raise OracleError("SymPy solves periodic inequalities in one period only")
    x = _symbol(var)
    relations = [to_sympy(p) for p in parts]
    with time_limit(seconds):
        found = _defined_set(statement, var, x)
        for r in relations:
            found = sympy.Intersection(found, sympy.solveset(r, x, sympy.S.Reals))
        if found is sympy.S.Reals:
            return In(var, REALS)
        if found is sympy.S.EmptySet:
            return In(var, EMPTY_SET)
        pieces = [_rational_ends(p) for p in _real_pieces(found)]
    pieces.sort(key=_piece_order)
    items = tuple(_set_piece(p) for p in pieces)
    return In(var, items[0] if len(items) == 1 else Union(items))


_DEFINED_EVERYWHERE = frozenset(
    {"exp", "sinh", "cosh", "tanh", "arctan", "arccot", "arsinh", "abs", "erf", "erfc", "erfi"}
)


def _defined_set(statement: Expr, var: Sym, x: SympyExpr) -> SympyExpr:
    """The real numbers where every term of ``statement`` is defined, read
    from the IR before SymPy sees it: SymPy turns ``(x-2)·(x-2)^{-1}`` into
    ``1`` and would keep ``x = 2``. Raises :class:`OracleError` for a term
    whose domain is not modelled here."""
    found = sympy.S.Reals
    for _, n in statement.walk():
        if n.free_of(var):
            continue
        for r in _domain_relations(n, var):
            found = sympy.Intersection(found, sympy.solveset(r, x, sympy.S.Reals))
    return found


def _domain_relations(n: Expr, var: Sym) -> list[SympyExpr]:
    """Relations on ``var`` that say where the node ``n`` itself is defined
    (its arguments have their own)."""
    if isinstance(n, (Sym, Add, Mul, Neg, Eq, Ne, Lt, Le, Gt, Ge, And)):
        return []
    if isinstance(n, Frac):
        return [sympy.Ne(to_sympy(n.den), 0)]
    if isinstance(n, Pow):
        exponent = to_sympy(n.exp)
        if not n.exp.free_of(var):
            if n.base.free_of(var) and to_sympy(n.base).is_positive is True:
                return []
            raise OracleError("a power with a variable exponent and base")
        if not exponent.is_Rational:
            raise OracleError("a power with an irrational exponent")
        base = to_sympy(n.base)
        if exponent.is_integer:
            return [sympy.Ne(base, 0)] if exponent < 0 else []
        return [sympy.Gt(base, 0) if exponent < 0 else sympy.Ge(base, 0)]
    if isinstance(n, Root) and isinstance(n.index, Int) and n.index.value >= 2:
        return [sympy.Ge(to_sympy(n.radicand), 0)] if n.index.value % 2 == 0 else []
    if isinstance(n, Apply):
        if n.fn in _DEFINED_EVERYWHERE and len(n.args) == 1:
            return []
        if n.fn == "ln" and len(n.args) == 1:
            return [sympy.Gt(to_sympy(n.args[0]), 0)]
        if n.fn == "log" and len(n.args) == 2 and n.args[0].free_of(var):
            return [sympy.Gt(to_sympy(n.args[1]), 0)]
        if n.fn in ("arcsin", "arccos") and len(n.args) == 1:
            u = to_sympy(n.args[0])
            return [sympy.Ge(u, -1), sympy.Le(u, 1)]
    raise OracleError(f"no domain for {type(n).__name__} in an inequality")


def _real_pieces(s: SympyExpr) -> list[SympyExpr]:
    """``s`` as a list of intervals and finite sets (a complement of points
    in an interval is split at the points)."""
    if isinstance(s, (sympy.Interval, sympy.FiniteSet)):
        return [s]
    if isinstance(s, sympy.Union):
        return [p for a in s.args for p in _real_pieces(a)]
    if s is sympy.S.Reals:
        return [sympy.Interval(-sympy.oo, sympy.oo)]
    if isinstance(s, sympy.Complement) and isinstance(s.args[1], sympy.FiniteSet):
        whole, points = _real_pieces(s.args[0]), s.args[1]
        out: list[SympyExpr] = []
        for piece in whole:
            if not isinstance(piece, sympy.Interval):
                raise OracleError("SymPy removes points from a set that is not an interval")
            inside = sorted(
                (v for v in points.args if piece.contains(v) is sympy.true),
                key=lambda v: (v.evalf(30), sympy.default_sort_key(v)),
            )
            lo, left_open = piece.start, piece.left_open
            for v in inside:
                out.append(sympy.Interval(lo, v, left_open, True))
                lo, left_open = v, True
            out.append(sympy.Interval(lo, piece.end, left_open, piece.right_open))
        return out
    raise OracleError(f"SymPy answers with a {type(s).__name__}")


def _rational_ends(p: SympyExpr) -> SympyExpr:
    """``p`` with each end or point that simplifies to a rational number
    written as that number (SymPy leaves ``(1/2)^x > 8`` at
    ``x < -\\log 8/\\log 2``)."""

    def tidy(v: SympyExpr) -> SympyExpr:
        if v.is_Rational or v in (sympy.oo, -sympy.oo):
            return v
        simple = sympy.simplify(v)
        return simple if simple.is_Rational else v

    if isinstance(p, sympy.FiniteSet):
        return sympy.FiniteSet(*(tidy(v) for v in p.args))
    return sympy.Interval(tidy(p.start), tidy(p.end), p.left_open, p.right_open)


def _piece_order(p: SympyExpr) -> tuple[Any, Any]:
    start = p.start if isinstance(p, sympy.Interval) else min(p.args, key=lambda v: v.evalf(30))
    value = -sympy.oo if start is -sympy.oo else start.evalf(30)
    return (value, sympy.default_sort_key(p))


def _set_piece(p: SympyExpr) -> Expr:
    """An interval or a finite set of real numbers, in the IR."""
    if isinstance(p, sympy.FiniteSet):
        if any(v.is_real is not True for v in p.args):
            raise OracleError("SymPy gives a solution that is not known to be real")
        ordered = sorted(p.args, key=lambda v: (v.evalf(30), sympy.default_sort_key(v)))
        return FiniteSet(tuple(from_sympy(v) for v in ordered))
    ends = (p.start, p.end)
    if any(e not in (sympy.oo, -sympy.oo) and e.is_real is not True for e in ends):
        raise OracleError("SymPy gives an interval whose ends are not known to be real")
    return Interval(from_sympy(p.start), from_sympy(p.end), bool(p.left_open), bool(p.right_open))


def _times_log_base(difference: SympyExpr, x: sympy.Symbol, found: SympyExpr) -> SympyExpr:
    """A logarithm to a base ``b`` reaches SymPy as ``log(u)/log(b)``,
    which ``solveset`` often leaves as a condition set; times the nonzero
    number ``log(b)`` (the same solutions) it often solves the equation."""
    bases = sorted(
        (a for a in difference.atoms(sympy.log) if a.is_number and a.is_nonzero),
        key=sympy.default_sort_key,
    )
    for m in bases:
        again = sympy.solveset(sympy.expand(difference * m), x, sympy.S.Reals)
        if not isinstance(again, sympy.ConditionSet):
            return again
    return found


def _solution_cases(s: SympyExpr, var: Sym, k: Sym) -> list[Expr] | None:
    """``x = …`` for each solution or family; ``None`` for every real
    number."""
    if s is sympy.S.Reals:
        return None
    if s is sympy.S.EmptySet:
        return []
    if isinstance(s, sympy.FiniteSet):
        if any(v.is_real is not True for v in s.args):
            raise OracleError("SymPy gives a solution that is not known to be real")
        ordered = sorted(s.args, key=lambda v: (v.evalf(30), sympy.default_sort_key(v)))
        return [Eq(var, from_sympy(v)) for v in ordered]
    if isinstance(s, sympy.Union):
        parts: list[Expr] = []
        for part in s.args:
            found = _solution_cases(part, var, k)
            if found is None:
                return None
            parts.extend(found)
        return parts
    if isinstance(s, sympy.ImageSet) and s.base_sets == (sympy.S.Integers,):
        (n,) = s.lamda.variables
        body = sympy.expand(_reciprocal_inverses(s.lamda.expr))
        period, start = body.coeff(n, 1), body.coeff(n, 0)
        if period == 0 or body != sympy.expand(start + period * n):
            raise OracleError("SymPy gives a family that is not an arithmetic progression")
        if period.is_real is not True or start.is_real is not True:
            raise OracleError("SymPy gives a family that is not known to be real")
        step = mul(from_sympy(period), k)
        family = step if start == 0 else add(from_sympy(start), step)
        return [Eq(var, family)]
    raise OracleError(f"SymPy answers with a {type(s).__name__}")


def _reciprocal_inverses(e: SympyExpr) -> SympyExpr:
    """``e`` with ``asec a`` as ``acos(1/a)`` and ``acsc a`` as ``asin(1/a)``
    (how SymPy defines them), so that it can tell that the values are real."""
    return e.replace(sympy.asec, lambda a: sympy.acos(1 / a)).replace(
        sympy.acsc, lambda a: sympy.asin(1 / a)
    )


def evaluate_task(expr: Expr) -> Expr:
    """Evaluate unevaluated task nodes (derivatives) with SymPy."""
    return from_sympy(to_sympy(expr).doit())


def implicit_derivative(equation: Eq, y: Sym, x: Sym) -> Expr:
    """``\\frac{dy}{dx}`` of ``equation`` (``y`` a plain symbol standing for
    ``y(x)``), as an expression in ``x`` and ``y``."""
    f = to_sympy(equation.lhs) - to_sympy(equation.rhs)
    try:
        return from_sympy(sympy.simplify(sympy.idiff(f, _symbol(y), _symbol(x))))
    except (ValueError, IndexError, NotImplementedError) as err:
        raise OracleError(f"no implicit derivative: {err}") from err


def line(f: Expr, x: Sym, a: Expr, y: Sym, *, normal: bool) -> Eq:
    """The tangent (or normal) line of ``y = f(x)`` at ``x = a``, as
    ``y = m x + c`` (``x = a`` for a vertical normal)."""
    xs, ys, fs, at = _symbol(x), _symbol(y), to_sympy(f), to_sympy(a)
    b = sympy.simplify(fs.subs(xs, at))
    m = sympy.simplify(sympy.diff(fs, xs).subs(xs, at))
    if not (b.is_finite and m.is_finite):
        raise OracleError("the curve or its slope is not finite at the point")
    if normal:
        if m == 0:
            return Eq(x, a)
        m = -1 / m
    rhs = sympy.expand(m * (xs - at) + b)
    return Eq(from_sympy(ys), from_sympy(rhs))


def symbolic_equal(a: Expr, b: Expr) -> bool | None:
    """True if SymPy proves ``a - b == 0``; None otherwise (unknown, never
    'different': simplification can fail on true identities).

    The verdict is cached per pair: the verifier asks about the same pair
    more than once (each side of an equation, then their difference), and a
    failed ``simplify`` is the slowest thing it does."""
    return _symbolic_equal(a, b)


def _is_log_slope(e: sympy.Basic) -> bool:
    """A product with ``sign(u)`` and ``1/|u|`` for a real ``u``."""
    return isinstance(e, sympy.Mul) and bool(_with_sign_and_bars(e))


def _log_slope(e: sympy.Mul) -> sympy.Expr:
    """``u'/u`` for ``sign(u) u'/|u|``, which SymPy gives as the derivative of ``ln|u|`` and
    does not simplify when ``u`` is a quotient."""
    put = {f: 1 for u in _with_sign_and_bars(e) for f in (sympy.sign(u), 1 / sympy.Abs(u))}
    return sympy.Mul(*(1 / u for u in _with_sign_and_bars(e)), *(put.get(f, f) for f in e.args))


def _with_sign_and_bars(e: sympy.Mul) -> list[sympy.Expr]:
    signs = [f.args[0] for f in e.args if isinstance(f, sympy.sign)]
    return [
        u
        for u in signs
        if 1 / sympy.Abs(u) in e.args and all(p.is_real for p in u.as_numer_denom())
    ]


_TRIG = (sympy.sin, sympy.cos, sympy.tan, sympy.cot, sympy.sec, sympy.csc)


@functools.lru_cache(maxsize=4096)
def _symbolic_equal(a: Expr, b: Expr) -> bool | None:
    if any(isinstance(n, (Integral, Limit)) for e in (a, b) for _, n in e.walk()):
        return None  # doit() would integrate or take the limit: not a zero test
    try:
        with time_limit(SYMBOLIC_SECONDS):
            diff = to_sympy(a).doit() - to_sympy(b).doit()
            diff = diff.replace(_is_log_slope, _log_slope)
            if sympy.expand(diff) == 0:  # fast path: polynomial-like identities
                return True
            trig = diff.has(*_TRIG) and not diff.has(sympy.Abs, sympy.Derivative)
            if trig and sympy.simplify(diff.rewrite(sympy.cos)) == 0:
                return True  # SymPy proves trigonometric identities more often in cosines
            return True if sympy.simplify(diff) == 0 else None
    except (OracleError, TypeError, ValueError):
        return None  # includes running out of time: "not proved"
