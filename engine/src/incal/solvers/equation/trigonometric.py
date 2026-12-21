r"""Trigonometric equations (docs/06 §4): the unknown inside ``\sin``,
``\cos``, ``\tan``, ``\cot``, ``\sec`` or ``\csc``. The answer is the
general solution (ADR-0017 §5.2): families ``x = a + p k`` for every
integer ``k``.

1. One trigonometric function ``f(u)`` of an argument ``u = a x + b``
   (``a`` rational), isolated as ``f(u) = c`` for a number ``c``
   (``eq.isolate``, ``eq.divide``). ``\sec``, ``\csc`` and ``\cot`` are
   first turned into ``\cos``, ``\sin`` and ``\tan`` of ``u`` equal to
   ``\frac{1}{c}`` (``eq.trig_reciprocal``). Then the general solution
   (``eq.trig_general``): the angles in one period where ``f`` takes the
   value ``c`` (the angles of the unit circle for the values of the special
   angles, else ``\arcsin c``, ``\arccos c`` or ``\arctan c``) plus a whole
   number ``k`` of periods; no angle when ``c`` is out of the range of
   ``f``. Each ``u = a_i + p k`` is solved for ``x`` (``eq.isolate``,
   ``eq.divide``), with ``k`` renamed to ``-k`` when the period came out
   negative (``eq.trig_relabel``).
2. A polynomial of degree 2 or more in one trigonometric function
   (``2\sin^2 x - \sin x - 1 = 0``): solved for it as for a new unknown,
   then each value as in 1 (:mod:`.substitution`).
3. ``\sin u`` and ``\cos u`` together, read as a polynomial in both:

   a. a common factor ``\sin^i u \cos^j u`` is taken out
      (``eq.factor_out``) and each factor set to 0 (``eq.zero_product``);
   b. a homogeneous polynomial of degree ``n`` whose ``\sin^n u`` term is
      not 0 is divided by ``\cos^n u``, which is not 0 at any solution
      (``eq.trig_divide_cos``): a polynomial in ``\tan u``;
   c. ``\cos u`` (or ``\sin u``) only in even powers: by
      ``\sin^2 u + \cos^2 u = 1`` it becomes a polynomial in the other
      (``eq.trig_pythagorean``).
4. A double angle ``2u`` next to ``u``: ``\sin 2u = 2\sin u\cos u`` and
   ``\cos 2u`` in the form that fits the other functions
   (``eq.trig_double_angle``), then 2 or 3.

At the end, families whose angles repeat with a shorter period are
written as fewer families (``eq.trig_combine``: ``\frac{\pi}{4} + \pi k``
and ``\frac{3\pi}{4} + \pi k`` are ``\frac{\pi}{4} + \frac{\pi k}{2}``).
Otherwise families of multiples of π get their first angle between 0
and their period and are listed in order (``eq.trig_shift``:
``-\frac{7\pi}{6} + 2\pi k`` is ``\frac{5\pi}{6} + 2\pi k``).
"""

from __future__ import annotations

from fractions import Fraction
from math import lcm

from incal.algebra.terms import Term, expand, read_sum, write_sum
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param
from incal.ir.build import mul, num
from incal.ir.nodes import (
    EMPTY_SET,
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Gt,
    In,
    Int,
    Lt,
    Mul,
    Neg,
    Or,
    Pow,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.equation.common import Steps
from incal.solvers.equation.conditions import Solver
from incal.solvers.equation.polynomial import solve_each
from incal.solvers.equation.substitution import polynomial_in
from incal.solvers.integral.common import power
from incal.verify.relations import (
    exact_square,
    holds_at,
    integer_parameters,
    linear_in,
    pi_multiple,
    solution_families,
    trig_parts,
)

PI = Const(ConstKind.PI)
PARAMETERS = ("k", "m", "n", "j", "l")
"""Names for the integer of a family (the first one the equation does not use)."""

RECIPROCAL = {"sec": "cos", "csc": "sin", "cot": "tan"}

# The angles in [0, period) where a function takes a value, as multiples of π,
# keyed by (the value squared, its sign); the period is 2π for sin and cos, π
# for tan.
_SIN: dict[tuple[Fraction, int], tuple[Fraction, ...]] = {
    (Fraction(1, 4), 1): (Fraction(1, 6), Fraction(5, 6)),
    (Fraction(1, 4), -1): (Fraction(7, 6), Fraction(11, 6)),
    (Fraction(1, 2), 1): (Fraction(1, 4), Fraction(3, 4)),
    (Fraction(1, 2), -1): (Fraction(5, 4), Fraction(7, 4)),
    (Fraction(3, 4), 1): (Fraction(1, 3), Fraction(2, 3)),
    (Fraction(3, 4), -1): (Fraction(4, 3), Fraction(5, 3)),
    (Fraction(1), 1): (Fraction(1, 2),),
    (Fraction(1), -1): (Fraction(3, 2),),
}
_COS: dict[tuple[Fraction, int], tuple[Fraction, ...]] = {
    (Fraction(1, 4), 1): (Fraction(1, 3), Fraction(5, 3)),
    (Fraction(1, 4), -1): (Fraction(2, 3), Fraction(4, 3)),
    (Fraction(1, 2), 1): (Fraction(1, 4), Fraction(7, 4)),
    (Fraction(1, 2), -1): (Fraction(3, 4), Fraction(5, 4)),
    (Fraction(3, 4), 1): (Fraction(1, 6), Fraction(11, 6)),
    (Fraction(3, 4), -1): (Fraction(5, 6), Fraction(7, 6)),
    (Fraction(1), 1): (Fraction(0),),
    (Fraction(1), -1): (Fraction(1),),
}
_TAN: dict[tuple[Fraction, int], tuple[Fraction, ...]] = {
    (Fraction(0), 0): (Fraction(0),),
    (Fraction(1, 3), 1): (Fraction(1, 6),),
    (Fraction(1, 3), -1): (Fraction(5, 6),),
    (Fraction(1), 1): (Fraction(1, 4),),
    (Fraction(1), -1): (Fraction(3, 4),),
    (Fraction(3), 1): (Fraction(1, 3),),
    (Fraction(3), -1): (Fraction(2, 3),),
}
_ZERO = {"sin": Fraction(0), "cos": Fraction(1, 2)}
"""``\\sin u = 0`` at ``πk``; ``\\cos u = 0`` at ``\\frac{π}{2} + πk``."""

_INVERSE = {"sin": "arcsin", "cos": "arccos", "tan": "arctan"}

COMBINE = (4, 2)
"""Families are combined when their angles are the quarter turns (or the
opposite points) of a common period: ``\\frac{\\pi}{6} + \\pi k`` for
``\\frac{\\pi}{6} + 2\\pi k`` and ``\\frac{7\\pi}{6} + 2\\pi k``. Other
spacings (thirds) are left as they are, which reads more easily."""


def solve_trigonometric(goal: Eq, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for a trigonometric equation, or ``None``."""
    if not _nodes(goal, x):
        return None
    used = {s.name for s in goal.free_symbols()}
    k = Sym(next(n for n in PARAMETERS if n not in used), Domain.INTEGER)
    s = Steps(goal)
    if not _solve(s, x, k, ctx, solve):
        return None
    _combine(s, x)
    return s.derivation()


def _nodes(e: Expr, x: Sym) -> list[Apply]:
    """The distinct trigonometric function values of ``x`` in ``e``."""
    found: dict[Expr, None] = {}
    for _, n in e.walk():
        if trig_parts(n, x) is not None:
            found[n] = None
    return [n for n in found if isinstance(n, Apply)]


def _solve(s: Steps, x: Sym, k: Sym, ctx: Context, solve: Solver) -> bool:
    goal = s.current
    if not isinstance(goal, Eq):
        return False
    nodes = _nodes(goal, x)
    if len(nodes) == 1:
        t = nodes[0]
        c = _isolate(s, goal, x, t)
        if c is not None:
            return _general(s, t, c, x, k)
        found = polynomial_in(goal, x, t, ctx, solve)
        if found is None:
            return False
        s.steps.extend(found.steps)
        s.current = found.result
        return True
    arguments = list(dict.fromkeys(n.args[0] for n in nodes))
    if len(arguments) == 1 and all(n.fn in ("sin", "cos") for n in nodes):
        return _sine_cosine(s, goal, arguments[0], x, k=k, ctx=ctx, solve=solve)
    if _double_angle(s, goal, nodes, arguments):
        return _solve(s, x, k, ctx, solve)
    return False


# -- f(u) = c ------------------------------------------------------------------------------
def _isolate(s: Steps, goal: Eq, x: Sym, t: Expr) -> Expr | None:
    """Steps that leave ``t = c`` for a number ``c`` from an equation that
    is linear in ``t`` with constant coefficients: ``c``, or ``None``."""
    lhs, rhs = goal.lhs, goal.rhs
    if t not in _walk(lhs):
        lhs, rhs = rhs, lhs
    if not rhs.free_of(x) or rhs.free_symbols():
        return None
    terms = lhs.terms if isinstance(lhs, Add) else (lhs,)
    with_t = [term for term in terms if not term.free_of(x)]
    if len(with_t) != 1:
        return None
    term = with_t[0]
    a = _coefficient(term, t)
    if a is None or a.free_symbols():
        return None
    others = [o for o in terms if o is not term]
    if lhs is not goal.lhs:
        s.go(Eq(lhs, rhs), "eq.swap_sides", "eq-swap-sides-trig", level=Level.MINOR)
    if others:
        rhs = _tidy(Add((rhs, *(Neg(o) for o in others))))
        s.go(Eq(term, rhs), "eq.isolate", "eq-isolate-trig")
    q = rational_value(a)
    if q == 1:
        if term != t:
            s.go(Eq(t, rhs), "eq.simplify_sides", "eq-simplify-sides", level=Level.MINOR)
        return rhs
    c = _tidy(Frac(rhs, a))
    params: dict[str, Param]
    if q == -1:
        message, params = "eq-multiply", {"c": Int(-1)}
    elif q is not None and q.numerator == 1 and q.denominator != 1:
        message, params = "eq-multiply", {"c": num(1 / q)}
    else:
        message, params = "eq-divide", {"c": a}
    s.go(Eq(t, c), "eq.divide", message, params)
    return c


def _coefficient(term: Expr, t: Expr) -> Expr | None:
    """``a`` for a term ``a·t`` written as ``t``, ``-t``, a product with
    ``t`` once, or such a term over a number."""
    if term == t:
        return Int(1)
    if isinstance(term, Neg):
        inner = _coefficient(term.arg, t)
        return None if inner is None else _tidy(Neg(inner))
    if isinstance(term, Mul):
        rest = [f for f in term.factors if f != t]
        if len(rest) != len(term.factors) - 1 or any(t in _walk(f) for f in rest):
            return None
        return _tidy(mul(*rest))
    if isinstance(term, Frac) and t not in _walk(term.den):
        inner = _coefficient(term.num, t)
        return None if inner is None else _tidy(Frac(inner, term.den))
    return None


def _general(s: Steps, t: Apply, c: Expr, x: Sym, k: Sym) -> bool:
    """From ``f(u) = c``: the general solution, then ``x``."""
    fn, u = t.fn, t.args[0]
    params: dict[str, Param] = {"u": u, "c": c}
    if fn in RECIPROCAL:
        zero = rational_value(c) == 0
        if zero and fn != "cot":
            s.go(In(x, EMPTY_SET), "eq.trig_general", f"eq-trig-range-{fn}", params)
            return True
        fn = "cos" if zero else RECIPROCAL[t.fn]
        c = Int(0) if zero else _tidy(Frac(Int(1), c))
        key = "eq-trig-cot-zero" if zero else f"eq-trig-reciprocal-{t.fn}"
        s.go(Eq(Apply(fn, (u,)), c), "eq.trig_reciprocal", key, params)
        params = {"u": u, "c": c}
    angles = _angles(fn, c)
    if angles is None:
        return False
    starts, period, kind = angles
    if kind == "range":
        s.go(In(x, EMPTY_SET), "eq.trig_general", f"eq-trig-range-{fn}", params)
        return True
    params.update({"k": k, "period": _pi(period)})
    if len(starts) == 1:
        params["angle"] = starts[0]
    else:
        params["first"], params["second"] = starts
    suffix = f"-{kind}"
    if kind == "table":
        suffix = "-one" if len(starts) == 1 and fn != "tan" else ""
    items = [Eq(u, _family(a, period, k)) for a in starts]
    s.go(_or(items), "eq.trig_general", f"eq-trig-general-{fn}{suffix}", params)
    return _for_x(s, u, x, k, starts=starts, period=period)


Angles = tuple[list[Expr], Fraction, str]
_RANGE: Angles = ([], Fraction(0), "range")


def _angles(fn: str, c: Expr) -> Angles | None:
    """The angles in one period where ``fn`` (sin, cos or tan) is ``c``,
    the period (a multiple of π) and how they were found (``table``,
    ``zero``, ``inverse``; ``range`` when there is none); ``None`` when it
    cannot be told."""
    square = exact_square(c)
    sign = _sign(c)
    if sign is None:
        return None
    if fn in ("sin", "cos"):
        if square is not None and square == 0:
            return [_pi(_ZERO[fn])], Fraction(1), "zero"
        if square is not None:
            if square > 1:
                return _RANGE
            table = (_SIN if fn == "sin" else _COS).get((square, sign))
            if table is not None:
                return [_pi(q) for q in table], Fraction(2), "table"
        elif holds_at(Gt(c, Int(1)), _NONE, Int(0)) or holds_at(Lt(c, Int(-1)), _NONE, Int(0)):
            return _RANGE
        inside = holds_at(Lt(Mul((c, c)), Int(1)), _NONE, Int(0))
        if not inside:
            return None
        return _inverse(fn, c, sign), Fraction(2), "inverse"
    if square is not None:
        found = _TAN.get((square, sign))
        if found is not None:
            return [_pi(q) for q in found], Fraction(1), "table"
    return _inverse(fn, c, sign), Fraction(1), "inverse"


_NONE = Sym("_")


def _inverse(fn: str, c: Expr, sign: int) -> list[Expr]:
    """The angles of one period by the inverse function: ``\\arcsin c`` and
    ``π − \\arcsin c``; ``\\pm\\arccos c``; ``\\arctan c`` (written with a
    positive number inside)."""
    d = c if sign > 0 else _tidy(Neg(c))
    a = Apply(_INVERSE[fn], (d,))
    if fn == "sin":
        return [a, Add((PI, Neg(a)))] if sign > 0 else [Neg(a), Add((PI, a))]
    if fn == "cos":
        return [a, Neg(a)] if sign > 0 else [Add((PI, Neg(a))), Add((PI, a))]
    return [a] if sign > 0 else [Neg(a)]


def _sign(c: Expr) -> int | None:
    q = rational_value(c)
    if q is not None:
        return (q > 0) - (q < 0)
    if holds_at(Gt(c, Int(0)), _NONE, Int(0)):
        return 1
    if holds_at(Lt(c, Int(0)), _NONE, Int(0)):
        return -1
    return None


def _for_x(s: Steps, u: Expr, x: Sym, k: Sym, *, starts: list[Expr], period: Fraction) -> bool:
    """Solve each ``u = a_i + p k`` (``u = a x + b``) for ``x``."""
    if u == x:
        return True
    if not linear_in(u, x):
        return False
    b = _tidy(substitute(u, {x: Int(0)}))
    a = rational_value(_tidy(Add((substitute(u, {x: Int(1)}), Neg(b)))))
    if not a or b.free_symbols():
        return False
    left = u
    if rational_value(b) != 0:
        left = _tidy(Add((u, Neg(b))))
        starts = [_tidy(Add((v, Neg(b)))) for v in starts]
        params: dict[str, Param]
        if _sign(b) == -1:
            message, params = "eq-add", {"term": _tidy(Neg(b))}
        else:
            message, params = "eq-subtract", {"term": b}
        s.go(_or([Eq(left, _family(v, period, k)) for v in starts]), "eq.isolate", message, params)
    if a != 1:
        starts = [_tidy(mul(num(1 / a), v)) for v in starts]
        period = period / a
        if a == -1:
            message, params = "eq-multiply", {"c": Int(-1)}
        elif a.numerator == 1:
            message, params = "eq-multiply", {"c": num(1 / a)}
        else:
            message, params = "eq-divide", {"c": num(a)}
        s.go(_or([Eq(x, _family(v, period, k)) for v in starts]), "eq.divide", message, params)
    if period < 0:
        period = -period
        s.go(
            _or([Eq(x, _family(v, period, k)) for v in starts]),
            "eq.trig_relabel",
            "eq-trig-relabel",
            {"k": k},
            level=Level.MINOR,
        )
    return True


# -- sin u and cos u together ------------------------------------------------------------------
Monomials = dict[tuple[int, int], Expr]
"""The coefficient of ``\\sin^i u \\cos^j u`` for each ``(i, j)``."""


def _sine_cosine(
    s: Steps, goal: Eq, u: Expr, x: Sym, *, k: Sym, ctx: Context, solve: Solver
) -> bool:
    sine, cosine = Apply("sin", (u,)), Apply("cos", (u,))
    terms = _read(Add((goal.lhs, Neg(goal.rhs))), sine, cosine, x)
    if terms is None or not terms:
        return False
    gi = min(i for i, _ in terms)
    gj = min(j for _, j in terms)
    if gi or gj:
        return _factor_out(s, goal, (terms, sine, cosine), (gi, gj), x=x, ctx=ctx, solve=solve)
    degrees = {i + j for i, j in terms}
    n = max(degrees)
    if len(degrees) == 1 and (n, 0) in terms:
        tangent = Apply("tan", (u,))
        quotient = _write({(i, 0): c for (i, _), c in terms.items()}, tangent, tangent)
        key = "eq-trig-divide-cos" if n == 1 else "eq-trig-divide-cos-power"
        s.go(Eq(quotient, Int(0)), "eq.trig_divide_cos", key, {"power": _power(cosine, Int(n))})
        return _solve(s, x, k, ctx, solve)
    if all(j % 2 == 0 for _, j in terms):
        return _pythagorean(s, goal, (terms, sine, cosine), x=x, k=k, ctx=ctx, solve=solve)
    if all(i % 2 == 0 for i, _ in terms):
        return _pythagorean(s, goal, (terms, cosine, sine), x=x, k=k, ctx=ctx, solve=solve)
    return False


def _factor_out(
    s: Steps,
    goal: Eq,
    read: tuple[Monomials, Expr, Expr],
    common: tuple[int, int],
    *,
    x: Sym,
    ctx: Context,
    solve: Solver,
) -> bool:
    """Take out ``\\sin^i u \\cos^j u`` and set each factor to 0."""
    gi, gj = common
    terms, sine, cosine = read
    whole = _write(terms, sine, cosine)
    if goal != Eq(whole, Int(0)):
        s.go(Eq(whole, Int(0)), "eq.collect", "eq-trig-collect")
    factors: list[Expr] = []
    if gi:
        factors.append(_power(sine, Int(gi)))
    if gj:
        factors.append(_power(cosine, Int(gj)))
    rest = _write({(i - gi, j - gj): c for (i, j), c in terms.items()}, sine, cosine)
    if rest.free_of(x):
        items = factors  # a single term: its factors other than the number
    else:
        params: dict[str, Param] = {"factor": mul(*factors)}
        s.go(Eq(mul(*factors, rest), Int(0)), "eq.factor_out", "eq-factor-out", params)
        items = [*factors, rest]
    if len(items) == 1:
        return False  # one power of one function: a polynomial in it
    s.go(Or(tuple(Eq(f, Int(0)) for f in items)), "eq.zero_product", "eq-zero-product")
    return solve_each(s, x, ctx, solve)


def _pythagorean(
    s: Steps,
    goal: Eq,
    read: tuple[Monomials, Expr, Expr],
    *,
    x: Sym,
    k: Sym,
    ctx: Context,
    solve: Solver,
) -> bool:
    """Write the even powers of ``other`` with ``\\sin^2 u + \\cos^2 u = 1``
    (``read`` is the polynomial, the function kept and ``other``)."""
    terms, keep, other = read
    one_minus = Add((Int(1), Neg(_power(keep, Int(2)))))
    mapping: dict[Expr, Expr] = {}
    for i, j in terms:
        m = (j if keep == sine_of(keep) else i) // 2
        if m:
            replacement = one_minus if m == 1 else Pow(one_minus, Int(m))
            mapping[_power(other, Int(2 * m))] = replacement
    new = substitute(goal, mapping)
    if other in _walk(new):
        return False
    identity = Eq(_power(other, Int(2)), one_minus)
    key = "eq-trig-pythagorean"
    s.go(new, "eq.trig_pythagorean", key, {"identity": identity})
    return _solve(s, x, k, ctx, solve)


def sine_of(e: Expr) -> Expr:
    """``\\sin u`` for ``f(u)``."""
    assert isinstance(e, Apply)
    return Apply("sin", e.args)


def _read(e: Expr, sine: Expr, cosine: Expr, x: Sym) -> Monomials | None:
    """``e`` as a polynomial in ``\\sin u`` and ``\\cos u`` with constant
    coefficients, or ``None``."""
    sig, gam = Sym("σ"), Sym("γ")
    f = substitute(e, {sine: sig, cosine: gam})
    if not f.free_of(x):
        return None
    grouped: dict[tuple[int, int], list[Term]] = {}
    for term in read_sum(expand(f)):
        i = j = 0
        rest: list[tuple[Expr, Fraction | Expr]] = []
        for base, exp in term.factors:
            if base in (sig, gam):
                if not isinstance(exp, Fraction) or exp.denominator != 1 or exp < 0:
                    return None
                if base == sig:
                    i = int(exp)
                else:
                    j = int(exp)
            elif base.free_of(sig) and base.free_of(gam):
                rest.append((base, exp))
            else:
                return None
        grouped.setdefault((i, j), []).append(Term(term.coef, tuple(rest)))
    out: Monomials = {}
    for key in sorted(grouped, key=lambda ij: (-(ij[0] + ij[1]), -ij[0])):
        c = write_sum(grouped[key])
        if rational_value(c) != 0:
            out[key] = c
    return out


def _write(terms: Monomials, sine: Expr, cosine: Expr) -> Expr:
    """The polynomial, highest degree first, the coefficients in front."""
    parts: list[Expr] = []
    for (i, j), c in sorted(terms.items(), key=lambda t: (-(t[0][0] + t[0][1]), -t[0][0])):
        factors: list[Expr] = []
        if i:
            factors.append(_power(sine, Int(i)))
        if j and cosine is not sine:
            factors.append(_power(cosine, Int(j)))
        parts.append(_term(c, factors))
    if not parts:
        return Int(0)
    return parts[0] if len(parts) == 1 else Add(tuple(parts))


def _term(c: Expr, factors: list[Expr]) -> Expr:
    if not factors:
        return c
    q = rational_value(c)
    if q == 1:
        return mul(*factors)
    if q == -1:
        return Neg(mul(*factors))
    if isinstance(c, Neg):
        return Neg(mul(c.arg, *factors))
    if q is not None and q < 0:
        return Neg(mul(num(-q), *factors))
    return mul(c, *factors)


# -- double angles -----------------------------------------------------------------------------
def _double_angle(s: Steps, goal: Eq, nodes: list[Apply], arguments: list[Expr]) -> bool:
    """``f(2u)`` next to functions of ``u``: written in terms of ``u``."""
    if len(arguments) != 2:
        return False
    for u, double in (arguments, arguments[::-1]):
        if _tidy(mul(Int(2), u)) != _tidy(double):
            continue
        single = {n.fn for n in nodes if n.args[0] == u}
        sine, cosine = Apply("sin", (u,)), Apply("cos", (u,))
        mapping: dict[Expr, Expr] = {}
        for n in nodes:
            if n.args[0] != double:
                continue
            if n.fn == "sin":
                mapping[n] = mul(Int(2), sine, cosine)
            elif n.fn == "cos":
                if single == {"sin"}:
                    mapping[n] = Add((Int(1), Neg(mul(Int(2), _power(sine, Int(2))))))
                elif single == {"cos"}:
                    mapping[n] = Add((mul(Int(2), _power(cosine, Int(2))), Neg(Int(1))))
                else:
                    mapping[n] = Add((_power(cosine, Int(2)), Neg(_power(sine, Int(2)))))
            else:
                return False
        if not mapping:
            return False
        identities = [Eq(n, v) for n, v in mapping.items()]
        identity = identities[0] if len(identities) == 1 else And(tuple(identities))
        s.go(
            substitute(goal, mapping),
            "eq.trig_double_angle",
            "eq-trig-double-angle",
            {"identity": identity},
        )
        return True
    return False


# -- the answer --------------------------------------------------------------------------------
def _combine(s: Steps, x: Sym) -> None:
    """Families whose angles repeat with a shorter period, written as
    fewer families (each angle once); otherwise each first angle between
    0 and the period, the families in order."""
    found = solution_families(s.current, x)
    if found is None or found[0] or not found[1]:
        return
    families = found[1]
    ks = {p for a, q in families for p in integer_parameters(Add((a, q)))}
    params = integer_parameters(s.current)
    if len(params) != 1 or ks:
        return
    k = params[0]
    read = [(pi_multiple(a), pi_multiple(q)) for a, q in families]
    if any(a is None or q is None or q == 0 for a, q in read):
        return
    pairs = [(a, abs(q)) for a, q in read if a is not None and q is not None]
    period = _lcm(*(q for _, q in pairs))
    residues = sorted({(a + j * q) % period for a, q in pairs for j in range(int(period / q))})
    step = period
    for m in COMBINE:
        d = period / m
        if len(residues) % m == 0 and all((r + d) % period in residues for r in residues):
            step = d
            break
    starts = [r for r in residues if r < step]
    if len(starts) < len(families):
        items = [Eq(x, _family(_pi(a), step, k)) for a in starts]
        s.go(_or(items), "eq.trig_combine", "eq-trig-combine", {"k": k}, level=Level.MINOR)
        return
    tidy = sorted({(a % q, q) for a, q in pairs})
    if read == tidy:
        return
    moved = any(a % q != a for a, q in pairs)
    key = ("eq-trig-shift" if len(tidy) > 1 else "eq-trig-shift-one") if moved else "eq-trig-order"
    items = [Eq(x, _family(_pi(a), q, k)) for a, q in tidy]
    s.go(_or(items), "eq.trig_shift", key, {"k": k}, level=Level.MINOR)


def _lcm(*values: Fraction) -> Fraction:
    out = values[0]
    for v in values[1:]:
        out = Fraction(lcm(out.numerator, v.numerator), _gcd(out.denominator, v.denominator))
    return out


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


# -- writing -----------------------------------------------------------------------------------
def _pi(q: Fraction) -> Expr:
    """``q π`` written plainly (``\\frac{5\\pi}{6}``, ``\\pi``, ``0``)."""
    return _tidy(mul(num(q), PI)) if q else Int(0)


def _family(start: Expr, period: Fraction, k: Sym) -> Expr:
    """``a + p k`` (``p`` a multiple of π), or ``p k`` when ``a`` is 0."""
    step = _tidy(mul(num(period), PI, k))
    if rational_value(start) == 0:
        return step
    return Add((start, step))


def _power(base: Expr, n: Int) -> Expr:
    """``base^n``, printed ``\\sin^2 x``; ``base`` itself for ``n = 1``."""
    return base if n == Int(1) else power(base, n)


def _or(items: list[Eq]) -> Expr:
    return items[0] if len(items) == 1 else Or(tuple(items))


def _tidy(e: Expr) -> Expr:
    return expand(e)


def _walk(e: Expr) -> list[Expr]:
    return [n for _, n in e.walk()]
