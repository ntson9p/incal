r"""Maxima and minima under equality constraints (ADR-0018 §4 and §5,
P4.9d-3), by Lagrange multipliers, checked from the verifier's own partial
derivatives and the facts of verified steps.

**The theorem.** Let ``f`` and the functions ``g_1, …, g_m`` of the
constraints ``g_j = c_j`` (``m < n``) have continuous partial derivatives
on all of ℝⁿ (:func:`incal.verify.several.defined_everywhere`), and let
``S`` be the set where every constraint holds. Where ``f`` takes a largest
or smallest value on ``S`` (even a local one), either the gradients
``∇g_j`` are linearly dependent, or ``∇f = λ_1 ∇g_1 + … + λ_m ∇g_m`` for
some numbers ``λ_j``. So the *candidates* are the points ``(x_1, …, x_n)``
of the solutions of the Lagrange system (the fact filed under
:func:`lagrange_key`, verified by system steps), and the points of ``S``
where the gradients are dependent:

* none, when every ``g_j`` has a constant gradient (a linear constraint)
  and the gradients are independent (rank ``m``, exactly);
* for one constraint, the solutions of ``∇g = 0, g = c`` (the fact filed
  under :func:`regular_key`). Two or more constraints, one of them not
  linear, are not certified.

**A largest (smallest) value exists**, so it is the largest (smallest)
value at the candidates, when one of these holds (:func:`existence`):

* *a closed and bounded constraint set*: some ``g_j - c_j`` grows (or
  falls) without bound in every direction
  (:func:`incal.verify.several.leading_part`), or ``g_j`` is a quadratic
  with a definite (constant) Hessian. ``S`` is then bounded, and closed as
  ``g_j`` is continuous, and a continuous ``f`` takes a largest and a
  smallest value on it;
* *``f`` itself* tends to ``-\infty`` (``+\infty``) far from the origin
  (:func:`incal.verify.several.global_proof`), so it takes a largest
  (smallest) value on the closed set ``S``;
* *linear constraints*: ``S`` is the image of ℝ^k under the verifier's own
  solution of the constraints for ``m`` of the variables
  (:func:`linear_restriction`, exact), and ``F``, ``f`` there as a function
  of the ``k`` others, has a proof of its own;
* *a graph*: one constraint where a variable ``u`` appears linearly with a
  number ``a \neq 0`` as its coefficient, ``a u + B = 0`` with ``B`` a
  polynomial in the others (:func:`graph_restrictions`): ``S`` is the graph
  of ``u = -\frac{B}{a}``, every point of it regular (``g_u = a``), and
  ``F`` has a proof of its own.

**No maximum (minimum):** ``F`` on linear constraints tending to
``+\infty`` (``-\infty``) along a line, by the verifier's own limit; or,
for one constraint ``A u + B = 0`` with ``A`` and ``B`` polynomials in the
other variables (``A`` not 0), ``F = f`` with ``u = -\frac{B}{A}`` doing
so along a line of the others where ``A`` is not 0 (``xy = 1``: along
``(t, \frac{1}{t})``, points of ``S`` once ``t \neq 0``); or no candidate
at all, every point of ``S`` being regular, so that ``f`` has no largest
value on ``S``.

**Local claims** (two variables, one constraint, every point regular): the
bordered Hessian ``\det \begin{pmatrix} 0 & g_x & g_y \\ g_x & L_{xx} &
L_{xy} \\ g_y & L_{xy} & L_{yy} \end{pmatrix}``, with ``L = f - \lambda g``,
at each solution of the Lagrange system: a local maximum on ``S`` when it
is positive, a local minimum when negative; when it is 0 the test does
not decide, and the claim is ``unknown``.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

import mpmath

from incal.algebra.terms import Term, read_sum, write_sum
from incal.algebra.terms import expand as multiply_out
from incal.core.steps import Step, Verification, VStatus
from incal.ir.build import add, mul, sub
from incal.ir.nodes import (
    EMPTY_SET,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Int,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.analysis import Constraint, Definition, Facts, expand
from incal.verify.asymptotes import limit_of
from incal.verify.chart import Numbers
from incal.verify.several import (
    DIRECTIONS,
    _constant_hessian,
    _failed,
    _ok,
    _same_point,
    _same_points,
    _text,
    _unknown,
    _value_ok,
    _worst,
    classify,
    defined_everywhere,
    global_proof,
    leading_part,
    line_parameter,
    line_point,
    own_partial,
    partial_key,
    unbounded_along_a_line,
)
from incal.verify.systems import _determinant, system_points

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]
Point = tuple[Expr, ...]

_INF: Final = Const(ConstKind.INF)

MULTIPLIERS: Final = ("lambda", "mu", "nu", "kappa")
"""The names of the multipliers: the first ones that are not variables."""

BOUNDED: Final = "a closed and bounded constraint set"
RESTRICTED: Final = "f on the constraints, solved"


def multipliers(d: Definition) -> tuple[Sym, ...]:
    """``λ`` (and ``μ``, …): one multiplier for each constraint (fewer when
    the variables take the names)."""
    taken = {v.name for v in d.variables}
    free = tuple(Sym(n) for n in MULTIPLIERS if n not in taken)
    return free[: len(d.constraints)]


def functions(d: Definition) -> tuple[Definition, ...]:
    """``f`` and the functions of its constraints."""
    return (d, *(c.function for c in d.constraints))


# -- the keys of the facts -------------------------------------------------------------------
def lagrange_key(d: Definition) -> And:
    """``f_x(x, y) = λ g_x(x, y), f_y(x, y) = λ g_y(x, y), g(x, y) = c``:
    the key of the fact of the Lagrange system's solutions."""
    ms = multipliers(d)
    items: list[Expr] = []
    for v in d.variables:
        parts = [
            mul(m, partial_key(c.function, (v,))) for m, c in zip(ms, d.constraints, strict=False)
        ]
        items.append(Eq(partial_key(d, (v,)), add(*parts)))
    items.extend(c.equation for c in d.constraints)
    return And(tuple(items))


def regular_key(d: Definition) -> And:
    """``g_x(x, y) = 0, g_y(x, y) = 0, g(x, y) = c``: the key of the fact of
    the points of the (one) constraint where ``∇g = 0``."""
    c = d.constraints[0]
    g = c.function
    return And((*(Eq(partial_key(g, (v,)), Int(0)) for v in g.variables), c.equation))


# -- linear constraints ----------------------------------------------------------------------
def constant_gradient(g: Definition) -> tuple[Fraction, ...] | None:
    """The verifier's own gradient of ``g`` when it is a vector of rational
    numbers (``g`` linear), else ``None``."""
    values: list[Fraction] = []
    for v in g.variables:
        e = own_partial(g, (v,))
        r = None if e is None else rational_value(e)
        if r is None:
            return None
        values.append(r)
    return tuple(values)


def rank(rows: Sequence[Sequence[Fraction]]) -> int:
    """The rank of a matrix of rational numbers, exactly."""
    m = [list(r) for r in rows]
    found = 0
    for col in range(len(m[0]) if m else 0):
        pivot = next((i for i in range(found, len(m)) if m[i][col] != 0), None)
        if pivot is None:
            continue
        m[found], m[pivot] = m[pivot], m[found]
        for i in range(len(m)):
            if i != found and m[i][col] != 0:
                k = m[i][col] / m[found][col]
                m[i] = [a - k * b for a, b in zip(m[i], m[found], strict=True)]
        found += 1
    return found


@dataclass(frozen=True)
class Restriction:
    """``f`` on linear constraints: each variable solved for, as a number
    plus multiples of the others (the variables left, in their order), and
    ``F``, ``f`` with them put in, a function of the variables left."""

    solved: tuple[tuple[Sym, Fraction, tuple[tuple[Sym, Fraction], ...]], ...]
    function: Definition

    @property
    def free(self) -> tuple[Sym, ...]:
        """The variables left."""
        return self.function.variables

    def value(self, v: Sym, at: dict[Sym, Expr] | None = None) -> Expr:
        """The variable ``v`` on the constraint set: itself (a variable left)
        or ``c + a x + …``; with ``at``, the variables left replaced by
        multiples of one letter (``{x: t}``, ``{x: -t}``)."""
        for name, const, coefs in self.solved:
            if name == v:
                return _affine(const, coefs, at)
        if at is None:
            return v
        return _affine(Fraction(0), ((v, Fraction(1)),), at)

    def point(self, d: Definition, at: dict[Sym, Expr] | None = None) -> Point:
        """Every variable on the constraint set."""
        return tuple(self.value(v, at) for v in d.variables)

    @property
    def equations(self) -> tuple[Eq, ...]:
        """The variables solved for: ``y = 10 - x``."""
        return tuple(Eq(v, self.value(v)) for v, _, _ in self.solved)

    def defined_along(self, at: dict[Sym, Expr]) -> bool:
        """Every point of the line ``at`` is on the constraint set."""
        return True


@dataclass(frozen=True)
class Graph:
    """``f`` on one constraint ``A u + B = 0`` (``g - c``, multiplied out),
    with ``A`` and ``B`` polynomials in the other variables and ``A`` not
    0: ``u = -\frac{B}{A}`` where ``A \neq 0`` (the ``solution``), and
    ``F``, ``f`` with it put in, a function of the other variables."""

    u: Sym
    solution: Expr
    coefficient: Expr
    function: Definition

    @property
    def free(self) -> tuple[Sym, ...]:
        """The other variables."""
        return self.function.variables

    @property
    def everywhere(self) -> bool:
        """``A`` is a number: the constraint set is the graph of ``u``."""
        return rational_value(self.coefficient) is not None

    @property
    def equations(self) -> tuple[Eq, ...]:
        """``u`` solved for: ``y = \frac{1}{x}``."""
        return (Eq(self.u, self.solution),)

    def value(self, v: Sym, at: dict[Sym, Expr] | None = None) -> Expr:
        """The variable ``v`` on the constraint set (``u``, or one of the
        others); with ``at``, the others replaced."""
        e = self.solution if v == self.u else v
        return e if at is None else substitute(e, _mapping(at))

    def point(self, d: Definition, at: dict[Sym, Expr] | None = None) -> Point:
        """Every variable on the constraint set."""
        return tuple(self.value(v, at) for v in d.variables)

    def defined_along(self, at: dict[Sym, Expr]) -> bool:
        """``A`` is not 0 along the line ``at`` (but at finitely many points):
        its points far out are on the constraint set."""
        along = read_sum(multiply_out(substitute(self.coefficient, _mapping(at))))
        return bool(along)


def _mapping(at: dict[Sym, Expr]) -> dict[Expr, Expr]:
    return dict(at.items())


def graph_restrictions(d: Definition) -> list[Graph]:
    """One constraint read as ``A u + B = 0`` for each variable ``u`` that
    appears in it linearly, with polynomials ``A`` (not 0) and ``B`` in the
    others with rational numbers; those with ``A`` a number first, then
    the last variables first (``xy = 1``: ``y = \frac{1}{x}``, then
    ``x = \frac{1}{y}``)."""
    if len(d.constraints) != 1:
        return []
    c = d.constraints[0]
    terms = read_sum(multiply_out(sub(c.function.body, c.value)))
    degrees: list[dict[Sym, int]] = []
    for t in terms:
        found: dict[Sym, int] = {}
        for base, exp in t.factors:
            if not (isinstance(base, Sym) and base in d.variables):
                return []
            if not (isinstance(exp, Fraction) and exp.denominator == 1 and exp > 0):
                return []
            found[base] = found.get(base, 0) + exp.numerator
        degrees.append(found)
    graphs: list[tuple[int, int, Graph]] = []
    for k, u in enumerate(d.variables):
        if any(found.get(u, 0) > 1 for found in degrees):
            continue
        a = [_without(t, u) for t, found in zip(terms, degrees, strict=True) if u in found]
        b = [t for t, found in zip(terms, degrees, strict=True) if u not in found]
        if not a:
            continue
        number = rational_value(write_sum(a)) if all(not t.factors for t in a) else None
        if number is not None and number == 0:
            continue
        if number is not None:
            value = _written([Term(-t.coef / number, t.factors) for t in b])
            coefficient: Expr = Int(1)
        else:
            flip = Fraction(-1) if a[0].coef < 0 else Fraction(1)
            top = _written([Term(-flip * t.coef, t.factors) for t in b])
            coefficient = write_sum([Term(flip * t.coef, t.factors) for t in a])
            value = Frac(top, coefficient)
        free = tuple(v for v in d.variables if v != u)
        body = substitute(d.body, {u: value})
        graph = Graph(u, value, coefficient, Definition(d.name, free, body))
        graphs.append((0 if number is not None else 1, -k, graph))
    graphs.sort(key=lambda g: g[:2])
    return [g for _, _, g in graphs]


def _written(terms: list[Term]) -> Expr:
    """The sum, a positive term first when there is one (``1 - y^2``)."""
    if not terms:
        return Int(0)
    first = next((i for i, t in enumerate(terms) if t.coef > 0), 0)
    return write_sum([terms[first], *terms[:first], *terms[first + 1 :]])


def _without(t: Term, u: Sym) -> Term:
    return Term(t.coef, tuple(f for f in t.factors if f[0] != u))


def restriction(
    d: Definition, sign: int, compare: Compare, n: Numbers
) -> Restriction | Graph | None:
    """``f`` on the constraints, solved (linear constraints, or a graph), as
    a function ``F`` with a proof of its own that it takes a largest
    (``sign`` 1) or smallest value; ``None`` when there is none."""
    r = linear_restriction(d)
    if r is not None:
        return r if global_proof(r.function, sign, compare, n) is not None else None
    for graph in graph_restrictions(d):
        if graph.everywhere and global_proof(graph.function, sign, compare, n) is not None:
            return graph
    return None


def restrictions(d: Definition) -> list[Restriction | Graph]:
    """Every way to write ``f`` on the constraints that a line in the
    variables left can follow: the linear one, else the graphs."""
    r = linear_restriction(d)
    if r is not None:
        return [r]
    return list(graph_restrictions(d))


def _affine(
    const: Fraction, coefs: tuple[tuple[Sym, Fraction], ...], at: dict[Sym, Expr] | None
) -> Expr:
    """``c + a x + b y`` written as one sum; with ``at`` (each variable a
    multiple of one letter), collected in that letter."""
    terms: list[Term] = [Term(const)] if const else []
    collected: dict[Sym, Fraction] = {}
    order: list[Sym] = []
    for v, a in coefs:
        found = (v, Fraction(1)) if at is None else _multiple(at[v])
        if found is None:
            continue  # the variable is 0 on this line
        letter, k = found
        if letter not in collected:
            collected[letter] = Fraction(0)
            order.append(letter)
        collected[letter] += a * k
    terms.extend(Term(collected[s], ((s, Fraction(1)),)) for s in order if collected[s])
    return write_sum(terms) if terms else Int(0)


def _multiple(e: Expr) -> tuple[Sym, Fraction] | None:
    """``k t`` read back from :func:`incal.verify.several.line_point`
    (``None`` for 0)."""
    terms = read_sum(e)
    if not terms:
        return None
    assert len(terms) == 1 and len(terms[0].factors) == 1
    base = terms[0].factors[0][0]
    assert isinstance(base, Sym)
    return base, terms[0].coef


def linear_restriction(d: Definition) -> Restriction | None:
    """``f`` on its constraints when every one is linear with rational
    numbers and they are independent: solved, one constraint after the
    other, for a variable with the coefficient ``±1`` where there is one
    (the last such), else the last one left (``x + y = 10``: ``y = 10 -
    x``); ``None`` otherwise."""
    rows: list[list[Fraction]] = []
    zero = tuple(Int(0) for _ in d.variables)
    for c in d.constraints:
        grad = constant_gradient(c.function)
        at_zero = rational_value(c.function.at(*zero))
        value = rational_value(c.value)
        if grad is None or at_zero is None or value is None:
            return None
        rows.append([*grad, value - at_zero])
    n = len(d.variables)
    pivots: list[int] = []
    for r, row in enumerate(rows):
        choices = [j for j in range(n) if row[j] != 0 and j not in pivots]
        if not choices:
            return None  # dependent constraints
        units = [j for j in choices if abs(row[j]) == 1]
        j = (units or choices)[-1]
        rows[r] = [a / row[j] for a in row]
        for i in range(len(rows)):
            if i != r and rows[i][j] != 0:
                k = rows[i][j]
                rows[i] = [a - k * b for a, b in zip(rows[i], rows[r], strict=True)]
        pivots.append(j)
    free = tuple(v for j, v in enumerate(d.variables) if j not in pivots)
    if not free:
        return None
    solved = tuple(
        (
            d.variables[j],
            rows[r][n],
            tuple(
                (d.variables[i], -rows[r][i]) for i in range(n) if i not in pivots and rows[r][i]
            ),
        )
        for r, j in enumerate(pivots)
    )
    partial = Restriction(solved, Definition(d.name, free, d.body))
    body = substitute(d.body, dict(zip(d.variables, partial.point(d), strict=True)))
    return Restriction(solved, Definition(d.name, free, body))


# -- the candidates --------------------------------------------------------------------------
def _fully_given(statement: Expr, unknowns: Sequence[Sym]) -> list[Point] | None:
    points = system_points(statement, unknowns)
    if points is None or any(v is None for p in points for v in p):
        return None
    return [tuple(v for v in p if v is not None) for p in points]


def singular_points(
    d: Definition, compare: Compare, facts: Facts
) -> tuple[list[Point], VStatus] | Verification:
    """The points of the constraint set where the gradients of the
    constraints are linearly dependent, and the status of what shows them."""
    gradients = [constant_gradient(c.function) for c in d.constraints]
    rows = [g for g in gradients if g is not None]
    if len(rows) == len(gradients):
        if rank(rows) == len(rows):
            return [], VStatus.PASSED
        return _unknown("the gradients of the constraints are linearly dependent")
    if len(d.constraints) != 1:
        return _unknown("two or more constraints, one of them not linear")
    fact = facts.get(regular_key(d))
    if fact is None or not _ok(fact.verification):
        return _unknown("no verified solutions of grad g = 0 on the constraint")
    points = _fully_given(fact.statement, d.variables)
    if points is None:
        return _unknown("the points where grad g = 0 are not finitely many")
    return points, fact.verification.status


def lagrange_points(
    d: Definition, compare: Compare, facts: Facts
) -> tuple[list[Point], VStatus] | Verification:
    """The solutions ``(x, y, λ)`` of the Lagrange system, each fully given."""
    ms = multipliers(d)
    if len(ms) != len(d.constraints):
        return _unknown("no names left for the multipliers")
    fact = facts.get(lagrange_key(d))
    if fact is None or not _ok(fact.verification):
        return _unknown("no verified solutions of the Lagrange system")
    points = _fully_given(fact.statement, (*d.variables, *ms))
    if points is None:
        return _unknown("the solutions of the Lagrange system are not finitely many")
    return points, fact.verification.status


def candidates(
    d: Definition, compare: Compare, facts: Facts
) -> tuple[list[Point], VStatus] | Verification:
    """The candidates, each once: the points of the Lagrange solutions,
    then the singular points."""
    if not 0 < len(d.constraints) < len(d.variables):
        return _unknown("fewer constraints than variables, and at least one")
    if not all(defined_everywhere(g) for g in functions(d)):
        return _unknown("f, g or a partial derivative is not defined everywhere")
    found = lagrange_points(d, compare, facts)
    if isinstance(found, Verification):
        return found
    singular = singular_points(d, compare, facts)
    if isinstance(singular, Verification):
        return singular
    n = Numbers(compare)
    points: list[Point] = []
    for p in [q[: len(d.variables)] for q in found[0]] + singular[0]:
        if not any(_same_point(p, q, n) for q in points):
            points.append(p)
    return points, _worst(found[1], singular[1])


# -- a largest or smallest value exists ------------------------------------------------------
def bounded_constraint(
    d: Definition, compare: Compare, n: Numbers
) -> tuple[Constraint, Expr | None] | None:
    """A constraint whose set is bounded, with the terms of the highest
    degree of ``g - c`` that show it (``None``: ``g`` a quadratic with a
    definite Hessian)."""
    for c in d.constraints:
        g = c.function
        shifted = Definition(g.name, g.variables, sub(g.body, c.value))
        lead = leading_part(shifted, compare)
        if lead is not None:
            return c, lead[0]
        h = _constant_hessian(g)
        if h is not None and classify(h, n) in ("max", "min"):
            return c, None
    return None


def existence(d: Definition, sign: int, compare: Compare, n: Numbers) -> str | None:
    """Why ``f`` takes a largest (``sign`` 1) or smallest value on the
    constraint set (see the module); ``None`` when nothing shows it."""
    if bounded_constraint(d, compare, n) is not None:
        return BOUNDED
    proof = global_proof(d, sign, compare, n)
    if proof is not None:
        return proof
    if restriction(d, sign, compare, n) is not None:
        return RESTRICTED
    return None


def unbounded_on_the_constraints(d: Definition, sign: int, facts: Facts) -> Verification | None:
    """``F`` tends to ``+\\infty`` (``sign`` 1) or ``-\\infty`` along a
    line: on linear constraints (:func:`linear_restriction`), or on one
    constraint solved for a variable (:func:`graph_restrictions`), along a
    line of the others where ``A`` is not 0."""
    r = linear_restriction(d)
    if r is not None:
        return unbounded_along_a_line(r.function, sign, facts)
    t = line_parameter(d)
    for graph in graph_restrictions(d):
        for u in DIRECTIONS.get(len(graph.free), ()):
            for way in (1, -1):
                direction = tuple(way * k for k in u)
                at = dict(zip(graph.free, line_point(direction, t), strict=True))
                if not graph.defined_along(at):
                    continue
                body = substitute(graph.function.body, _mapping(at))
                found = limit_of(body, t, _INF, None, facts)
                if found is None or found.value is None:
                    continue
                with mpmath.workdps(30):
                    hit = bool(mpmath.isinf(found.value)) and (found.value > 0) == (sign > 0)
                if hit:
                    where = _text(graph.point(d, at))
                    return Verification(
                        found.status,
                        f"f{where} on the constraint tends to {'+' if sign > 0 else '-'}infinity",
                    )
    return None


# -- the claims ------------------------------------------------------------------------------
def constrained_extreme_check(
    c: Claim, d: Definition, compare: Compare, facts: Facts
) -> Verification:
    """``\\text{maximum: } f(a, b) = v`` (or ``minimum``) on the constraint
    set, proven to exist, at the candidates where ``f`` is largest; or
    ``\\text{no maximum}`` (see the module)."""
    sign = 1 if c.kind == "maximum" else -1
    word = c.kind
    if not all(defined_everywhere(g) for g in functions(d)):
        return _unknown("f, g or a partial derivative is not defined everywhere")
    n = Numbers(compare)
    proof = existence(d, sign, compare, n)
    if not c.items:
        if proof is not None:
            return _failed(f"f has a {word} on the constraint set: {proof}")
        line = unbounded_on_the_constraints(d, sign, facts)
        if line is not None:
            return line
        found = candidates(d, compare, facts)
        if isinstance(found, Verification):
            return found
        if found[0]:
            return _unknown(f"no {word} not shown")
        return Verification(found[1], "no candidate, and every point of the constraint is regular")
    if proof is None:
        return _unknown(f"not shown to have a {word} on the constraint set")
    found = candidates(d, compare, facts)
    if isinstance(found, Verification):
        return found
    points, status = found
    if not points:
        return _failed(f"f takes a {word} at a candidate, and there is none")
    values = [d.at(*p) for p in points]
    best = values[0]
    for v in values[1:]:
        s = n.sign(v, best)
        if s is None:
            return _unknown("the values at the candidates are not told apart")
        if sign * s > 0:
            best = v
    expected = [p for p, v in zip(points, values, strict=True) if n.sign(v, best) == 0]
    claimed: list[Point] = []
    statuses = [status]
    for item in c.items:
        got = _value_ok(item, d, compare, word)
        if isinstance(got, Verification):
            return got
        claimed.append(got[0])
        statuses.append(got[1])
    if not _same_points(claimed, expected, n):
        return _failed(f"the {word} is taken at {len(expected)} point(s), not those listed")
    final = _worst(*statuses, VStatus.NUMERIC if n.numeric else VStatus.PASSED)
    return Verification(
        final, f"the {word} on the constraint set: {proof}, at {len(points)} candidate(s)"
    )


def bordered(d: Definition, point: Point) -> Expr | None:
    """The bordered Hessian's determinant at a solution ``(x, y, λ)`` of the
    Lagrange system (two variables, one constraint), from the verifier's
    own partial derivatives."""
    if len(d.variables) != 2 or len(d.constraints) != 1:
        return None
    g = d.constraints[0].function
    x, y = d.variables
    (lam,) = multipliers(d)
    mapping: dict[Expr, Expr] = dict(zip((x, y, lam), point, strict=True))
    parts: dict[tuple[Sym, ...], Expr] = {}
    firsts: tuple[tuple[Sym, ...], ...] = ((x,), (y,))
    for path in firsts:
        e = own_partial(g, path)
        if e is None:
            return None
        parts[path] = substitute(e, mapping)
    seconds: tuple[tuple[Sym, ...], ...] = ((x, x), (x, y), (y, y))
    for path in seconds:
        fp, gp = own_partial(d, path), own_partial(g, path)
        if fp is None or gp is None:
            return None
        parts[path] = substitute(sub(fp, mul(lam, gp)), mapping)
    gx, gy = parts[(x,)], parts[(y,)]
    lxx, lxy, lyy = parts[(x, x)], parts[(x, y)], parts[(y, y)]
    return _determinant([[Int(0), gx, gy], [gx, lxx, lxy], [gy, lxy, lyy]])


_KINDS: Final = {"local_max": 1, "local_min": -1}


def constrained_local_check(
    c: Claim, d: Definition, compare: Compare, facts: Facts
) -> Verification:
    """``\\text{local maximum: } f(a, b) = v, …`` (or ``local_min``) on the
    constraint: exactly the solutions of the Lagrange system where the
    bordered Hessian has that sign, every point of the constraint regular."""
    found = lagrange_points(d, compare, facts)
    if isinstance(found, Verification):
        return found
    singular = singular_points(d, compare, facts)
    if isinstance(singular, Verification):
        return singular
    if singular[0]:
        return _unknown("a point of the constraint where grad g = 0")
    if not all(defined_everywhere(g) for g in functions(d)):
        return _unknown("f, g or a partial derivative is not defined everywhere")
    n = Numbers(compare)
    expected: list[Point] = []
    for p in found[0]:
        det = bordered(d, p)
        s = None if det is None else n.sign(det, Int(0))
        if not s:
            return _unknown(f"the bordered Hessian does not decide at {_text(p)}")
        if s == _KINDS[c.kind]:
            expected.append(p[: len(d.variables)])
    claimed: list[Point] = []
    statuses = [found[1], singular[1]]
    for item in c.items:
        got = _value_ok(item, d, compare, c.kind)
        if isinstance(got, Verification):
            return got
        claimed.append(got[0])
        statuses.append(got[1])
    if not _same_points(claimed, expected, n):
        return _failed(f"the test gives {len(expected)} such point(s), not those listed")
    final = _worst(*statuses, VStatus.NUMERIC if n.numeric else VStatus.PASSED)
    return Verification(
        final, f"by the bordered Hessian at the {len(found[0])} solution(s) of the system"
    )


LAGRANGE_CLAIMS: Final[dict[str, Callable[[Claim, Definition, Compare, Facts], Verification]]] = {
    "maximum": constrained_extreme_check,
    "minimum": constrained_extreme_check,
    "local_max": constrained_local_check,
    "local_min": constrained_local_check,
}
"""The certificates of the claims under constraints."""


# -- the facts -------------------------------------------------------------------------------
def _fact_constraint(step: Step, d: Definition, compare: Compare, _facts: Facts) -> Verification:
    """``E = F`` as written is ``g(x, y) = c``: a constraint of the problem
    whose ``g - c`` equals ``E - F``."""
    before, after = step.before, step.after
    match = [c for c in d.constraints if c.equation == after]
    if not (match and isinstance(before, Eq)):
        return Verification(VStatus.FAILED, "not a constraint g(x, y) = c of the problem")
    c = match[0]
    v = compare(sub(before.lhs, before.rhs), sub(c.function.body, c.value), ())
    if not _ok(v):
        return Verification(v.status, f"the constraint is not g = c: {v.method}")
    return Verification(v.status, "the constraint written as g = c")


def _fact_written_out(step: Step, d: Definition, compare: Compare, _facts: Facts) -> Verification:
    """A system of keys (``f_x(x, y) = λ g_x(x, y)``, ``g(x, y) = c``) with
    every side written out: each equal to the key's side, expanded."""
    before, after = step.before, step.after
    if not (
        isinstance(before, And) and isinstance(after, And) and len(before.items) == len(after.items)
    ):
        return Verification(VStatus.FAILED, "not the equations written out, one by one")
    statuses: list[VStatus] = []
    for key, written in zip(before.items, after.items, strict=True):
        if not (isinstance(key, Eq) and isinstance(written, Eq)):
            return Verification(VStatus.FAILED, "not an equation written out")
        for a, b in ((key.lhs, written.lhs), (key.rhs, written.rhs)):
            v = compare(expand(a, d), b, ())
            if not _ok(v):
                return Verification(v.status, f"a side written out: {v.method}")
            statuses.append(v.status)
    return Verification(_worst(*statuses), "each side written out")


def _gradients(e: Expr, m: int) -> list[tuple[Expr, ...]] | None:
    """The gradients written: one vector ``(1, 1)``, or a vector of them."""
    if not isinstance(e, Tuple):
        return None
    if m == 1:
        return [e.items]
    if not all(isinstance(r, Tuple) for r in e.items):
        return None
    return [r.items for r in e.items if isinstance(r, Tuple)]


def _fact_regular_constant(
    step: Step, d: Definition, _compare: Compare, _facts: Facts
) -> Verification:
    """The gradients of the constraints, written as numbers (each the
    verifier's own), are linearly independent."""
    written = _gradients(step.after, len(d.constraints))
    if written is None or len(written) != len(d.constraints):
        return Verification(VStatus.FAILED, "not the gradients of the constraints")
    rows: list[tuple[Fraction, ...]] = []
    for c, w in zip(d.constraints, written, strict=True):
        own = constant_gradient(c.function)
        values = [rational_value(e) for e in w]
        if own is None or list(own) != values:
            return Verification(VStatus.FAILED, f"the gradient of {c.function.name} is not that")
        rows.append(own)
    if rank(rows) != len(rows):
        return Verification(VStatus.FAILED, "the gradients are linearly dependent")
    return Verification(VStatus.PASSED, "constant gradients, linearly independent")


def _points_of(e: Expr) -> list[Point] | None:
    if e == EMPTY_SET:
        return []
    if isinstance(e, FiniteSet) and all(isinstance(p, Tuple) for p in e.items):
        return [p.items for p in e.items if isinstance(p, Tuple)]
    return None


def _fact_candidates(step: Step, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """The set of the candidates (:func:`candidates`)."""
    written = _points_of(step.after)
    if written is None:
        return Verification(VStatus.FAILED, "not a set of points")
    found = candidates(d, compare, facts)
    if isinstance(found, Verification):
        return found
    if not _same_points(written, found[0], Numbers(compare)):
        return Verification(VStatus.FAILED, f"the candidates are {len(found[0])} point(s)")
    return Verification(found[1], "the points of the solutions, and where the method fails")


def _fact_curve(step: Step, d: Definition, compare: Compare, _facts: Facts) -> Verification:
    """``f(t, \\frac{1}{t}) = E``: a point of the constraint set for every
    value of ``t`` where it is defined (each constraint holds there,
    compared), and ``f`` there written out as ``E``."""
    before, after = step.before, step.after
    if not (
        isinstance(before, Apply) and before.fn == d.name and len(before.args) == len(d.variables)
    ):
        return Verification(VStatus.FAILED, "not f at a point")
    statuses: list[VStatus] = []
    for c in d.constraints:
        v = compare(c.function.at(*before.args), c.value, ())
        if not _ok(v):
            return Verification(v.status, f"the points are not on the constraint: {v.method}")
        statuses.append(v.status)
    v = compare(d.at(*before.args), after, ())
    if not _ok(v):
        return Verification(v.status, f"f there: {v.method}")
    return Verification(_worst(*statuses, v.status), "points of the constraint set, f put in")


LAGRANGE_FACTS: Final[dict[str, Callable[[Step, Definition, Compare, Facts], Verification]]] = {
    "opt.constraint": _fact_constraint,
    "opt.curve": _fact_curve,
    "opt.written-out": _fact_written_out,
    "opt.regular-constant": _fact_regular_constant,
    "opt.lagrange-candidates": _fact_candidates,
}
"""The certificates of the facts of Lagrange multipliers."""

__all__ = [
    "BOUNDED",
    "LAGRANGE_CLAIMS",
    "LAGRANGE_FACTS",
    "MULTIPLIERS",
    "RESTRICTED",
    "Graph",
    "Restriction",
    "bordered",
    "bounded_constraint",
    "candidates",
    "constant_gradient",
    "constrained_extreme_check",
    "constrained_local_check",
    "existence",
    "functions",
    "graph_restrictions",
    "lagrange_key",
    "lagrange_points",
    "linear_restriction",
    "multipliers",
    "rank",
    "regular_key",
    "restriction",
    "restrictions",
    "singular_points",
    "unbounded_on_the_constraints",
]
