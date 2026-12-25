r"""Facts and claims about a function (ADR-0018 §4).

The verifier is given the problem's definition ``f(x) := E``
(:class:`Definition`). A step is checked after :func:`expand` writes every
``f(a)`` as ``E`` at ``a`` (and ``f'(x)``, ``f'(a)`` with the verifier's
own derivative); statements are then compared by their real
solutions in ``x`` (:func:`statement_check`, which also takes ``and``
statements part by part and conditions ``c \ne 0`` that leave out families
of points), values by equality.

*Facts* are steps that read something off the definition, each with its
own certificate (:data:`FACTS`): the condition one part of ``E`` needs to
be defined, the conditions of the whole domain, the equation of the
x-intercepts, the symmetry of the domain; for P4.9c, the domain answer
(``fn.domain-of``), ``f'(x)`` written out (``fn.substitute-derivative``),
the equation ``f'(x) = 0`` solved by its steps (``fn.critical-zeros``),
the critical points and the sign chart, checked against the facts the
pipeline gathered (:mod:`incal.verify.chart`).

*Claims* (:class:`incal.ir.nodes.Claim`) are checked by the certificate of
their kind, from the definition alone, never from the step that states
them (:func:`claim_check`):

* ``x_intercepts``: the points ``(a, 0)`` are exactly the real solutions of
  ``E = 0`` (in the interval, if any);
* ``y_intercept``: ``(0, E(0))`` when 0 is in the domain, decided exactly;
  none otherwise;
* ``even``/``odd``: ``E(-x) \equiv \pm E`` where both are defined, on a
  domain whose conditions do not change when ``x`` becomes ``-x``;
  ``neither``: a witness ``a`` with ``E(-a) \ne \pm E(a)`` (exactly or with
  a 50-digit margin), or ``a`` in the domain and ``-a`` not;
* ``period``: ``T`` is a period (``E(x + T) \equiv E`` and the domain does
  not change) and no ``T/p`` for a prime ``p`` is one, each by a witness,
  for every prime that can divide ``T/T_0`` for the smallest period
  ``T_0``: those up to ``TM/(2Δ)`` for a function continuous on ℝ
  (``M`` an interval-arithmetic bound of ``|E'|`` on a period, ``Δ`` a
  difference of two values), those dividing ``T/d`` when the domain leaves
  out the points ``a + dk``. A rational function that is not constant is
  not periodic;
* ``increasing``/``decreasing``, ``local_max``/``local_min``: from the sign
  chart of ``f'`` that :mod:`incal.verify.chart` builds from the facts
  (runs of one sign; the first-derivative test); ``concave_up``,
  ``concave_down``, ``inflection_points`` from the chart of ``f''``;
* ``vertical_asymptotes``, ``horizontal_asymptotes``,
  ``slant_asymptotes``: from the domain and the limits of ``f``
  (:mod:`incal.verify.asymptotes`).

The domain itself (:func:`function_domain`) extends
:func:`incal.verify.relations.domain_conditions` with ``\arcsin``,
``\arccos``, ``\operatorname{artanh}``, ``\operatorname{arcosh}`` and
``u^v`` (``u > 0``). An answer for the domain is also tested at points
inside and outside it, by evaluating ``E`` (:func:`domain_check`).
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import pairwise
from typing import Final

import mpmath

from incal.core.steps import Derivation, Step, StepKind, Verification, VStatus
from incal.ir.build import add, neg, num
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    And,
    Apply,
    At,
    Claim,
    Const,
    ConstKind,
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
    Interval,
    Le,
    Lt,
    Mul,
    Ne,
    Neg,
    Or,
    Pow,
    Rat,
    Root,
    Sym,
    Tuple,
    Union,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.check import (
    _ORDER,
    SymbolicCheck,
    _by_its_steps,
    derivation_conditions,
    equivalent,
)
from incal.verify.evaluate import exact_value, mp_value
from incal.verify.intervals import UnsupportedError, box, derivative, enclose, precision
from incal.verify.limits import is_no_limit
from incal.verify.open_integrals import opened
from incal.verify.relations import (
    _condition_of,
    finite_values,
    holds_at,
    is_statement,
    same_solutions,
)

DPS: Final = 50
"""Digits of the numerical comparisons (witnesses, periods)."""

MARGIN: Final = mpmath.mpf(10) ** -30
"""Two values differ when they are farther apart than this at :data:`DPS`."""

WITNESSES: Final = tuple(
    Fraction(n, d) for n, d in ((1, 1), (2, 1), (1, 2), (3, 1), (1, 3), (5, 7), (7, 3), (11, 5))
)
"""The points tried, in this order, as witnesses."""

FAR: Final = tuple(Fraction(v) for v in ("4", "5", "10", "100", "1/10", "1/100"))
"""More points for witnesses about the domain (``\\sqrt{x + 3}`` is defined
at 4 and not at -4)."""

MAX_PRIME: Final = 10_000
"""A period whose minimality needs primes beyond this is not certified."""

TRIG: Final = frozenset({"sin", "cos", "tan", "cot", "sec", "csc"})

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]


@dataclass(frozen=True)
class Fact:
    """A statement established by verified steps elsewhere: ``statement``
    has the real solutions of the goal it is filed under (the solutions of
    ``f(x) = 0`` that the equation pipeline found and checked)."""

    statement: Expr
    verification: Verification


Facts = Mapping[Expr, Fact]
NO_FACTS: Final[Facts] = {}


@dataclass(frozen=True)
class Definition:
    """The problem's function ``name(variables) := body`` and the interval
    it is studied on (a statement in the variable, or ``None``)."""

    name: str
    variables: tuple[Sym, ...]
    body: Expr
    interval: Expr | None = None
    constraints: tuple[Constraint, ...] = ()
    """The equality constraints of an optimization problem (P4.9d-3)."""

    @property
    def x(self) -> Sym:
        """The (first) variable."""
        return self.variables[0]

    @property
    def call(self) -> Apply:
        """``f(x)``."""
        return Apply(self.name, self.variables)

    @property
    def equation(self) -> Eq:
        """``f(x) = E``, the definition as it is written."""
        return Eq(self.call, self.body)

    def at(self, *points: Expr) -> Expr:
        """``E`` with the variables replaced by ``points``."""
        return substitute(self.body, dict(zip(self.variables, points, strict=True)))


@dataclass(frozen=True)
class Constraint:
    """A constraint ``g(x, y) = c`` of an optimization problem, as written
    (``source``): ``g`` a function of the problem's variables (its own
    :class:`Definition`), ``c`` free of them."""

    function: Definition
    value: Expr
    source: Expr

    @property
    def equation(self) -> Eq:
        """``g(x, y) = c``."""
        return Eq(self.function.call, self.value)

    @property
    def written(self) -> Eq:
        """``E = c``, the constraint with ``g`` written out."""
        return Eq(self.function.body, self.value)


def _worst(*statuses: VStatus) -> VStatus:
    return min(statuses, key=_ORDER.index)


def _ok(v: Verification) -> bool:
    return v.status in (VStatus.PASSED, VStatus.NUMERIC)


# -- the domain ----------------------------------------------------------------------
def part_conditions(n: Expr, x: Sym) -> tuple[Expr, ...] | None:
    """The conditions the node ``n`` itself needs (not its arguments):
    ``d \\ne 0`` for a fraction, ``r \\ge 0`` for an even root, ``u > 0`` for
    a logarithm, ``-1 \\le u \\le 1`` for ``\\arcsin u``, … (``None`` when
    not modelled)."""
    if n.free_of(x):
        return ()
    if isinstance(n, Apply) and len(n.args) == 1:
        u = n.args[0]
        if n.fn in ("arcsin", "arccos"):
            return (Ge(u, num(-1)), Le(u, Int(1)))
        if n.fn == "artanh":
            return (Gt(u, num(-1)), Lt(u, Int(1)))
        if n.fn == "arcosh":
            return (Ge(u, Int(1)),)
        if n.fn == "Ei":
            return (Ne(u, Int(0)),)
        if n.fn == "li":
            return (Ge(u, Int(0)), Ne(u, Int(1)))
        if n.fn in ("Ci", "Chi"):
            return (Gt(u, Int(0)),)
    if isinstance(n, Pow) and not n.exp.free_of(x) and not n.base.free_of(x):
        return (Gt(n.base, Int(0)),)
    return _condition_of(n, x)


def function_domain(e: Expr, x: Sym) -> tuple[Expr, ...] | None:
    """The conditions on ``x`` under which ``e`` is defined, each once, in
    the order of the parts that need them (``None``: not modelled)."""
    found: dict[Expr, None] = {}
    for _, n in opened(e, x).walk():
        conditions = part_conditions(n, x)
        if conditions is None:
            return None
        for c in conditions:
            found[c] = None
    return tuple(found)


def interval_items(interval: Expr | None) -> tuple[Expr, ...]:
    """The conditions of an interval statement (``-2 \\le x \\le 3`` is an
    ``and`` of two)."""
    if interval is None:
        return ()
    return interval.items if isinstance(interval, And) else (interval,)


def conjunction(items: tuple[Expr, ...], x: Sym) -> Expr:
    """``x \\in ℝ`` for no condition, the condition for one, else ``and``."""
    if not items:
        return In(x, REALS)
    return items[0] if len(items) == 1 else And(items)


def domain_statement(d: Definition) -> Expr | None:
    """Where the function is defined (in its interval), as one statement."""
    own = function_domain(d.body, d.x)
    if own is None:
        return None
    return conjunction((*own, *interval_items(d.interval)), d.x)


# -- expanding the definition --------------------------------------------------------
def expand(e: Expr, d: Definition) -> Expr:
    """``e`` with every ``f(a)`` written as the body at ``a``, and ``f'(x)``,
    ``f''(x)``, ``f'(a)`` as the verifier's own derivatives
    (:func:`incal.verify.intervals.derivative`; left as they are where its
    rules do not apply)."""
    if isinstance(e, Apply) and e.fn == d.name and len(e.args) == len(d.variables):
        return d.at(*(expand(a, d) for a in e.args))
    own = _own_derivative(e, d)
    if own is not None:
        return own
    for c in d.constraints:  # g(a, b) and the partial derivatives of g
        g = c.function
        if isinstance(e, Apply) and e.fn == g.name and len(e.args) == len(g.variables):
            return g.at(*(expand(a, d) for a in e.args))
        own = _own_derivative(e, g)
        if own is not None:
            return own
    if isinstance(e, At) and (inner := _own_derivative(e.expr, d)) is not None:
        return substitute(inner, {e.var: expand(e.point, d)})
    kids = e.children()
    if not kids:
        return e
    new = tuple(expand(c, d) for c in kids)
    return e if new == kids else e.rebuild(new)


def _own_derivative(e: Expr, d: Definition) -> Expr | None:
    """The verifier's derivative for ``e = f^{(n)}(x)``, or a partial
    derivative ``f_x(x, y)``, ``f_{xy}(x, y)`` of a function of several
    variables; else ``None``."""
    if len(d.variables) > 1:
        from incal.verify.several import key_path, own_partial  # noqa: PLC0415 - imports this module

        path = key_path(e, d)
        return None if path is None else own_partial(d, path)
    if not (
        isinstance(e, Derivative) and e.expr == d.call and len(d.variables) == 1 and e.var == d.x
    ):
        return None
    body = d.body
    try:
        for _ in range(e.order):
            body = derivative(body, d.x)
    except UnsupportedError:
        return None
    return body


# -- statements ----------------------------------------------------------------------
def _items(s: Expr) -> tuple[Expr, ...]:
    return s.items if isinstance(s, And) else (s,)


def _has_family(e: Expr) -> bool:
    return any(s.domain is Domain.INTEGER for s in e.free_symbols())


def _periodic_condition(c: Expr, x: Sym) -> bool:
    """``c \\ne 0`` with a trigonometric function of ``x`` in ``c``."""
    return isinstance(c, Ne) and any(
        isinstance(n, Apply) and n.fn in TRIG and not n.free_of(x) for _, n in c.walk()
    )


def _points_left_out(c: Expr) -> bool:
    """``x \ne a`` for a number or a family ``a``."""
    return isinstance(c, Ne) and isinstance(c.lhs, Sym) and c.rhs.free_of(c.lhs)


def _excluded_points(c: Expr) -> bool:
    """``x \\ne a + bk`` (a family of points left out)."""
    return isinstance(c, Ne) and isinstance(c.lhs, Sym) and _has_family(c.rhs)


def statement_check(
    a: Expr, b: Expr, x: Sym, compare: Compare, where: tuple[Expr, ...] = ()
) -> Verification:
    """``a`` and ``b`` have the same real solutions in ``x``: directly, else
    part by part. Conditions that stand on both sides of an ``and`` cancel
    (``A`` and ``C`` has the solutions of ``B`` and ``C`` when ``A`` has those
    of ``B``). The conditions that leave out families of points (``c \\ne
    0`` with ``c`` trigonometric on one side, ``x \\ne a + bk`` on the
    other) are compared as the equations ``c = 0`` and ``x = a + bk``, which
    is sound because ``c`` is defined for every ``x``; the rest together."""
    direct = same_solutions(a, b, x, compare, where)
    if direct.status is not VStatus.UNKNOWN:
        return direct
    left, right = _items(a), _items(b)
    common = [c for c in left if c in right]
    if common:
        rest_a = tuple(c for c in left if c not in common)
        rest_b = tuple(c for c in right if c not in common)
        if not rest_a and not rest_b:
            return Verification(VStatus.PASSED, "the same conditions")
        if not rest_a or not rest_b:
            return direct
        v = statement_check(_single_and(rest_a), _single_and(rest_b), x, compare, where)
        return replace(v, method=f"the other conditions unchanged; {v.method}")
    periodic = tuple(c for c in left if _periodic_condition(c, x))
    excluded = tuple(c for c in right if _excluded_points(c))
    if not periodic or not excluded:
        return direct
    if any(function_domain(sub_(c), x) != () for c in periodic):
        return direct
    zeros = _either(tuple(_equation(c) for c in periodic))
    points = _either(tuple(_equation(c) for c in excluded))
    families = same_solutions(zeros, points, x, compare, where)
    if not _ok(families):
        return families if families.status is VStatus.FAILED else direct
    rest_a = tuple(c for c in left if c not in periodic)
    rest_b = tuple(c for c in right if c not in excluded)
    if not rest_a and not rest_b:
        return Verification(families.status, f"the points left out: {families.method}")
    if not rest_a or not rest_b:
        return direct
    rest = same_solutions(_single_and(rest_a), _single_and(rest_b), x, compare, where)
    if not _ok(rest):
        return rest if rest.status is VStatus.FAILED else direct
    return Verification(
        _worst(families.status, rest.status),
        f"part by part: {rest.method}; the points left out: {families.method}",
    )


def _equation(c: Expr) -> Eq:
    """``a = b`` for the condition ``a \\ne b``."""
    assert isinstance(c, Ne)
    return Eq(c.lhs, c.rhs)


def sub_(c: Expr) -> Expr:
    """``lhs - rhs`` of a condition (``lhs`` when ``rhs`` is 0)."""
    assert isinstance(c, (Eq, Ne, Lt, Le, Gt, Ge))
    return c.lhs if c.rhs == Int(0) else Add((c.lhs, Neg(c.rhs)))


def _either(items: tuple[Expr, ...]) -> Expr:
    return items[0] if len(items) == 1 else Or(items)


def _single_and(items: tuple[Expr, ...]) -> Expr:
    return items[0] if len(items) == 1 else And(items)


# -- facts ---------------------------------------------------------------------------
def _fact_domain_part(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """One part of the body and the condition it needs."""
    if not d.body.contains(step.before):
        return Verification(VStatus.FAILED, "not a part of the function")
    own = part_conditions(step.before, d.x)
    if own is None:
        return Verification(VStatus.UNKNOWN, "a part whose domain is not modelled")
    if not own:
        return Verification(VStatus.FAILED, "this part needs no condition")
    return statement_check(_single_and(own), step.after, d.x, compare)


def _fact_domain(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """All the conditions of the domain (and the interval)."""
    if expand(step.before, d) != expand(d.equation, d) and step.before != d.equation:
        return Verification(VStatus.FAILED, "not the function's definition")
    own = domain_statement(d)
    if own is None:
        return Verification(VStatus.UNKNOWN, "a function whose domain is not modelled")
    v = statement_check(own, step.after, d.x, compare)
    return replace(v, method=f"the domain conditions: {v.method}")


def _fact_x_intercepts(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """The x-intercepts are where ``f(x) = 0``."""
    if step.before != d.equation:
        return Verification(VStatus.FAILED, "not the function's definition")
    goal = Eq(d.body, Int(0))
    v = statement_check(goal, expand(step.after, d), d.x, compare, interval_items(d.interval))
    return replace(v, method=f"the equation f(x) = 0: {v.method}")


def _fact_symmetric(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """The domain conditions at ``-x`` have the same solutions as at ``x``
    (and the step's right side is them at ``-x``)."""
    x = d.x
    reflected = substitute(step.before, {x: neg(x)})
    written = statement_check(reflected, step.after, x, compare)
    same = statement_check(step.before, step.after, x, compare)
    status = _worst(written.status, same.status)
    return Verification(status, f"the conditions at -x: {written.method}; the same: {same.method}")


def _fact_period_part(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """The period of one part of the body, by the period certificate of
    that part as a function."""
    if not d.body.contains(step.before) or not isinstance(step.after, Claim):
        return Verification(VStatus.FAILED, "not a part of the function")
    part = Definition(d.name, d.variables, step.before)
    return claim_check(step.after, part, compare)


def _fact_in_interval(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """The solutions that lie in the interval."""
    interval = interval_items(d.interval)
    if not interval:
        return Verification(VStatus.FAILED, "no interval")
    kept = And((step.before, *interval))
    v = statement_check(kept, step.after, d.x, compare)
    return replace(v, method=f"the solutions in the interval: {v.method}")


def _fact_leave_out(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """``c \\ne 0`` becomes ``x \\ne a_i`` for the solutions ``x = a_i`` of
    ``c = 0``: directly, else by the step's sub-steps, which solve ``c = 0``
    and are each verified (the negation of the same solutions has the same
    solutions), when ``c`` is defined for every ``x`` or wherever the other
    conditions hold."""
    x = d.x
    direct = statement_check(step.before, step.after, x, compare)
    if direct.status is not VStatus.UNKNOWN:
        return direct
    left, right = _items(step.before), _items(step.after)
    gone = [c for c in left if c not in right]
    new = [c for c in right if c not in left and c != In(x, REALS)]
    if len(gone) != 1 or not isinstance(gone[0], Ne) or not all(_points_left_out(c) for c in new):
        return direct
    (c,) = gone
    needed = function_domain(sub_(c), x)
    if needed is None:
        return direct
    implied = VStatus.PASSED
    if needed:
        # ``\ln x \ne 0`` beside ``x > 0``: where the others hold, ``c`` is
        # defined, so there ``c \ne 0`` and ``x \ne a_i`` agree
        others = tuple(i for i in left if i != c)
        if not others:
            return direct
        check = statement_check(_single_and(others), _single_and((*others, *needed)), x, compare)
        if not _ok(check):
            return direct
        implied = check.status
    chain = [s for s in step.children if s.kind is not StepKind.CHECK]
    if not chain or chain[0].before != _equation(c):
        return direct
    if any(a.after != b.before for a, b in pairwise(chain)):
        return direct
    solved = chain[-1].after
    items = solved.items if isinstance(solved, Or) else (solved,)
    points = [Ne(i.lhs, i.rhs) for i in items if isinstance(i, Eq) and i.lhs == x]
    empty = len(items) == 1 and items[0] == In(x, EMPTY_SET)
    if not empty and (len(points) != len(items) or set(points) != set(new)):
        return direct
    if empty and new:
        return direct
    statuses = [s.verification.status if s.verification else VStatus.UNKNOWN for s in chain]
    if not all(st in (VStatus.PASSED, VStatus.NUMERIC) for st in statuses):
        return direct
    return Verification(
        _worst(*statuses, implied),
        "the points left out: the solutions of c = 0, by its verified steps",
    )


def _vanishing_with(e: Expr) -> Expr | None:
    """``u`` for ``\\sqrt[n]{u}``, ``u^{p/q}`` (``p/q > 0``) or ``|u|``: each
    is 0 exactly when ``u`` is, wherever it is defined."""
    if isinstance(e, Root):
        return e.radicand
    if isinstance(e, Pow):
        q = rational_value(e.exp)
        if q is not None and q > 0:
            return e.base
    if isinstance(e, Apply) and e.fn == "abs" and len(e.args) == 1:
        return e.args[0]
    return None


def _fact_nonzero(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """One condition ``r \\ne 0`` becomes ``u \\ne 0`` for a root or power
    ``r`` of ``u`` (:func:`_vanishing_with`), the other conditions unchanged,
    and the conditions ``r`` needs to be defined among them: where they all
    hold, ``r = 0`` exactly when ``u = 0``."""
    x = d.x
    left, right = _items(step.before), _items(step.after)
    if len(left) != len(right):
        return Verification(VStatus.UNKNOWN, "not one condition rewritten")
    changed = [(a, b) for a, b in zip(left, right, strict=True) if a != b]
    if len(changed) != 1:
        return Verification(VStatus.UNKNOWN, "not one condition rewritten")
    ((a, b),) = changed
    if not (isinstance(a, Ne) and isinstance(b, Ne) and a.rhs == Int(0) == b.rhs):
        return Verification(VStatus.UNKNOWN, "not a condition that something is not 0")
    if _vanishing_with(a.lhs) != b.lhs:
        return Verification(VStatus.UNKNOWN, "not a root of what the new condition names")
    needs = part_conditions(a.lhs, x)
    if needs is None or not all(c in left for c in needs):
        return Verification(VStatus.UNKNOWN, "the conditions of the root are not all listed")
    return Verification(
        VStatus.PASSED, "where the root is defined, it is 0 exactly when its radicand is"
    )


def _fact_domain_answer(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """The domain, found by the steps inside (the certificate of the
    ``domain`` answer, :func:`domain_check`)."""
    if step.before != d.equation:
        return Verification(VStatus.FAILED, "not the function's definition")
    return domain_check(step.after, d, compare, step.children)


def _fact_substitute_derivative(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """``f'(x)`` in a relation replaced by an expression equal to the
    verifier's own derivative wherever both are defined."""
    before, after = step.before, step.after
    if not (
        isinstance(before, (Eq, Ne, Lt, Le, Gt, Ge))
        and type(after) is type(before)
        and isinstance(after, (Eq, Ne, Lt, Le, Gt, Ge))
        and after.rhs == before.rhs
    ):
        return Verification(VStatus.FAILED, "not f'(x) replaced in a relation")
    own = _own_derivative(before.lhs, d)
    if own is None:
        return Verification(VStatus.UNKNOWN, "not a derivative the verifier can take")
    parts = [function_domain(e, d.x) for e in (d.body, own, after.lhs)]
    if any(p is None for p in parts):
        return Verification(VStatus.UNKNOWN, "a derivative whose domain is not modelled")
    where = tuple(c for p in parts if p is not None for c in p)
    v = compare(own, after.lhs, (*where, *interval_items(d.interval)))
    return replace(v, method=f"f'(x) written out (where both are defined): {v.method}")


def _fact_everywhere(
    step: Step, d: Definition, _compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """``f`` (of several variables) and its first and second partial
    derivatives are defined at every point
    (:func:`incal.verify.several.defined_everywhere`), and so are the
    functions of its constraints."""
    from incal.verify.several import defined_everywhere  # noqa: PLC0415 - imports this module

    functions = (d, *(c.function for c in d.constraints))
    if len(d.variables) < 2 or not all(defined_everywhere(g) for g in functions):
        return Verification(VStatus.UNKNOWN, "not shown defined everywhere")
    return Verification(VStatus.PASSED, "every condition of f and its partials always holds")


def _fact_gradient(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """``f_x = 0 and f_y = 0`` with each partial derivative written out: each
    equal to the verifier's own (it is defined everywhere, :func:`_fact_everywhere`)."""
    from incal.verify.several import gradient_key  # noqa: PLC0415 - imports this module

    before, after = step.before, step.after
    if before != gradient_key(d) or not isinstance(after, And):
        return Verification(VStatus.FAILED, "not grad f = 0 written out")
    assert isinstance(before, And)
    if len(after.items) != len(before.items):
        return Verification(VStatus.FAILED, "not one equation per variable")
    statuses: list[VStatus] = []
    for key, written in zip(before.items, after.items, strict=True):
        if not (isinstance(key, Eq) and isinstance(written, Eq) and written.rhs == key.rhs):
            return Verification(VStatus.FAILED, "not a partial derivative = 0 written out")
        own = _own_derivative(key.lhs, d)
        if own is None:
            return Verification(VStatus.UNKNOWN, "a partial derivative the verifier cannot take")
        v = compare(own, written.lhs, ())
        if not _ok(v):
            return Verification(v.status, f"a partial derivative written out: {v.method}")
        statuses.append(v.status)
    return Verification(_worst(*statuses), "each partial derivative written out")


def _fact_nonzero_factors(
    step: Step, _d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """A system with factors that are never 0 divided out
    (:func:`incal.verify.several.nonzero_reduction_check`)."""
    from incal.verify.several import nonzero_reduction_check  # noqa: PLC0415 - imports this module

    return nonzero_reduction_check(step.before, step.after, compare)


def _fact_point_values(
    step: Step, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """``f(a, b) = v`` at each listed point."""
    items = step.after.items if isinstance(step.after, Tuple) else (step.after,)
    statuses: list[VStatus] = []
    for item in items:
        if not (
            isinstance(item, Eq)
            and isinstance(item.lhs, Apply)
            and item.lhs.fn == d.name
            and len(item.lhs.args) == len(d.variables)
        ):
            return Verification(VStatus.FAILED, "a value is written f(a, b) = v")
        v = compare(d.at(*item.lhs.args), item.rhs, ())
        if not _ok(v):
            return Verification(v.status, f"a value: {v.method}")
        statuses.append(v.status)
    return Verification(_worst(*statuses) if statuses else VStatus.PASSED, "each value put in")


def _fact_critical_several(
    step: Step, d: Definition, compare: Compare, facts: Facts = NO_FACTS
) -> Verification:
    """The critical points of a function of several variables
    (:func:`incal.verify.several.critical_check_several`)."""
    from incal.verify.several import critical_check_several  # noqa: PLC0415 - imports this module

    return critical_check_several(step.after, d, compare, facts)


def _fact_by_steps(
    step: Step, _d: Definition, _compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    """A group shown by its steps: they form a chain from the group's left
    side to its right side, each verified."""
    return _by_its_steps(step, step.children) or Verification(
        VStatus.UNKNOWN, "the steps inside do not lead to the result"
    )


def _fact_critical(
    step: Step, d: Definition, compare: Compare, facts: Facts = NO_FACTS
) -> Verification:
    """The critical points (:func:`incal.verify.chart.critical_check`)."""
    from incal.verify.chart import critical_check  # noqa: PLC0415 - it imports this module

    return critical_check(step.after, d, compare, facts)


def _fact_cells(
    step: Step, d: Definition, compare: Compare, facts: Facts = NO_FACTS
) -> Verification:
    """The cells of the sign chart of ``f'`` or ``f''`` (the step's
    left side), each tested by a verified step inside."""
    from incal.verify.chart import cells_check  # noqa: PLC0415 - it imports this module

    order = step.before.order if isinstance(step.before, Derivative) else 1
    cells = cells_check(step.after, d, compare, facts, order)
    statuses = [c.verification.status if c.verification else VStatus.UNKNOWN for c in step.children]
    if not _ok(cells) or not all(st in (VStatus.PASSED, VStatus.NUMERIC) for st in statuses):
        return cells if not _ok(cells) else Verification(VStatus.UNKNOWN, "a test is not verified")
    return Verification(_worst(cells.status, *statuses), cells.method)


def _fact_candidates(
    step: Step, d: Definition, compare: Compare, facts: Facts = NO_FACTS
) -> Verification:
    """The points where ``f''`` is 0 or not defined, inside the domain
    (:func:`incal.verify.chart.candidates_check`)."""
    from incal.verify.chart import candidates_check  # noqa: PLC0415 - it imports this module

    return candidates_check(step.after, d, compare, facts)


def _fact_vertical_candidates(
    step: Step, d: Definition, compare: Compare, facts: Facts = NO_FACTS
) -> Verification:
    """The finite ends of the domain where ``f`` is not defined
    (:func:`incal.verify.asymptotes.candidates_check`)."""
    from incal.verify.asymptotes import candidates_check  # noqa: PLC0415 - it imports this module

    return candidates_check(step.after, d, compare, facts)


def _fact_no_limit(
    step: Step, d: Definition, compare: Compare, facts: Facts = NO_FACTS
) -> Verification:
    """A periodic function that is not constant has no limit at ``±∞``
    (:func:`incal.verify.asymptotes.no_limit_check`)."""
    from incal.verify.asymptotes import no_limit_check  # noqa: PLC0415 - it imports this module

    if not is_no_limit(step.after):
        return Verification(VStatus.FAILED, "the step does not say that there is no limit")
    return no_limit_check(step.before, d, compare, facts)


def _fact_range_values(
    step: Step, d: Definition, compare: Compare, facts: Facts = NO_FACTS
) -> Verification:
    """``f(c) = v`` at points of the domain
    (:func:`incal.verify.image.values_check`)."""
    from incal.verify.image import values_check  # noqa: PLC0415 - it imports this module

    return values_check(step.after, d, compare)


def _fact_range_images(
    step: Step, d: Definition, compare: Compare, facts: Facts = NO_FACTS
) -> Verification:
    """The image of each cell of the sign chart
    (:func:`incal.verify.image.images_check`)."""
    from incal.verify.image import images_check  # noqa: PLC0415 - it imports this module

    return images_check(step.after, d, compare, facts)


def _fact_range(
    step: Step, d: Definition, compare: Compare, facts: Facts = NO_FACTS
) -> Verification:
    """``f(x) \\in S``, the range (:func:`incal.verify.image.range_check`)."""
    from incal.verify.image import range_check  # noqa: PLC0415 - it imports this module

    return range_check(step.after, d, compare, facts)


def _lagrange_fact(step: Step, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """The facts of Lagrange multipliers (:data:`incal.verify.lagrange.LAGRANGE_FACTS`)."""
    from incal.verify.lagrange import LAGRANGE_FACTS  # noqa: PLC0415 - it imports this module

    return LAGRANGE_FACTS[step.rule_id](step, d, compare, facts)


FACTS: Final[dict[str, Callable[[Step, Definition, Compare, Facts], Verification]]] = {
    "fn.domain-of": _fact_domain_answer,
    "fn.range-values": _fact_range_values,
    "opt.candidates": _fact_range_values,
    "fn.range-images": _fact_range_images,
    "fn.range-constant": _fact_range,
    "fn.range": _fact_range,
    "fn.vertical-candidates": _fact_vertical_candidates,
    "fn.periodic-no-limit": _fact_no_limit,
    "fn.substitute-derivative": _fact_substitute_derivative,
    "fn.critical-zeros": _fact_by_steps,
    "fn.domain-everywhere": _fact_everywhere,
    "fn.gradient-written": _fact_gradient,
    "fn.gradient-zero": _fact_by_steps,
    "fn.gradient-nonzero": _fact_nonzero_factors,
    "fn.critical-points-several": _fact_critical_several,
    "opt.values": _fact_point_values,
    "fn.second-zeros": _fact_by_steps,
    "fn.critical-points": _fact_critical,
    "fn.inflection-candidates": _fact_candidates,
    "fn.sign-chart": _fact_cells,
    "fn.domain-leave-out": _fact_leave_out,
    "fn.domain-nonzero": _fact_nonzero,
    "fn.period-part": _fact_period_part,
    "fn.in-interval": _fact_in_interval,
    "fn.domain-part": _fact_domain_part,
    "fn.domain-conditions": _fact_domain,
    "fn.x-intercept-equation": _fact_x_intercepts,
    "fn.symmetric-domain": _fact_symmetric,
    "opt.constraint": _lagrange_fact,
    "opt.curve": _lagrange_fact,
    "opt.written-out": _lagrange_fact,
    "opt.regular-constant": _lagrange_fact,
    "opt.regular": _fact_by_steps,
    "opt.lagrange": _fact_by_steps,
    "opt.lagrange-candidates": _lagrange_fact,
}
"""The certificates of the steps that read a fact off the definition."""


# -- claims --------------------------------------------------------------------------
def claims_of(e: Expr) -> tuple[Claim, ...] | None:
    """The claims of an answer (a claim, or parts that are all claims)."""
    if isinstance(e, Claim):
        return (e,)
    if isinstance(e, Tuple) and "parts" in e.hints() and all(isinstance(i, Claim) for i in e.items):
        return tuple(i for i in e.items if isinstance(i, Claim))
    return None


def claim_check(c: Claim, d: Definition, compare: Compare, facts: Facts = NO_FACTS) -> Verification:
    """The certificate of the claim's kind (unknown for kinds it does not
    know yet), with the ``facts`` that verified steps established."""
    from incal.verify.asymptotes import ASYMPTOTE_CLAIMS  # noqa: PLC0415 - it imports this module
    from incal.verify.chart import CHART_CLAIMS  # noqa: PLC0415 - it imports this module
    from incal.verify.optimize import OPTIMIZE_CLAIMS  # noqa: PLC0415 - it imports this module

    if len(d.variables) > 1:
        from incal.verify.lagrange import LAGRANGE_CLAIMS  # noqa: PLC0415 - it imports this module
        from incal.verify.several import SEVERAL_CLAIMS  # noqa: PLC0415 - it imports this module

        several = (LAGRANGE_CLAIMS if d.constraints else SEVERAL_CLAIMS).get(c.kind)
        if several is None:
            where = "under constraints" if d.constraints else "in several variables"
            return Verification(VStatus.UNKNOWN, f"no certificate for {c.kind} {where}")
        return several(c, d, compare, facts)
    check = (
        CLAIMS.get(c.kind)
        or CHART_CLAIMS.get(c.kind)
        or ASYMPTOTE_CLAIMS.get(c.kind)
        or OPTIMIZE_CLAIMS.get(c.kind)
    )
    if check is None:
        return Verification(VStatus.UNKNOWN, f"no certificate for {c.kind} claims")
    return check(c, d, compare, facts)


def answer_check(e: Expr, d: Definition, compare: Compare, facts: Facts = NO_FACTS) -> Verification:
    """Every claim of the answer by its certificate (the weakest status)."""
    claims = claims_of(e)
    if claims is None:
        return Verification(VStatus.UNKNOWN, "not a claim")
    found = [claim_check(c, d, compare, facts) for c in claims]
    worst = min(found, key=lambda v: _ORDER.index(v.status))
    if worst.status is VStatus.FAILED:
        return worst
    return Verification(worst.status, "; ".join(v.method for v in found))


def _x_intercepts(
    c: Claim, d: Definition, compare: Compare, facts: Facts = NO_FACTS
) -> Verification:
    values: list[Expr] = []
    for p in c.items:
        if not (isinstance(p, Tuple) and len(p.items) == 2 and p.items[1] == Int(0)):
            return Verification(VStatus.FAILED, "an x-intercept is a point (a, 0)")
        values.append(p.items[0])
    x = d.x
    listed: Expr = (
        In(x, EMPTY_SET)
        if not values
        else (Eq(x, values[0]) if len(values) == 1 else Or(tuple(Eq(x, v) for v in values)))
    )
    interval = interval_items(d.interval)
    zero = Eq(d.body, Int(0))
    goal: Expr = And((zero, *interval)) if interval else zero
    v = same_solutions(goal, listed, x, compare)
    known = facts.get(Eq(d.body, Int(0)))
    if v.status is VStatus.UNKNOWN and known is not None and _ok(known.verification):
        base = And((known.statement, *interval)) if interval else known.statement
        same = statement_check(base, listed, x, compare)
        if same.status is not VStatus.UNKNOWN:
            v = Verification(
                _worst(known.verification.status, same.status),
                f"the verified solutions ({known.verification.method}): {same.method}",
            )
    return replace(v, method=f"x-intercepts: the solutions of f(x) = 0: {v.method}")


def in_domain(d: Definition, a: Expr) -> bool | None:
    """Is ``x = a`` in the domain (and the interval)? ``None``: cannot tell."""
    own = function_domain(d.body, d.x)
    if own is None:
        return None
    truths = [holds_at(c, d.x, a) for c in (*own, *interval_items(d.interval))]
    if False in truths:
        return False
    return None if None in truths else True


def _y_intercept(
    c: Claim, d: Definition, compare: Compare, _facts: Facts = NO_FACTS
) -> Verification:
    inside = in_domain(d, Int(0))
    if inside is None:
        return Verification(VStatus.UNKNOWN, "cannot tell whether 0 is in the domain")
    if not inside:
        if c.items:
            return Verification(VStatus.FAILED, "0 is not in the domain")
        return Verification(VStatus.PASSED, "y-intercept: 0 is not in the domain")
    if len(c.items) != 1:
        return Verification(VStatus.FAILED, "0 is in the domain: there is one y-intercept")
    p = c.items[0]
    if not (isinstance(p, Tuple) and len(p.items) == 2 and p.items[0] == Int(0)):
        return Verification(VStatus.FAILED, "the y-intercept is a point (0, b)")
    v = compare(d.at(Int(0)), p.items[1], ())
    return replace(v, method=f"y-intercept: the value at 0: {v.method}")


def _reflection(d: Definition, compare: Compare) -> Verification:
    """The domain does not change when ``x`` becomes ``-x``."""
    own = function_domain(d.body, d.x)
    if own is None:
        return Verification(VStatus.UNKNOWN, "a function whose domain is not modelled")
    if not own:
        return Verification(VStatus.PASSED, "defined for every x")
    reflected = tuple(substitute(c, {d.x: neg(d.x)}) for c in own)
    return statement_check(_single_and(own), _single_and(reflected), d.x, compare)


def _parity(sign: int) -> Callable[[Claim, Definition, Compare, Facts], Verification]:
    def check(c: Claim, d: Definition, compare: Compare, _facts: Facts = NO_FACTS) -> Verification:
        if c.items != (Sym(d.name),):
            return Verification(VStatus.FAILED, "the claim names another function")
        symmetric = _reflection(d, compare)
        if not _ok(symmetric):
            return symmetric
        own = function_domain(d.body, d.x) or ()
        target = d.body if sign > 0 else neg(d.body)
        same = compare(substitute(d.body, {d.x: neg(d.x)}), target, own)
        word = "even" if sign > 0 else "odd"
        return Verification(
            _worst(symmetric.status, same.status),
            f"{word}: f(-x) = {'' if sign > 0 else '-'}f(x): {same.method}; "
            f"symmetric domain: {symmetric.method}",
        )

    return check


def _value(e: Expr, x: Sym, a: Fraction) -> mpmath.mpf | None:
    """The real value of ``e`` at ``x = a`` (:data:`DPS` digits), or
    ``None`` where it is undefined or not real: a part that is not real
    leaves ``e`` undefined, even when the whole comes out real
    (``\\frac{x}{\\sqrt{x^2 - 4}}`` at 0 is ``\\frac{0}{2i} = 0``)."""
    with mpmath.workdps(DPS):
        env = {x: mpmath.mpf(a.numerator) / a.denominator}
        v = mp_value(e, env)
        if not _real_number(v):
            return None
        for _, part in e.walk():
            if not part.free_of(x) and not _real_number(mp_value(part, env)):
                return None
        assert v is not None
        return mpmath.re(v)


def _real_number(v: mpmath.mpc | mpmath.mpf | None) -> bool:
    return v is not None and bool(mpmath.isfinite(v)) and abs(mpmath.im(v)) <= MARGIN


def _differs(u: mpmath.mpf, v: mpmath.mpf, sign: int = 1) -> bool:
    """``u \\ne sign · v`` beyond the rounding of :data:`DPS`-digit values
    (all arithmetic at that precision, the margin relative to their size)."""
    with mpmath.workdps(DPS):
        w = v if sign == 1 else -v
        return bool(abs(u - w) > MARGIN * max(1, abs(u), abs(w)))


def parity_witness(d: Definition) -> tuple[Fraction, str] | None:
    """A point ``a`` that shows ``f`` is neither even nor odd, and how:
    ``"values"`` (``f(-a) \\ne \\pm f(a)``) or ``"domain"`` (``a`` in the
    domain, ``-a`` not)."""
    x = d.x
    for a in (*WITNESSES, *FAR):
        for s in (a, -a):
            here, there = in_domain(d, num(s)), in_domain(d, num(-s))
            if here is True and there is False:
                return s, "domain"
    for a in WITNESSES:
        fa, fma = _value(d.body, x, a), _value(d.body, x, -a)
        if fa is None or fma is None:
            continue
        if _differs(fma, fa) and _differs(fma, fa, -1):
            return a, "values"
    return None


def _neither(c: Claim, d: Definition, compare: Compare, _facts: Facts = NO_FACTS) -> Verification:
    """A witness point (:func:`parity_witness`); without one, a proof that
    ``f`` is even or odd shows the claim is wrong."""
    if c.items != (Sym(d.name),):
        return Verification(VStatus.FAILED, "the claim names another function")
    found = parity_witness(d)
    if found is None:
        for sign, word in ((1, "even"), (-1, "odd")):
            proof = _parity(sign)(Claim(word, c.items), d, compare, NO_FACTS)
            if proof.status is VStatus.PASSED:
                return Verification(VStatus.FAILED, f"f is {word}: {proof.method}")
        return Verification(VStatus.UNKNOWN, "no witness found")
    a, how = found
    if how == "domain":
        return Verification(VStatus.PASSED, f"neither: {a} is in the domain and {-a} is not")
    exact = exact_value(d.body, {d.x: a}), exact_value(d.body, {d.x: -a})
    status = VStatus.PASSED if None not in exact else VStatus.NUMERIC
    return Verification(status, f"neither: f(-a) is not ±f(a) at a = {a}")


# -- periods -------------------------------------------------------------------------
def _primes_up_to(n: int) -> list[int]:
    sieve = [True] * (n + 1)
    out = []
    for p in range(2, n + 1):
        if sieve[p]:
            out.append(p)
            for m in range(p * p, n + 1, p):
                sieve[m] = False
    return out


def _number(e: Expr) -> mpmath.mpf | None:
    with mpmath.workdps(DPS):
        v = mp_value(e, {})
        if v is None or abs(mpmath.im(v)) > MARGIN:
            return None
        return mpmath.re(v)


def _ratio(a: mpmath.mpf, b: mpmath.mpf) -> Fraction | None:
    """``a / b`` as a fraction with a small denominator, when it is one to
    :data:`DPS` digits."""
    with mpmath.workdps(DPS):
        q = a / b
        f = Fraction(mpmath.nstr(q, 30)).limit_denominator(10_000)
        return f if abs(q - mpmath.mpf(f.numerator) / f.denominator) < MARGIN else None


def _shift_invariant(c: Expr, x: Sym, t: Expr, compare: Compare) -> Verification:
    """The condition ``c`` does not change when ``x`` becomes ``x + t``:
    ``g(x + t)^2 \\equiv g(x)^2`` for ``g \\ne 0``, ``g(x + t) \\equiv g(x)``
    otherwise."""
    g = sub_(c)
    shifted = substitute(g, {x: add(x, t)})
    if isinstance(c, Ne):
        return compare(Pow(shifted, Int(2)), Pow(g, Int(2)), ())
    return compare(shifted, g, ())


def _not_a_period(d: Definition, t: Expr, p: int) -> bool:
    """A witness point where ``f(x + t/p) \\ne f(x)``, both defined (all
    at :data:`DPS` digits)."""
    x = d.x
    with mpmath.workdps(DPS):
        tv = mp_value(t, {})
        if tv is None or abs(mpmath.im(tv)) > MARGIN:
            return False
        step = mpmath.re(tv) / p
        for a in WITNESSES:
            xa = mpmath.mpf(a.numerator) / a.denominator
            u = mp_value(d.body, {x: xa})
            v = mp_value(d.body, {x: xa + step})
            if u is None or v is None or not mpmath.isfinite(u) or not mpmath.isfinite(v):
                continue
            if abs(u - v) > MARGIN * max(1, abs(u), abs(v)):
                return True
    return False


def _spacing(conditions: tuple[Expr, ...], x: Sym) -> mpmath.mpf | None:
    """``d`` when the domain leaves out exactly the points ``a + dk``: one
    condition ``\\sin u \\ne 0`` or ``\\cos u \\ne 0`` with ``u`` linear in
    ``x`` (``d = π/|u'|``)."""
    if len(conditions) != 1:
        return None
    (c,) = conditions
    if not (isinstance(c, Ne) and c.rhs == Int(0) and isinstance(c.lhs, Apply)):
        return None
    if c.lhs.fn not in ("sin", "cos") or len(c.lhs.args) != 1:
        return None
    slope = derivative(c.lhs.args[0], x)
    if not slope.free_of(x):
        return None
    k = _number(slope)
    if k is None or k == 0:
        return None
    with mpmath.workdps(DPS):
        return mpmath.pi / abs(k)


def _bound_of_ratio(d: Definition, period: mpmath.mpf) -> int | None:
    """An integer ``n`` with ``T/T_0 \\le n`` for every period ``T_0`` of a
    function continuous on ℝ: ``TM/(2Δ)``."""
    x = d.x
    try:
        with precision():
            hi = Fraction(mpmath.nstr(period * mpmath.mpf("1.001"), 20))
            bound = enclose(derivative(d.body, x), x, box(Fraction(0), hi))
    except UnsupportedError:
        return None
    if bound is None:
        return None
    m = max(abs(mpmath.mpf(bound.a)), abs(mpmath.mpf(bound.b)))
    if not mpmath.isfinite(m):
        return None
    with mpmath.workdps(DPS):
        values = []
        for j in range(16):
            v = mp_value(d.body, {x: period * j / 16})
            if v is None or abs(mpmath.im(v)) > MARGIN:
                return None
            values.append(mpmath.re(v))
        spread = (max(values) - min(values)) * (1 - mpmath.mpf(10) ** -20)
        if spread <= MARGIN:
            return None
        return int(mpmath.floor(mpmath.mpf(hi.numerator) / hi.denominator * m / (2 * spread)))


def _period(c: Claim, d: Definition, compare: Compare, _facts: Facts = NO_FACTS) -> Verification:
    x = d.x
    own = function_domain(d.body, x)
    if own is None:
        return Verification(VStatus.UNKNOWN, "a function whose domain is not modelled")
    if not c.items:
        return _not_periodic(d)
    (t,) = c.items
    period = _number(t)
    if period is None or period <= 0:
        return Verification(VStatus.FAILED, "a period is a positive number")
    shifted = substitute(d.body, {x: add(x, t)})
    same = compare(shifted, d.body, own)
    if not _ok(same):
        return Verification(same.status, f"f(x + T) = f(x): {same.method}")
    for cond in own:
        kept = _shift_invariant(cond, x, t, compare)
        if not _ok(kept):
            return Verification(VStatus.UNKNOWN, "the domain may change under the shift")
    if own:
        spacing = _spacing(own, x)
        n = None if spacing is None else _ratio(period, spacing)
        if n is None or n.denominator != 1:
            return Verification(VStatus.UNKNOWN, "smallest period not certified")
        primes = [p for p in _primes_up_to(n.numerator) if n.numerator % p == 0]
        how = f"every period is a multiple of the spacing of the points left out ({n} of them)"
    else:
        bound = _bound_of_ratio(d, period)
        if bound is None or bound > MAX_PRIME:
            return Verification(VStatus.UNKNOWN, "smallest period not certified")
        primes = _primes_up_to(bound)
        how = f"a smaller period divides T at most {bound} times"
    for p in primes:
        if not _not_a_period(d, t, p):
            return Verification(VStatus.FAILED, f"T/{p} may be a period")
    status = _worst(same.status, VStatus.NUMERIC)
    return Verification(
        status,
        f"period: f(x + T) = f(x): {same.method}; the smallest: {how}, "
        f"and no T/p is a period for the {len(primes)} primes p that could divide it",
    )


def _rational_function(e: Expr, x: Sym) -> bool:
    for _, n in e.walk():
        if isinstance(n, (Sym, Int, Rat, Const, Add, Mul, Neg, Frac)):
            continue
        if isinstance(n, Pow) and isinstance(n.exp, Int):
            continue
        if isinstance(n, Pow) and isinstance(n.exp, Neg) and isinstance(n.exp.arg, Int):
            continue
        if n.free_of(x):
            continue
        return False
    return True


def _not_periodic(d: Definition) -> Verification:
    x = d.x
    if not _rational_function(d.body, x):
        return Verification(VStatus.UNKNOWN, "not periodic: only certified for rational functions")
    values = {exact_value(d.body, {x: a}) for a in WITNESSES}
    values.discard(None)
    if len(values) < 2:
        return Verification(VStatus.UNKNOWN, "not periodic: the function may be constant")
    return Verification(
        VStatus.PASSED,
        "not periodic: a rational function that is not constant takes each value finitely often",
    )


CLAIMS: Final[dict[str, Callable[[Claim, Definition, Compare, Facts], Verification]]] = {
    "x_intercepts": _x_intercepts,
    "y_intercept": _y_intercept,
    "even": _parity(1),
    "odd": _parity(-1),
    "neither": _neither,
    "period": _period,
}
"""The claim certificates, by kind."""


# -- the domain as an answer ---------------------------------------------------------
def _test_points(answer: Expr) -> list[Fraction]:
    """Rational points to test a domain answer at: each finite end of its
    intervals, a little to either side, a point inside each piece."""
    pieces: list[Expr] = []
    for item in _items(answer):
        if isinstance(item, In):
            s = item.set
            pieces.extend(s.items if isinstance(s, Union) else (s,))
    points: list[Fraction] = [Fraction(0)]
    small = Fraction(1, 1000)
    for piece in pieces:
        ends: list[Fraction] = []
        if isinstance(piece, Interval):
            for e in (piece.lo, piece.hi):
                q = exact_value(e, {})
                if q is not None:
                    ends.append(q)
        elif isinstance(piece, FiniteSet):
            ends.extend(q for q in (exact_value(v, {}) for v in piece.items) if q is not None)
        for q in ends:
            points.extend((q, q - small, q + small))
        if len(ends) == 2:
            points.append((ends[0] + ends[1]) / 2)
        elif len(ends) == 1:
            points.extend((ends[0] + 1, ends[0] - 1))
    return list(dict.fromkeys(points))


def _truth_at(statement: Expr, x: Sym, a: Fraction) -> bool | None:
    if isinstance(statement, And):
        found = [_truth_at(i, x, a) for i in statement.items]
        return False if False in found else (None if None in found else True)
    if isinstance(statement, Or):
        found = [_truth_at(i, x, a) for i in statement.items]
        return True if True in found else (None if None in found else False)
    if isinstance(statement, In) and statement.element == x:
        return _in_set(statement.set, a)
    return holds_at(statement, x, num(a))


def _in_set(s: Expr, a: Fraction) -> bool | None:
    if s == REALS:
        return True
    if isinstance(s, Union):
        found = [_in_set(i, a) for i in s.items]
        return True if True in found else (None if None in found else False)
    if isinstance(s, FiniteSet):
        values = [exact_value(v, {}) for v in s.items]
        if a in values:
            return True
        return None if None in values else False
    if isinstance(s, Interval):
        lo, hi = _end(s.lo), _end(s.hi)
        if lo is None or hi is None:
            return None
        above = lo == "-inf" or (a > lo if s.left_open else a >= lo)  # type: ignore[operator]
        below = hi == "inf" or (a < hi if s.right_open else a <= hi)  # type: ignore[operator]
        return bool(above and below)
    return None


def _end(e: Expr) -> Fraction | str | None:
    if isinstance(e, Const) and e.kind is ConstKind.INF:
        return "inf"
    if isinstance(e, Const) and e.kind is ConstKind.NEG_INF:
        return "-inf"
    if isinstance(e, Neg) and isinstance(e.arg, Const) and e.arg.kind is ConstKind.INF:
        return "-inf"
    return exact_value(e, {})


def chain_check(steps: tuple[Step, ...], first: str, answer: Expr) -> Verification:
    """The steps lead from a fact (a first step with the rule ``first``) to
    the answer, each step's right side the next one's left side, and every
    step verified."""
    if not steps or steps[0].rule_id != first or steps[-1].after != answer:
        return Verification(VStatus.UNKNOWN, "no chain of steps to the answer")
    if any(a.after != b.before for a, b in pairwise(steps)):
        return Verification(VStatus.UNKNOWN, "the steps do not form a chain")
    statuses = [s.verification.status if s.verification else VStatus.UNKNOWN for s in steps]
    if not all(st in (VStatus.PASSED, VStatus.NUMERIC) for st in statuses):
        return Verification(VStatus.UNKNOWN, "a step of the chain is not verified")
    return Verification(_worst(*statuses), f"{len(steps)} verified steps from the conditions")


def domain_check(
    answer: Expr, d: Definition, compare: Compare, steps: tuple[Step, ...] = ()
) -> Verification:
    """The answer of ``domain``: the same real solutions as the domain
    conditions (:func:`statement_check`), else reached from them by the
    verified ``steps`` (the first one certifies the conditions); and, at
    test points, ``f`` is defined (a finite real value) exactly where the
    answer says."""
    own = domain_statement(d)
    if own is None:
        return Verification(VStatus.UNKNOWN, "a function whose domain is not modelled")
    v = statement_check(own, answer, d.x, compare)
    if v.status is VStatus.FAILED:
        return v
    if v.status is VStatus.UNKNOWN:
        v = chain_check(steps, "fn.domain-conditions", answer)
    tested = 0
    for a in _test_points(answer):
        claimed = _truth_at(answer, d.x, a)
        if (
            claimed is None
            or _truth_at(conjunction(interval_items(d.interval), d.x), d.x, a) is False
        ):
            continue
        defined = _value(d.body, d.x, a) is not None
        if defined != claimed:
            return Verification(
                VStatus.FAILED, f"at x = {a} the function is {'' if defined else 'not '}defined"
            )
        tested += 1
    return Verification(v.status, f"{v.method}; f is defined exactly there at {tested} test points")


# -- verifying a derivation ----------------------------------------------------------
def verify_analysis(
    derivation: Derivation,
    d: Definition,
    symbolic: SymbolicCheck | None = None,
    facts: Facts = NO_FACTS,
) -> Derivation:
    """Verify every step of an analysis derivation: facts by their
    certificates, claims by theirs, other steps after :func:`expand` (where
    the domain conditions and the steps' conditions hold). A step that
    carries a verification already keeps it."""
    own = function_domain(d.body, d.x) or ()
    where = (*derivation_conditions(derivation.steps), *own)

    def compare(a: Expr, b: Expr, at: tuple[Expr, ...]) -> Verification:
        return equivalent(a, b, symbolic, at)

    def check(step: Step) -> Step:
        if step.verification is not None:
            return step  # verified before (the steps of an equation)
        children = tuple(check(c) for c in step.children)
        v = _step_check(replace(step, children=children), d, compare, where, facts)
        if v.status is VStatus.UNKNOWN:
            v = _by_its_steps(step, children) or v
        return replace(step, children=children, verification=v)

    return replace(derivation, steps=tuple(check(s) for s in derivation.steps))


def _step_check(
    step: Step, d: Definition, compare: Compare, where: tuple[Expr, ...], facts: Facts
) -> Verification:
    fact = FACTS.get(step.rule_id)
    if fact is not None:
        return fact(step, d, compare, facts)
    if claims_of(step.after) is not None:
        return answer_check(step.after, d, compare, facts)
    before, after = expand(step.before, d), expand(step.after, d)
    at = (*where, *step.conditions_added)
    if is_statement(before) or is_statement(after):
        return statement_check(before, after, d.x, compare, tuple(c for c in at if c.free_of(d.x)))
    return compare(before, after, at)


def values_of(statement: Expr, x: Sym) -> tuple[Expr, ...] | None:
    """The values ``a`` of ``x = a or …`` (none for ``x \\in ∅``)."""
    return finite_values(statement, x)


__all__ = [
    "CLAIMS",
    "FACTS",
    "NO_FACTS",
    "Constraint",
    "Definition",
    "Fact",
    "Facts",
    "answer_check",
    "chain_check",
    "claim_check",
    "claims_of",
    "conjunction",
    "domain_check",
    "domain_statement",
    "expand",
    "function_domain",
    "in_domain",
    "interval_items",
    "parity_witness",
    "part_conditions",
    "statement_check",
    "values_of",
    "verify_analysis",
]
