"""Decide what the problem is (docs/02 §3, docs/04 §4–4.1).

The tasks of Phase 1 and the inputs each accepts:

* ``auto``: a ``Derivative`` (``\\frac{d}{dx}…``), a derivative at a point
  (``\\left.\\frac{d}{dx}…\\right|_{x=a}``), or ``y = f(x)`` (read as "find
  ``\\frac{dy}{dx}``", stated as an assumption);
* ``differentiate``: the same, plus a plain expression (differentiated by its
  variable), ``f,\\ x=a`` (the derivative at ``a``) and an equation with
  ``y`` on both sides (implicit differentiation);
* ``tangent_line`` / ``normal_line``: ``f,\\ x=a``, ``y=f,\\ x=a`` or
  ``f,\\ (a, b)``;
* ``implicit_differentiate``: an equation in ``x`` and ``y``, optionally
  after ``\\frac{dy}{dx},\\ ``.

Phase 2 adds integrals (docs/04 §4.2):

* ``auto``: an indefinite integral (or an expression made of them, such as
  ``2\\int x\\,dx``), or a definite integral;
* ``integrate``: the same, plus a plain expression (integrated with respect
  to its variable).

Phase 3 adds limits (docs/04 §4.3):

* ``auto`` and ``limit``: ``\\lim_{x\\to a} f``, one-sided
  (``a^{+}``, ``a^{-}``) or at ``\\pm\\infty``.

Integrals, limits and derivatives take conditions on their letters after a comma,
``\\int \\frac{dx}{x^2+a^2},\\ a > 0`` (:mod:`incal.router.conditions`), and an integral or a
limit can have a name, ``I = \\int x\\,dx``.

Phase 4 adds equations (ADR-0017):

* ``auto`` and ``solve``: an equation in one unknown, solved for it over
  the real numbers. ``auto`` keeps reading ``y = f(x)`` as "find
  ``\\frac{dy}{dx}``" (v1). ``solve`` takes the unknown named after a
  comma (``A = \\pi r^2,\\ r``), else ``x``, ``y``, ``z``, ``w`` or ``t``;
  the other letters are parameters (ADR-0017 §8). ``auto`` solves an
  equation with several letters when the unknown is named, or when
  exactly one of its letters is one of those (``ax + b = 0``);
* ``auto`` and ``solve``: an inequality in one unknown, or a chain of two;
* ``auto`` and ``solve``: a system of equations (``\\begin{cases}``, or
  equations separated by commas), solved for all its letters over the
  real numbers (ADR-0017 §6).

Phase 5 adds sums and series (ADR-0019, :mod:`incal.router.series`):

* ``auto``: a sum or product, finite or infinite; ``convergence``: an
  infinite sum; ``taylor`` and ``series``: a function with a centre and a
  degree. A letter that stands for whole numbers (``n`` in ``n!``) is
  refused in the tasks for real variables, except in a limit.
* ``auto`` and ``solve``: recurrences such as ``a_{n+1} = 2a_n + 1``, and
  ``generating_function`` (:mod:`incal.router.recurrences`).
* ``auto`` and ``solve``: differential equations such as ``y' = 2xy,\\ y(0) = 1``
  (ADR-0020, :mod:`incal.router.odes`).
* ``fourier_series``, ``fourier_sine_series``, ``fourier_cosine_series`` and
  ``complex_fourier_series``: a function with an interval (ADR-0022,
  :mod:`incal.router.fourier`). ``auto`` reads a function with its period as the first.
"""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
from typing import Final

from incal.core.steps import VStatus
from incal.ir.nodes import (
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
    Ge,
    Gt,
    In,
    Integral,
    Le,
    Limit,
    Lt,
    Meta,
    Ne,
    Or,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.router import (
    analysis,
    conditions,
    fourier,
    fourier_integrals,
    kernels,
    ode_tables,
    odes,
    recurrences,
    series,
    transforms,
)
from incal.router.problem import (
    Iteration,
    Problem,
    RouteError,
    is_inequality,
)
from incal.solvers.derivative.variants import Implicit, Line, dependent
from incal.verify import equivalent
from incal.verify.evaluate import KNOWN_FUNCTIONS

MAX_DERIVATIVE_ORDER = 10
"""The highest order of a derivative the solvers take on. Each order is a
level of steps, each checked numerically with a derivative of that order,
so the work grows quickly (order 10 of ``x^3 e^x`` takes about 2 s, order
20 over 20 s). Problems with a higher order are not supported yet."""

TASKS = (
    "auto",
    "differentiate",
    "integrate",
    "limit",
    "tangent_line",
    "normal_line",
    "implicit_differentiate",
    "solve",
    "newton",
    "bisection",
    "secant",
    "fixed_point",
    *analysis.TASKS,
    *series.TASKS,
    *recurrences.TASKS,
    *ode_tables.TASKS,
    *transforms.TASKS,
    *fourier.TASKS,
)
"""Task names the API accepts."""

METHODS: Final = ("newton", "bisection", "secant", "fixed_point")
"""Named numerical methods (ADR-0017 §9): each a task."""

_STATEMENTS: Final = (And, Claim, Eq, Ge, Gt, In, Le, Lt, Ne, Or)

MAX_ITERATIONS: Final = 60
"""The most iterations a method takes (``n = 4`` asks for 4)."""


def route(expr: Expr, task: str = "auto") -> Problem:
    """The problem to solve for ``expr`` and the requested ``task``."""
    if task not in TASKS:
        raise RouteError("route-unknown-task", f"unknown task {task!r}")
    if transforms.has_transforms(expr):
        return transforms.transform_problem(expr, task)
    if task in ("auto", *transforms.TASKS):
        whole = fourier_integrals.with_transform(expr)
        if whole is not None:
            return replace(transforms.transform_problem(whole, "auto"), task=task, shown=expr)
    if task in ("laplace", "mellin"):
        whole = kernels.with_kernel(expr, task)
        if whole is not None:
            return replace(transforms.transform_problem(whole, task), shown=expr)
    if task in ("auto", "solve", "laplace") and odes.is_ode(expr, task):
        return odes.ode_problem(expr, task)
    defined = task in recurrences.BY_TRANSFORM and recurrences.is_definition(expr)
    if (
        task in ("auto", "solve", *recurrences.BY_TRANSFORM)
        and recurrences.is_recurrence(expr)
        and not defined
    ):
        return recurrences.recurrence_problem(expr, task)
    if task in transforms.TASKS:
        return transforms.transform_problem(expr, task)
    if task in fourier.TASKS or (task == "auto" and fourier.is_periodic_function(expr)):
        return fourier.series_problem(expr, task)
    transforms.check_switches(expr)
    if task in ode_tables.TASKS:
        return ode_tables.ode_table_problem(expr, task)
    if recurrences.has_elements(expr) or task in recurrences.TASKS:
        return recurrences.recurrence_problem(expr, task)
    if task in series.TASKS:
        return series.series_problem(expr, task)
    if series.has_sums(expr):
        return series.sum_problem(expr, task)
    asked = conditions.asked(expr, task)
    if asked is not None:
        problem = route(asked.problem, task)
        return conditions.with_conditions(problem, asked.conditions, expr)
    if (
        isinstance(expr, Limit)
        and expr.var.domain is Domain.INTEGER
        and expr.point != Const(ConstKind.INF)
    ):
        raise RouteError(
            "route-sequence-limit",
            "a letter in a factorial or a binomial coefficient is a whole number: only its "
            "limit for n \\to \\infty makes sense",
        )
    factorials = series.factorial_problem(expr, task)
    if factorials is not None:
        return factorials
    if series.whole_letters(expr) and not isinstance(expr, Limit):
        raise RouteError(
            "route-whole-number",
            "a letter in a factorial or a binomial coefficient is a whole number, and this "
            "task needs a real variable",
        )
    if task in analysis.TASKS:
        return analysis.analysis_problem(expr, task)
    if task == "auto" and isinstance(expr, Claim) and expr.kind == "identity":
        return analysis.identity_problem(expr, "prove")
    if analysis.has_claims(expr):
        raise RouteError(
            "route-claim-input",
            "\\text{about} belongs to a volume and \\equiv to an identity to prove: "
            "choose the task volume or prove",
        )
    if any(isinstance(n, Derivative) and n.order > MAX_DERIVATIVE_ORDER for _, n in expr.walk()):
        raise RouteError(
            "route-order-too-high",
            f"derivatives of order above {MAX_DERIVATIVE_ORDER} are not supported yet",
        )
    if task in ("tangent_line", "normal_line"):
        return _line_problem(expr, task)
    if task == "implicit_differentiate":
        return _implicit_problem(expr, task)
    if task in METHODS:
        return _method_problem(expr, task)
    if task in ("auto", "solve") and _method_inputs(expr):
        raise RouteError(
            "route-method-task",
            "a starting value x_0 belongs to a numerical method: choose the task newton, "
            "secant or fixed_point",
        )
    if task in ("auto", "solve"):
        named = _named_unknowns(expr)
        if named is not None:
            relations, unknowns = named
            if len(relations) > 1:
                return _system_problem(Tuple(relations, Meta(hints=("bare",))), unknowns)
            if len(unknowns) > 1:
                raise RouteError(
                    "route-solve-unknown",
                    "one equation is solved for one unknown; write one letter after the comma",
                )
            return _equation_problem(relations[0], unknowns[0])
    if task in ("auto", "solve") and is_system(expr):
        return _system_problem(expr)
    if task == "solve":
        return _equation_problem(expr)
    if task == "auto" and is_inequality(expr):
        return _equation_problem(expr)
    said = _named_value(expr) if task in ("auto", "integrate", "limit") else None
    if said is not None:
        name, value = said
        return replace(route(value, task), answer_lhs=name, shown=expr)
    if isinstance(expr, Limit) and task in ("auto", "limit"):
        return Problem("limit", expr, expr.var, kind="limit")
    if task == "limit":
        raise RouteError("route-limit-form", "write a limit such as \\lim_{x\\to a} f(x)")
    integral = _integral_problem(expr, task)
    if integral is not None:
        return integral
    if task == "integrate":
        raise RouteError(
            "route-integrate-form", "write the integrand, or an integral such as \\int f(x)\\,dx"
        )
    if isinstance(expr, Derivative):
        notation = ("partial",) if "partial" in expr.hints() else ()
        return Problem("differentiate", expr, expr.var, notation)
    if isinstance(expr, At) and isinstance(expr.expr, Derivative) and expr.var == expr.expr.var:
        return Problem("differentiate", expr, expr.var, kind="point")
    if isinstance(expr, Eq):
        explicit = _explicit_function(expr)
        if explicit is not None:
            y, f = explicit
            var = choose_variable(f)
            notes = ("assume-explicit-function",) if task == "auto" else ()
            return Problem(
                "differentiate",
                Derivative(f, var),
                var,
                answer_lhs=Derivative(dependent(y.name, var), var),
                notes=notes,
            )
        if task == "differentiate":
            return _implicit_problem(expr, task)
        if task == "auto" and (_one_unknown(expr) or _one_usual_letter(expr)):
            return _equation_problem(expr)
    if task == "differentiate":
        if isinstance(expr, Tuple):
            f, x, a, _b = _function_at(expr)
            return Problem("differentiate", At(Derivative(f, x), x, a), x, kind="point", shown=expr)
        var = choose_variable(expr)
        return Problem("differentiate", Derivative(expr, var), var)
    raise RouteError(
        "route-unsupported",
        "this kind of problem is not supported yet; write a derivative such as "
        "d/dx(...) or choose a task",
    )


# -- integrals ---------------------------------------------------------------------
def _integral_problem(expr: Expr, task: str) -> Problem | None:
    """An integral problem, or ``None`` if ``expr`` is not one."""
    if task not in ("auto", "integrate"):
        return None
    if isinstance(expr, Integral) and expr.lower is not None:
        return Problem("integrate", expr, expr.var, kind="definite")
    first = next((n for _, n in expr.walk() if isinstance(n, Integral) and n.lower is None), None)
    if first is not None:
        if any(
            isinstance(n, (Derivative, At)) or (isinstance(n, Integral) and n.lower is not None)
            for _, n in expr.walk()
        ):
            return None
        if any(isinstance(n, Tuple) for _, n in expr.walk()):
            raise conditions.form()
        if any(isinstance(n, _STATEMENTS) for _, n in expr.walk()):
            raise RouteError(
                "route-solve-calculus", "equations with integrals in them are not supported yet"
            )
        return Problem("integrate", expr, first.var, kind="integral")
    if task != "integrate" or isinstance(expr, (Eq, Tuple)) or _has_calculus(expr):
        return None
    var = choose_variable(expr)
    return Problem("integrate", Integral(expr, var), var, kind="integral")


def _named_value(expr: Expr) -> tuple[Expr, Expr] | None:
    """``(I, \\int x\\,dx)`` for ``I = \\int x\\,dx``: a name for an integral or a limit."""
    if not isinstance(expr, Eq) or not any(
        isinstance(n, (Integral, Limit)) for _, n in expr.rhs.walk()
    ):
        return None
    name, value = expr.lhs, expr.rhs
    if isinstance(name, Sym):
        return (name, value) if value.free_of(name) else None
    if isinstance(name, Apply) and name.fn not in KNOWN_FUNCTIONS:
        return (name, value) if name.fn not in _names(value) else None
    return None


def _has_calculus(e: Expr) -> bool:
    return any(isinstance(n, (Derivative, At, Integral)) for _, n in e.walk())


# -- y = f(x) ----------------------------------------------------------------------
def _explicit_function(eq: Eq) -> tuple[Sym, Expr] | None:
    """``(y, f)`` for ``y = f(x)``: a lone symbol other than the variable on
    the left that does not occur on the right."""
    y, f = eq.lhs, eq.rhs
    if isinstance(y, Apply) and "dependent" in y.hints():
        y = Sym(y.fn)
    if not isinstance(y, Sym) or not f.free_of(y) or any(_names(f) & {y.name}):
        return None
    if not f.free_symbols() or y.name in ("x", "t"):
        return None
    return y, f


def _names(e: Expr) -> set[str]:
    return {s.name for s in e.free_symbols()} | {
        n.fn for _, n in e.walk() if isinstance(n, Apply) and "dependent" in n.hints()
    }


# -- f, x = a  /  f, (a, b) -------------------------------------------------------
def _function_at(expr: Tuple) -> tuple[Expr, Sym, Expr, Expr | None]:
    """``(f, x, a, b)`` from ``f,\\ x=a``, ``y=f,\\ x=a`` or ``f,\\ (a, b)``."""
    if len(expr.items) != 2:
        raise RouteError("route-point-form", "write the point as x=a or (a, b) after a comma")
    first, point = expr.items
    f = first.rhs if isinstance(first, Eq) and _explicit_function(first) is not None else first
    if isinstance(f, Eq):
        raise RouteError("route-point-form", "write the curve as y=f(x) or f(x)")
    x = choose_variable(f)
    if isinstance(point, Eq) and isinstance(point.lhs, Sym) and not point.rhs.free_symbols():
        if point.lhs != x and x.name in _names(f):
            raise RouteError("route-point-form", f"the point gives {point.lhs.name}, not {x.name}")
        return f, point.lhs, point.rhs, None
    if isinstance(point, Tuple) and len(point.items) == 2:
        a, b = point.items
        if not a.free_symbols() and not b.free_symbols():
            return f, x, a, b
    raise RouteError("route-point-form", "write the point as x=a or (a, b) after a comma")


def _line_problem(expr: Expr, task: str) -> Problem:
    if not isinstance(expr, Tuple):
        raise RouteError("route-line-needs-point", "give the point after a comma: f(x), x=a")
    f, x, a, b = _function_at(expr)
    first = expr.items[0]
    y = first.lhs if isinstance(first, Eq) and isinstance(first.lhs, Sym) else Sym("y")
    if b is not None and equivalent(At(f, x, a), b).status == VStatus.FAILED:
        raise RouteError("route-point-not-on-curve", "the point is not on the curve")
    line = Line(f, x, a, y, normal=task == "normal_line", b=b)
    return Problem(task, line.goal(), x, kind="line", shown=expr, line=line)


# -- implicit differentiation --------------------------------------------------------
def _implicit_problem(expr: Expr, task: str) -> Problem:
    eq = expr
    if isinstance(expr, Tuple) and len(expr.items) == 2 and isinstance(expr.items[1], Eq):
        eq = expr.items[1]  # \frac{dy}{dx},\ F = G
    if not isinstance(eq, Eq):
        raise RouteError("route-implicit-needs-equation", "write an equation in x and y")
    y_name, x = _implicit_variables(eq)
    y = dependent(y_name, x)
    eq_y = substitute(eq, {Sym(y_name): y})
    assert isinstance(eq_y, Eq)
    return Problem(
        task,
        eq_y,
        x,
        kind="implicit",
        implicit=Implicit(eq_y, x, y),
    )


def _implicit_variables(eq: Eq) -> tuple[str, Sym]:
    """The dependent variable (``y``) and the variable (``x``)."""
    deps = [n for _, n in eq.walk() if isinstance(n, Apply) and "dependent" in n.hints()]
    if deps and isinstance(deps[0].args[0], Sym):
        return deps[0].fn, deps[0].args[0]
    names = sorted(s.name for s in eq.free_symbols())
    if "y" in names and len(names) == 2:
        other = next(n for n in names if n != "y")
        return "y", Sym(other)
    raise RouteError(
        "route-implicit-variables",
        "implicit differentiation needs an equation in x and y",
    )


# -- equations -----------------------------------------------------------------------
def _one_unknown(eq: Eq) -> bool:
    """An equation in exactly one symbol, without calculus in it."""
    return len(eq.free_symbols()) == 1 and not _has_task_nodes(eq)


def _one_usual_letter(eq: Eq) -> bool:
    """An equation with parameters whose unknown is plain: exactly one of
    its letters is in :data:`UNKNOWN_ORDER` (``ax + b = 0``, not
    ``x^2 + y^2 = 25``), without calculus in it."""
    usual = [s for s in eq.free_symbols() if s.name in UNKNOWN_ORDER]
    return len(usual) == 1 and not _has_task_nodes(eq)


def _has_task_nodes(e: Expr) -> bool:
    return any(isinstance(n, (Derivative, At, Integral, Limit)) for _, n in e.walk()) or any(
        isinstance(n, Apply) and "dependent" in n.hints() for _, n in e.walk()
    )


UNKNOWN_ORDER: Final = ("x", "y", "z", "w", "t")
"""The letters taken as the unknown, in this order, when the problem does
not name it (ADR-0017 §8); every other letter is a parameter."""


def _named_unknowns(expr: Expr) -> tuple[tuple[Expr, ...], tuple[Sym, ...]] | None:
    """``A = \\pi r^2,\\ r`` or ``x+y=a,\\ x-y=b,\\ x,\\ y``: relations,
    then the letters to solve for; ``None`` for any other input."""
    if not (isinstance(expr, Tuple) and "bare" in expr.hints()):
        return None
    items = expr.items
    split = next((i for i, item in enumerate(items) if isinstance(item, Sym)), None)
    if split is None or split == 0:
        return None
    relations, letters = items[:split], items[split:]
    if not all(isinstance(r, (Eq, Ne, Lt, Le, Gt, Ge)) or is_inequality(r) for r in relations):
        return None
    if not all(isinstance(u, Sym) for u in letters):
        return None
    unknowns = tuple(u for u in letters if isinstance(u, Sym))
    used = {s for r in relations for s in r.free_symbols()}
    if len(set(unknowns)) != len(unknowns) or not set(unknowns) <= used:
        raise RouteError(
            "route-solve-unknown-absent",
            "each letter after the relations must be an unknown of them, written once",
        )
    return relations, unknowns


def _default_unknown(free: tuple[Sym, ...]) -> Sym | None:
    if len(free) == 1:
        return free[0]
    for name in UNKNOWN_ORDER:
        for s in free:
            if s.name == name:
                return s
    return None


def _equation_problem(expr: Expr, named: Sym | None = None) -> Problem:
    """Solve an equation or an inequality for its unknown (ADR-0017 §2):
    ``named``, else :data:`UNKNOWN_ORDER`, else its only letter. The other
    letters are parameters (§8)."""
    inequality = is_inequality(expr)
    if not (isinstance(expr, Eq) or inequality):
        raise RouteError(
            "route-solve-form", "write an equation or an inequality to solve, such as 2x+3=7"
        )
    noun = "inequality" if inequality else "equation"
    what = "inequalities" if inequality else "equations"
    if _has_task_nodes(expr):
        raise RouteError(
            "route-solve-calculus",
            f"{what} with derivatives, integrals or limits in them are not supported yet",
        )
    free = expr.free_symbols()
    if not free:
        raise RouteError("route-solve-no-unknown", f"the {noun} has no unknown to solve for")
    unknown = named if named is not None else _default_unknown(free)
    if unknown is None:
        names = ", ".join(s.name for s in free)
        raise RouteError(
            "route-solve-unknown",
            f"which letter is the unknown ({names})? write it after a comma, as A=\\pi r^2, r",
        )
    parameters = tuple(s for s in free if s != unknown)
    kind = "inequality" if inequality else "equation"
    return Problem("solve", expr, unknown, kind=kind, parameters=parameters)


# -- systems ------------------------------------------------------------------------
MAX_UNKNOWNS = 6
"""The most unknowns a system may have."""


def _method_problem(expr: Expr, task: str) -> Problem:
    """An equation in one unknown and the inputs of a numerical method
    (ADR-0017 §9): ``x^3-2x-5=0,\\ x_0=2``, ``x=\\cos x,\\ x_0=1``,
    ``x^3-2x-5=0,\\ x_0=2,\\ x_1=3``, ``x^3-2x-5=0,\\ 2 \\le x \\le 3``,
    with ``n=4`` for the number of iterations."""
    items = expr.items if isinstance(expr, Tuple) and "bare" in expr.hints() else (expr,)
    equations = [i for i in items if isinstance(i, Eq) and not _given(i)]
    if len(equations) != 1:
        raise RouteError(
            "route-method-form",
            "a numerical method takes one equation, then its starting values: x^3-2x-5=0, x_0=2",
        )
    (goal,) = equations
    assert isinstance(goal, Eq)
    letters = sorted(goal.free_symbols(), key=lambda v: v.name)
    if len(letters) != 1 or "_" in letters[0].name:
        raise RouteError(
            "route-method-unknown", "a numerical method solves an equation in one letter"
        )
    (x,) = letters
    if any(isinstance(n, (Derivative, Integral, Limit)) for _, n in goal.walk()):
        raise RouteError("route-solve-calculus", "the equation has a derivative or an integral")
    starts: dict[int, Fraction] = {}
    bracket: tuple[Fraction, Fraction] | None = None
    count: int | None = None
    for item in items:
        if item is goal:
            continue
        if isinstance(item, Eq) and isinstance(item.lhs, Sym) and item.lhs.name == "n":
            count = _iterations(item.rhs)
            continue
        if isinstance(item, Eq) and isinstance(item.lhs, Sym) and _is_start(item.lhs, x):
            starts[int(item.lhs.name.split("_")[1])] = _number(item.rhs)
            continue
        found = _bracket(item, x)
        if found is None or bracket is not None:
            raise RouteError(
                "route-method-form",
                f"{task}: write the starting value as x_0=2 (or a bracket 2 \\le x \\le 3)",
            )
        bracket = found
    if sorted(starts) not in ([], [0], [0, 1]):
        raise RouteError("route-method-start", "the starting values are x_0 (and x_1)")
    given = tuple(starts[k] for k in sorted(starts))
    _check_inputs(task, given, bracket, goal, x)
    iteration = Iteration(given, bracket, count)
    shown = expr if expr is not goal else None
    return Problem(task, goal, x, kind="iteration", shown=shown, iteration=iteration)


def _method_inputs(expr: Expr) -> bool:
    """One equation in one letter ``x`` and starting values ``x_0 = 2``
    (with ``n = 4``): the inputs of a numerical method."""
    if not (isinstance(expr, Tuple) and "bare" in expr.hints()):
        return False
    equations = [i for i in expr.items if isinstance(i, Eq) and not _given(i)]
    if len(equations) != 1:
        return False
    letters = equations[0].free_symbols()
    if len(letters) != 1:
        return False
    (x,) = letters
    starts = [i for i in expr.items if isinstance(i, Eq) and _given(i)]
    return len(starts) == len(expr.items) - 1 and any(
        isinstance(i.lhs, Sym) and _is_start(i.lhs, x) and rational_value(i.rhs) is not None
        for i in starts
    )


def _given(e: Eq) -> bool:
    """``x_0 = 2`` or ``n = 4``: an input of the method, not the equation."""
    return isinstance(e.lhs, Sym) and (e.lhs.name == "n" or "_" in e.lhs.name)


def _is_start(s: Sym, x: Sym) -> bool:
    letter, _, index = s.name.partition("_")
    return letter == x.name and index.isdigit()


def _number(e: Expr) -> Fraction:
    q = rational_value(e)
    if q is None:
        raise RouteError("route-method-start", "a starting value is a number such as 2 or 1.5")
    return q


def _iterations(e: Expr) -> int:
    q = rational_value(e)
    if q is None or q.denominator != 1 or not 1 <= q <= MAX_ITERATIONS:
        raise RouteError(
            "route-method-iterations",
            f"the number of iterations n is a whole number from 1 to {MAX_ITERATIONS}",
        )
    return int(q)


def _bracket(e: Expr, x: Sym) -> tuple[Fraction, Fraction] | None:
    """``a \\le x \\le b`` (or with ``<``) with numbers ``a < b``."""
    if not (isinstance(e, And) and len(e.items) == 2):
        return None
    low, high = e.items
    if not (isinstance(low, (Le, Lt)) and isinstance(high, (Le, Lt))):
        return None
    if low.rhs != x or high.lhs != x:
        return None
    a, b = rational_value(low.lhs), rational_value(high.rhs)
    if a is None or b is None or a >= b:
        return None
    return a, b


def _check_inputs(
    task: str,
    starts: tuple[Fraction, ...],
    bracket: tuple[Fraction, Fraction] | None,
    goal: Eq,
    x: Sym,
) -> None:
    if task == "bisection" and starts:
        raise RouteError("route-method-start", "bisection starts from a bracket: 2 \\le x \\le 3")
    if task != "bisection" and bracket is not None:
        raise RouteError("route-method-start", f"{task} starts from a value: x_0=2")
    if task == "secant" and len(starts) == 1:
        raise RouteError("route-method-start", "the secant method starts from x_0 and x_1")
    if task in ("newton", "fixed_point") and len(starts) > 1:
        raise RouteError("route-method-start", f"{task} starts from one value: x_0")
    if task == "fixed_point" and x not in (goal.lhs, goal.rhs):
        raise RouteError(
            "route-method-fixed-point", "a fixed-point iteration solves x = g(x): x=\\cos x"
        )


def is_system(e: Expr) -> bool:
    """A system: ``\\begin{cases} … \\end{cases}`` (an ``and`` with the hint
    ``system``) or a list of two or more relations, at least one of them an
    equation."""
    if (isinstance(e, And) and "system" in e.hints()) or (
        isinstance(e, Tuple) and "bare" in e.hints()
    ):
        items = e.items
    else:
        return False
    relations = (Eq, Ne, Lt, Le, Gt, Ge)
    return all(isinstance(i, relations) or is_inequality(i) for i in items) and any(
        isinstance(i, Eq) for i in items
    )


def _system_problem(expr: Expr, named: tuple[Sym, ...] = ()) -> Problem:
    """Solve a system of equations (ADR-0017 §6, §8) for the ``named``
    unknowns, else for all its letters when they are no more than its
    equations, else for its letters among :data:`UNKNOWN_ORDER` when they
    are at least as many as the equations, else for all its letters."""
    assert isinstance(expr, (And, Tuple))
    items = expr.items
    if not all(isinstance(i, Eq) for i in items):
        raise RouteError(
            "route-system-inequality",
            "systems with inequalities in them are not supported yet",
        )
    if any(_has_task_nodes(i) for i in items):
        raise RouteError(
            "route-solve-calculus",
            "equations with derivatives, integrals or limits in them are not supported yet",
        )
    letters = tuple(sorted({s for i in items for s in i.free_symbols()}, key=lambda s: s.name))
    if not letters:
        raise RouteError("route-solve-no-unknown", "the system has no unknown to solve for")
    usual = tuple(s for s in letters if s.name in UNKNOWN_ORDER)
    if named:
        unknowns = named
    elif len(letters) > len(items) and len(usual) >= len(items):
        unknowns = usual
    else:
        unknowns = letters
    parameters = tuple(s for s in letters if s not in unknowns)
    if len(unknowns) > MAX_UNKNOWNS:
        raise RouteError(
            "route-system-size",
            f"systems with more than {MAX_UNKNOWNS} unknowns are not supported yet",
        )
    goal = And(items, Meta(hints=("system",)))
    return Problem("solve", goal, None, kind="system", unknowns=unknowns, parameters=parameters)


def choose_variable(expr: Expr) -> Sym:
    """The variable to differentiate by: ``x`` if present, else ``t``, else
    the only free symbol; a constant is differentiated by ``x``."""
    free = expr.free_symbols()
    for name in ("x", "t"):
        for s in free:
            if s.name == name:
                return s
    if len(free) == 1:
        return free[0]
    if not free:
        return Sym("x")
    names = ", ".join(s.name for s in free)
    raise RouteError("route-ambiguous-variable", f"which variable? the expression has {names}")
