"""Routing of function analysis, optimization, applications and identity
proofs (ADR-0018 §1–2).

* The function: ``f(x)=E`` (any letter applied to letters), ``y=E`` or
  ``E``; called by its given name, else ``f`` (``g`` when ``f`` is a letter
  of ``E``).
* After commas: an interval of the variable (``-2 \\le x \\le 3``,
  ``x \\ge 0``) for one variable, equality constraints (``x+y=10``) for
  ``maximize`` and ``minimize`` in several.
* Regions (``area``, ``volume``): curves ``y=f(x)`` with lines ``x=a``,
  ``x=b`` or ``a \\le x \\le b``, or curves ``x=g(y)`` with ``y`` bounds;
  ``\\text{about } y=c`` (or ``x=c``) is the axis of a volume.
* Identities: ``L = R`` with ``prove``, or ``L \\equiv R``.
"""

from __future__ import annotations

from dataclasses import replace
from typing import Final

from incal.ir.nodes import (
    And,
    Apply,
    At,
    Claim,
    Derivative,
    Eq,
    Expr,
    Ge,
    Gt,
    Int,
    Integral,
    Le,
    Limit,
    Lt,
    Ne,
    Pow,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.router.problem import Function, Problem, Region, RouteError, is_inequality

ANALYSIS_TASKS: Final = (
    "domain",
    "range",
    "intercepts",
    "parity",
    "period",
    "asymptotes",
    "critical_points",
    "monotonicity",
    "extrema",
    "concavity",
    "inflection_points",
)
"""Function analysis: one task per property (ADR-0018 §1)."""

OPTIMIZATION_TASKS: Final = ("maximize", "minimize")
APPLICATION_TASKS: Final = ("area", "volume", "arc_length")
IDENTITY_TASKS: Final = ("prove",)

TASKS: Final = (*ANALYSIS_TASKS, *OPTIMIZATION_TASKS, *APPLICATION_TASKS, *IDENTITY_TASKS)
"""Every task of ADR-0018."""

SEVERAL_VARIABLES: Final = ("critical_points", "extrema", "maximize", "minimize")
"""The tasks that take a function of several variables."""

WHOLE_FUNCTION: Final = ("parity", "period")
"""Properties of the whole function: they take no interval."""

VARIABLE_ORDER: Final = ("x", "y", "z", "w")
"""The variables of a function of several variables, in this order (then
the other letters in alphabetical order)."""

MAX_VARIABLES: Final = 4


X: Final = Sym("x")
Y: Final = Sym("y")


def analysis_problem(expr: Expr, task: str) -> Problem:
    """The problem for a task of ADR-0018."""
    if task in IDENTITY_TASKS:
        return identity_problem(expr, task)
    if task in APPLICATION_TASKS:
        return _application_problem(expr, task)
    return _function_problem(expr, task)


def has_claims(expr: Expr) -> bool:
    """A claim stands in the input (``\\text{about } …`` or ``\\equiv``)."""
    return any(isinstance(n, Claim) for _, n in expr.walk())


# -- the function ------------------------------------------------------------------
def _function_problem(expr: Expr, task: str) -> Problem:
    items = expr.items if isinstance(expr, Tuple) and "bare" in expr.hints() else (expr,)
    name, args, body = function_definition(items[0])
    interval, constraints = _restrictions(items[1:], task)
    variables = _variables(task, args, body, constraints)
    if interval is not None and (len(variables) != 1 or interval.free_symbols() != variables):
        raise RouteError(
            "route-analysis-interval-variable",
            f"the interval must be one of the variable {variables[0].name}",
        )
    fn = Function(name, variables, body, interval, constraints)
    kind = "optimization" if task in OPTIMIZATION_TASKS else "analysis"
    notes = ("assume-principal-power",) if _odd_root_power(body) else ()
    return Problem(
        task, Eq(fn.call, body), variables[0], kind=kind, shown=expr, function=fn, notes=notes
    )


def _odd_root_power(body: Expr) -> bool:
    """A power ``u^{p/q}`` with ``q`` odd and ``u`` not a number: the
    principal power (real for ``u \\ge 0``) and the real root
    (``\\sqrt[q]{u}^p``, real for every ``u``) differ, so the solution says
    which one it reads (ADR-0018 §2)."""
    for _, n in body.walk():
        if isinstance(n, Pow) and n.base.free_symbols():
            q = rational_value(n.exp)
            if q is not None and q.denominator > 1 and q.denominator % 2 == 1:
                return True
    return False


def function_definition(item: Expr) -> tuple[str, tuple[Sym, ...] | None, Expr]:
    """``(name, arguments, body)`` of ``f(x)=E``, ``y=E`` or ``E``
    (arguments ``None`` when the input does not name them)."""
    if isinstance(item, Eq) and isinstance(item.lhs, Apply) and not item.lhs.is_known:
        args = item.lhs.args
        if not all(isinstance(a, Sym) for a in args) or len(set(args)) != len(args):
            raise RouteError(
                "route-function-form",
                "write the function as f(x) = …, with letters as its arguments",
            )
        body, name = item.rhs, item.lhs.fn
        _check_body(body)
        return name, tuple(a for a in args if isinstance(a, Sym)), body
    if isinstance(item, Eq) and isinstance(item.lhs, Sym) and item.rhs.free_of(item.lhs):
        body = item.rhs
    elif isinstance(item, (Eq, Ne, Lt, Le, Gt, Ge, And, Claim)) or is_inequality(item):
        raise RouteError(
            "route-function-form", "write the function as f(x) = …, y = … or an expression"
        )
    else:
        body = item
    _check_body(body)
    letters = {s.name for s in body.free_symbols()}
    return ("g" if "f" in letters else "f"), None, body


def _check_body(body: Expr) -> None:
    if any(isinstance(n, (Derivative, At, Integral, Limit)) for _, n in body.walk()):
        raise RouteError(
            "route-function-calculus",
            "the function must be an expression without derivatives, integrals or limits",
        )
    if any(isinstance(n, Apply) and not n.is_known for _, n in body.walk()):
        raise RouteError(
            "route-function-unknown",
            "the function uses another function that is not defined",
        )


def _restrictions(items: tuple[Expr, ...], task: str) -> tuple[Expr | None, tuple[Eq, ...]]:
    """The interval (at most one) and the equality constraints after the
    function."""
    interval: Expr | None = None
    constraints: list[Eq] = []
    for item in items:
        if isinstance(item, Eq) and task in OPTIMIZATION_TASKS:
            constraints.append(item)
        elif _is_interval(item) and interval is None:
            interval = item
        else:
            raise RouteError(
                "route-analysis-extra",
                "after the function write an interval such as -2 \\le x \\le 3"
                + (" or constraints such as x + y = 10" if task in OPTIMIZATION_TASKS else ""),
            )
    if interval is not None and task in WHOLE_FUNCTION:
        raise RouteError(
            "route-analysis-whole",
            f"{task} is a property of the whole function: leave out the interval",
        )
    if interval is not None and constraints:
        raise RouteError(
            "route-analysis-extra", "write either an interval or constraints, not both"
        )
    return interval, tuple(constraints)


def _is_interval(e: Expr) -> bool:
    """``a \\le x \\le b`` or ``x \\ge a``: inequalities between the variable
    and numbers (constants such as ``\\pi`` included)."""
    parts = e.items if isinstance(e, And) and is_inequality(e) else (e,)
    if not all(isinstance(p, (Lt, Le, Gt, Ge)) for p in parts):
        return False
    for p in parts:
        assert isinstance(p, (Lt, Le, Gt, Ge))
        sides = (p.lhs, p.rhs)
        if not any(isinstance(s, Sym) for s in sides):
            return False
        if not any(not s.free_symbols() for s in sides):
            return False
    return True


def _variables(
    task: str, args: tuple[Sym, ...] | None, body: Expr, constraints: tuple[Eq, ...]
) -> tuple[Sym, ...]:
    """The variables: the arguments of ``f(x, y) = …``, else the letters of
    the function (and its constraints) in :data:`VARIABLE_ORDER`; one, unless
    the task takes several (:data:`SEVERAL_VARIABLES`)."""
    letters = list(body.free_symbols())
    for c in constraints:
        letters += [s for s in c.free_symbols() if s not in letters]
    if args is not None:
        extra = [s.name for s in letters if s not in args]
        if extra:
            raise RouteError(
                "route-analysis-parameters",
                f"the function has letters that are not its variables ({', '.join(extra)}); "
                "parameters are not supported yet",
            )
        variables = args
    else:
        ordered = sorted(letters, key=_variable_rank)
        variables = tuple(ordered) or (Sym("x"),)
    if not variables:
        raise RouteError("route-function-form", "a function has at least one variable")
    if len(variables) > 1 and task not in SEVERAL_VARIABLES:
        if args is None:
            names = ", ".join(s.name for s in variables)
            raise RouteError(
                "route-analysis-parameters",
                f"the function has the letters {names}: {task} takes a function of one "
                "variable, and parameters are not supported yet",
            )
        raise RouteError("route-analysis-variables", f"{task} takes a function of one variable")
    if len(variables) > MAX_VARIABLES:
        raise RouteError(
            "route-analysis-variables", f"at most {MAX_VARIABLES} variables are supported"
        )
    return variables


def _variable_rank(s: Sym) -> tuple[int, str]:
    if s.name in VARIABLE_ORDER:
        return (VARIABLE_ORDER.index(s.name), s.name)
    return (len(VARIABLE_ORDER), s.name)


# -- regions ----------------------------------------------------------------------
def _application_problem(expr: Expr, task: str) -> Problem:
    items = expr.items if isinstance(expr, Tuple) and "bare" in expr.hints() else (expr,)
    axis: Eq | None = None
    rest: list[Expr] = []
    for item in items:
        if isinstance(item, Claim) and item.kind == "about":
            if task != "volume" or axis is not None:
                raise RouteError(
                    "route-axis-task", "an axis (\\text{about } …) belongs to one volume"
                )
            axis = _axis(item.items[0])
        else:
            rest.append(item)
    region = _region(tuple(rest), task)
    notes: tuple[str, ...] = ()
    if len(region.curves) == 1 and task != "arc_length":
        notes += ("assume-region-axis",)
    if task == "volume" and axis is None:
        axis, notes = Eq(Y, Int(0)), (*notes, "assume-axis-x")
    region = replace(region, axis=axis)
    return Problem(task, expr, region.variable, kind="application", notes=notes, region=region)


def _axis(line: Expr) -> Eq:
    if isinstance(line, Eq) and line.lhs in (X, Y) and not line.rhs.free_symbols():
        return line
    raise RouteError(
        "route-axis-form", "write the axis as \\text{about } y = c or \\text{about } x = c"
    )


def _region(items: tuple[Expr, ...], task: str) -> Region:
    """The curves and bounds of a region: all ``y = f(x)`` with lines
    ``x = c`` (or the other way round)."""
    if any(not {s.name for s in i.free_symbols()} <= {"x", "y"} for i in items):
        raise RouteError("route-region-letters", "write the curves with the letters x and y")
    of_x: list[Expr] = []  # y = f(x)
    of_y: list[Expr] = []  # x = g(y)
    chains: list[Expr] = []
    for item in items:
        if isinstance(item, Eq) and item.lhs == Y and item.rhs.free_of(Y):
            of_x.append(item.rhs)
        elif isinstance(item, Eq) and item.lhs == X and item.rhs.free_of(X):
            of_y.append(item.rhs)
        elif _is_interval(item):
            chains.append(item)
        elif not isinstance(item, (Eq, Ne, Lt, Le, Gt, Ge, And, Claim, Tuple)) and item.free_of(Y):
            of_x.append(item)
        else:
            raise RouteError(
                "route-region-form",
                "write the region with curves such as y = x^2 and bounds such as x = 1 "
                "or 0 \\le x \\le 1",
            )
    if any(c.free_symbols() for c in of_x):
        variable, curves, lines = X, of_x, of_y
    elif any(c.free_symbols() for c in of_y):
        variable, curves, lines = Y, of_y, of_x
    else:
        variable, curves, lines = X, of_x, of_y
    if any(line.free_symbols() for line in lines):
        raise RouteError(
            "route-region-mixed", "write all the curves as y = f(x), or all as x = g(y)"
        )
    bounds, line = _bounds(variable, lines, chains)
    if not curves or len(curves) > 2 or (task == "arc_length" and len(curves) != 1):
        raise RouteError(
            "route-region-curves",
            "an arc length takes one curve"
            if task == "arc_length"
            else "a region takes one or two curves (three or more are not supported yet)",
        )
    if bounds is None and (task == "arc_length" or (len(curves) == 1 and line is None)):
        raise RouteError(
            "route-region-bounds",
            f"give the bounds, such as 0 \\le {variable.name} \\le 1",
        )
    return Region(variable, tuple(curves), bounds, line=line)


def _bounds(
    variable: Sym, lines: list[Expr], chains: list[Expr]
) -> tuple[tuple[Expr, Expr] | None, Expr | None]:
    """The two bounds, or one line ``x = c`` (the other end is where the
    curves meet), or neither."""
    if (lines and chains) or len(chains) > 1 or len(lines) > 2:
        raise RouteError(
            "route-region-bounds",
            f"give two bounds, as {variable.name} = a and {variable.name} = b "
            f"or a \\le {variable.name} \\le b",
        )
    if len(lines) == 2:
        return (lines[0], lines[1]), None
    if lines:
        return None, lines[0]
    if not chains:
        return None, None
    chain = chains[0]
    if not (isinstance(chain, And) and chain.free_symbols() == (variable,)):
        raise RouteError(
            "route-region-bounds",
            f"give two bounds, as a \\le {variable.name} \\le b",
        )
    first, second = chain.items
    assert isinstance(first, (Lt, Le, Gt, Ge)) and isinstance(second, (Lt, Le, Gt, Ge))
    if first.rhs != variable:
        raise RouteError(
            "route-region-bounds", f"give two bounds, as a \\le {variable.name} \\le b"
        )
    return (first.lhs, second.rhs), None


# -- identities -------------------------------------------------------------------
def identity_problem(expr: Expr, task: str) -> Problem:
    """``L = R`` (``prove``) or ``L \\equiv R``: an identity in one variable."""
    if isinstance(expr, Claim) and expr.kind == "identity":
        lhs, rhs = expr.items
    elif isinstance(expr, Eq) and not has_claims(expr):
        lhs, rhs = expr.lhs, expr.rhs
    else:
        raise RouteError("route-prove-form", "write an identity such as \\sin^2 x + \\cos^2 x = 1")
    _check_body(lhs)
    _check_body(rhs)
    letters = list(lhs.free_symbols())
    letters += [s for s in rhs.free_symbols() if s not in letters]
    if len(letters) > 1:
        raise RouteError("route-prove-variables", "an identity to prove has one variable")
    variable = letters[0] if letters else X
    return Problem(task, Claim("identity", (lhs, rhs)), variable, kind="identity")
