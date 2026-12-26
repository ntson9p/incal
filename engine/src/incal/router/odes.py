r"""Routing of differential equations (ADR-0020 §2–3, P5.9).

``auto`` and ``solve``: one equation with derivatives of an unknown function,
or as many equations as functions, with values of the functions
(``y(0) = 1``, ``y'(0) = 2``) and conditions (``x > 0``, ``y > 0``, ``k > 0``) in
any order. A function named at the end (``y' = y,\ y``) is what is asked for.
"""

from __future__ import annotations

from typing import Final

from incal.ir.nodes import (
    And,
    Apply,
    At,
    BigOperator,
    Bounds,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Ge,
    Gt,
    Integral,
    Le,
    Limit,
    Lt,
    Meta,
    Mul,
    Ne,
    Sym,
    Tuple,
)
from incal.ir.subst import free_letters, substitute
from incal.router.conditions import for_each_letter
from incal.router.problem import Problem, RouteError
from incal.verify.odes import Given, Ode

MAX_ORDER: Final = 10
"""The highest order of a differential equation."""
MAX_FUNCTIONS: Final = 2
"""Systems with more functions come with matrices (Phase 6)."""

LETTER: Final = Sym("y")
"""The letter that is a function even when no derivative of its own is written."""

_CALCULUS: Final = (Bounds, Integral, Limit, BigOperator, Claim)
_OTHERWISE: Final = Claim("otherwise", ())
_RELATIONS: Final = (Lt, Le, Gt, Ge, Ne)


def is_ode(expr: Expr) -> bool:
    """An equation in the input has a derivative of an unknown function."""
    return any(isinstance(item, Eq) and _differentiated(item) for item in _read(expr)[0])


def ode_problem(expr: Expr, task: str) -> Problem:
    """The differential equations in ``expr`` with the values given for them."""
    if any(isinstance(n, _CALCULUS) and n != _OTHERWISE for _, n in expr.walk()):
        raise RouteError(
            "route-ode-calculus",
            "differential equations with integrals, limits or sums in them are not supported yet",
        )
    if any(isinstance(n, Const) and n.kind is ConstKind.I for _, n in expr.walk()):
        raise RouteError(
            "route-ode-real", "differential equations with complex numbers are not supported yet"
        )
    items, letter = _read(expr)
    equations, values, conditions = _sorted_items(for_each_letter(_with_definitions(items)))
    names = tuple(dict.fromkeys(f.fn for eq in equations for f, _, _ in _differentiated(eq)))
    x = _variable(equations)
    if x.name in names:
        raise _form()
    orders = tuple(
        max(k for eq in equations for f, k, _ in _differentiated(eq) if f.fn == name)
        for name in names
    )
    _check_functions(equations, names, x, inputs=task == "laplace")
    if len(equations) != len(names):
        raise RouteError(
            "route-ode-count", "one equation is needed for each unknown function, not more"
        )
    if len(names) > MAX_FUNCTIONS:
        raise RouteError(
            "route-ode-system", f"systems of more than {MAX_FUNCTIONS} equations come later"
        )
    if max(orders) > MAX_ORDER:
        raise RouteError("route-ode-order", f"orders above {MAX_ORDER} are not supported yet")
    given = tuple(_given(item, names, orders, x) for item in values)
    if len({(g.name, g.order, g.at) for g in given}) != len(given):
        raise RouteError("route-ode-twice", "a value is given twice")
    _check_conditions(conditions, names, x)
    ode = Ode(
        names,
        x,
        equations,
        orders,
        given,
        conditions,
        _notation(equations),
        not any("dependent" in f.hints() for eq in equations for f, _, _ in _differentiated(eq)),
    )
    shown = expr if expr != equations[0] else None
    notes = ("assume-ode-function",) if letter else ()
    return Problem(task, equations[0], x, kind="ode", shown=shown, notes=notes, ode=ode)


def _is_step(item: Expr) -> bool:
    """``h = 0.1`` or ``n = 5``, the step size and the number of steps of a numerical method"""
    return (
        isinstance(item, Eq)
        and isinstance(item.lhs, Sym)
        and item.lhs.name in ("h", "n")
        and not item.rhs.free_symbols()
    )


def _form() -> RouteError:
    return RouteError(
        "route-ode-form",
        "write a differential equation and the values given for it, for example y'=2xy, y(0)=1",
    )


def _read(expr: Expr) -> tuple[tuple[Expr, ...], bool]:
    """The items of the input, and whether the letter ``y`` was made a function:
    in ``\\frac{d}{dx}(xy) = x`` no derivative of ``y`` itself is written, so the
    parser leaves ``y`` a letter (and ``y(0)`` a product)."""
    items = _items(expr)
    if any(isinstance(n, Apply) and _is_unknown(n) for _, n in expr.walk()):
        return items, False
    found = [
        d.var
        for item in items
        if isinstance(item, Eq)
        for _, d in item.walk()
        if isinstance(d, Derivative) and "partial" not in d.hints() and not d.expr.free_of(LETTER)
    ]
    variables = {n.var for _, n in expr.walk() if isinstance(n, (Derivative, At))}
    if not found or variables != {found[0]} or found[0] == LETTER:
        return items, False
    y = Apply(LETTER.name, (found[0],), Meta(hints=("dependent",)))
    return tuple(_value(item) or substitute(item, {LETTER: y}) for item in items), True


def _value(item: Expr) -> Eq | None:
    """``y(0) = 1``, read by the parser as the product ``y \\cdot 0 = 1``."""
    if not isinstance(item, Eq) or not isinstance(item.lhs, Mul) or len(item.lhs.factors) != 2:
        return None
    y, at = item.lhs.factors
    if y != LETTER or not at.free_of(LETTER) or not item.rhs.free_of(LETTER):
        return None
    return Eq(Apply(LETTER.name, (at,)), item.rhs)


def _items(expr: Expr) -> tuple[Expr, ...]:
    listed = isinstance(expr, Tuple) and "bare" in expr.hints()
    if listed or (isinstance(expr, And) and "system" in expr.hints()):
        return expr.children()
    return (expr,)


def _differentiated(e: Expr) -> tuple[tuple[Apply, int, Sym], ...]:
    """Each unknown function of one variable or more that is differentiated in
    ``e``, with the order (of nested derivatives together) and the variable; its
    value at a point does not count."""
    out: list[tuple[Apply, int, Sym]] = []

    def walk(node: Expr, order: int, var: Sym | None) -> None:
        if isinstance(node, At):
            return
        if isinstance(node, Derivative):
            walk(node.expr, order + node.order, node.var)
            return
        if _is_unknown(node) and order and var is not None:
            assert isinstance(node, Apply)
            out.append((node, order, var))
            return
        for child in node.children():
            walk(child, order, var)

    walk(e, 0, None)
    return tuple(out)


def _is_unknown(e: Expr) -> bool:
    return isinstance(e, Apply) and not e.is_known


def _sorted_items(
    items: tuple[Expr, ...],
) -> tuple[tuple[Eq, ...], tuple[Eq, ...], tuple[Expr, ...]]:
    """The differential equations, the values and the conditions."""
    equations: list[Eq] = []
    values: list[Eq] = []
    conditions: list[Expr] = []
    for i, item in enumerate(items):
        if isinstance(item, Eq) and _differentiated(item):
            equations.append(item)
        elif isinstance(item, Eq) and any(_is_unknown(n) for _, n in item.walk()):
            values.append(item)
        elif isinstance(item, _RELATIONS) or (
            isinstance(item, And) and all(isinstance(c, _RELATIONS) for c in item.items)
        ):
            conditions.append(item)
        elif not (i == len(items) - 1 and i and _is_unknown(item)):  # "…, y": what is asked for
            if any(map(_is_step, items)):
                raise RouteError(
                    "route-ode-table-task",
                    "a step size h or a number of steps n belongs to a numerical method: choose "
                    "the task euler, improved_euler or runge_kutta",
                )
            raise _form()
    return tuple(equations), tuple(values), tuple(conditions)


def _variable(equations: tuple[Eq, ...]) -> Sym:
    """The one variable of all functions."""
    found = [(f, v) for eq in equations for f, _, v in _differentiated(eq)]
    derivatives = [n for eq in equations for _, n in eq.walk() if isinstance(n, Derivative)]
    partial = any("partial" in d.hints() for d in derivatives)
    if partial or any(len(f.args) != 1 for f, _ in found):
        raise RouteError(
            "route-ode-partial", "equations with partial derivatives are not supported yet"
        )
    variables = {v for _, v in found} | {f.args[0] for f, _ in found}
    if len(variables) != 1:
        raise RouteError(
            "route-ode-variable", "all functions of a differential equation have the same variable"
        )
    return found[0][1]


def _with_definitions(items: tuple[Expr, ...]) -> tuple[Expr, ...]:
    """``y' + y = f(t)`` with ``f(t) = \\sin t`` after it becomes ``y' + y = \\sin t``."""
    asked = {f.fn for item in items if isinstance(item, Eq) for f, _, _ in _differentiated(item)}
    known: dict[str, tuple[Sym, Expr]] = {}
    rest: list[Expr] = []
    for i, item in enumerate(items):
        if isinstance(item, Eq) and isinstance(item.lhs, Apply) and _is_unknown(item.lhs):
            f, body = item.lhs, item.rhs
            used = any(
                isinstance(n, Apply) and n.fn == f.fn
                for j, other in enumerate(items)
                if j != i
                for _, n in other.walk()
            )
            inner = {n.fn for _, n in body.walk() if isinstance(n, Apply) and _is_unknown(n)}
            is_var = len(f.args) == 1 and isinstance(f.args[0], Sym)
            if f.fn not in asked and f.fn not in known and used and is_var and not inner:
                var = f.args[0]
                assert isinstance(var, Sym)
                known[f.fn] = (var, body)
                continue
        rest.append(item)
    if not known:
        return items

    def replaced(e: Expr) -> Expr:
        if isinstance(e, Apply) and e.fn in known and len(e.args) == 1:
            var, body = known[e.fn]
            return substitute(body, {var: replaced(e.args[0])})
        children = e.children()
        return e.rebuild(tuple(replaced(c) for c in children)) if children else e

    return tuple(replaced(item) for item in rest)


def _check_functions(
    equations: tuple[Eq, ...], names: tuple[str, ...], x: Sym, *, inputs: bool = False
) -> None:
    """Every function in the equations is one of ``names``, taken at ``x``; with ``inputs``
    there may be other functions without a formula, ``y'' + y = g(t)``."""
    for eq in equations:
        for _, n in eq.walk():
            if isinstance(n, At):
                raise RouteError(
                    "route-ode-delay", "the value of a function at another point is not supported"
                )
            if not isinstance(n, Apply) or not _is_unknown(n):
                continue
            if n.fn not in names and inputs and n.args == (x,):
                continue
            if n.fn not in names:
                raise RouteError(
                    "route-ode-unknown",
                    f"{n.fn}({x.name}) is not known: write the function itself",
                )
            if n.args != (x,):
                raise RouteError(
                    "route-ode-delay", "the value of a function at another point is not supported"
                )
    if any(s.name in names for eq in equations for s in eq.free_symbols()):
        raise RouteError(
            "route-ode-letter", "the function and a number are written with the same letter"
        )


def _given(item: Eq, names: tuple[str, ...], orders: tuple[int, ...], x: Sym) -> Given:
    """``y'(0) = 1`` or ``1 = y'(0)``, also ``\\left. y \\right|_{x=0} = 1``."""
    for side, value in ((item.lhs, item.rhs), (item.rhs, item.lhs)):
        found = _place(side, x)
        if found is None:
            continue
        name, order, at = found
        if name not in names:
            raise _form()
        letters = free_letters(at) | free_letters(value)
        if x in letters or any(s.name in names for s in letters):
            raise _form()
        if any(_is_unknown(n) for e in (at, value) for _, n in e.walk()):
            raise _form()
        if any(isinstance(n, Const) and _is_infinite(n) for e in (at, value) for _, n in e.walk()):
            raise RouteError(
                "route-ode-place", "the values of a differential equation are given at numbers"
            )
        if order > orders[names.index(name)]:
            raise RouteError(
                "route-ode-value-order",
                "a derivative of a higher order than the equation has a value",
            )
        return Given(name, order, at, value)
    raise _form()


def _is_infinite(c: Const) -> bool:
    return c.kind in (ConstKind.INF, ConstKind.NEG_INF)


def _place(e: Expr, x: Sym) -> tuple[str, int, Expr] | None:
    """The function, the order and the point of ``y'(0)``."""
    if isinstance(e, Apply) and _is_unknown(e) and len(e.args) == 1:
        return e.fn, 0, e.args[0]
    if not isinstance(e, At) or e.var != x:
        return None
    inner, order = e.expr, 0
    while isinstance(inner, Derivative) and inner.var == x:
        order += inner.order
        inner = inner.expr
    if isinstance(inner, Apply) and _is_unknown(inner) and inner.args == (x,):
        return inner.fn, order, e.point
    return None


def _check_conditions(conditions: tuple[Expr, ...], names: tuple[str, ...], x: Sym) -> None:
    """Conditions speak about ``x``, the functions at ``x`` and other letters."""
    for c in conditions:
        for _, n in c.walk():
            if isinstance(n, (Derivative, At)) or (
                isinstance(n, Apply) and _is_unknown(n) and (n.fn not in names or n.args != (x,))
            ):
                raise _form()


def _notation(equations: tuple[Eq, ...]) -> tuple[str, ...]:
    """How the first derivative in the input is written."""
    first = next(n for eq in equations for _, n in eq.walk() if isinstance(n, Derivative))
    return tuple(h for h in first.hints() if h in ("prime", "dot"))


__all__ = ["MAX_FUNCTIONS", "MAX_ORDER", "is_ode", "ode_problem"]
