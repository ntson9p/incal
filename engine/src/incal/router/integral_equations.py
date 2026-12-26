r"""Reading equations with an unknown function under an integral (ADR-0021 §7).

``y(t) = t + \int_0^t y(\tau)\sin(t - \tau)\,d\tau`` and ``y' + 9\int_0^t y(\tau)\,d\tau = 1``:
the integral begins at 0 and ends at the variable, and the function inside is ``y(\tau)`` or
``y(t - \tau)``. ``F(x) = \int_0^x f(t)\,dt`` is no equation for ``f``: it has two unknown
functions."""

from __future__ import annotations

from incal.ir.nodes import Add, Apply, Eq, Expr, Int, Integral, Neg, Sym
from incal.router.problem import RouteError


def is_unknown(e: Expr) -> bool:
    """A function without a formula, ``y(t)``."""
    return isinstance(e, Apply) and not e.is_known


def areas(e: Expr) -> tuple[Integral, ...]:
    """The integrals of ``e`` with an unknown function inside."""
    return tuple(
        n
        for _, n in e.walk()
        if isinstance(n, Integral) and any(is_unknown(x) for _, x in n.expr.walk())
    )


def functions_inside(e: Expr) -> tuple[tuple[Apply, Sym], ...]:
    """Each unknown function under an integral, with the variable of the equation."""
    out: list[tuple[Apply, Sym]] = []
    for area in areas(e):
        if isinstance(area.upper, Sym):
            out += [
                (n, area.upper)
                for _, n in area.expr.walk()
                if isinstance(n, Apply) and is_unknown(n)
            ]
    return tuple(out)


def is_integral_equation(items: tuple[Expr, ...], task: str) -> bool:
    """One of the items is an equation for the function under its integral."""
    equations = [x for x in items if isinstance(x, Eq) and functions_inside(x)]
    if not equations:
        return False
    names = {f.fn for eq in equations for f, _ in functions_inside(eq)}
    others = {
        n.fn
        for eq in equations
        for _, n in eq.walk()
        if isinstance(n, Apply) and is_unknown(n) and n.fn not in names
    }
    known = {  # defined after the equation, "g(t) = \\sin t"
        x.lhs.fn
        for x in items
        if isinstance(x, Eq) and isinstance(x.lhs, Apply) and x not in equations
    }
    if others <= known:
        return True
    named = any(isinstance(eq.lhs, Apply) and eq.lhs.fn in others for eq in equations)
    return task == "laplace" and not named


def check_areas(e: Expr, x: Sym) -> None:
    """Every such integral goes from 0 to ``x``."""
    for area in areas(e):
        if area.lower != Int(0) or area.upper != x:
            raise RouteError(
                "route-ode-integral",
                "the integral of an unknown function must go from 0 to the variable, for example "
                "\\int_0^t y(\\tau) d\\tau",
            )
        for _, n in area.expr.walk():
            if isinstance(n, Apply) and is_unknown(n) and not _is_inside(n.args, area.var, x):
                raise RouteError(
                    "route-ode-delay", "the value of a function at another point is not supported"
                )


def _is_inside(args: tuple[Expr, ...], v: Sym, x: Sym) -> bool:
    """``y(v)`` or ``y(x - v)``"""
    if len(args) != 1:
        return False
    (at,) = args
    return at == v or (isinstance(at, Add) and set(at.terms) == {x, Neg(v)})


__all__ = ["areas", "check_areas", "functions_inside", "is_integral_equation", "is_unknown"]
