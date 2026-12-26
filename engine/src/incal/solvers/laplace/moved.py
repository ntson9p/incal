r"""Starting values at another place than 0 (P5.15g).

``y(2) = 3`` and ``y'(2) = 0``: with ``\tau = t - 2`` and ``v(\tau) = y(\tau + 2)`` the values
are at ``\tau = 0``, and the method works for ``v``."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace

from incal.algebra.simplify import tidy
from incal.core.steps import Step
from incal.ir.nodes import Apply, Derivative, Eq, Expr, Meta, Sym, Tuple
from incal.ir.subst import substitute
from incal.solvers.laplace.answers import in_short
from incal.solvers.laplace.common import ZERO, LaplaceError, Work, less, step, terms_of, total
from incal.verify.odes import Given, Ode


@dataclass(frozen=True)
class Moved:
    """The equation with the place of the values at 0."""

    ode: Ode
    place: Expr
    names: Mapping[str, str]
    """``y``: ``v``"""


def common_place(ode: Ode) -> Expr | None:
    """The place, other than 0, at which all values are given."""
    places = {g.at for g in ode.given}
    if len(places) != 1 or len(ode.given) != sum(ode.orders):
        return None
    (place,) = places
    return None if place == ZERO else place


def moved(ode: Ode, place: Expr, used: set[str]) -> Moved:
    """The equation for ``v(\\tau) = y(\\tau + a)``."""
    time = next((Sym(n) for n in ("tau", "sigma", "theta") if n not in used), None)
    letters = [n for n in ("v", "w", "z", "u", "p", "q") if n not in used][: len(ode.names)]
    if time is None or len(letters) < len(ode.names):
        raise LaplaceError("laplace-no-letter")
    names = dict(zip(ode.names, letters, strict=True))
    new = Ode(
        tuple(letters),
        time,
        ode.equations,
        ode.orders,
        tuple(Given(names[g.name], g.order, ZERO, g.value) for g in ode.given),
        tuple(c for c in ode.conditions if c.free_of(ode.x)),
        ode.notation or ("prime",),
    )

    def read(e: Expr) -> Expr:
        if isinstance(e, Derivative) and isinstance(e.expr, Apply) and e.expr.fn in names:
            return new.derivative(names[e.expr.fn], e.order)
        if isinstance(e, Apply) and e.fn in names:
            return new.function(names[e.fn])
        if e == ode.x:
            return total(time, place)
        children = e.children()
        return e.rebuild(tuple(read(c) for c in children)) if children else e

    def side(e: Expr) -> Expr:
        found = tidy(total(*(tidy(read(x)) for x in terms_of(e))))
        return found

    equations = tuple(Eq(side(eq.lhs), side(eq.rhs)) for eq in ode.equations)
    return Moved(replace(new, equations=equations), place, names)


def first_step(ode: Ode, x: Moved) -> Step:
    items = [
        Eq(Apply(x.names[n], (x.ode.x,)), Apply(n, (total(x.ode.x, x.place),))) for n in ode.names
    ]
    params: dict[str, Expr | str | int] = {
        "time": Eq(x.ode.x, less(ode.x, x.place)),
        "functions": _listed(items),
        "place": x.place,
    }
    return step("ode-move", _together(ode.equations), _together(x.ode.equations), params)


def back(w: Work, ode: Ode, x: Moved, formulas: Sequence[Expr]) -> tuple[tuple[Expr, ...], Step]:
    """The functions of ``t``, and the step to them."""
    put: dict[Expr, Expr] = {x.ode.x: less(ode.x, x.place)}
    found = tuple(in_short(w, substitute(f, put)) for f in formulas)
    before = _together(
        [Eq(x.ode.function(n), f) for n, f in zip(x.ode.names, formulas, strict=True)]
    )
    after = _together([Eq(ode.function(n), f) for n, f in zip(ode.names, found, strict=True)])
    params: dict[str, Expr | str | int] = {"time": Eq(x.ode.x, less(ode.x, x.place))}
    return found, step("ode-move-back", before, after, params)


def _together(equations: Sequence[Eq]) -> Expr:
    return equations[0] if len(equations) == 1 else Tuple(tuple(equations))


def _listed(items: Sequence[Expr]) -> Expr:
    return items[0] if len(items) == 1 else Tuple(tuple(items), Meta(hints=("bare",)))


__all__ = ["Moved", "back", "common_place", "first_step", "moved"]
