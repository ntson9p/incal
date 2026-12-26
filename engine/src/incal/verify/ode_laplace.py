r"""Checks of the steps from a differential equation to ``Y(s)`` and back (ADR-0021 §6).

*Both sides are transformed*: the unknown functions get test formulas with the starting values
in them, and each side is compared with its own transform.

*Every equation for* ``Y(s)`` must hold for the ``Y(s)`` that the solution finds, and must stop
to hold when this ``Y(s)`` is changed. So a linear equation with a coefficient that is not 0
goes over into another one with the same solution.

*Back to* ``y``: the transform of ``y`` is ``Y(s)``."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, sub
from incal.ir.nodes import Apply, At, Derivative, Eq, Expr, Int, Sym, Tuple
from incal.ir.subst import free_letters, substitute
from incal.verify.check import equivalent
from incal.verify.odes import Ode, jet, sides
from incal.verify.transforms import Checker, worst

_SHOWN = (VStatus.PASSED, VStatus.NUMERIC)


@dataclass
class OdeChecker(Checker):
    """Checks the steps of a differential equation that is solved with transforms."""

    images: Mapping[str, Expr] = field(default_factory=dict)
    """``Y``: its formula in ``s``."""
    first: Mapping[str, tuple[Expr, ...]] = field(default_factory=dict)
    """``y``: ``(y(0), y'(0))``"""

    fixed: Mapping[Sym, Expr] = field(default_factory=dict)
    """The constants that these values fix: they are the solution of linear equations."""

    def _holds(self, a: Expr, b: Expr) -> Verification:
        if a == b or not _is_statement(a) or not _is_statement(b):
            return super()._holds(a, b)
        before, after = _equations_in(a), _equations_in(b)
        if self._about_y(before) and self._about_images(after):
            pairs = list(zip(before, after, strict=True))
            return worst([self._equations(x, y) for x, y in pairs])
        if self._about_images(before) and self._about_images(after):
            return worst([self._for_images(eq) for eq in (*before, *after)])
        if self.fixed and self._about_y((*before, *after)):
            return self._with_constants(before, after)
        if len(before) == len(after) == 1:
            return self._equations(before[0], after[0])
        return Verification(VStatus.UNKNOWN, "statements of another kind")

    def _with_constants(self, before: Sequence[Eq], after: Sequence[Eq]) -> Verification:
        """A given value becomes an equation for the constants, or the constants get their
        values: every statement is true with these."""
        put: dict[Expr, Expr] = {c: v for c, v in self.fixed.items()}
        if len(before) == len(after) and all(
            x.lhs == y.lhs for x, y in zip(before, after, strict=True)
        ):
            pairs = list(zip(before, after, strict=True))
            return worst([self._same_value(substitute(x.rhs, put), y.rhs, 0) for x, y in pairs])
        found = []
        for eq in after:  # C_1 + 2C_2 = 3
            for c in {n for n in free_letters(eq) if n in self.fixed}:
                other: dict[Expr, Expr] = {**put, c: add(self.fixed[c], Int(1))}
                left, right = substitute(eq.lhs, other), substitute(eq.rhs, other)
                if equivalent(left, right).status is not VStatus.FAILED:
                    return Verification(VStatus.UNKNOWN, "an equation without the constant")
            left, right = substitute(eq.lhs, put), substitute(eq.rhs, put)
            found.append(equivalent(left, right, conditions=self.conditions))
        return worst(found)

    def _about_images(self, equations: Sequence[Eq]) -> bool:
        return all(
            any(isinstance(n, Apply) and n.fn in self.images for _, n in eq.walk())
            for eq in equations
        )

    def _about_y(self, equations: Sequence[Eq]) -> bool:
        return all(self.s not in free_letters(eq) for eq in equations)

    def _for_images(self, eq: Eq) -> Verification:
        """The equation holds for the transforms that were found, and only for these."""
        eq = self._with_values(eq)
        shown = [n for n in self._transforms_in(eq)]
        put: dict[Expr, Expr] = {n: self.images[n.fn] for n in shown}
        found = self._same_value(substitute(eq.lhs, put), substitute(eq.rhs, put), 0)
        if found.status not in _SHOWN:
            return found
        for n in shown:
            other = {**put, n: add(self.images[n.fn], Int(1))}
            changed = self._same_value(substitute(eq.lhs, other), substitute(eq.rhs, other), 0)
            if changed.status is not VStatus.FAILED:
                return Verification(VStatus.UNKNOWN, "an equation without the transform")
        return found

    def _transforms_in(self, eq: Eq) -> list[Apply]:
        found = [n for _, n in eq.walk() if isinstance(n, Apply) and n.fn in self.images]
        return list(dict.fromkeys(found))

    def _with_values(self, eq: Eq) -> Eq:
        """``y(0)`` and ``y'(0)`` get their values."""
        put: dict[Expr, Expr] = {}
        for _, n in eq.walk():
            if isinstance(n, Apply) and n.fn in self.first and n.args == (Int(0),):
                put[n] = self.first[n.fn][0]
            elif isinstance(n, At) and isinstance(n.expr, Derivative) and n.point == Int(0):
                inner = n.expr.expr
                if isinstance(inner, Apply) and inner.fn in self.first:
                    put[n] = self.first[inner.fn][n.expr.order]
        out = substitute(eq, put)
        assert isinstance(out, Eq)
        return out


def same_in_another_time(
    ode: Ode, other: Ode, names: Mapping[str, str], place: Expr
) -> Verification:
    """``other`` is ``ode`` for ``v(\\tau) = y(\\tau + a)``: the derivatives are the same."""
    found: list[Verification] = []
    back: dict[Expr, Expr] = {other.x: sub(ode.x, place)}
    for name, order in zip(ode.names, ode.orders, strict=True):
        back |= {jet(names[name], k): jet(name, k) for k in range(order + 1)}
    for before, after in zip(sides(ode), sides(other), strict=True):
        for x, y in zip(before, after, strict=True):
            found.append(equivalent(x, substitute(y, back), conditions=ode.conditions))
    for g in ode.given:
        inside = [h for h in other.given if (h.name, h.order) == (names[g.name], g.order)]
        if len(inside) != 1 or inside[0].value != g.value or g.at != place:
            return Verification(VStatus.FAILED, "another value")
    return worst(found)


def _is_statement(e: Expr) -> bool:
    return isinstance(e, Eq) or (isinstance(e, Tuple) and all(isinstance(x, Eq) for x in e.items))


def _equations_in(e: Expr) -> list[Eq]:
    items = e.items if isinstance(e, Tuple) else (e,)
    return [x for x in items if isinstance(x, Eq)]


__all__ = ["OdeChecker", "same_in_another_time"]
