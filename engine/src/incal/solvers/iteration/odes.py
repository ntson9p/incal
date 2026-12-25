r"""Euler's method, the improved Euler method and the classical Runge–Kutta method (ADR-0020
§2, P5.13).

They follow the solution of ``y' = f(x, y)`` with ``y(x_0) = y_0`` in steps of the length
``h``. Each step is written with its numbers::

    y_1 = 1 + 0.1 \cdot (0 + 1)   becomes   y_1 = 1.1

A value is exact when it is a decimal of at most 8 places, else rounded to 8 places, and the
method goes on with the value as it is shown. A few steps are written out, and a table has
the values of all."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Final

from incal.core.steps import Derivation, Param, Step
from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Approx, Dec, Eq, Expr, Frac, Int, Mul, Neg, Sym, Table, Tuple
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.router.problem import OdeSteps
from incal.solvers.analysis.common import fact
from incal.solvers.iteration.values import PLACES, MethodError, Value, decimal, terminates, value_of
from incal.solvers.iteration.values import places_in as places_of
from incal.solvers.odes.common import ONE, ZERO, Question, evaluated, neat, product, quotient, total
from incal.solvers.odes.reading import slope_of

BOUND: Final = Fraction(10**12)
"""A value beyond this ends the method."""
ALL_SHOWN: Final = 10
"""Up to this many steps are all written out, else the first :data:`FIRST`."""
FIRST: Final = 3
ROWS: Final = 50
"""The table has about this many rows at most."""
EVERY: Final = (1, 2, 5, 10, 20, 25, 50, 100)
HALF: Final = Fraction(1, 2)

At = tuple[Expr, Expr]


def solve_by_steps(q: Question, task: str, way: OdeSteps) -> Derivation:
    """The steps of the method ``task``; :class:`MethodError` when it cannot go on."""
    found = slope_of(q)
    if found is None:
        raise MethodError("ode-table-slope", "the equation is not solved for y'")
    run = _Run(q, task, way, found.g)
    before = found.steps[-1].after if found.steps else q.ode.equations[0]
    steps = (*found.steps, run.idea(before), run.count(), *run.rounded_start())
    follow = {
        "euler": run.euler,
        "improved_euler": run.improved_euler,
        "runge_kutta": run.runge_kutta,
    }[task]
    shown = way.count if way.count <= ALL_SHOWN else FIRST
    done = []
    for i in range(way.count):
        one = follow(i, i < shown)
        if one is not None:
            done.append(one)
    steps = (*steps, *done, run.table(shown), run.last())
    return Derivation(q.ode.equations[0], steps[-1].after, steps, float(len(steps)))


@dataclass
class _Run:
    """The values so far."""

    q: Question
    task: str
    way: OdeSteps
    g: Expr
    values: list[Value] = field(default_factory=list)

    def __post_init__(self) -> None:
        first = value_of(self.way.value)
        if first is None:
            raise MethodError("ode-table-undefined", "the starting value is no number")
        self.values = [first]
        names = self.q.names.copy()
        self.f, self.h = names.new("f g F").name, names.new("h s d")
        self.k, self.n = names.new("k m p").name, names.new("n N m")

    # -- letters and places --------------------------------------------------------------------
    def x(self, i: int) -> Sym:
        return Sym(f"{self.q.x.name}_{i}")

    def y(self, i: int) -> Sym:
        return Sym(f"{self.q.y.name}_{i}")

    def slope(self, j: int) -> Sym:
        return Sym(f"{self.k}_{j}")

    def place(self, i: Fraction | int) -> Expr:
        """``x_0 + i h``"""
        i = Fraction(i)
        if i == 0:
            return as_decimal(self.way.start)
        if i == self.way.count:
            return as_decimal(self.way.end)
        return as_decimal(total(self.way.start, product(num(i), self.way.step)))

    @property
    def length(self) -> Expr:
        return as_decimal(self.way.step)

    def at(self, x: Expr, y: Expr) -> Expr:
        """``f`` with these numbers in it"""
        return substitute(self.g, {self.q.x: x, self.q.y: y})

    def value(self, e: Expr) -> Value:
        found = value_of(e)
        if found is None:
            raise MethodError("ode-table-undefined", "f has no value at a point")
        if abs(found.q) > BOUND:
            raise MethodError("ode-table-large", "the values grow beyond all bounds")
        return found if found.exact else _known(e, found)

    # -- before the first step -----------------------------------------------------------------
    def idea(self, before: Expr) -> Step:
        """``y' = x + y`` becomes ``f(x, y) = x + y``, with the idea of the method."""
        f = Eq(Apply(self.f, (self.q.x, self.q.y)), self.g)
        key = f"num-{self.task.replace('_', '-')}"
        said: dict[str, Param] = {"f": f, "places": PLACES}
        return line("num.ode_function", key, before, f, said)

    def count(self) -> Step:
        """``n = \\frac{0.5 - 0}{0.1} = 5``"""
        start, end = self.place(0), self.place(self.way.count)
        n, given = num(self.way.count), self.way.given
        distance = Add((end, Neg(start)))
        said: dict[str, Param] = {
            "start": Eq(self.x(0), start),
            "end": Eq(self.q.x, end),
            "h": Eq(self.h, self.length),
            "n": Eq(self.n, n),
        }
        if "end" not in given:
            last = self.x(self.way.count)
            before = Eq(last, Add((start, _times(n, self.length))))
            chosen = {"step-count": "", "count": "-step", "step": "-count"}.get(given, "-both")
            return line("num.ode_count", f"num-ode-end{chosen}", before, Eq(last, end), said)
        if "step" not in given:
            chosen = "" if "count" in given else "-chosen"
            before = Eq(self.h, Frac(distance, n))
            after = Eq(self.h, self.length)
            return line("num.ode_count", f"num-ode-length{chosen}", before, after, said)
        before = Eq(self.n, Frac(distance, self.length))
        left = "-left" if isinstance(self.length, Neg) else ""
        return line("num.ode_count", f"num-ode-count{left}", before, Eq(self.n, n), said)

    def rounded_start(self) -> tuple[Step, ...]:
        first = self.values[0]
        if first.exact:
            return ()
        before = Eq(self.y(0), self.way.value)
        said: dict[str, Param] = {"places": PLACES}
        return (line("num.ode_start", "num-ode-start", before, first.statement(self.y(0)), said),)

    # -- the methods -----------------------------------------------------------------------------
    def point(self, i: Fraction | int, y: Expr) -> At:
        return self.place(i), y

    def moved(self, i: int, part: Fraction, slope: Value) -> Expr:
        """``y_i + \\frac{h}{2} k_1``, as it is shown"""
        way = total(self.values[i].node, product(num(part), self.way.step, slope.node))
        return self.value(way).node

    def euler(self, i: int, shown: bool) -> Step | None:
        x, y = self.point(i, self.values[i].node)
        new = Add((y, _times(self.length, self.at(x, y))))
        return self.done(i, new, "num-euler-step", shown=shown, by=self.formula(i))

    def formula(self, i: int) -> Expr:
        """``y_0 + h f(x_0, y_0)``"""
        slope = Apply(self.f, (self.x(i), self.y(i)))
        return Add((self.y(i), Mul((self.h, slope))))

    def improved_euler(self, i: int, shown: bool) -> Step | None:
        ks = self.slopes(i, ((ZERO, "start", 0), (ONE, "end", 1)), shown=shown)
        (a, b), (k1, k2) = ks.nodes, ks.letters
        new = Add((self.values[i].node, _part(self.length, 2, Add((a, b)))))
        by = Add((self.y(i), Mul((Frac(self.h, num(2)), Add((k1, k2))))))
        return self.done(i, new, "num-improved-euler-step", ks.steps, shown=shown, by=by)

    def runge_kutta(self, i: int, shown: bool) -> Step | None:
        half = num(HALF)
        parts = ((ZERO, "start", 0), (half, "middle", 1), (half, "again", 2), (ONE, "end", 3))
        ks = self.slopes(i, parts, shown=shown)

        def mean(a: Expr, b: Expr, c: Expr, d: Expr) -> Expr:
            return Add((a, Mul((num(2), b)), Mul((num(2), c)), d))

        new = Add((self.values[i].node, _part(self.length, 6, mean(*ks.nodes))))
        by = Add((self.y(i), Mul((Frac(self.h, num(6)), mean(*ks.letters)))))
        return self.done(i, new, "num-runge-kutta-step", ks.steps, shown=shown, by=by)

    def slopes(self, i: int, parts: tuple[tuple[Expr, str, int], ...], *, shown: bool) -> _Slopes:
        """``k_1 = f(x_0, y_0)``, ``k_2 = f(x_0 + \\frac{h}{2}, y_0 + \\frac{h}{2} k_1)``, …"""
        found: list[Value] = []
        steps: list[Step] = []
        for part, key, by in parts:
            c = rational_value(part)
            assert c is not None
            y = self.moved(i, c, found[by - 1]) if by else self.values[i].node
            x = self.place(i + c)
            k = self.value(self.at(x, y))
            found.append(k)
            if not shown:
                continue
            name = self.slope(len(found))
            said: dict[str, Param] = {
                "point": Tuple((x, y)),
                "formula": Eq(name, self._slope_formula(i, part, by)),
                "other": self.slope(by) if by else name,
            }
            before, after = Eq(name, self.at(x, y)), k.statement(name)
            steps.append(line("num.ode_slope", f"num-slope-{key}", before, after, said))
        letters = tuple(self.slope(j + 1) for j in range(len(found)))
        return _Slopes(tuple(k.node for k in found), letters, tuple(steps))

    def _slope_formula(self, i: int, part: Expr, by: int) -> Expr:
        if not by:
            return Apply(self.f, (self.x(i), self.y(i)))
        h = self.h if part == ONE else Frac(self.h, num(2))
        up = Add((self.y(i), Mul((h, self.slope(by)))))
        return Apply(self.f, (Add((self.x(i), h)), up))

    def done(
        self,
        i: int,
        new: Expr,
        key: str,
        children: tuple[Step, ...] = (),
        *,
        shown: bool,
        by: Expr,
    ) -> Step | None:
        """``y_{i+1}``, and the step with it when it is written out"""
        v = self.value(new)
        old = self.values[i].node
        self.values.append(v)
        if not shown:
            return None
        name = self.y(i + 1)
        said: dict[str, Param] = {
            "number": i + 1,
            "point": Eq(Tuple((self.x(i), self.y(i))), Tuple((self.place(i), old))),
            "next": Eq(self.x(i + 1), self.place(i + 1)),
            "formula": Eq(name, by),
        }
        one = line("num.ode_step", key, Eq(name, new), v.statement(name), said)
        return replace(one, children=children) if children else one

    # -- after the last step -------------------------------------------------------------------
    def table(self, shown: int) -> Step:
        n = self.way.count
        every = next((m for m in EVERY if n <= m * ROWS), EVERY[-1])
        rows = [i for i in range(n + 1) if i % every == 0 or i == n]
        index = self.n.name
        header = (self.n, Sym(f"{self.q.x.name}_{index}"), Sym(f"{self.q.y.name}_{index}"))
        table = Table(header, tuple((num(i), self.place(i), self.values[i].node) for i in rows))
        key = "num-ode-table" if shown == n else "num-ode-table-more"
        key = key if every == 1 else "num-ode-table-every"
        before = self.values[shown].statement(self.y(shown))
        said: dict[str, Param] = {"every": every, "last": self.y(n)}
        return line("num.ode_table", key, before, table, said)

    def last(self) -> Step:
        """``y_5 = 1.72102`` becomes ``y(0.5) \\approx 1.72102``."""
        n = self.way.count
        v = self.values[n]
        end = self.place(n)
        after = Approx(Apply(self.q.y.name, (end,)), v.node)
        said: dict[str, Param] = {"end": Eq(self.x(n), end), "last": self.y(n)}
        return line("num.ode_value", "num-ode-value", v.statement(self.y(n)), after, said)


@dataclass(frozen=True)
class _Slopes:
    nodes: tuple[Expr, ...]
    letters: tuple[Expr, ...]
    steps: tuple[Step, ...]


def as_decimal(e: Expr) -> Expr:
    """A place: 0.25 for ``\\frac{1}{4}``, but ``\\frac{1}{3}`` and ``\\frac{\\pi}{8}``"""
    q = rational_value(e)
    if q is None:
        return neat(e)
    return decimal(q, places_of(q)) if terminates(q, PLACES) else num(q)


def _known(e: Expr, v: Value) -> Value:
    """``\\sqrt{4}`` and ``\\sin 0`` are exactly 2 and 0."""
    if rational_value(e) is not None or value_of(e, 3 * PLACES) != replace(v, places=3 * PLACES):
        return v
    q = rational_value(neat(evaluated(e)))
    return v if q is None or q != v.q else Value(q, True)


def line(rule: str, key: str, before: Expr, after: Expr, said: dict[str, Param]) -> Step:
    """A step whose numbers are also kept for the check."""
    numbers = tuple((k, v) for k, v in said.items() if isinstance(v, Expr))
    return replace(fact(rule, key, before, after, said), bindings=numbers)


def _times(h: Expr, e: Expr) -> Expr:
    """``0.1 \\cdot (0 + 1)``, with the sign in front"""
    return Neg(Mul((h.arg, e))) if isinstance(h, Neg) else Mul((h, e))


def _part(h: Expr, n: int, e: Expr) -> Expr:
    """``\\frac{0.1}{6} (…)``, with the sign in front"""
    if isinstance(h, Neg):
        return Neg(_part(h.arg, n, e))
    return Mul((Frac(h, num(n)) if isinstance(h, Dec | Int) else neat(quotient(h, num(n))), e))


__all__ = ["as_decimal", "solve_by_steps"]
