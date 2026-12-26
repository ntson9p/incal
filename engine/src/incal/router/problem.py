"""The routed problem and its parts (docs/02 §3; ADR-0017, ADR-0018)."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from incal.ir.nodes import And, Apply, Eq, Expr, Ge, Gt, Le, Lt, Ne, Sym
from incal.solvers.derivative.variants import Implicit, Line
from incal.verify.fourier_series import Question as FourierQuestion
from incal.verify.odes import Given, Ode
from incal.verify.recurrences import Recurrence


@dataclass(frozen=True)
class Function:
    """The function a problem is about (ADR-0018 §2): ``name(variables) =
    body``, with an interval of its one variable (a statement such as
    ``-2 \\le x \\le 3``) or equality constraints on its variables."""

    name: str
    variables: tuple[Sym, ...]
    body: Expr
    interval: Expr | None = None
    constraints: tuple[Eq, ...] = ()

    @property
    def call(self) -> Apply:
        """``f(x)``, ``f(x, y)``."""
        return Apply(self.name, self.variables)

    def at(self, *points: Expr) -> Apply:
        """``f(-1)``, ``f(1, 2)``: the function at a point, as steps and
        answers write it."""
        return Apply(self.name, points)


@dataclass(frozen=True)
class Region:
    """A plane region (``area``, ``volume``) or a curve (``arc_length``),
    ADR-0018 §2.

    ``variable`` is ``x`` when the curves are ``y = f(x)`` (vertical strips)
    and ``y`` when they are ``x = g(y)``; ``curves`` are the right sides,
    one or two (one: the region between the curve and the axis ``0``, or
    the curve of an arc length); ``bounds`` the two ends as written (in any
    order), or ``None`` for the region between the first and last
    intersections of two curves; ``axis`` the line a volume turns about;
    ``line`` one end written as a line ``x = c`` without the other
    (``y=\\sqrt{x},\\ y=0,\\ x=4``: the region runs from the curves' meeting
    point to the line).
    """

    variable: Sym
    curves: tuple[Expr, ...]
    bounds: tuple[Expr, Expr] | None
    axis: Eq | None = None
    line: Expr | None = None


@dataclass(frozen=True)
class Iteration:
    """The inputs of a named numerical method (ADR-0017 §9): the starting
    values ``x_0`` (and ``x_1``), a bracket ``a \\le x \\le b`` for
    bisection, and the number of iterations ``n`` (``None``: until the
    values agree to 6 decimal places)."""

    starts: tuple[Fraction, ...] = ()
    bracket: tuple[Fraction, Fraction] | None = None
    count: int | None = None


@dataclass(frozen=True)
class OdeSteps:
    """The way of a numerical method for ``y' = f(x, y)`` (ADR-0020 §2): from ``y(x_0) =
    y_0`` in ``count`` steps of the length ``step``, which is negative to the left."""

    start: Expr
    value: Expr
    step: Expr
    count: int
    end: Expr
    """``x_0 + n h``, where the value is wanted."""
    given: str = "step-end"
    """What the reader wrote: ``step-end``, ``count-end``, ``step-count``, or only ``end``,
    ``step`` or nothing (``-``); the rest was chosen."""


@dataclass(frozen=True)
class Expansion:
    """What ``taylor`` and ``series`` expand (ADR-0019 §2): the function,
    the centre (``∞`` or ``-∞`` for ``series`` only) and the degree asked
    for (``None``: the whole series, or the first terms). ``side`` is ``+``
    for ``x=0^+``, ``-`` for ``x=0^-`` (``series`` only)."""

    function: Function
    centre: Expr
    degree: int | None = None
    side: str | None = None


class RouteError(ValueError):
    """The problem or the task is not supported; ``key`` is a message id."""

    def __init__(self, key: str, message: str) -> None:
        super().__init__(message)
        self.key = key


@dataclass(frozen=True)
class Problem:
    """A routed problem: what to compute, as an IR goal."""

    task: str
    goal: Expr
    variable: Sym | None
    notation: tuple[str, ...] = ()
    """Print hints for derivatives the rules create (``("partial",)``)."""
    kind: str = "derivative"
    """Which solver: ``derivative``, ``point``, ``line``, ``implicit``,
    ``integral`` (indefinite), ``definite``, ``limit``, ``equation``,
    ``inequality``, ``system``, ``iteration``, ``analysis``,
    ``optimization``, ``application``, ``identity``, ``sum``,
    ``convergence``, ``taylor``, ``expansion``, ``recurrence``,
    ``generating``, ``ode``, ``ode_table``, ``transform`` or
    ``fourier_series``."""
    shown: Expr | None = None
    """The problem as the reader wrote it, when that differs from ``goal``."""
    answer_lhs: Expr | None = None
    """What the answer is the value of (``\\frac{dy}{dx}`` for ``y = f(x)``)."""
    line: Line | None = None
    implicit: Implicit | None = None
    notes: tuple[str, ...] = ()
    """Message keys of the readings the router chose (assumptions)."""
    unknowns: tuple[Sym, ...] = ()
    """The unknowns of a system, in the order its answer lists them."""
    parameters: tuple[Sym, ...] = ()
    """The letters of an equation, inequality or system that are not
    unknowns (ADR-0017 §8): numbers that are not known, answered under
    conditions on them."""
    iteration: Iteration | None = None
    """The inputs of a named numerical method (kind ``iteration``)."""
    function: Function | None = None
    """The function of an analysis or optimization problem (ADR-0018)."""
    region: Region | None = None
    """The region or curve of an application of integrals (ADR-0018)."""
    expansion: Expansion | None = None
    """What ``taylor`` or ``series`` expands (ADR-0019)."""
    recurrence: Recurrence | None = None
    """The recurrences and their first values (ADR-0019, P5.7)."""
    ode: Ode | None = None
    """The differential equations with the values given for them (ADR-0020)."""
    fourier: FourierQuestion | None = None
    """The function, its interval and the form of a Fourier series (ADR-0022)."""
    ode_steps: OdeSteps | None = None
    """The steps of ``euler``, ``improved_euler`` or ``runge_kutta`` (kind ``ode_table``)."""
    given: tuple[Expr, ...] = ()
    """The conditions on the letters of an integral, limit or derivative that the question
    states after a comma (docs/04 §4.2), as ``c < 0`` also for ``c \\le 0``."""
    period: Expr | None = None
    """``2`` for ``f(t + 2) = f(t)`` after the transform of ``f(t)`` (ADR-0021 §2)."""
    periodic: Expr | None = None
    """``f(t)``: the function with this period; the goal has its values on one period."""
    values: tuple[Given, ...] = ()
    """``y(0) = 1`` after a transform with a function without a formula."""
    exists: tuple[Expr, ...] = ()
    """``|z| > 2``: where a transform exists, said after an inverse transform."""
    edges: tuple[Ne, ...] = ()
    """``c \\ne 0`` for ``c \\le 0``: the places that ``given`` leaves out."""


def is_inequality(e: Expr) -> bool:
    """``a < b`` (also ``≤``, ``>``, ``≥``, ``≠``) or a chain ``a < b \\le c``."""
    if isinstance(e, And):
        return len(e.items) == 2 and all(isinstance(i, (Lt, Le, Gt, Ge)) for i in e.items)
    return isinstance(e, (Lt, Le, Gt, Ge, Ne))
