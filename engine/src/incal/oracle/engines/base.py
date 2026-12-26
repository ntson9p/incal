"""What the three subprocess adapters share: the IR printer, symbol naming
and the :class:`ProcessEngine` base class that implements the
:class:`~incal.oracle.engine.Engine` contract on a :class:`ProcessPool`.

**Printers** turn IR into an engine's input syntax with every compound
sub-expression in parentheses, so no engine's precedence rules matter.
Each engine supplies its tables (constants, function names, roots). IR the
engine cannot take (a user function, a derivative node, a function the
engine does not know) is a :class:`PrintError`: the adapter answers
``NoAnswer("unsupported")`` without starting the engine.

**Symbols** are renamed for the engine: ``incalr0``, ``incalp1``, … (one
letter for the domain: ``r`` real, ``p`` positive, ``c`` complex, ``i``
integer, ``n`` natural; a number for the position among the problem's
symbols). The user's names never reach an engine (no clash with ``D``,
``e``, ``gamma``, …), and a declaration made for a name (``incalp1 > 0``)
is right for every later problem that uses the same name.
"""

from __future__ import annotations

import threading
import time
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from fractions import Fraction

from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Dec,
    Domain,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Rat,
    Root,
    Sym,
)
from incal.oracle.engine import (
    TASK_IDS,
    Candidate,
    Case,
    NoAnswer,
    NoAnswerReason,
    Side,
    Task,
    TaskId,
)
from incal.oracle.engines.process import (
    DEFAULT_CPU_SECONDS,
    DEFAULT_MAX_PROBLEMS,
    DEFAULT_MEMORY_BYTES,
    EngineProcess,
    Markers,
    ProcessCancelledError,
    ProcessDiedError,
    ProcessError,
    ProcessPool,
    ProcessSpec,
    ProcessTimeoutError,
    ProcessUnavailableError,
)
from incal.oracle.engines.syntax import Dialect, Reader, ReadError

_DOMAIN_LETTER = {
    Domain.REAL: "r",
    Domain.POSITIVE: "p",
    Domain.NEGATIVE: "m",
    Domain.COMPLEX: "c",
    Domain.INTEGER: "i",
    Domain.NATURAL: "n",
}


class PrintError(Exception):
    """The IR cannot be written in the engine's syntax."""


def task_symbols(task: Task) -> tuple[Sym, ...]:
    """Every symbol of the task (integrand or body, variable, bounds or
    limit point), sorted."""
    found: set[Sym] = {task.var}
    for e in (task.expr, task.lower, task.upper, task.point):
        if e is not None:
            found.update(e.free_symbols())
    return tuple(sorted(found, key=lambda s: (s.name, s.domain.value)))


def engine_names(task: Task) -> dict[Sym, str]:
    """The engine-side name of each symbol of the task."""
    return {s: f"incal{_DOMAIN_LETTER[s.domain]}{k}" for k, s in enumerate(task_symbols(task))}


_OPPOSITE = {ConstKind.INF: ConstKind.NEG_INF, ConstKind.NEG_INF: ConstKind.INF}


class Printer:
    """IR → engine input. Subclasses set the tables and override the
    engine-specific cases."""

    constants: Mapping[ConstKind, str] = {}
    functions: Mapping[str, str] = {}
    """IR function name → engine function name (one argument)."""

    def __init__(self, names: Mapping[Sym, str]) -> None:
        self.names = names

    def print(self, e: Expr) -> str:
        """The engine text of ``e``."""
        if isinstance(e, Int):
            return str(e.value) if e.value >= 0 else f"(-{-e.value})"
        if isinstance(e, Rat):
            return self.rational(Fraction(e.p, e.q))
        if isinstance(e, Dec):
            return self.rational(Fraction(e.text))  # exact: "2.50" → 5/2
        if isinstance(e, Sym):
            name = self.names.get(e)
            if name is None:
                raise PrintError(f"symbol {e.name} is not part of the task")
            return name
        if isinstance(e, Const):
            text = self.constants.get(e.kind)
            if text is None:
                raise PrintError(f"the constant {e.kind.value} cannot be given to the engine")
            return text
        if isinstance(e, Add):
            return "(" + "+".join(self.print(t) for t in e.terms) + ")"
        if isinstance(e, Mul):
            return "(" + "*".join(self.print(f) for f in e.factors) + ")"
        if isinstance(e, Neg):
            if isinstance(e.arg, Const) and e.arg.kind in _OPPOSITE:
                return self.print(Const(_OPPOSITE[e.arg.kind]))  # -∞ as one constant
            return f"(-{self.print(e.arg)})"
        if isinstance(e, Frac):
            return f"({self.print(e.num)}/{self.print(e.den)})"
        if isinstance(e, Pow):
            return self.power(e)
        if isinstance(e, Root):
            return self.root(e)
        if isinstance(e, Apply):
            return self.apply(e)
        raise PrintError(f"{type(e).__name__} cannot be given to an engine")

    def rational(self, value: Fraction) -> str:
        """An exact rational number."""
        if value.denominator == 1:
            return self.print(Int(int(value)))
        sign = "-" if value < 0 else ""
        return f"({sign}{abs(value.numerator)}/{value.denominator})"

    def power(self, e: Pow) -> str:
        """``base ^ exp``."""
        if e.base == Const(ConstKind.E):
            return f"exp({self.print(e.exp)})"
        return f"({self.print(e.base)}^{self.print(e.exp)})"

    def root(self, e: Root) -> str:
        """A root; the index-2 case is ``sqrt`` in every engine."""
        if e.index == Int(2):
            return f"sqrt({self.print(e.radicand)})"
        return self.odd_root(e)

    def odd_root(self, e: Root) -> str:
        """``\\sqrt[n]{a}`` for ``n ≠ 2``: real for odd ``n`` (IR semantics)."""
        raise PrintError("roots other than square roots")  # pragma: no cover - overridden

    def apply(self, e: Apply) -> str:
        """A function application."""
        if e.fn == "log":
            base, x = e.args
            return f"({self.ln(x)}/{self.ln(base)})"
        if e.fn == "polylog":
            return self.polylog(e.args[0], e.args[1])
        name = self.functions.get(e.fn)
        if name is None or len(e.args) != 1:
            raise PrintError(f"the function {e.fn} cannot be given to the engine")
        return f"{name}({self.print(e.args[0])})"

    def ln(self, x: Expr) -> str:
        """The natural logarithm of ``x``."""
        return self.apply(Apply("ln", (x,)))

    def polylog(self, s: Expr, z: Expr) -> str:
        """``Li_s(z)``."""
        raise PrintError("polylog cannot be given to the engine")


def odd_index(e: Root) -> int | None:
    """The index of a root as a positive odd integer literal, or None."""
    if isinstance(e.index, Int) and e.index.value > 0 and e.index.value % 2 == 1:
        return e.index.value
    return None


# -- limits ---------------------------------------------------------------------------------
def principal_powers(e: Expr) -> Expr:
    """Roots with a symbolic index ``\\sqrt[n]{u}`` as powers ``u^{1/n}``
    (the principal root, as SymPy and the verifier read them), which the
    engines' printers can write; other nodes are kept."""
    kids = e.children()
    if kids:
        new = tuple(principal_powers(k) for k in kids)
        if new != kids:
            e = e.rebuild(new)
    if isinstance(e, Root) and not isinstance(e.index, Int):
        return Pow(e.radicand, Frac(Int(1), e.index))
    return e


def infinity_sign(e: Expr) -> int:
    """``1`` for ``∞``, ``-1`` for ``-∞`` (also written ``-(∞)``), else 0."""
    if isinstance(e, Neg):
        return -infinity_sign(e.arg)
    if isinstance(e, Const) and e.kind is ConstKind.INF:
        return 1
    if isinstance(e, Const) and e.kind is ConstKind.NEG_INF:
        return -1
    return 0


@dataclass(frozen=True)
class LimitRequest:
    """A limit task in one engine's syntax."""

    body: str
    var: str
    point: str
    side: Side | None
    """``"+"``, ``"-"`` or ``None`` (two-sided, or a limit at ``±∞``, which
    is approached from inside)."""


def limit_request(task: Task, printer: Printer) -> LimitRequest:
    """The parts of a ``limit`` request, printed (raises :class:`PrintError`).
    A root with a symbolic index in the body is sent as the principal power
    (:func:`principal_powers`)."""
    assert task.point is not None
    point = task.point
    return LimitRequest(
        body=printer.print(principal_powers(task.expr)),
        var=printer.print(task.var),
        point=printer.print(point),
        side=None if infinity_sign(point) else task.side,
    )


# -- the engine ----------------------------------------------------------------------------
@dataclass(frozen=True)
class Outcome:
    """What an adapter read from a transcript: an answer or no answer."""

    answer: Expr | None = None
    reason: NoAnswerReason = "error"
    detail: str = ""
    raw: str = ""
    recycle: bool = False
    """Restart the process before the next problem (state may have leaked)."""
    conditions: tuple[Expr, ...] = ()
    """Conditions under which the engine gave ``answer`` (see
    :attr:`Candidate.conditions`)."""
    alternatives: tuple[Case, ...] = ()
    """Other answers to the same problem (see :attr:`Candidate.alternatives`)."""


class ProcessEngine(ABC):
    """An answer engine that runs as a warm subprocess pool."""

    name: str = ""
    executable: str = ""
    address_limit: bool = True
    """Hold the memory budget as an address-space limit (see
    :attr:`ProcessSpec.address_limit`)."""

    def __init__(
        self,
        *,
        pool_size: int = 1,
        memory_bytes: int | None = DEFAULT_MEMORY_BYTES,
        cpu_seconds: int | None = DEFAULT_CPU_SECONDS,
        max_problems: int = DEFAULT_MAX_PROBLEMS,
        start_seconds: float = 30.0,
        argv: tuple[str, ...] | None = None,
    ) -> None:
        self.spec = ProcessSpec(
            name=self.name,
            argv=argv or self.default_argv(),
            init=self.init_script,
            memory_bytes=memory_bytes,
            address_limit=self.address_limit,
            cpu_seconds=cpu_seconds,
            max_problems=max_problems,
            start_seconds=start_seconds,
        )
        self.pool = ProcessPool(self.spec, pool_size)
        self._version: str | None = None
        self._version_failed_at: float | None = None
        self._lock = threading.Lock()

    # -- engine-specific parts -------------------------------------------------------------
    @abstractmethod
    def default_argv(self) -> tuple[str, ...]:
        """The command line that starts the engine reading stdin."""

    @abstractmethod
    def init_script(self, markers: Markers) -> str:
        """Settings, helper definitions and the version, between markers."""

    @abstractmethod
    def read_version(self, startup: str, markers: Markers) -> str | None:
        """The version from the start-up transcript."""

    @abstractmethod
    def dialect(self) -> Dialect:
        """The normalization table of the engine's output."""

    @abstractmethod
    def request(self, task: Task, names: Mapping[Sym, str]) -> Callable[[Markers], str]:
        """The request script for ``task`` (raises :class:`PrintError`)."""

    @abstractmethod
    def interpret(self, task: Task, markers: Markers, text: str, reader: Reader) -> Outcome:
        """Turn a request transcript into an :class:`Outcome`."""

    def exchange(
        self,
        task: Task,
        names: Mapping[Sym, str],
        script: Callable[[Markers], str],
        proc: EngineProcess,
        *,
        deadline: float,
        cancel: threading.Event | None,
    ) -> Outcome:
        """Run the request ``script`` on ``proc`` and interpret the
        transcript. An engine that needs further requests to answer the
        task (Maxima's questions) overrides this; :class:`ProcessError`
        from ``proc.run`` may propagate."""
        markers, text = proc.run(script, deadline, cancel)
        return self.interpret(task, markers, text, self.reader(names))

    def reader(self, names: Mapping[Sym, str]) -> Reader:
        """The reader of this engine's output for a task with ``names``."""
        return Reader(self.dialect(), {v: k for k, v in names.items()})

    # -- the Engine contract ---------------------------------------------------------------
    def version(self) -> str | None:
        """The engine's version, or None when it is not installed (or did
        not start; retried after a minute)."""
        with self._lock:
            if self._version is not None:
                return self._version
            if self.spec.executable() is None:
                return None
            failed = self._version_failed_at
            if failed is not None and time.monotonic() - failed < 60:
                return None
        try:
            proc = self.pool.acquire(time.monotonic() + self.spec.start_seconds)
        except ProcessError:
            with self._lock:
                self._version_failed_at = time.monotonic()
            return None
        self._record_version(proc)
        self.pool.release(proc)
        return self._version

    def known_version(self) -> str | None:
        """The version if a process has reported it already (never starts
        or waits for one)."""
        return self._version

    def _record_version(self, proc: EngineProcess) -> None:
        if self._version is None and proc.startup:
            version = self.read_version(proc.startup, proc.startup_markers)
            if version is not None:
                with self._lock:
                    self._version = version

    def capabilities(self) -> frozenset[TaskId]:
        """Indefinite and definite integrals, and limits."""
        return frozenset(TASK_IDS)

    def solve(self, task: Task, seconds: float) -> Candidate | NoAnswer:
        """Answer ``task`` within ``seconds``; never raises for engine problems."""
        return self.solve_cancellable(task, seconds, None)

    def solve_cancellable(
        self, task: Task, seconds: float, cancel: threading.Event | None
    ) -> Candidate | NoAnswer:
        """:meth:`solve`, stopped early (process killed) when ``cancel`` is set."""
        start = time.monotonic()
        deadline = start + seconds

        def no(reason: NoAnswerReason, detail: str, raw: str = "") -> NoAnswer:
            return NoAnswer(self.name, reason, detail, time.monotonic() - start, raw)

        if task.id not in self.capabilities():
            return no("unsupported", f"{self.name} is not asked {task.id}")
        names = engine_names(task)
        try:
            script = self.request(task, names)
        except PrintError as err:
            return no("unsupported", str(err))
        try:
            proc = self.pool.acquire(deadline, cancel)
        except ProcessUnavailableError as err:
            return no("unavailable", str(err), err.output)
        except ProcessTimeoutError as err:
            return no("timeout", str(err))
        except ProcessCancelledError:
            return no("timeout", "cancelled")
        self._record_version(proc)
        recycle = True
        try:
            outcome = self.exchange(task, names, script, proc, deadline=deadline, cancel=cancel)
            recycle = outcome.recycle or (outcome.answer is None and outcome.reason == "error")
        except ProcessTimeoutError as err:
            return no("timeout", f"no answer within {seconds:g} s", err.output[-2000:])
        except ProcessCancelledError:
            return no("timeout", "cancelled: the portfolio stopped")
        except ProcessDiedError as err:
            return no("error", str(err), err.output[-2000:])
        finally:
            self.pool.release(proc, recycle=recycle)
        if outcome.answer is None:
            return no(outcome.reason, outcome.detail, outcome.raw)
        return Candidate(
            engine=self.name,
            answer=outcome.answer,
            seconds=time.monotonic() - start,
            raw=outcome.raw,
            conditions=outcome.conditions,
            alternatives=outcome.alternatives,
        )

    def close(self) -> None:
        """Stop every process of the engine."""
        self.pool.close()


__all__ = [
    "LimitRequest",
    "Outcome",
    "PrintError",
    "Printer",
    "ProcessEngine",
    "ReadError",
    "engine_names",
    "infinity_sign",
    "limit_request",
    "odd_index",
    "principal_powers",
    "task_symbols",
]
