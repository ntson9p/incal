"""The oracle portfolio: run a task on every capable engine, verify every
candidate, rank the verified ones and choose (docs/13 §3.4–3.6, ADR-0012).

**Scheduling.** Subprocess engines (FriCAS, Giac, Maxima) run in parallel
threads, each within the budget; SymPy runs in the calling thread (its time
limit needs ``SIGALRM``). For integrals SymPy comes last in priority and
starts after a short grace period (:data:`SYMPY_GRACE`) so that, most of
the time, a top-priority engine has already answered and SymPy is not
needed. Where SymPy comes first (limits), it answers first, and the
subprocess engines are started only when its answer does not settle the
task. **Stop rule:** the portfolio stops when the highest-priority engine
that can still answer has a verified answer, when every engine has
finished, or when the budget is spent; engines still running are
cancelled (their processes killed). With ``complete=True`` it asks every
engine at once and waits for all of them (the corpus and CI use it: the
result is then a function of the engines' answers alone, byte-identical
between runs).

**Verification** (:mod:`incal.verify`), in the calling thread:

* antiderivatives: :func:`~incal.verify.antiderivative` (derivatives agree
  where the integrand is real, and the candidate is real there). A
  candidate that fails only because a logarithm is not real gets one
  repair, ``ln u → ln|u|`` for logarithms that occur linearly (and
  ``Ci u → Ci|u|``, ``Chi u → Chi|u|``: :func:`.checks.abs_logs`), and is
  verified again in full. One that is
  real only for some values of the parameters (``arctan(x√(ab)/a)/√(ab)``)
  is verified under the conditions where it can be (``ab > 0``,
  :func:`.checks.parameter_conditions`) and carries them (ADR-0015). An
  engine's cases on the parameters (FriCAS's case lists, Maxima's answers
  to its questions) are each verified, under the conditions the engine
  gave with the case and those derived from it, and the best verified
  case is kept;
* definite integrals: :func:`~incal.verify.equivalent` against the
  integral by quadrature. Where quadrature cannot certify a value
  (``UNKNOWN``: oscillating tails, singular points), a value is accepted
  only if **two engines agree** on it exactly or numerically, and only if
  the integrand has no non-integrable singularity in the interval
  (:func:`.checks.nonintegrable_singularity`: Giac and Maxima both return
  the principal value 0 for the divergent ``∫_0^π tan x dx``);
* divergence: an engine's ``±∞`` or "divergent" is a vote, and so is a
  non-integrable singularity found by the scan. With no verified finite
  value and at least two votes the integral is divergent; ``±∞`` is the
  answer when every infinite answer has the same sign;
* limits (:meth:`_State._check_limit`): a value must be a number or
  ``±∞`` (no ``undefined``, no infinity inside an expression), free of the
  variable and real (:func:`.checks.real_value`); it is accepted when
  :func:`~incal.verify.equivalent` of the limit and the value passes, which
  evaluates the limit numerically along a sequence towards the point.
  Where that evaluation cannot decide (``UNKNOWN``: slow convergence,
  cancellation, one-sided limits that differ), the value is accepted only
  if **two engines agree** on it and nothing speaks against it: every
  engine that gives a value gives the same one and the numeric check
  rules none out, no engine says that there is no limit or that the
  one-sided limits differ (nor, for a finite value, answers an unsigned
  infinity), and at a finite point neither one-sided limit evaluated
  numerically contradicts it. A value accepted by agreement does not stop
  the portfolio early: it waits for every engine, so that their answers
  are all considered.

**Ranking** (docs/13 §3.6): ``score = weighted leaf count + penalties`` for
``i`` in a real problem, special functions that the input does not have
when another verified answer does without them, nested radicals, jumps of
an antiderivative on the real line where the integrand is continuous, and
``u/|u|`` (a piecewise sign) where the input has no absolute value. Ties go
to the engine priority (integrals: Rubi > FriCAS > Giac > Maxima > SymPy),
then to the engine name and the answer's canonical key (a total order).
Every verified value of a limit is the same number, so limits are ranked
by priority first (SymPy > Giac > Maxima > FriCAS): the value shown is
SymPy's whenever SymPy's verifies, in complete mode too.
"""

from __future__ import annotations

import atexit
import os
import queue
import threading
import time
from collections.abc import Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from itertools import takewhile

from incal.core.steps import Verification, VStatus
from incal.ir.nodes import (
    SPECIAL_FUNCTIONS,
    Apply,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Int,
    Integral,
    Limit,
    Pow,
    Rat,
    Root,
)
from incal.ir.normal import canonical_key
from incal.oracle.engine import Candidate, Case, Engine, NoAnswer, Side, Task, TaskId
from incal.oracle.engines.base import ProcessEngine, infinity_sign
from incal.oracle.engines.checks import (
    abs_logs,
    abs_repair_text,
    jump,
    nonintegrable_singularity,
    parameter_conditions,
    real_value,
)
from incal.oracle.engines.fricas import FricasEngine
from incal.oracle.engines.giac import GiacEngine
from incal.oracle.engines.maxima import MaximaEngine
from incal.oracle.engines.sympy_engine import SympyEngine
from incal.present.text import to_text
from incal.verify import antiderivative, conditions_hold, equivalent
from incal.verify.check import SymbolicCheck

PRIORITY: dict[TaskId, tuple[str, ...]] = {
    "integral.indefinite": ("rubi", "fricas", "giac", "maxima", "sympy"),
    "integral.definite": ("rubi", "fricas", "giac", "maxima", "sympy"),
    "limit": ("sympy", "giac", "maxima", "fricas"),
}
"""Engine priority per task (docs/13 §3.6); engines not listed come last,
by name. Limits: SymPy first (Gruntz; the limit layer's steps are checked
against its forms), then the order of the limit corpus (P3.1)."""

DEFAULT_SECONDS = 8.0
"""Per-engine budget (docs/13 §5: integrals 8 s synchronous)."""
SYMPY_GRACE = 0.5
"""Seconds the subprocess engines get before SymPy starts (non-complete mode)."""
STRAGGLER_SECONDS = 2.0
"""Extra wait after the budget for engines to report their timeouts."""

PENALTY_COMPLEX = 20
PENALTY_SPECIAL = 15
PENALTY_NESTED_RADICAL = 6
PENALTY_DISCONTINUOUS = 30
PENALTY_PIECEWISE = 8
PENALTY_CONDITION = 4
"""Per condition on the parameters the answer needs (an answer that holds
for all values beats one that holds for some)."""
PENALTY_UNUSUAL_CASE = 20
"""Conditions that fail when every parameter is positive: of the cases of
``∫dx/(a + b x²)``, the ``arctan`` form (``ab > 0``) comes first."""

_OK = (VStatus.PASSED, VStatus.NUMERIC)
_INFINITE = (ConstKind.INF, ConstKind.NEG_INF)


@dataclass(frozen=True)
class Verified:
    """A verified answer with its score."""

    candidate: Candidate
    answer: Expr
    """The verified form (the candidate's answer, or its ``ln|·|`` repair)."""
    verification: Verification
    score: int = 0
    leaf_count: int = 0
    penalties: tuple[tuple[str, int], ...] = ()
    repairs: tuple[str, ...] = ()
    conditions: tuple[Expr, ...] = ()
    """Conditions on the parameters under which the answer was verified
    (``a b > 0``), to be shown with it; empty when it holds for all."""
    agreed: tuple[str, ...] = ()
    """The other engines whose value agrees, when a limit's value was
    accepted because engines agree (the numeric check could not decide);
    empty otherwise."""

    @property
    def engine(self) -> str:
        """The engine that gave the answer."""
        return self.candidate.engine


@dataclass(frozen=True)
class Rejected:
    """A candidate that failed verification or could not be verified."""

    candidate: Candidate
    reason: str
    verification: Verification | None = None

    @property
    def engine(self) -> str:
        """The engine that gave the answer."""
        return self.candidate.engine


@dataclass(frozen=True)
class PortfolioResult:
    """The outcome of one portfolio run."""

    task: Task
    chosen: Verified | None
    verified: tuple[Verified, ...]
    """Every verified answer, best first (the rest are alternate forms)."""
    rejected: tuple[Rejected, ...]
    no_answers: tuple[NoAnswer, ...]
    engines_answered: tuple[str, ...]
    """Engines whose candidate was considered, in priority order."""
    versions: tuple[tuple[str, str], ...]
    """``(engine, version)`` of every engine that was asked."""
    divergent: bool = False
    """A definite integral the portfolio found divergent (see the module
    docstring); ``chosen`` is ±∞ when the sign is agreed, else None."""
    complete: bool = False
    seconds: float = 0.0

    def alternates(self, n: int = 3) -> tuple[Verified, ...]:
        """Up to ``n`` other verified forms, different from the chosen one."""
        seen = {canonical_key(self.chosen.answer)} if self.chosen else set()
        out: list[Verified] = []
        for v in self.verified[1:] if self.chosen else self.verified:
            key = canonical_key(v.answer)
            if key not in seen:
                seen.add(key)
                out.append(v)
            if len(out) == n:
                break
        return tuple(out)


Outcome = Candidate | NoAnswer


class Portfolio:
    """A set of engines asked together."""

    def __init__(
        self,
        engines: Sequence[Engine],
        *,
        seconds: float = DEFAULT_SECONDS,
        symbolic: SymbolicCheck | None = None,
        sympy_grace: float = SYMPY_GRACE,
    ) -> None:
        names = [e.name for e in engines]
        if len(set(names)) != len(names):
            raise ValueError("engine names must be unique")
        self.engines = tuple(engines)
        self.seconds = seconds
        self.symbolic = symbolic
        self.sympy_grace = sympy_grace

    def ordered(self, task_id: TaskId) -> tuple[Engine, ...]:
        """The engines in priority order for ``task_id``."""
        return tuple(sorted(self.engines, key=lambda e: _rank(task_id, e.name)))

    def available(self, task_id: TaskId) -> tuple[Engine, ...]:
        """The installed engines that take ``task_id``, in priority order."""
        return tuple(
            e for e in self.ordered(task_id) if task_id in e.capabilities() and _installed(e)
        )

    def warm(self) -> None:
        """Start the subprocess engines' processes in the background."""
        for e in self.engines:
            if isinstance(e, ProcessEngine) and e.spec.executable() is not None:
                e.pool.warm()

    def run(
        self, task: Task, *, seconds: float | None = None, complete: bool = False
    ) -> PortfolioResult:
        """Ask every capable engine, verify, rank and choose. Runs are
        serialized process-wide: verification uses mpmath's global
        precision, and SymPy's time limit needs the main thread."""
        with _RUN_LOCK:
            return self._run(task, seconds, complete)

    def _run(self, task: Task, seconds: float | None, complete: bool) -> PortfolioResult:
        start = time.monotonic()
        budget = self.seconds if seconds is None else seconds
        asked = self.available(task.id)
        threaded = [e for e in asked if isinstance(e, ProcessEngine)]
        inline: list[Engine] = [e for e in asked if not isinstance(e, ProcessEngine)]
        state = _State(task, tuple(e.name for e in asked), self.symbolic)
        # In-process engines ahead of every subprocess engine in priority
        # (SymPy for limits) answer first; when that settles the task, no
        # process is started.
        lead = [] if complete else list(takewhile(_in_process, asked))
        for e in lead:
            if state.stop():
                break
            state.add(_solve(e, task, budget))
        cancel = threading.Event()
        results: queue.Queue[tuple[str, Outcome]] = queue.Queue()
        waiting: set[str] = set()

        def drain(until: float) -> None:
            while waiting and (complete or not state.stop()):
                timeout = until - time.monotonic()
                if timeout <= 0:
                    return
                try:
                    name, outcome = results.get(timeout=timeout)
                except queue.Empty:
                    return
                waiting.discard(name)
                state.add(outcome)

        if not (lead and state.stop()):
            begun = time.monotonic()
            for p in threaded:
                threading.Thread(
                    target=_work,
                    args=(p, task, budget, cancel, results),
                    name=f"incal-portfolio-{p.name}",
                    daemon=True,
                ).start()
            waiting.update(p.name for p in threaded)
            grace = 0.0 if complete or lead else min(self.sympy_grace, budget)
            drain(begun + grace)
            for e in inline:
                if e.name in state.outcomes:
                    continue
                if not complete and state.stop():
                    break
                remaining = max(0.05, begun + budget - time.monotonic())
                state.add(_solve(e, task, remaining))
            drain(begun + budget + STRAGGLER_SECONDS)
        cancel.set()
        for name in sorted(waiting):
            state.add(NoAnswer(name, "timeout", "not waited for: the portfolio had stopped"))
        for e in asked:
            if e.name not in state.outcomes:
                state.add(NoAnswer(e.name, "timeout", "not asked: the portfolio had stopped"))
        versions = tuple((e.name, _version(e)) for e in asked)
        return state.result(versions, complete, time.monotonic() - start)

    def close(self) -> None:
        """Stop every engine's processes."""
        for e in self.engines:
            e.close()


_RUN_LOCK = threading.Lock()


def _rank(task_id: TaskId, name: str) -> tuple[int, str]:
    order = PRIORITY.get(task_id, ())
    return (order.index(name) if name in order else len(order), name)


def _version(e: Engine) -> str:
    """The version for the result, without waiting for a process to start."""
    known = e.known_version() if isinstance(e, ProcessEngine) else e.version()
    return known or ""


def _in_process(e: Engine) -> bool:
    return not isinstance(e, ProcessEngine)


def _installed(e: Engine) -> bool:
    if isinstance(e, ProcessEngine):
        return e.spec.executable() is not None
    return e.version() is not None


def _work(
    e: ProcessEngine,
    task: Task,
    seconds: float,
    cancel: threading.Event,
    results: queue.Queue[tuple[str, Outcome]],
) -> None:
    try:
        outcome: Outcome = e.solve_cancellable(task, seconds, cancel)
    except Exception as err:  # an adapter bug must not hang the portfolio
        outcome = NoAnswer(e.name, "error", f"adapter error: {type(err).__name__}: {err}")
    results.put((e.name, outcome))


def _solve(e: Engine, task: Task, seconds: float) -> Outcome:
    try:
        return e.solve(task, seconds)
    except Exception as err:  # the contract says never raise; be safe anyway
        return NoAnswer(e.name, "error", f"adapter error: {type(err).__name__}: {err}")


# -- verification state ------------------------------------------------------------------------
@dataclass
class _Check:
    candidate: Candidate
    answer: Expr
    verification: Verification
    repairs: tuple[str, ...] = ()
    conditions: tuple[Expr, ...] = ()
    agreed: tuple[str, ...] = ()


@dataclass
class _Settled:
    verified: list[_Check] = field(default_factory=list)
    rejected: list[Rejected] = field(default_factory=list)
    divergent: bool = False


class _State:
    """Outcomes so far, and what they verify to. Everything derived is a
    function of the *set* of outcomes (computed in priority order)."""

    def __init__(self, task: Task, order: tuple[str, ...], symbolic: SymbolicCheck | None) -> None:
        self.task = task
        self.order = order
        self.symbolic = symbolic
        self.outcomes: dict[str, Outcome] = {}
        self._checks: dict[str, _Check] = {}
        self._by_answer: dict[_Answer, _Check] = {}  # identical answers verify alike
        self._agree: dict[tuple[str, str], bool] = {}
        self._singular: str | bool | None = False  # False: not scanned yet
        self._settled: _Settled | None = None

    def add(self, outcome: Outcome) -> None:
        self.outcomes[outcome.engine] = outcome
        self._settled = None
        if isinstance(outcome, Candidate):
            key = (outcome.answer, outcome.conditions, outcome.alternatives)
            same = self._by_answer.get(key)
            if same is None:
                check = self._by_answer[key] = self._check(outcome)
            else:
                check = replace(same, candidate=outcome)
            self._checks[outcome.engine] = check

    # -- per-candidate checks --------------------------------------------------------
    def _check(self, c: Candidate) -> _Check:
        task = self.task
        if task.id == "limit":
            return self._check_limit(c)
        if task.id == "integral.definite":
            if _infinite(c.answer):
                return _Check(c, c.answer, Verification(VStatus.UNKNOWN, "an infinite value"))
            if _has_const(c.answer, (*_INFINITE, ConstKind.UNDEFINED)):
                return _Check(c, c.answer, Verification(VStatus.FAILED, "not a number"))
            assert task.lower is not None and task.upper is not None
            integral = Integral(task.expr, task.var, task.lower, task.upper)
            return _Check(c, c.answer, equivalent(integral, c.answer, self.symbolic))
        first = self._antiderivative(c, c.answer, c.conditions)
        if not c.alternatives or (first.verification.status in _OK and not first.conditions):
            return first
        rest = (self._antiderivative(c, a.answer, a.conditions) for a in c.alternatives)
        cases = [first, *rest]
        verified = [(k, ch) for k, ch in enumerate(cases, 1) if ch.verification.status in _OK]
        if not verified:
            method = f"{first.verification.method}; none of the {len(cases)} cases verifies"
            return replace(first, verification=Verification(first.verification.status, method))
        k, best = min(verified, key=lambda kc: (_case_rank(kc[1]), kc[0]))
        v = best.verification
        method = f"{v.method}; case {k} of {len(cases)}"
        repairs = (*best.repairs, f"case-{k}")
        return replace(best, verification=Verification(v.status, method), repairs=repairs)

    def _check_limit(self, c: Candidate) -> _Check:
        """A limit value: a number or ``±∞``, free of the variable and real
        (on a real problem), checked against the limit evaluated
        numerically."""
        task, value = self.task, c.answer
        if not infinity_sign(value) and _has_const(value, (*_INFINITE, ConstKind.UNDEFINED)):
            return _Check(c, value, Verification(VStatus.FAILED, "not a number"))
        if task.var in value.free_symbols():
            return _Check(c, value, Verification(VStatus.FAILED, "depends on the variable"))
        if _real_problem(task) and not real_value(value):
            return _Check(c, value, Verification(VStatus.FAILED, "not a real number"))
        return _Check(c, value, equivalent(_limit_of(task), value, self.symbolic))

    def _antiderivative(self, c: Candidate, answer: Expr, given: tuple[Expr, ...] = ()) -> _Check:
        """``answer`` verified where the engine's conditions ``given`` hold
        (everywhere when there are none); if it is not real there, after
        the ``ln|u|`` repair, then also where the conditions derived from
        it hold (ADR-0015). The check carries the conditions it used."""
        task = self.task
        if _has_const(answer, (*_INFINITE, ConstKind.UNDEFINED)):
            failed = Verification(VStatus.FAILED, "not a function")
            return _Check(c, answer, _where(failed, given), (), given)
        v = antiderivative(task.expr, answer, task.var, self.symbolic, given)
        if v.status is not VStatus.FAILED or "not real" not in v.method:
            return _Check(c, answer, _where(v, given), (), given)
        repaired = abs_logs(answer, task.var, given)
        if repaired != answer:
            w = antiderivative(task.expr, repaired, task.var, self.symbolic, given)
            if w.status in _OK:
                method = f"{w.method}; after {abs_repair_text(answer, repaired)} ({v.method})"
                w = _where(Verification(w.status, method), given)
                return _Check(c, repaired, w, ("ln-abs",), given)
        # real only for some values of the parameters: verified where it is
        conditions = _joined(given, parameter_conditions(answer, task.var))
        if len(conditions) > len(given):
            fixed = abs_logs(answer, task.var, conditions)
            for form, repairs in ((answer, ()), (fixed, ("ln-abs",))):
                if repairs and fixed == answer:
                    continue
                w = antiderivative(task.expr, form, task.var, self.symbolic, conditions)
                if w.status in _OK:
                    where = ", ".join(to_text(cond) for cond in conditions)
                    method = f"{w.method}, where {where} ({v.method} otherwise)"
                    return _Check(c, form, Verification(w.status, method), repairs, conditions)
        return _Check(c, answer, _where(v, given), (), given)

    def _agrees(self, a: _Check, b: _Check) -> bool:
        key = (a.candidate.engine, b.candidate.engine)
        if key not in self._agree:
            v = equivalent(a.answer, b.answer, self.symbolic)
            self._agree[key] = v.status in _OK
        return self._agree[key]

    def _singularity(self) -> str | None:
        if self._singular is False:
            task = self.task
            assert task.lower is not None and task.upper is not None
            self._singular = nonintegrable_singularity(task.expr, task.var, task.lower, task.upper)
        assert not isinstance(self._singular, bool)
        return self._singular

    # -- settling ------------------------------------------------------------------------
    def settle(self) -> _Settled:
        if self._settled is None:
            if self.task.id == "limit":
                self._settled = self._settle_limit()
            elif self.task.id == "integral.definite":
                self._settled = self._settle_definite()
            else:
                self._settled = self._settle_indefinite()
        return self._settled

    def _in_order(self) -> list[_Check]:
        return [self._checks[n] for n in self._names() if n in self._checks]

    def _names(self) -> list[str]:
        extra = sorted(n for n in self.outcomes if n not in self.order)
        return [*self.order, *extra]

    def _settle_indefinite(self) -> _Settled:
        out = _Settled()
        for check in self._in_order():
            if check.verification.status in _OK:
                out.verified.append(check)
            else:
                out.rejected.append(_rejected(check, "failed verification"))
        return out

    def _settle_definite(self) -> _Settled:
        out = _Settled()
        checks = self._in_order()
        finite = [c for c in checks if not _infinite(c.answer)]
        infinite = [c for c in checks if _infinite(c.answer)]
        unknown = [c for c in finite if c.verification.status is VStatus.UNKNOWN]
        for c in finite:
            if c.verification.status in _OK:
                out.verified.append(c)
            elif c.verification.status is VStatus.FAILED:
                out.rejected.append(_rejected(c, "failed verification"))
        if len(unknown) >= 2 and self._singularity() is None:
            partners: dict[str, list[str]] = {c.candidate.engine: [] for c in unknown}
            for i, a in enumerate(unknown):
                for b in unknown[i + 1 :]:
                    if self._agrees(a, b):
                        partners[a.candidate.engine].append(b.candidate.engine)
                        partners[b.candidate.engine].append(a.candidate.engine)
            still: list[_Check] = []
            for c in unknown:
                names = partners[c.candidate.engine]
                if not names:
                    still.append(c)
                    continue
                method = "quadrature could not certify it; agrees with " + ", ".join(names)
                out.verified.append(
                    _Check(c.candidate, c.answer, Verification(VStatus.NUMERIC, method))
                )
            unknown = still
        for c in unknown:
            out.rejected.append(
                _rejected(c, "unverified: quadrature could not certify it, no engine agrees")
            )
        if out.verified:
            for c in infinite:
                out.rejected.append(_rejected(c, "a finite value is verified"))
            return out
        votes = [c.candidate.engine for c in infinite]
        votes += [
            n.engine
            for name in self._names()
            if isinstance(n := self.outcomes.get(name), NoAnswer) and n.reason == "divergent"
        ]
        if len(votes) == 1:
            singular = self._singularity()
            if singular is not None:
                votes.append(f"verifier: integrand not integrable at {singular}")
        if len(votes) >= 2:
            out.divergent = True
            signs = {c.answer for c in infinite}
            method = "divergent: " + ", ".join(votes)
            for c in infinite:
                if len(signs) == 1:
                    out.verified.append(
                        _Check(c.candidate, c.answer, Verification(VStatus.NUMERIC, method))
                    )
                else:
                    out.rejected.append(_rejected(c, "engines disagree on the sign of ∞"))
        else:
            for c in infinite:
                out.rejected.append(_rejected(c, "unverified: no other evidence of divergence"))
        return out

    def _settle_limit(self) -> _Settled:
        out = _Settled()
        unknown: list[_Check] = []
        for c in self._in_order():
            if c.verification.status in _OK:
                out.verified.append(c)
            elif c.verification.status is VStatus.FAILED:
                out.rejected.append(_rejected(c, "failed verification"))
            else:
                unknown.append(c)
        why = "another value is verified" if out.verified else self._disagreement(unknown)
        if why is not None:
            for c in unknown:
                out.rejected.append(_rejected(c, f"unverified ({why})"))
            return out
        for c in unknown:
            others = tuple(d.candidate.engine for d in unknown if d is not c)
            method = "the numeric evaluation cannot decide it; agrees with " + ", ".join(others)
            v = Verification(VStatus.NUMERIC, method)
            out.verified.append(_Check(c.candidate, c.answer, v, agreed=others))
        return out

    def _disagreement(self, unknown: list[_Check]) -> str | None:
        """Why the values the numeric check cannot decide are not accepted
        by agreement (see the module docstring), or ``None`` when they are."""
        if not unknown:
            return "no value"
        if len(unknown) < 2:
            return "no other engine gives it"
        first = unknown[0]
        for c in self._in_order():
            if c.verification.status is VStatus.FAILED:
                return f"{c.candidate.engine}'s value is ruled out"
            if c is not first and not self._agrees(first, c):
                return f"{first.candidate.engine} and {c.candidate.engine} differ"
        finite = not infinity_sign(first.answer)
        for name in self._names():
            o = self.outcomes.get(name)
            if not isinstance(o, NoAnswer):
                continue
            if o.reason in ("no_limit", "sides_differ") or (finite and o.reason == "divergent"):
                return f"{name} says otherwise: {o.detail}"
        return self._one_sided_refutes(first.answer)

    def _one_sided_refutes(self, value: Expr) -> str | None:
        """At a finite point from both sides: why a one-sided limit,
        evaluated numerically, rules ``value`` out (``None`` when neither
        does)."""
        task = self.task
        assert task.point is not None
        if task.side is not None or infinity_sign(task.point):
            return None
        sides: tuple[Side, ...] = ("-", "+")
        for side in sides:
            lim = Limit(task.expr, task.var, task.point, side)
            v = equivalent(lim, value, self.symbolic)
            if v.status is VStatus.FAILED:
                return f"the limit from the {'left' if side == '-' else 'right'}: {v.method}"
        return None

    def stop(self) -> bool:
        """The stop rule: the highest-priority engine that can still answer
        has a verified answer (or every engine has finished). A limit value
        that rests on agreement alone does not stop the run."""
        settled = self.settle()
        good = {c.candidate.engine for c in settled.verified if not c.agreed}
        for name in self.order:
            if name not in self.outcomes:
                return False
            if name in good:
                return True
        return True

    # -- the result ------------------------------------------------------------------------
    def result(
        self, versions: tuple[tuple[str, str], ...], complete: bool, seconds: float
    ) -> PortfolioResult:
        settled = self.settle()
        ranked = _rank_all(self.task, settled.verified, self._names())
        no_answers = tuple(
            o for name in self._names() if isinstance(o := self.outcomes.get(name), NoAnswer)
        )
        answered = tuple(
            name for name in self._names() if isinstance(self.outcomes.get(name), Candidate)
        )
        return PortfolioResult(
            task=self.task,
            chosen=ranked[0] if ranked else None,
            verified=ranked,
            rejected=tuple(settled.rejected),
            no_answers=no_answers,
            engines_answered=answered,
            versions=versions,
            divergent=settled.divergent,
            complete=complete,
            seconds=seconds,
        )


_Answer = tuple[Expr, tuple[Expr, ...], tuple[Case, ...]]
"""A candidate's answer, its conditions and its other cases."""


def _where(v: Verification, conditions: tuple[Expr, ...]) -> Verification:
    """``v`` with the conditions it was checked under in its method."""
    if not conditions:
        return v
    where = ", ".join(to_text(c) for c in conditions)
    return Verification(v.status, f"{v.method}, where {where}")


def _joined(given: tuple[Expr, ...], derived: tuple[Expr, ...]) -> tuple[Expr, ...]:
    """The engine's conditions, then the derived ones it does not have."""
    seen = {canonical_key(c) for c in given}
    return (*given, *(c for c in derived if canonical_key(c) not in seen))


def _rejected(c: _Check, why: str) -> Rejected:
    return Rejected(c.candidate, f"{why}: {c.verification.method}", c.verification)


def _infinite(e: Expr) -> bool:
    return isinstance(e, Const) and e.kind in _INFINITE


def _limit_of(task: Task) -> Limit:
    assert task.point is not None
    return Limit(task.expr, task.var, task.point, task.side)


def _has_const(e: Expr, kinds: tuple[ConstKind, ...]) -> bool:
    return any(isinstance(n, Const) and n.kind in kinds for _, n in e.walk())


# -- ranking --------------------------------------------------------------------------------------
def leaf_count(e: Expr) -> int:
    """Weighted leaf count: every node counts 1 (function and operator
    heads too, as in Mathematica's ``LeafCount``); integers with more than
    three digits count more; the index 2 of a square root is free."""
    if isinstance(e, Int):
        return 1 + max(0, len(str(abs(e.value))) - 3) // 3
    if isinstance(e, Rat):
        return 1 + leaf_count(Int(e.p)) + leaf_count(Int(e.q))
    if isinstance(e, Root) and e.index == Int(2):
        return 1 + leaf_count(e.radicand)
    return 1 + sum(leaf_count(c) for c in e.children())


def _rank_all(task: Task, checks: list[_Check], names: list[str]) -> tuple[Verified, ...]:
    if not checks:
        return ()
    input_special = _special(task.expr)
    elementary = [c for c in checks if not (_special(c.answer) - input_special)]
    real = _real_problem(task)
    scored: list[Verified] = []
    for c in checks:
        penalties: list[tuple[str, int]] = []
        if real and _has_const(c.answer, (ConstKind.I,)):
            penalties.append(("complex", PENALTY_COMPLEX))
        extra = sorted(_special(c.answer) - input_special)
        if extra and elementary:
            penalties.append(
                ("special functions: " + ", ".join(extra), PENALTY_SPECIAL * len(extra))
            )
        nested = _nested_radicals(c.answer)
        if nested:
            penalties.append(("nested radicals", PENALTY_NESTED_RADICAL * nested))
        if _sign_pieces(c.answer) and not _has_abs(task.expr):
            penalties.append(("piecewise sign", PENALTY_PIECEWISE))
        if task.id == "integral.indefinite" and real and len(checks) > 1:
            where = jump(task.expr, c.answer, task.var)
            if where is not None:
                penalties.append((f"jumps at {where}", PENALTY_DISCONTINUOUS))
        if c.conditions:
            penalties.append(
                ("conditions on the parameters", PENALTY_CONDITION * len(c.conditions))
            )
            if not _hold_for_positive(c.conditions):
                penalties.append(("not for positive parameters", PENALTY_UNUSUAL_CASE))
        leaves = leaf_count(c.answer)
        scored.append(
            Verified(
                candidate=c.candidate,
                answer=c.answer,
                verification=c.verification,
                score=leaves + sum(p for _, p in penalties),
                leaf_count=leaves,
                penalties=tuple(penalties),
                repairs=c.repairs,
                conditions=c.conditions,
                agreed=c.agreed,
            )
        )
    order = {name: i for i, name in enumerate(names)}

    def key(v: Verified) -> tuple[int, int, str, str]:
        rank = order.get(v.engine, len(order))
        first, second = (rank, v.score) if task.id == "limit" else (v.score, rank)
        return (first, second, v.engine, canonical_key(v.answer))

    scored.sort(key=key)
    return tuple(scored)


def _case_rank(c: _Check) -> tuple[int, int, int]:
    """Of an engine's verified cases: one that holds for all values of the
    parameters, then one that holds when they are positive, then the
    fewest conditions and leaves."""
    usual = not c.conditions or _hold_for_positive(c.conditions)
    return (0 if not c.conditions else 1 if usual else 2, len(c.conditions), leaf_count(c.answer))


def _hold_for_positive(conditions: tuple[Expr, ...]) -> bool:
    """Whether the conditions hold at one point where every parameter is
    positive (the primes 2, 3, 5, … in the order of the names)."""
    names = sorted({s for c in conditions for s in c.free_symbols()}, key=lambda s: s.name)
    point = {s: Fraction(p) for s, p in zip(names, _PRIMES, strict=False)}
    return len(names) <= len(_PRIMES) and conditions_hold(conditions, point)


_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def _special(e: Expr) -> set[str]:
    return {n.fn for _, n in e.walk() if isinstance(n, Apply) and n.fn in SPECIAL_FUNCTIONS}


def _real_problem(task: Task) -> bool:
    parts = [p for p in (task.expr, task.lower, task.upper, task.point) if p is not None]
    if any(_has_const(p, (ConstKind.I,)) for p in parts):
        return False
    return all(s.domain is not Domain.COMPLEX for p in parts for s in p.free_symbols())


def _is_radical(e: Expr) -> bool:
    if isinstance(e, Root):
        return True
    return isinstance(e, Pow) and isinstance(e.exp, (Frac, Rat)) and not isinstance(e.base, Root)


def _nested_radicals(e: Expr) -> int:
    count = 0
    for _, n in e.walk():
        if _is_radical(n):
            inner = n.radicand if isinstance(n, Root) else n.children()[0]
            if any(_is_radical(m) for _, m in inner.walk()):
                count += 1
    return count


def _sign_pieces(e: Expr) -> bool:
    """``u/|u|`` somewhere (how ``sign``/``signum`` answers are read)."""
    return any(isinstance(n, Frac) and n.den == Apply("abs", (n.num,)) for _, n in e.walk())


def _has_abs(e: Expr) -> bool:
    return any(isinstance(n, Apply) and n.fn == "abs" for _, n in e.walk())


# -- the default portfolio -------------------------------------------------------------------------
class _Default:
    """The process-wide portfolio (one slot, guarded by a lock)."""

    portfolio: Portfolio | None = None
    lock = threading.Lock()


ENGINES_ENV = "INCAL_ORACLE_ENGINES"
"""Comma-separated engine names to use (default: all installed)."""


def default_engines() -> tuple[Engine, ...]:
    """FriCAS, Giac, Maxima and SymPy (filtered by :data:`ENGINES_ENV`)."""
    engines: tuple[Engine, ...] = (FricasEngine(), GiacEngine(), MaximaEngine(), SympyEngine())
    wanted = os.environ.get(ENGINES_ENV, "").strip()
    if wanted:
        names = {w.strip() for w in wanted.split(",") if w.strip()}
        engines = tuple(e for e in engines if e.name in names)
    return engines


def default_portfolio() -> Portfolio:
    """The process-wide portfolio (created on first use; its processes are
    started in the background and stopped at exit)."""
    with _Default.lock:
        if _Default.portfolio is None:
            _Default.portfolio = Portfolio(default_engines())
            _Default.portfolio.warm()
            atexit.register(close)
        return _Default.portfolio


def close() -> None:
    """Stop the default portfolio's processes."""
    with _Default.lock:
        portfolio, _Default.portfolio = _Default.portfolio, None
    if portfolio is not None:
        portfolio.close()


def solve(task: Task, *, seconds: float | None = None, complete: bool = False) -> PortfolioResult:
    """Run ``task`` on the default portfolio."""
    return default_portfolio().run(task, seconds=seconds, complete=complete)


__all__ = [
    "DEFAULT_SECONDS",
    "PRIORITY",
    "Portfolio",
    "PortfolioResult",
    "Rejected",
    "Verified",
    "close",
    "default_engines",
    "default_portfolio",
    "leaf_count",
    "solve",
]
