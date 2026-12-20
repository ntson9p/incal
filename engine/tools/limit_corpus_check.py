r"""Oracle answers for the limit corpus (work package P3.1, docs/12 §4).

A development tool, not engine code. For every problem of a limit corpus
(``tests/corpora/limits_v1.toml``) it

1. parses the LaTeX with :func:`incal.parse.parse_latex`; the result must be
   a ``Limit``;
2. asks every oracle: SymPy in process (:func:`incal.oracle.limit`), then
   Giac, Maxima and FriCAS through the warm process pools of
   :mod:`incal.oracle.engines` (their processes, framing, printers and
   output readers; only the ``limit`` request is written here). A root with
   a symbolic index ``\sqrt[n]{u}``, which the engines' printers do not
   write, is sent as the principal power ``u^{1/n}`` (as SymPy and the
   verifier read it). An engine's answer is tried first as SymPy reads it
   back (folded constants, ordered terms), then as received;
3. accepts a value (a number, ``\infty`` or ``-\infty``) only in the form
   that is stored (printed with :func:`incal.present.latex.to_latex` and
   parsed back), and only when

   * incal's verifier passes it: :func:`incal.verify.equivalent` of the
     limit and the value evaluates the limit numerically along a sequence
     towards the point (``incal.verify.evaluate._limit``) and must say
     ``passed`` or ``numeric``. The first verified answer in the order
     sympy, giac, maxima, fricas is stored; and
   * at least one other oracle gives the same value (``confirmed_by``);

   or, when the numeric evaluation cannot settle (``unknown``, never
   ``failed``), two oracles agree on the value exactly
   (``oracle = "sympy+giac"``); an infinite value then also needs the
   growth with that sign seen numerically (:func:`growth_sign`);
4. accepts "does not exist" (``oracle_answer = '\text{DNE}'``) only as

   * ``dne = "sides"``: a two-sided limit at a finite point where SymPy says
     there is no limit (it raises: no value, no limit, or "left hand limit
     ≠ right hand limit"), no oracle gives a value, and the two one-sided
     limits are values accepted as in 3. (stored as ``left``/``right``)
     that differ (the verifier fails their equality);
   * ``dne = "oscillation"``: no oracle gives a value, SymPy raises, at
     least two engines say there is no limit (Giac ``undef`` or
     ``bounded_function``, Maxima ``und`` or ``ind``, FriCAS ``"failed"``),
     and the body keeps oscillating numerically on the approach
     (:func:`oscillation`);

5. writes ``oracle``, ``oracle_answer``, ``confirmed_by`` and, for "does
   not exist", ``dne``/``left``/``right`` back into the TOML file, next to
   the problem's other keys.

A value is not accepted when any oracle contradicts it: it gives another
value (the verifier does not pass their equality), says there is no limit,
says that the one-sided limits differ (FriCAS), or answers an unsigned
infinity (Giac ``infinity``, Maxima ``infinity``) for a finite value.
Oracles that disagree drop the problem.

Problems that already store a verified answer keep it (``--recompute``
asks the oracles again). ``--check`` only verifies what is stored and exits
with status 1 on any problem without a verified answer; it asks the oracles
again only for two-oracle values and for oscillation claims.

Engine output is read with incal's own grammar (:mod:`incal.oracle.engines.syntax`)
into IR, never with ``eval``/``sympify``/``parse_expr``, and nothing is
accepted before the verifier passes it. Runs are deterministic: the tool
re-executes itself with ``PYTHONHASHSEED=0`` (SymPy's output order depends
on string hashing), works in file order and writes the file in file order.

Usage (from ``engine/``)::

    python tools/limit_corpus_check.py [CORPUS] [--check] [--jobs N]
        [--only ID[,ID...]] [--recompute] [--markdown] [--quiet] [--versions]
"""

from __future__ import annotations

import argparse
import multiprocessing.util
import os
import re
import sys
import time
import tomllib
from collections import Counter
from collections.abc import Callable, Iterator, Mapping, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from itertools import pairwise
from pathlib import Path
from typing import Any

import mpmath

from incal.core.steps import VStatus
from incal.ir.nodes import Const, ConstKind, Domain, Expr, Frac, Int, Limit, Neg, Pow, Root, Sym
from incal.oracle import (
    OracleError,
    OracleTimeoutError,
    from_sympy,
    limit,
    symbolic_equal,
    time_limit,
    to_sympy,
)
from incal.oracle.engines.base import Printer, PrintError, ProcessEngine
from incal.oracle.engines.fricas import FricasEngine, FricasPrinter
from incal.oracle.engines.giac import GiacEngine, GiacPrinter
from incal.oracle.engines.maxima import MaximaEngine, MaximaPrinter
from incal.oracle.engines.process import Markers, ProcessError, payload
from incal.oracle.engines.syntax import Reader, ReadError
from incal.parse import ParseError, parse_latex
from incal.present.latex import to_latex
from incal.verify import equivalent
from incal.verify.evaluate import mp_value

DEFAULT_CORPUS = Path(__file__).resolve().parents[1] / "tests" / "corpora" / "limits_v1.toml"

SYMPY_SECONDS = 30.0
"""Time limit of one SymPy limit."""
ENGINE_SECONDS = 30.0
"""Time limit of one engine request."""
START_SECONDS = 60.0
"""Time an engine process may take to start."""
SYMBOLIC_SECONDS = 10.0
"""Time limit of the optional symbolic check inside the verifier."""
PROBLEM_SECONDS = 600.0
"""Time limit of everything done for one problem."""

ORACLES = ("sympy", "giac", "maxima", "fricas")
"""The order in which the oracles are asked (and preferred)."""
ENGINES = ORACLES[1:]
OK = (VStatus.PASSED, VStatus.NUMERIC)

DNE_LATEX = r"\text{DNE}"
"""``oracle_answer`` of a limit that does not exist."""
SYMPY_NO_LIMIT = ("the limit has no value", "SymPy finds no limit", "The limit does not exist")
"""Starts of SymPy's refusals that say there is no limit (not a timeout or
an answer the adapter cannot convert)."""

OSCILLATION_DECADES = range(3, 11)
"""Decades of the approach sampled by :func:`oscillation`
(``t = p ± 10^{-u}`` or ``t = ±10^{u}`` for ``u`` in ``[3, 11)``)."""
OSCILLATION_POINTS = 32
"""Sample points per decade."""
OSCILLATION_SPREAD = mpmath.mpf("0.1")
"""The spread of the values that every one of the last decades must keep."""


# -- problems and outcomes ---------------------------------------------------------
@dataclass(frozen=True)
class Problem:
    """One corpus problem with the keys this tool reads and writes."""

    id: str
    latex: str
    category: str
    difficulty: str
    oracle: str | None = None
    oracle_answer: str | None = None
    confirmed_by: tuple[str, ...] = ()
    dne: str | None = None
    left: str | None = None
    right: str | None = None


@dataclass
class Outcome:
    """What the tool found for one problem."""

    id: str
    ok: bool
    oracle: str = ""
    answer: str = ""
    status: str = ""
    confirmed_by: tuple[str, ...] = ()
    dne: str = ""
    left: str = ""
    right: str = ""
    kept: bool = False
    notes: list[str] = field(default_factory=list)
    seconds: float = 0.0


def load_problems(path: Path) -> list[Problem]:
    """The problems of a corpus file, in file order."""
    data = tomllib.loads(path.read_text("utf-8"))
    out: list[Problem] = []
    for raw in data.get("problem", []):
        out.append(
            Problem(
                id=str(raw["id"]),
                latex=str(raw["latex"]),
                category=str(raw.get("category", "")),
                difficulty=str(raw.get("difficulty", "")),
                oracle=raw.get("oracle"),
                oracle_answer=raw.get("oracle_answer"),
                confirmed_by=tuple(str(s) for s in raw.get("confirmed_by", ())),
                dne=raw.get("dne"),
                left=raw.get("left"),
                right=raw.get("right"),
            )
        )
    return out


def read_limit(latex: str) -> Limit:
    """The problem's ``Limit`` node (anything else is an error)."""
    expr = parse_latex(latex).expr
    if not isinstance(expr, Limit):
        raise ValueError(f"parses to {type(expr).__name__}, not a Limit")
    return expr


def read_answer(latex: str) -> Expr:
    """A stored or printed answer, parsed back into IR."""
    return parse_latex(latex).expr


def one_sided(lim: Limit, side: str) -> Limit:
    """The same limit from one side (``"+"`` or ``"-"``)."""
    return Limit(lim.expr, lim.var, lim.point, side)


def infinity(e: Expr) -> int:
    """``1`` for ``∞``, ``-1`` for ``-∞`` (also ``-(∞)``), else 0."""
    if isinstance(e, Neg):
        return -infinity(e.arg)
    if isinstance(e, Const) and e.kind is ConstKind.INF:
        return 1
    if isinstance(e, Const) and e.kind is ConstKind.NEG_INF:
        return -1
    return 0


# -- verification ----------------------------------------------------------------------
def timed_symbolic(a: Expr, b: Expr) -> bool | None:
    """The oracle's symbolic zero test with a time limit (``None`` on timeout)."""
    try:
        with time_limit(SYMBOLIC_SECONDS):
            return symbolic_equal(a, b)
    except OracleError:
        return None


def stored_form(answer: Expr) -> tuple[str, Expr] | None:
    """The answer's LaTeX and its parse (what ``--check`` will read), or
    ``None`` if the printed form does not parse."""
    latex = to_latex(answer)
    try:
        return latex, read_answer(latex)
    except ParseError:
        return None


def real_value(e: Expr) -> bool:
    """True if ``e`` is ``±∞``, depends on parameters (the verifier samples
    them), or has a finite real value."""
    if infinity(e) or e.free_symbols():
        return True
    with mpmath.workdps(30):
        v = mp_value(e, {})
    return v is not None and mpmath.isfinite(v) and abs(mpmath.im(v)) < mpmath.mpf(10) ** -25


def same_value(a: Expr, b: Expr) -> VStatus:
    """The verifier's verdict on ``a = b`` for two limit values."""
    return equivalent(a, b, timed_symbolic).status


def _approach(lim: Limit, direction: int, u: Any) -> Any:
    """The point ``p + direction·10^{-u}`` (or ``direction·10^{u}`` at ``±∞``)."""
    inf = infinity(lim.point)
    if inf:
        return inf * mpmath.power(10, u)
    p = mp_value(lim.point, {})
    if p is None or mpmath.im(p) != 0:
        raise ValueError("the limit point has no real value")
    return mpmath.re(p) + direction * mpmath.power(10, -u)


def _directions(lim: Limit) -> tuple[int, ...]:
    inf = infinity(lim.point)
    if inf:
        return (-inf,)  # towards +∞ the variable grows: approach from below
    if lim.side is not None:
        return (1 if lim.side == "+" else -1,)
    return (-1, 1)


def _real_at(f: Expr, x: Sym, t: Any) -> Any:
    v = mp_value(f, {x: t})
    if v is None or not mpmath.isfinite(v):
        return None
    if abs(mpmath.im(v)) > mpmath.mpf(10) ** -20 * max(1, abs(v)):
        return None
    return mpmath.re(v)


def oscillation(lim: Limit) -> tuple[bool, str]:
    """True when the body keeps oscillating on the approach: in each of the
    last four sampled decades (on every side) its values spread over at
    least :data:`OSCILLATION_SPREAD` and change direction at least twice
    (a monotone divergence such as ``\\ln x`` changes direction never)."""
    f, x = lim.expr, lim.var
    details: list[str] = []
    for direction in _directions(lim):
        spreads: list[Any] = []
        turns: list[int] = []
        for decade in OSCILLATION_DECADES:
            values: list[Any] = []
            for j in range(OSCILLATION_POINTS):
                u = mpmath.mpf(decade) + mpmath.mpf(j) / OSCILLATION_POINTS
                with mpmath.workdps(30 + 2 * decade):
                    try:
                        v = _real_at(f, x, _approach(lim, direction, u))
                    except (ValueError, ZeroDivisionError, OverflowError):
                        v = None
                if v is not None:
                    values.append(v)
            if len(values) < OSCILLATION_POINTS // 2:
                return False, f"undefined near the point (decade {decade})"
            steps = [b - a for a, b in pairwise(values)]
            turns.append(sum(1 for s, t in pairwise(steps) if s * t < 0))
            spreads.append(max(values) - min(values))
        last_spreads, last_turns = spreads[-4:], turns[-4:]
        if min(last_spreads) < OSCILLATION_SPREAD or min(last_turns) < 2:
            spread = mpmath.nstr(min(last_spreads), 3)
            return False, f"settles or is monotone (spread {spread}, {min(last_turns)} turns)"
        details.append(f"side {direction:+d}: spread ≥ {mpmath.nstr(min(last_spreads), 3)}")
    return True, "oscillates: " + "; ".join(details)


def growth_sign(lim: Limit) -> int:
    """``±1`` when the body grows without bound with that sign on every
    side of the approach (magnitudes at ``10^{2^k}`` steps increase by a
    factor at least 2 each time), else 0."""
    f, x = lim.expr, lim.var
    signs: set[int] = set()
    for direction in _directions(lim):
        values: list[Any] = []
        for k in range(2, 9):
            with mpmath.workdps(30 + 3 * 2**k):
                try:
                    v = _real_at(f, x, _approach(lim, direction, mpmath.mpf(2**k)))
                except (ValueError, ZeroDivisionError, OverflowError):
                    v = None
            if v is None:
                return 0
            values.append(v)
        if not (all(v > 0 for v in values) or all(v < 0 for v in values)):
            return 0
        if any(abs(b) < 2 * abs(a) for a, b in pairwise(values)):
            return 0
        signs.add(1 if values[0] > 0 else -1)
    return signs.pop() if len(signs) == 1 else 0


# -- oracle answers ------------------------------------------------------------------------
@dataclass(frozen=True)
class Answer:
    """One oracle's answer: a value (a number, ``∞`` or ``-∞``), a claim
    that there is no limit, or why there is neither."""

    value: Expr | None = None
    no_limit: bool = False
    """The oracle says the limit does not exist (``und``, ``undef``, …)."""
    reason: str = ""
    recycle: bool = False
    """Restart the engine process before its next request."""
    claim: str = ""
    """A claim without a value: :data:`UNSIGNED_INFINITY` or
    :data:`SIDES_DIFFER`."""


UNSIGNED_INFINITY = "unsigned infinity"
SIDES_DIFFER = "the one-sided limits differ"


def contradicts(answer: Answer, value: Expr) -> bool:
    """Whether an answer without a value rules ``value`` out: it says there
    is no limit or that the one-sided limits differ, or it is an unsigned
    infinity and ``value`` is finite."""
    if answer.value is not None:
        return False
    if answer.no_limit or answer.claim == SIDES_DIFFER:
        return True
    return answer.claim == UNSIGNED_INFINITY and not infinity(value)


def ask_sympy(lim: Limit) -> Answer:
    """Ask SymPy (through :func:`incal.oracle.limit`)."""
    try:
        value = limit(lim.expr, lim.var, lim.point, lim.side, SYMPY_SECONDS)
    except OracleTimeoutError:
        return Answer(reason="timeout")
    except (OracleError, ValueError) as err:
        text = str(err)
        return Answer(no_limit=text.startswith(SYMPY_NO_LIMIT), reason=text[:120])
    except (TypeError, NotImplementedError, ArithmeticError, RecursionError, AttributeError) as err:
        return Answer(reason=f"{type(err).__name__}: {str(err)[:100]}")
    return Answer(value=value)


_DOMAIN_LETTER = {
    Domain.REAL: "r",
    Domain.POSITIVE: "p",
    Domain.COMPLEX: "c",
    Domain.INTEGER: "i",
    Domain.NATURAL: "n",
}


def engine_names(lim: Limit) -> dict[Sym, str]:
    """Engine-side names of the problem's symbols (as the adapters name
    them: ``incal`` + domain letter + position)."""
    found = {lim.var, *lim.expr.free_symbols(), *lim.point.free_symbols()}
    ordered = sorted(found, key=lambda s: (s.name, s.domain.value))
    return {s: f"incal{_DOMAIN_LETTER[s.domain]}{k}" for k, s in enumerate(ordered)}


@dataclass(frozen=True)
class Request:
    """A limit written in one engine's syntax."""

    body: str
    var: str
    point: str
    side: str | None
    """``"+"``, ``"-"`` or ``None`` (two-sided, or a limit at ``±∞``)."""
    names: Mapping[Sym, str]


def giac_script(r: Request) -> Callable[[Markers], str]:
    """Giac: ``limit(f, x, a[, 1|-1])`` under ``try … catch``, the result
    emitted by the adapter's ``incalemit`` helper."""
    side = {"+": ",1", "-": ",-1", None: ""}[r.side]
    call = f"limit({r.body},{r.var},{r.point}{side})"

    def script(m: Markers) -> str:
        head, n = m.head, m.nonce
        pre, suf = f'"{head}"+"{n}:"', f'":{n}>>"'
        return "\n".join(
            [
                f'print("{head}"+"{n}:begin>>"):;',
                f"try {{ incalq{n}:={call}; incals{n}:=string(incalq{n}); }} "
                f'catch(incale{n}) {{ incals{n}:="!error"; print(incale{n}); }}:;',
                f'incalemit({pre},{suf},"a",incals{n}):;',
                f'print("{head}"+"{n}:end>>"):;',
                "",
            ]
        )

    return script


def giac_answer(text: str, reader: Reader) -> Answer:
    """Giac's ``string(r)``: ``±infinity``, ``infinity`` (no sign),
    ``undef`` and ``bounded_function(…)`` (no limit), or a value."""
    whole = text.strip()
    if whole == "!error":
        return Answer(reason="giac: error", recycle=True)
    if whole in ("+infinity", "-infinity"):
        kind = ConstKind.INF if whole[0] == "+" else ConstKind.NEG_INF
        return Answer(value=Const(kind))
    if whole == "infinity":
        return Answer(reason=f"giac: {UNSIGNED_INFINITY}", claim=UNSIGNED_INFINITY)
    if whole == "undef" or whole.startswith("bounded_function"):
        return Answer(no_limit=True, reason=f"giac: {whole}")
    return read_engine("giac", whole, reader)


def maxima_script(r: Request) -> Callable[[Markers], str]:
    """Maxima: ``limit(f, x, a[, plus|minus])`` under ``errcatch``, the
    problem's symbols declared real (as the adapter does)."""
    side = {"+": ",plus", "-": ",minus", None: ""}[r.side]
    call = f"limit({r.body},{r.var},{r.point}{side})"
    declarations = [f"declare({name},real)$" for name in sorted(r.names.values())]

    def script(m: Markers) -> str:
        head, n = m.head, m.nonce
        pre, suf = f'sconcat("{head}","{n}:")', f'":{n}>>"'
        return "\n".join(
            [
                f'print(sconcat("{head}","{n}:begin>>"))$',
                "forget(facts())$",
                *declarations,
                f"incalr:errcatch({call})$",
                f'if incalr = [] then incalemit({pre},{suf},"e",string(error))'
                f' else incalemit({pre},{suf},"a",string(first(incalr)))$',
                f'print(sconcat("{head}","{n}:end>>"))$',
                "",
            ]
        )

    return script


def maxima_answer(text: str, reader: Reader) -> Answer:
    """Maxima's ``string(r)``: ``inf``/``minf``, ``infinity`` (complex
    infinity), ``und``/``ind`` (no limit), a noun form, or a value."""
    whole = text.strip()
    if whole in ("inf", "minf"):
        return Answer(value=Const(ConstKind.INF if whole == "inf" else ConstKind.NEG_INF))
    if whole == "infinity":
        return Answer(reason="maxima: complex infinity", claim=UNSIGNED_INFINITY)
    if whole in ("und", "ind"):
        return Answer(no_limit=True, reason=f"maxima: {whole}")
    return read_engine("maxima", whole, reader)


_FRICAS_TYPE = "OrderedCompletion(Expression(Integer))"


def fricas_script(r: Request) -> Callable[[Markers], str]:
    """FriCAS: ``limit(f::Expression(Integer), x = a[, "right"|"left"])``;
    the union it answers becomes a status string (``value:…``, ``sides``
    for a record of two different one-sided limits, ``failed``)."""
    side = {"+": ', "right"', "-": ', "left"', None: ""}[r.side]
    call = f"limit(({r.body})::Expression(Integer), {r.var} = {r.point}{side})"

    def script(m: Markers) -> str:
        head, n = m.head, m.nonce
        emit = f'incalEmit(concat ["{head}", "{n}:"], ":{n}>>", '
        res = f"incalR{n}"
        value = f'concat("value:", unparse(({res}::{_FRICAS_TYPE})::InputForm))'
        status = (
            f'if {res} case "failed" then "failed" else if {res} case {_FRICAS_TYPE} '
            f'then {value} else "sides"'
        )
        return "\n".join(
            [
                f'output(concat ["{head}", "{n}:begin>>"])',
                f'incalA{n} := "!error"',
                f"{res} := {call}",
                f"incalA{n} := {status}",
                f'{emit}"a", incalA{n})',
                f'output(concat ["{head}", "{n}:end>>"])',
                "",
            ]
        )

    return script


def fricas_answer(text: str, reader: Reader) -> Answer:
    """FriCAS's status string (see :func:`fricas_script`)."""
    whole = text.strip()
    if whole == "!error" or whole.startswith("incalR"):
        return Answer(reason="fricas: error", recycle=True)
    if whole == "failed":
        return Answer(no_limit=True, reason="fricas: failed")
    if whole == "sides":
        return Answer(reason=f"fricas: {SIDES_DIFFER}", claim=SIDES_DIFFER)
    value = whole.removeprefix("value:")
    if value in ("plusInfinity()", "minusInfinity()"):
        return Answer(value=Const(ConstKind.INF if value[0] == "p" else ConstKind.NEG_INF))
    return read_engine("fricas", value, reader)


def read_engine(name: str, text: str, reader: Reader) -> Answer:
    """An engine's value read by incal's grammar for that engine."""
    try:
        return Answer(value=reader.read(text))
    except ReadError as err:
        return Answer(reason=f"{name}: {err.reason}: {err.detail}"[:160])
    except RecursionError:
        return Answer(reason=f"{name}: unreadable (too deep)")


@dataclass(frozen=True)
class EngineKind:
    """How to ask one engine for a limit."""

    make: Callable[[], ProcessEngine]
    printer: Callable[[Mapping[Sym, str]], Printer]
    script: Callable[[Request], Callable[[Markers], str]]
    answer: Callable[[str, Reader], Answer]


KINDS: dict[str, EngineKind] = {
    "giac": EngineKind(GiacEngine, GiacPrinter, giac_script, giac_answer),
    "maxima": EngineKind(MaximaEngine, MaximaPrinter, maxima_script, maxima_answer),
    "fricas": EngineKind(FricasEngine, FricasPrinter, fricas_script, fricas_answer),
}
_RUNNING: dict[str, ProcessEngine] = {}
"""The engines started in this process (one warm process each)."""


def engine(name: str) -> ProcessEngine:
    """The running engine ``name`` (started on first use)."""
    if name not in _RUNNING:
        if not _RUNNING:
            multiprocessing.util.Finalize(None, close_engines, exitpriority=10)
        _RUNNING[name] = KINDS[name].make()
    return _RUNNING[name]


def close_engines() -> None:
    """Stop every engine process this process started."""
    for running in _RUNNING.values():
        running.close()
    _RUNNING.clear()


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


def ask_engine(name: str, lim: Limit) -> Answer:
    """Ask Giac, Maxima or FriCAS for the limit."""
    kind = KINDS[name]
    names = engine_names(lim)
    printer = kind.printer(names)
    try:
        request = Request(
            printer.print(principal_powers(lim.expr)),
            names[lim.var],
            printer.print(lim.point),
            None if infinity(lim.point) else lim.side,
            names,
        )
    except PrintError as err:
        return Answer(reason=f"{name}: unsupported: {err}")
    running = engine(name)
    if running.spec.executable() is None:
        return Answer(reason=f"{name}: not installed")
    try:
        proc = running.pool.acquire(time.monotonic() + START_SECONDS)
    except ProcessError as err:
        return Answer(reason=f"{name}: {err}")
    recycle = True
    try:
        markers, text = proc.run(kind.script(request), time.monotonic() + ENGINE_SECONDS)
        found = payload(markers, text, "a")
        if found is None:
            error = payload(markers, text, "e")
            detail = "asks a question" if error and "asks a question" in error else error
            return Answer(reason=f"{name}: {detail or 'no answer'}"[:160])
        reader = Reader(running.dialect(), {v: k for k, v in names.items()})
        answer = kind.answer(found, reader)
        recycle = answer.recycle
        return answer
    except ProcessError as err:
        return Answer(reason=f"{name}: {err}"[:160])
    finally:
        running.pool.release(proc, recycle=recycle)


def ask(name: str, lim: Limit) -> Answer:
    """Ask one oracle."""
    return ask_sympy(lim) if name == "sympy" else ask_engine(name, lim)


# -- solving and checking one problem -------------------------------------------------------
def readable_forms(name: str, value: Expr) -> list[Expr]:
    """An engine's answer read back through SymPy (``to_sympy`` then
    ``from_sympy``: folded constants, ordered terms), then as received."""
    if name == "sympy":
        return [value]
    try:
        with time_limit(SYMBOLIC_SECONDS):
            tidy = from_sympy(to_sympy(value))
    except (OracleError, TypeError, ValueError, ArithmeticError, RecursionError):
        return [value]
    return [tidy, value] if tidy != value else [value]


@dataclass(frozen=True)
class Value:
    """An accepted value of one limit (two-sided or one-sided)."""

    oracle: str
    latex: str
    status: str
    confirmed_by: tuple[str, ...]


def accept_value(lim: Limit, answers: Mapping[str, Answer], notes: list[str]) -> Value | None:
    """The value of ``lim`` from ``answers`` (see the module docstring, 3.),
    or ``None`` (the reasons go to ``notes``): no oracle may contradict it."""
    found = _verified_value(lim, answers, notes)
    if found is None:
        return None
    value = read_answer(found.latex)
    for name, answer in answers.items():
        if contradicts(answer, value):
            notes.append(f"{name} disagrees: {answer.reason}")
            return None
    return found


def _verified_value(lim: Limit, answers: Mapping[str, Answer], notes: list[str]) -> Value | None:
    """The value that 3. of the module docstring accepts, before the
    claims without a value are compared with it."""
    values = [(name, a.value) for name, a in answers.items() if a.value is not None]
    chosen: tuple[str, str, Expr, str] | None = None
    unknown: list[tuple[str, Expr, str]] = []
    for name, value in values:
        for candidate in readable_forms(name, value):
            printed = stored_form(candidate)
            if printed is None:
                notes.append(f"{name}: the printed value does not parse: {to_latex(candidate)}")
                continue
            latex, parsed = printed
            if not real_value(parsed):
                notes.append(f"{name}: {latex} is not a real number")
                continue
            v = equivalent(lim, parsed, timed_symbolic)
            if v.status in OK:
                chosen = (name, latex, parsed, f"{v.status.value}: {v.method}")
                break
            notes.append(f"{name}: {latex}: {v.status.value}: {v.method}")
            if v.status is VStatus.UNKNOWN:
                unknown.append((name, parsed, latex))
            break
        if chosen is not None:
            break
    if chosen is not None:
        name, latex, parsed, status = chosen
        confirmed: list[str] = []
        for other, value in values:
            if other == name:
                continue
            if same_value(value, parsed) in OK:
                confirmed.append(other)
            else:
                notes.append(f"{other} disagrees: {to_latex(value)}")
                return None
        if not confirmed:
            notes.append(f"{name}: {latex} verified, but no other oracle confirms it")
            return None
        return Value(name, latex, status, tuple(confirmed))
    return _two_agree(lim, unknown, values, notes)


def _two_agree(
    lim: Limit,
    unknown: list[tuple[str, Expr, str]],
    values: list[tuple[str, Expr]],
    notes: list[str],
) -> Value | None:
    """The first unverifiable value that a second oracle gives too (an
    infinite one only with the growth seen numerically); no oracle may give
    another value."""
    for name, parsed, latex in unknown:
        agree = [o for o, v in values if o != name and same_value(v, parsed) in OK]
        others = [o for o, v in values if o != name and o not in agree]
        if not agree or others:
            continue
        sign = infinity(parsed)
        if sign and growth_sign(lim) != sign:
            notes.append(f"{name}+{agree[0]}: {latex}, but the growth is not seen numerically")
            continue
        status = "two oracles agree; the numeric evaluation cannot settle"
        if sign:
            status += "; the growth is seen numerically"
        return Value(f"{name}+{agree[0]}", latex, status, tuple(agree[1:]))
    return None


def ask_all(lim: Limit) -> dict[str, Answer]:
    """Every oracle's answer, in :data:`ORACLES` order."""
    return {name: ask(name, lim) for name in ORACLES}


def solve_problem(p: Problem) -> Outcome:
    """Ask the oracles for one problem."""
    lim = read_limit(p.latex)
    answers = ask_all(lim)
    notes: list[str] = []
    found = accept_value(lim, answers, notes)
    if found is not None:
        return Outcome(
            p.id, True, found.oracle, found.latex, found.status, found.confirmed_by, notes=notes
        )
    notes.extend(
        a.reason if a.reason.startswith(f"{n}:") else f"{n}: {a.reason}"
        for n, a in answers.items()
        if a.value is None and a.reason
    )
    if any(a.value is not None for a in answers.values()):
        return Outcome(p.id, False, notes=notes)
    if not answers["sympy"].no_limit:
        notes.append("not a DNE: SymPy does not say there is no limit")
        return Outcome(p.id, False, notes=notes)
    if lim.side is None and not infinity(lim.point):
        sides = solve_sides(lim, notes)
        if sides is not None:
            return Outcome(
                p.id,
                True,
                sides.oracle,
                DNE_LATEX,
                sides.status,
                sides.confirmed_by,
                "sides",
                sides.left,
                sides.right,
                notes=notes,
            )
    claims = [n for n in ENGINES if answers[n].no_limit]
    if len(claims) < 2:
        notes.append(f"not an oscillation: {len(claims)} engine(s) say there is no limit")
        return Outcome(p.id, False, notes=notes)
    moving, detail = oscillation(lim)
    if not moving:
        notes.append(f"not an oscillation: {detail}")
        return Outcome(p.id, False, notes=notes)
    oracle = "+".join(claims)
    return Outcome(p.id, True, oracle, DNE_LATEX, detail, (), "oscillation", notes=notes)


@dataclass(frozen=True)
class Sides:
    """Two different one-sided limits."""

    oracle: str
    left: str
    right: str
    status: str
    confirmed_by: tuple[str, ...]


def solve_sides(lim: Limit, notes: list[str]) -> Sides | None:
    """Accepted one-sided values that differ, or ``None``."""
    found: list[Value] = []
    for side in ("-", "+"):
        side_notes: list[str] = []
        value = accept_value(one_sided(lim, side), ask_all(one_sided(lim, side)), side_notes)
        notes.extend(f"side {side}: {n}" for n in side_notes)
        if value is None:
            notes.append(f"no accepted limit from the {'left' if side == '-' else 'right'}")
            return None
        found.append(value)
    left, right = found
    if same_value(read_answer(left.latex), read_answer(right.latex)) is not VStatus.FAILED:
        notes.append(f"the one-sided limits agree: {left.latex}, {right.latex}")
        return None
    oracle = left.oracle if left.oracle == right.oracle else f"{left.oracle}/{right.oracle}"
    confirmed = tuple(o for o in left.confirmed_by if o in right.confirmed_by)
    status = f"one-sided limits differ; left {left.status}; right {right.status}"
    return Sides(oracle, left.latex, right.latex, status, confirmed)


def check_value(lim: Limit, oracle: str, latex: str) -> tuple[bool, str]:
    """Verify a stored value (re-asking the two oracles of a two-oracle value)."""
    value = read_answer(latex)
    v = equivalent(lim, value, timed_symbolic)
    if "+" not in oracle:
        return v.status in OK, f"{v.status.value}: {v.method}"
    if v.status is VStatus.FAILED:
        return False, f"the numeric evaluation disagrees: {v.method}"
    sign = infinity(value)
    if sign and growth_sign(lim) != sign:
        return False, "the growth is not seen numerically"
    for name in oracle.split("+"):
        answer = ask(name, lim)
        if answer.value is None or same_value(answer.value, value) not in OK:
            return False, f"{name} no longer agrees"
    return True, "two oracles agree"


def check_problem(p: Problem) -> Outcome:
    """Verify the stored answer of one problem (no oracle, except to
    re-confirm two-oracle values and "does not exist" claims)."""
    lim = read_limit(p.latex)
    if p.oracle is None or p.oracle_answer is None:
        return Outcome(p.id, False, notes=["no stored answer"])
    oracle, stored = p.oracle, p.oracle_answer

    def keep(ok: bool, status: str) -> Outcome:
        return Outcome(
            p.id,
            ok,
            oracle,
            stored,
            status,
            p.confirmed_by,
            p.dne or "",
            p.left or "",
            p.right or "",
        )

    if p.dne is None:
        if stored == DNE_LATEX:
            return keep(False, "DNE stored without dne")
        ok, status = check_value(lim, oracle, stored)
        return keep(ok, status)
    if stored != DNE_LATEX:
        return keep(False, "dne set but a value stored")
    sympy = ask_sympy(lim)
    if sympy.value is not None or not sympy.no_limit:
        return keep(False, "SymPy no longer says there is no limit")
    if p.dne == "sides":
        if p.left is None or p.right is None or lim.side is not None:
            return keep(False, "dne = sides needs left and right on a two-sided limit")
        left_oracle, _, right_oracle = oracle.partition("/")
        ok_l, st_l = check_value(one_sided(lim, "-"), left_oracle, p.left)
        ok_r, st_r = check_value(one_sided(lim, "+"), right_oracle or left_oracle, p.right)
        if not (ok_l and ok_r):
            return keep(False, f"left {st_l}; right {st_r}")
        if same_value(read_answer(p.left), read_answer(p.right)) is not VStatus.FAILED:
            return keep(False, "the one-sided limits agree")
        return keep(True, f"one-sided limits differ; left {st_l}; right {st_r}")
    if p.dne == "oscillation":
        for name in oracle.split("+"):
            if name not in ENGINES or not ask_engine(name, lim).no_limit:
                return keep(False, f"{name} no longer says there is no limit")
        moving, detail = oscillation(lim)
        return keep(moving, detail)
    return keep(False, f"unknown dne {p.dne!r}")


def work(job: tuple[Problem, bool, bool]) -> Outcome:
    """One problem in a worker process: check, keep or solve."""
    p, check, recompute = job
    t0 = time.monotonic()
    try:
        with time_limit(PROBLEM_SECONDS):
            if check:
                out = check_problem(p)
            else:
                out = Outcome(p.id, False)
                if p.oracle_answer is not None and not recompute:
                    out = check_problem(p)
                    out.kept = out.ok
                if not out.ok:
                    out = solve_problem(p)
    except OracleTimeoutError:
        out = Outcome(p.id, False, notes=[f"no result within {PROBLEM_SECONDS:g} s"])
    except (ParseError, ValueError, TypeError, ArithmeticError, RecursionError) as err:
        out = Outcome(p.id, False, notes=[f"{type(err).__name__}: {err}"])
    out.seconds = time.monotonic() - t0
    return out


# -- writing the TOML file ---------------------------------------------------------------------
_MANAGED_KEYS = ("oracle", "oracle_answer", "confirmed_by", "dne", "left", "right")


def toml_string(s: str) -> str:
    """A TOML literal string when possible (LaTeX keeps single backslashes)."""
    if "'" not in s and "\n" not in s:
        return f"'{s}'"
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def managed_lines(out: Outcome) -> list[str]:
    """The managed keys of an accepted outcome, in a fixed order."""
    lines = [f'oracle = "{out.oracle}"', f"oracle_answer = {toml_string(out.answer)}"]
    if out.confirmed_by:
        lines.append("confirmed_by = [" + ", ".join(f'"{o}"' for o in out.confirmed_by) + "]")
    if out.dne:
        lines.append(f'dne = "{out.dne}"')
    if out.left:
        lines.append(f"left = {toml_string(out.left)}")
    if out.right:
        lines.append(f"right = {toml_string(out.right)}")
    return lines


def write_back(path: Path, outcomes: dict[str, Outcome]) -> int:
    """Replace the managed keys of every problem with an accepted answer;
    returns the number of problems whose stored text changed."""
    lines = path.read_text("utf-8").splitlines()
    blocks = _problem_blocks(lines)
    changed = 0
    for start, end in reversed(blocks):
        block = lines[start:end]
        pid = _block_id(block)
        out = outcomes.get(pid or "")
        if out is None or not out.ok:
            continue
        kept = [ln for ln in block if not _is_managed(ln)]
        last = max(i for i, ln in enumerate(kept) if ln.strip() and not ln.startswith("#"))
        updated = kept[: last + 1] + managed_lines(out) + kept[last + 1 :]
        if updated != block:
            changed += 1
        lines[start:end] = updated
    path.write_text("\n".join(lines) + "\n", "utf-8")
    return changed


def _problem_blocks(lines: list[str]) -> list[tuple[int, int]]:
    starts = [i for i, ln in enumerate(lines) if ln.strip() == "[[problem]]"]
    ends = [*starts[1:], len(lines)]
    return list(zip(starts, ends, strict=True))


def _block_id(block: list[str]) -> str | None:
    for ln in block:
        m = re.match(r'id\s*=\s*"([^"]+)"', ln)
        if m:
            return m.group(1)
    return None


def _is_managed(line: str) -> bool:
    return any(re.match(rf"{key}\s*=", line) for key in _MANAGED_KEYS)


# -- report ------------------------------------------------------------------------------------
def summary(
    problems: Sequence[Problem], outcomes: Sequence[Outcome], seconds: float, check: bool
) -> str:
    """A plain-text summary: counts, oracles, kinds of answers, failures."""
    by_id = {o.id: o for o in outcomes}
    cats: dict[str, Counter[str]] = {}
    for p in problems:
        c = cats.setdefault(p.category, Counter())
        c["total"] += 1
        c[p.difficulty] += 1
        c["ok" if by_id[p.id].ok else "fail"] += 1
    lines = ["category            total  easy medium hard   ok fail"]
    total: Counter[str] = Counter()
    for cat, c in cats.items():
        total.update(c)
        lines.append(_row(cat, c))
    lines.append(_row("TOTAL", total))
    ok = [o for o in outcomes if o.ok]
    oracles = Counter(o.oracle for o in ok)
    kinds = Counter(_kind(o) for o in ok)
    statuses = Counter(o.status.split(":")[0].split(";")[0] for o in ok)
    confirmations = Counter(len(o.confirmed_by) for o in ok if not o.dne)
    lines.append("oracles: " + ", ".join(f"{k} {v}" for k, v in sorted(oracles.items())))
    lines.append("answers: " + ", ".join(f"{k} {v}" for k, v in sorted(kinds.items())))
    lines.append("verification: " + ", ".join(f"{k} {v}" for k, v in sorted(statuses.items())))
    lines.append(
        "values confirmed by n other oracles: "
        + ", ".join(f"{k}: {v}" for k, v in sorted(confirmations.items()))
    )
    if check:
        lines.append(f"checked stored answers: {len(outcomes)}")
    else:
        kept = sum(o.kept for o in outcomes)
        lines.append(f"kept stored answers: {kept}; asked the oracles: {len(outcomes) - kept}")
    failures = [o for o in outcomes if not o.ok]
    lines.append(f"failures: {len(failures)}")
    lines.extend(f"  {o.id}: {'; '.join(o.notes) or o.status}" for o in failures)
    slow = sorted(outcomes, key=lambda o: -o.seconds)[:5]
    lines.append("slowest: " + ", ".join(f"{o.id} {o.seconds:.1f} s" for o in slow))
    lines.append(f"wall time: {seconds:.1f} s")
    return "\n".join(lines)


def _kind(o: Outcome) -> str:
    if o.dne:
        return f"dne-{o.dne}"
    if o.answer in (r"\infty", r"-\infty"):
        return "infinite"
    return "finite"


def _row(name: str, c: Counter[str]) -> str:
    return (
        f"{name:<19}{c['total']:>6}{c['easy']:>6}{c['medium']:>7}{c['hard']:>5}"
        f"{c['ok']:>5}{c['fail']:>5}"
    )


def markdown(problems: Sequence[Problem], outcomes: Sequence[Outcome]) -> str:
    """Markdown tables for the corpus notes: oracle and answer kind per category."""
    by_id = {o.id: o for o in outcomes}
    rows: dict[str, Counter[str]] = {}
    for p in problems:
        o = by_id[p.id]
        c = rows.setdefault(p.category, Counter())
        c[o.oracle if o.ok else "none"] += 1
        c[f"kind:{_kind(o)}"] += 1
    names = sorted({k for c in rows.values() for k in c if not k.startswith("kind:")})
    kinds = sorted({k for c in rows.values() for k in c if k.startswith("kind:")})
    head = [*names, *(k.removeprefix("kind:") for k in kinds)]
    out = ["| category | " + " | ".join(head) + " |"]
    out.append("|---|" + "---:|" * len(head))
    for cat, c in rows.items():
        cells = " | ".join(str(c[n]) for n in [*names, *kinds])
        out.append(f"| {cat} | {cells} |")
    return "\n".join(out)


# -- main -------------------------------------------------------------------------------------
def _ensure_hash_seed() -> None:
    """Re-execute with ``PYTHONHASHSEED=0``: SymPy's output (and so the
    stored answers) depends on string hashing."""
    if os.environ.get("PYTHONHASHSEED") != "0":
        env = {**os.environ, "PYTHONHASHSEED": "0"}
        os.execve(sys.executable, [sys.executable, *sys.argv], env)


def run(problems: Sequence[Problem], check: bool, recompute: bool, jobs: int) -> Iterator[Outcome]:
    """Outcomes in file order (problems run in parallel when ``jobs > 1``)."""
    tasks = [(p, check, recompute) for p in problems]
    if jobs <= 1:
        try:
            yield from map(work, tasks)
        finally:
            close_engines()
        return
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        yield from pool.map(work, tasks, chunksize=1)


def versions() -> str:
    """The oracles' versions (starts each engine once)."""
    from incal.oracle import version as sympy_version  # noqa: PLC0415 - only for --versions

    found = [sympy_version()]
    for name in ENGINES:
        found.append(engine(name).version() or f"{name} (not installed)")
    close_engines()
    return ", ".join(found)


def main(argv: Sequence[str] | None = None) -> int:
    """Command-line entry point."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("corpus", nargs="?", type=Path, default=DEFAULT_CORPUS)
    parser.add_argument("--check", action="store_true", help="only verify the stored answers")
    parser.add_argument("--recompute", action="store_true", help="ask the oracles again")
    parser.add_argument("--only", default="", help="comma-separated problem ids")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--markdown", action="store_true", help="print oracle tables too")
    parser.add_argument("--quiet", action="store_true", help="no per-problem lines")
    parser.add_argument("--versions", action="store_true", help="print the oracles' versions")
    args = parser.parse_args(argv)
    _ensure_hash_seed()
    t0 = time.monotonic()
    problems = load_problems(args.corpus)
    if args.only:
        wanted = set(args.only.split(","))
        problems = [p for p in problems if p.id in wanted]
    outcomes: list[Outcome] = []
    for out in run(problems, args.check, args.recompute, args.jobs):
        outcomes.append(out)
        if not args.quiet:
            mark = "ok  " if out.ok else "FAIL"
            what = f"{out.oracle} {out.answer}"
            if out.dne == "sides":
                what += f" (left {out.left}, right {out.right})"
            if not out.ok:
                what = "; ".join(out.notes) or out.status
            print(f"{mark} {out.id:<12} {out.seconds:6.1f}s  {what}", flush=True)
    if not args.check:
        changed = write_back(args.corpus, {o.id: o for o in outcomes})
        print(f"wrote {args.corpus} ({changed} problem(s) changed)")
    print(summary(problems, outcomes, time.monotonic() - t0, args.check))
    if args.markdown:
        print(markdown(problems, outcomes))
    if args.versions:
        print("versions: " + versions())
    return 0 if all(o.ok for o in outcomes) else 1


if __name__ == "__main__":
    sys.exit(main())
