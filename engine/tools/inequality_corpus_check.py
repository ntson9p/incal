r"""Oracle answers for the inequality corpus (work package P4.6, docs/12 §4).

A development tool, not engine code. For every problem of an inequality
corpus (``tests/corpora/inequalities_v1.toml``) it

1. parses the LaTeX with :func:`incal.parse.parse_latex` and routes it with
   task ``solve`` (:func:`incal.router.route`): an inequality in one unknown
   (a chain such as ``-3 < 2x + 1 \le 7`` is one);
2. asks SymPy for the real solutions (:func:`incal.oracle.solve_real`:
   ``solveset`` over the reals, without the numbers where the inequality is
   undefined) and Giac (``solve(ineq, x)``; a chain is sent as the list of
   its two inequalities) through a warm Giac process of
   :mod:`incal.oracle.engines`. Giac answers with a list of pieces: a
   number, ``x < a``, ``((x > a) and (x <= b))``; ``[x]`` means every real
   number and ``[]`` none. Each side is read with incal's own grammar
   (:mod:`incal.oracle.engines.syntax`); a floating-point number or a
   ``rootof`` is no answer. Giac answers ``[]`` for ``x \ne 3``, so it is
   not asked about inequalities with ``\ne``;
3. accepts SymPy's set, in the form that is stored (the inequality form of
   the interval answer, each piece printed with
   :func:`incal.present.latex.to_latex` and parsed back), only when

   * it agrees with the inequality at test numbers: inside each piece, at
     each finite end and a little to either side (exact for rational
     numbers, else 50 digits); and
   * it is confirmed in at least one of two ways (``confirmed_by``):
     ``certificate``, the same-solutions verifier
     (:func:`incal.verify.relations.same_solutions`: the sign certificate
     and the monotone-function reductions) proves the inequality and the
     set equivalent; ``giac``, Giac's set is the same set (the same
     verifier);

   and no check fails: a disagreement at a test number, a failed
   certificate, or a Giac set that the verifier shows to differ, drops the
   problem;
4. writes ``oracle``, ``oracle_set`` (the pieces, joined by "or";
   ``[]`` when there is no solution) or ``oracle_all_real``, and
   ``confirmed_by`` back into the TOML file, next to the problem's other
   keys.

Problems that already store a verified set keep it (``--recompute`` asks the
oracles again). ``--check`` only verifies what is stored (test numbers, and
the certificate or Giac again) and exits with status 1 on any problem
without a verified set.

Engine output is read with incal's own grammar into IR, never with
``eval``/``sympify``/``parse_expr``, and nothing is accepted before the
verifier passes it. Runs are deterministic: the tool re-executes itself with
``PYTHONHASHSEED=0``, works in file order and writes the file in file order.

Usage (from ``engine/``)::

    python tools/inequality_corpus_check.py [CORPUS] [--check] [--jobs N]
        [--only ID[,ID...]] [--recompute] [--markdown] [--quiet]
"""

from __future__ import annotations

import argparse
import os
import re
import sys
import time
import tomllib
from collections import Counter
from collections.abc import Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

from equation_corpus_check import (
    GIAC_NAME,
    GIAC_SECONDS,
    OK,
    START_SECONDS,
    close_giac,
    compare,
    giac_engine,
    split_top_level,
    toml_string,
    weakest,
)

from incal.core.steps import VStatus
from incal.ir.build import add, sub
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Dec,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Interval,
    Le,
    Lt,
    Ne,
    Or,
    Rat,
    Sym,
    Union,
)
from incal.oracle import OracleError, OracleTimeoutError, solve_real, time_limit
from incal.oracle.engines.base import PrintError
from incal.oracle.engines.giac import GiacPrinter
from incal.oracle.engines.process import Markers, ProcessError, payload
from incal.oracle.engines.syntax import ReadError
from incal.parse import ParseError, parse_latex
from incal.present.latex import to_latex
from incal.router import RouteError, route
from incal.solvers.inequality import inequality_form, is_set_answer, set_form
from incal.solvers.inequality.forms import is_number
from incal.verify.relations import holds_at, same_solutions

DEFAULT_CORPUS = Path(__file__).resolve().parents[1] / "tests" / "corpora" / "inequalities_v1.toml"
SYMPY_SECONDS = 30.0
"""SymPy's time for one ``solveset``."""
PROBLEM_SECONDS = 300.0
"""Time for one whole problem."""
RELATIONS: dict[type[Expr], str] = {Lt: "<", Le: "<=", Gt: ">", Ge: ">="}
"""Giac's relation signs (``≠`` is not sent: Giac answers ``[]``)."""
GIAC_SIGNS = (("<=", Le), (">=", Ge), ("!=", Ne), ("==", Eq), ("<", Lt), (">", Gt), ("=", Eq))
"""Giac's relation signs in its answers, two-letter signs first."""


# -- problems ------------------------------------------------------------------------------
@dataclass(frozen=True)
class Problem:
    """A corpus problem with whatever reference it stores."""

    id: str
    latex: str
    category: str = ""
    difficulty: str = ""
    oracle: str | None = None
    pieces: tuple[str, ...] | None = None
    all_real: bool = False
    confirmed_by: tuple[str, ...] = ()


@dataclass
class Outcome:
    """What the tool decided for one problem."""

    id: str
    ok: bool
    pieces: tuple[str, ...] | None = None
    """The stored pieces (``None`` with ``all_real``)."""
    all_real: bool = False
    confirmed_by: tuple[str, ...] = ()
    notes: list[str] = field(default_factory=list)
    status: str = ""
    """The weakest verification status of the accepted set and how."""
    kept: bool = False
    seconds: float = 0.0


def load_problems(path: Path) -> list[Problem]:
    """The problems of a corpus file, in file order."""
    data = tomllib.loads(path.read_text("utf-8"))
    out: list[Problem] = []
    for raw in data.get("problem", []):
        pieces = raw.get("oracle_set")
        out.append(
            Problem(
                id=str(raw["id"]),
                latex=str(raw["latex"]),
                category=str(raw.get("category", "")),
                difficulty=str(raw.get("difficulty", "")),
                oracle=raw.get("oracle"),
                pieces=None if pieces is None else tuple(str(v) for v in pieces),
                all_real=bool(raw.get("oracle_all_real", False)),
                confirmed_by=tuple(str(s) for s in raw.get("confirmed_by", ())),
            )
        )
    return out


def read_inequality(latex: str) -> tuple[Expr, Sym]:
    """The inequality and its unknown, as the pipeline routes task ``solve``."""
    problem = route(parse_latex(latex).expr, "solve")
    if problem.kind != "inequality" or problem.variable is None:
        raise ValueError("not an inequality in one unknown")
    return problem.goal, problem.variable


def statement(pieces: Sequence[Expr] | None, x: Sym) -> Expr:
    """The ``or`` of the pieces (``None``: every real number)."""
    if pieces is None:
        return In(x, REALS)
    if not pieces:
        return In(x, EMPTY_SET)
    return pieces[0] if len(pieces) == 1 else Or(tuple(pieces))


def stored_pieces(answer: Expr, x: Sym) -> tuple[str, ...] | str | None:
    """The pieces of an answer ``x \\in S`` in LaTeX (``None`` for ``ℝ``),
    or why they do not read back."""
    assert isinstance(answer, In)
    if answer.set == REALS:
        return None
    if answer.set == EMPTY_SET:
        return ()
    form = inequality_form(answer, x)
    if form is None:
        return f"no inequality form for {to_latex(answer)}"
    items = form.items if isinstance(form, Or) else (form,)
    out: list[str] = []
    for item in items:
        latex = to_latex(item)
        try:
            back = parse_latex(latex).expr
        except ParseError:
            return f"{latex} does not parse"
        if back != item and same_solutions(item, back, x, compare).status is not VStatus.PASSED:
            return f"{latex} does not read back"
        out.append(latex)
    return tuple(out)


# -- verification ----------------------------------------------------------------------
@dataclass(frozen=True)
class Verdict:
    """incal's checks of a candidate set."""

    ok: bool
    confirmed_by: tuple[str, ...]
    status: str
    notes: tuple[str, ...]


def test_points(answer: Expr) -> list[Expr]:
    """Numbers inside each piece of ``x \\in S``, at each finite end and a
    little to either side of it."""
    assert isinstance(answer, In)
    s = answer.set
    items = s.items if isinstance(s, Union) else (s,)
    small = Rat(1, 1000)
    points: list[Expr] = [Int(0), Int(-7), Int(9)]
    for item in items:
        ends: list[Expr] = []
        if isinstance(item, FiniteSet):
            ends = list(item.items)
        elif isinstance(item, Interval):
            ends = [e for e in (item.lo, item.hi) if is_number(e)]
            if len(ends) == 2:
                points.append(Frac(add(item.lo, item.hi), Int(2)))
            elif ends:
                points.append(add(ends[0], Int(1)) if ends[0] == item.lo else sub(ends[0], Int(1)))
        for e in ends:
            points.extend((e, sub(e, small), add(e, small)))
    return points


def truth(s: Expr, x: Sym, v: Expr) -> bool | None:
    """Does the statement hold at ``x = v`` (``None``: cannot tell)?"""
    if isinstance(s, (And, Or)):
        values = [truth(i, x, v) for i in s.items]
        if isinstance(s, And):
            return False if False in values else (None if None in values else True)
        return True if True in values else (None if None in values else False)
    if isinstance(s, In) and s.element == x:
        if s.set in (REALS, EMPTY_SET):
            return s.set == REALS
        form = inequality_form(s, x)
        return None if form is None else truth(form, x, v)
    return holds_at(s, x, v)


def verify_set(goal: Expr, x: Sym, found: Expr, giac: Expr | str) -> Verdict:
    """Test numbers, the certificate and agreement with Giac (module doc, 3.)."""
    notes: list[str] = []
    answer = set_form(found, x)
    if answer is None or not is_set_answer(answer, x):
        return Verdict(False, (), "", (f"{to_latex(found)} is not a set of real numbers",))
    tested = 0
    for v in test_points(answer):
        want, got = truth(goal, x, v), truth(answer, x, v)
        if want is None or got is None:
            continue
        if want != got:
            return Verdict(False, (), "", (f"at x = {to_latex(v)} the set and the problem differ",))
        tested += 1
    if not tested:
        notes.append("no test number could be decided")
    statuses: list[VStatus] = []
    confirmed: list[str] = []
    cert = same_solutions(goal, answer, x, compare)
    if cert.status is VStatus.FAILED:
        return Verdict(False, (), "", (f"the certificate fails: {cert.method}",))
    if cert.status in OK:
        confirmed.append("certificate")
        statuses.append(cert.status)
    else:
        notes.append(f"no certificate ({cert.method})")
    if isinstance(giac, str):
        notes.append(giac)
    else:
        agree = same_solutions(answer, giac, x, compare)
        if agree.status is VStatus.FAILED:
            return Verdict(False, (), "", (f"Giac finds another set: {to_latex(giac)}",))
        if agree.status in OK:
            confirmed.append("giac")
            statuses.append(agree.status)
        else:
            notes.append(f"Giac's set {to_latex(giac)} is not shown the same ({agree.method})")
    if not confirmed:
        return Verdict(False, (), "", tuple(notes))
    status = f"{weakest(statuses).value}: {'+'.join(confirmed)}"
    return Verdict(True, tuple(confirmed), status, tuple(notes))


# -- oracles -------------------------------------------------------------------------------
def ask_sympy(goal: Expr, x: Sym) -> Expr | str:
    """SymPy's answer ``x \\in S``, or why there is none."""
    try:
        found = solve_real(goal, x, SYMPY_SECONDS)
    except OracleTimeoutError:
        return "SymPy: no answer in time"
    except (OracleError, ValueError, TypeError, NotImplementedError) as err:
        return f"SymPy: {err}"[:160]
    if not is_set_answer(found, x):
        return f"SymPy's answer is not a set of intervals: {to_latex(found)}"
    return found


def giac_call(goal: Expr, x: Sym) -> str:
    """``solve(…)`` for Giac (a chain as the list of its inequalities)."""
    printer = GiacPrinter({x: GIAC_NAME})
    items = goal.items if isinstance(goal, And) else (goal,)
    sent: list[str] = []
    for item in items:
        sign = RELATIONS.get(type(item))
        if sign is None:
            raise PrintError(f"Giac is not asked about {type(item).__name__}")
        assert isinstance(item, (Lt, Le, Gt, Ge))
        sent.append(f"({printer.print(item.lhs)}){sign}({printer.print(item.rhs)})")
    whole = sent[0] if len(sent) == 1 else "[" + ",".join(sent) + "]"
    return f"solve({whole},{GIAC_NAME})"


def ask_giac(goal: Expr, x: Sym) -> Expr | str:
    """Giac's set as a statement, or why there is none."""
    engine = giac_engine()
    if engine.spec.executable() is None:
        return "Giac is not installed"
    try:
        call = giac_call(goal, x)
    except PrintError as err:
        return f"Giac: {err}"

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

    try:
        proc = engine.pool.acquire(time.monotonic() + START_SECONDS)
    except ProcessError as err:
        return f"Giac: {err}"[:160]
    recycle = True
    try:
        markers, text = proc.run(script, time.monotonic() + GIAC_SECONDS)
        recycle = False
    except ProcessError as err:
        return f"Giac: {err}"[:160]
    finally:
        engine.pool.release(proc, recycle=recycle)
    answer = payload(markers, text, "a")
    if answer is None or answer == "!error":
        return "Giac gives no answer"
    try:
        return read_giac_set(answer, x)
    except ReadError as err:
        return f"Giac: {err.detail}"[:160]
    except ValueError as err:
        return f"Giac: {err}"[:160]


def read_giac_set(text: str, x: Sym) -> Expr:
    """``list[a, x<b, ((x>c) and (x<=d))]`` as a statement (``ValueError``
    when it is not one)."""
    whole = text.strip().removeprefix("list")
    if not (whole.startswith("[") and whole.endswith("]")):
        raise ValueError(f"the answer is not a list: {text[:80]}")
    items = split_top_level(whole[1:-1])
    if items == [GIAC_NAME]:
        return In(x, REALS)
    pieces: list[Expr] = []
    for item in items:
        parts = [_relation(p, x) for p in _split_and(_unwrap(item))]
        pieces.append(parts[0] if len(parts) == 1 else And(tuple(parts)))
    return statement(pieces, x)


def _unwrap(text: str) -> str:
    """Without the brackets around the whole text."""
    text = text.strip()
    while text.startswith("(") and _closing(text, 0) == len(text) - 1:
        text = text[1:-1].strip()
    return text


def _closing(text: str, start: int) -> int:
    depth = 0
    for i in range(start, len(text)):
        if text[i] in "([":
            depth += 1
        elif text[i] in ")]":
            depth -= 1
            if depth == 0:
                return i
    return -1


def _top_level(text: str) -> Iterator[tuple[int, str]]:
    """Positions and characters outside brackets."""
    depth = 0
    for i, ch in enumerate(text):
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        elif depth == 0:
            yield i, ch


def _split_and(text: str) -> list[str]:
    parts: list[str] = []
    start = 0
    for i, _ in _top_level(text):
        if i >= start and text.startswith(" and ", i):
            parts.append(_unwrap(text[start:i]))
            start = i + len(" and ")
    parts.append(_unwrap(text[start:]))
    return parts


def _relation(text: str, x: Sym) -> Expr:
    """``x < a``, ``a <= x``, … or a number ``a`` (``x = a``)."""
    reader = giac_engine().reader({x: GIAC_NAME})
    for i, _ in _top_level(text):
        for sign, kind in GIAC_SIGNS:
            if text.startswith(sign, i):
                left = _value(reader.read(text[:i]), x)
                right = _value(reader.read(text[i + len(sign) :]), x)
                if left == x and x not in right.free_symbols():
                    return kind(x, right)
                if right == x and x not in left.free_symbols():
                    return kind(left, x)
                raise ValueError(f"not a bound of x: {text[:80]}")
    if "rootof" in text:
        raise ValueError("Giac answers with rootof")
    v = _value(reader.read(text), x)
    if x in v.free_symbols():
        raise ValueError(f"not a number: {text[:80]}")
    return Eq(x, v)


def _value(v: Expr, x: Sym) -> Expr:
    if any(isinstance(n, Dec) for _, n in v.walk()):
        raise ValueError(f"not an exact number: {to_latex(v)}")
    if v != x and x in v.free_symbols():
        raise ValueError(f"not a number: {to_latex(v)}")
    return v


# -- solving and checking one problem -------------------------------------------------------
def solve_problem(p: Problem) -> Outcome:
    """Ask both oracles and accept SymPy's set if the checks pass it."""
    goal, x = read_inequality(p.latex)
    found = ask_sympy(goal, x)
    if isinstance(found, str):
        return Outcome(p.id, False, notes=[found])
    pieces = stored_pieces(found, x)
    if isinstance(pieces, str):
        return Outcome(p.id, False, notes=[pieces])
    giac = _giac_or_why(goal, x)
    verdict = verify_set(goal, x, found, giac)
    return Outcome(
        p.id,
        verdict.ok,
        pieces=pieces,
        all_real=pieces is None,
        confirmed_by=verdict.confirmed_by,
        notes=list(verdict.notes),
        status=verdict.status,
    )


def _giac_or_why(goal: Expr, x: Sym) -> Expr | str:
    if any(isinstance(n, Ne) for _, n in goal.walk()):
        return "Giac not asked (it answers [] for ≠)"
    return ask_giac(goal, x)


def check_problem(p: Problem) -> Outcome:
    """Verify a stored set: test numbers, then the certificate, or Giac
    again when the set was confirmed by Giac alone."""
    if p.pieces is None and not p.all_real:
        return Outcome(p.id, False, notes=["no stored set"])
    goal, x = read_inequality(p.latex)
    pieces = None if p.all_real else [parse_latex(v).expr for v in p.pieces or ()]
    found = statement(pieces, x)
    giac: Expr | str = "Giac not asked"
    if "certificate" not in p.confirmed_by:
        giac = _giac_or_why(goal, x)
    verdict = verify_set(goal, x, found, giac)
    needed = ("certificate",) if "certificate" in p.confirmed_by else p.confirmed_by
    ok = verdict.ok and bool(needed) and all(c in verdict.confirmed_by for c in needed)
    return Outcome(
        p.id,
        ok,
        pieces=p.pieces,
        all_real=p.all_real,
        confirmed_by=p.confirmed_by,
        notes=list(verdict.notes),
        status=verdict.status,
    )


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
                if (p.pieces is not None or p.all_real) and not recompute:
                    out = check_problem(p)
                    out.kept = out.ok
                if not out.ok:
                    out = solve_problem(p)
    except OracleTimeoutError:
        out = Outcome(p.id, False, notes=[f"no result within {PROBLEM_SECONDS:g} s"])
    except (ParseError, RouteError, ValueError, TypeError, ArithmeticError, RecursionError) as err:
        out = Outcome(p.id, False, notes=[f"{type(err).__name__}: {err}"])
    out.seconds = time.monotonic() - t0
    return out


# -- writing the TOML file ---------------------------------------------------------------------
_MANAGED_KEYS = ("oracle", "oracle_set", "oracle_all_real", "confirmed_by")


def managed_lines(out: Outcome) -> list[str]:
    """The managed keys of an accepted outcome, in a fixed order."""
    lines = ['oracle = "sympy"']
    if out.all_real:
        lines.append("oracle_all_real = true")
    else:
        lines.append("oracle_set = [" + ", ".join(map(toml_string, out.pieces or ())) + "]")
    lines.append("confirmed_by = [" + ", ".join(f'"{c}"' for c in out.confirmed_by) + "]")
    return lines


def write_back(path: Path, outcomes: dict[str, Outcome]) -> int:
    """Replace the managed keys of every problem with an accepted set;
    returns the number of problems whose stored text changed."""
    lines = path.read_text("utf-8").splitlines()
    starts = [i for i, ln in enumerate(lines) if ln.strip() == "[[problem]]"]
    blocks = list(zip(starts, [*starts[1:], len(lines)], strict=True))
    changed = 0
    for start, end in reversed(blocks):
        block = lines[start:end]
        pid = next((m.group(1) for ln in block if (m := re.match(r'id\s*=\s*"([^"]+)"', ln))), "")
        out = outcomes.get(pid)
        if out is None or not out.ok:
            continue
        kept = [ln for ln in block if not any(re.match(rf"{k}\s*=", ln) for k in _MANAGED_KEYS)]
        last = max(i for i, ln in enumerate(kept) if ln.strip() and not ln.startswith("#"))
        updated = kept[: last + 1] + managed_lines(out) + kept[last + 1 :]
        if updated != block:
            changed += 1
        lines[start:end] = updated
    path.write_text("\n".join(lines) + "\n", "utf-8")
    return changed


# -- report ------------------------------------------------------------------------------------
def kind(o: Outcome) -> str:
    if o.all_real:
        return "all real"
    n = len(o.pieces or ())
    return "none" if n == 0 else ("1 piece" if n == 1 else f"{n} pieces")


def summary(
    problems: Sequence[Problem], outcomes: Sequence[Outcome], seconds: float, check: bool
) -> str:
    """A plain-text summary: counts, confirmations, kinds of sets, failures."""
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
    confirmations = Counter("+".join(o.confirmed_by) for o in ok)
    kinds = Counter(kind(o) for o in ok)
    statuses = Counter(o.status.split(":")[0] for o in ok)
    lines.append("confirmed by: " + ", ".join(f"{k} {v}" for k, v in sorted(confirmations.items())))
    lines.append("sets: " + ", ".join(f"{k} {v}" for k, v in sorted(kinds.items())))
    lines.append("verification: " + ", ".join(f"{k} {v}" for k, v in sorted(statuses.items())))
    if check:
        lines.append(f"checked stored sets: {len(outcomes)}")
    else:
        kept = sum(o.kept for o in outcomes)
        lines.append(f"kept stored sets: {kept}; asked the oracles: {len(outcomes) - kept}")
    failures = [o for o in outcomes if not o.ok]
    lines.append(f"failures: {len(failures)}")
    lines.extend(f"  {o.id}: {'; '.join(o.notes) or o.status}" for o in failures)
    slow = sorted(outcomes, key=lambda o: -o.seconds)[:5]
    lines.append("slowest: " + ", ".join(f"{o.id} {o.seconds:.1f} s" for o in slow))
    lines.append(f"wall time: {seconds:.1f} s")
    return "\n".join(lines)


def _row(name: str, c: Counter[str]) -> str:
    return (
        f"{name:<19}{c['total']:>6}{c['easy']:>6}{c['medium']:>7}{c['hard']:>5}"
        f"{c['ok']:>5}{c['fail']:>5}"
    )


def markdown(problems: Sequence[Problem], outcomes: Sequence[Outcome]) -> str:
    """A Markdown table for the corpus notes: how each category's sets were
    confirmed and what they hold."""
    by_id = {o.id: o for o in outcomes}
    rows: dict[str, Counter[str]] = {}
    for p in problems:
        o = by_id[p.id]
        c = rows.setdefault(p.category, Counter())
        c["problems"] += 1
        for how in o.confirmed_by if o.ok else ("dropped",):
            c[how] += 1
        if o.ok:
            c["set:" + kind(o)] += 1
    sets = sorted(
        {k for c in rows.values() for k in c if k.startswith("set:")},
        key=lambda k: (k != "set:none", k == "set:all real", k),
    )
    cols = ["problems", "certificate", "giac", "dropped", *sets]
    names = [c.removeprefix("set:") for c in cols]
    out = ["| category | " + " | ".join(names) + " |", "|---|" + "---:|" * len(cols)]
    for cat, c in rows.items():
        out.append(f"| {cat} | " + " | ".join(str(c[k]) for k in cols) + " |")
    return "\n".join(out)


# -- main -------------------------------------------------------------------------------------
def ensure_hash_seed() -> None:
    """Re-execute with ``PYTHONHASHSEED=0``: SymPy's output (and so the
    stored sets) depends on string hashing."""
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
            close_giac()
        return
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        yield from pool.map(work, tasks, chunksize=1)


def main(argv: Sequence[str] | None = None) -> int:
    """Command-line entry point."""
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument("corpus", nargs="?", type=Path, default=DEFAULT_CORPUS)
    parser.add_argument("--check", action="store_true", help="only verify the stored sets")
    parser.add_argument("--recompute", action="store_true", help="ask the oracles again")
    parser.add_argument("--only", default="", help="comma-separated problem ids")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--markdown", action="store_true", help="print the category table too")
    parser.add_argument("--quiet", action="store_true", help="no per-problem lines")
    args = parser.parse_args(argv)
    ensure_hash_seed()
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
            what = "x in R" if out.all_real else " or ".join(out.pieces or ()) or "none"
            detail = out.status if out.ok else "; ".join(out.notes)
            print(f"{mark} {out.id:<8} {out.seconds:5.1f}s  {what}  [{detail}]", flush=True)
    if not args.check:
        changed = write_back(args.corpus, {o.id: o for o in outcomes})
        print(f"wrote {args.corpus} ({changed} problem(s) changed)")
    print(summary(problems, outcomes, time.monotonic() - t0, args.check))
    if args.markdown:
        print(markdown(problems, outcomes))
    return 0 if all(o.ok for o in outcomes) else 1


if __name__ == "__main__":
    sys.exit(main())
