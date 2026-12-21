r"""Oracle answers for the equation corpus (work package P4.2, docs/12 §4).

A development tool, not engine code. For every problem of an equation corpus
(``tests/corpora/equations_v1.toml``) it

1. parses the LaTeX with :func:`incal.parse.parse_latex` and routes it with
   task ``solve`` (:func:`incal.router.route`): an equation in one unknown;
2. asks SymPy for the real solutions (:func:`incal.oracle.solve_real`:
   ``solveset`` over the reals) and Giac (``solve(lhs=rhs, x)``, whose
   answers are real by default) through a warm Giac process of
   :mod:`incal.oracle.engines`. Giac's list is read with incal's own
   grammar (:mod:`incal.oracle.engines.syntax`); ``[x]`` (the unknown
   itself) means every real number, ``[]`` no solution; an answer with
   floating-point numbers or a ``rootof`` is no answer;
3. accepts SymPy's set, in the form that is stored (each value printed with
   :func:`incal.present.latex.to_latex` and parsed back), only when incal's
   verifier passes it (``passed`` or ``numeric``):

   * every value satisfies the equation: the difference of the two sides
     at the value is zero (exact arithmetic, or 50 digits and SymPy's
     symbolic zero test); and
   * the set is confirmed complete in at least one of two ways
     (``confirmed_by``): ``certificate``, the same-solutions verifier
     (:func:`incal.verify.relations.same_solutions`) proves the equation
     and the set equivalent (Sturm's count for a polynomial with rational
     coefficients, linear equations, powers of a number); ``giac``, Giac's
     set is the same set (the same verifier, value by value);

   and no check fails: a failed certificate, or a Giac set that the
   verifier shows to differ, drops the problem;
4. writes ``oracle``, ``oracle_values`` (or ``oracle_all_real``) and
   ``confirmed_by`` back into the TOML file, next to the problem's other
   keys.

SymPy's families (``x = a + p k`` for every integer ``k``, from
trigonometric equations) are stored as ``oracle_families``: pairs
``[a, p]`` beside the values. Giac is then asked for all of its periodic
solutions (``all_trig_solutions``), and the verifier compares the two as
residues modulo a common period. Condition sets, intervals and roots SymPy
cannot write in radicals are not stored.

Problems that already store a verified set keep it (``--recompute`` asks the
oracles again). ``--check`` only verifies what is stored (substitution, and
the certificate or Giac again) and exits with status 1 on any problem
without a verified set.

Engine output is read with incal's own grammar into IR, never with
``eval``/``sympify``/``parse_expr``, and nothing is accepted before the
verifier passes it. Runs are deterministic: the tool re-executes itself with
``PYTHONHASHSEED=0`` (SymPy's output order depends on string hashing), works
in file order and writes the file in file order.

Usage (from ``engine/``)::

    python tools/equation_corpus_check.py [CORPUS] [--check] [--jobs N]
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
from collections.abc import Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

from incal.core.steps import Verification, VStatus
from incal.ir.build import mul
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    Apply,
    Dec,
    Domain,
    Eq,
    Expr,
    In,
    Int,
    Or,
    Sym,
)
from incal.ir.subst import substitute
from incal.oracle import OracleError, OracleTimeoutError, solve_real, symbolic_equal, time_limit
from incal.oracle.engines.base import PrintError
from incal.oracle.engines.giac import GiacEngine, GiacPrinter
from incal.oracle.engines.process import Markers, ProcessError, payload
from incal.oracle.engines.syntax import ReadError
from incal.parse import ParseError, parse_latex
from incal.present.latex import to_latex
from incal.router import RouteError, route
from incal.verify import equivalent
from incal.verify.relations import difference, same_solutions, solution_families

DEFAULT_CORPUS = Path(__file__).resolve().parents[1] / "tests" / "corpora" / "equations_v1.toml"
SYMPY_SECONDS = 30.0
"""SymPy's time for one ``solveset``."""
GIAC_SECONDS = 30.0
"""Giac's time for one ``solve`` (after its process has started)."""
START_SECONDS = 60.0
"""Time for a Giac process to start."""
SYMBOLIC_SECONDS = 10.0
"""Time for one symbolic zero test."""
PROBLEM_SECONDS = 300.0
"""Time for one whole problem."""
OK = (VStatus.PASSED, VStatus.NUMERIC)
GIAC_NAME = "incalr0"
"""The unknown's name in Giac requests."""
K = Sym("k", Domain.INTEGER)
"""The integer of a family of solutions."""
GIAC_K = "incalk0"
"""Its name in Giac's answers (Giac calls it ``n_1``, ``n_2``, …)."""

Family = tuple[str, str]


# -- problems ------------------------------------------------------------------------------
@dataclass(frozen=True)
class Problem:
    """A corpus problem with whatever reference it stores."""

    id: str
    latex: str
    category: str = ""
    difficulty: str = ""
    oracle: str | None = None
    values: tuple[str, ...] | None = None
    all_real: bool = False
    confirmed_by: tuple[str, ...] = ()
    families: tuple[Family, ...] = ()


@dataclass
class Outcome:
    """What the tool decided for one problem."""

    id: str
    ok: bool
    values: tuple[str, ...] | None = None
    """The stored values (``None`` with ``all_real``)."""
    all_real: bool = False
    confirmed_by: tuple[str, ...] = ()
    families: tuple[Family, ...] = ()
    """The stored families ``(a, p)``: ``x = a + p k``."""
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
        values = raw.get("oracle_values")
        out.append(
            Problem(
                id=str(raw["id"]),
                latex=str(raw["latex"]),
                category=str(raw.get("category", "")),
                difficulty=str(raw.get("difficulty", "")),
                oracle=raw.get("oracle"),
                values=None if values is None else tuple(str(v) for v in values),
                all_real=bool(raw.get("oracle_all_real", False)),
                confirmed_by=tuple(str(s) for s in raw.get("confirmed_by", ())),
                families=tuple((str(a), str(q)) for a, q in raw.get("oracle_families", ())),
            )
        )
    return out


def read_equation(latex: str) -> tuple[Eq, Sym]:
    """The equation and its unknown, as the pipeline routes task ``solve``."""
    problem = route(parse_latex(latex).expr, "solve")
    if not isinstance(problem.goal, Eq) or problem.variable is None:
        raise ValueError("not an equation in one unknown")
    return problem.goal, problem.variable


def solution_set(
    values: Sequence[Expr] | None, x: Sym, families: Sequence[tuple[Expr, Expr]] = ()
) -> Expr:
    """The solved statement of ``values`` and ``families`` (``None``:
    every real number)."""
    if values is None:
        return In(x, REALS)
    cases = (*(Eq(x, v) for v in values), *(Eq(x, family(a, q)) for a, q in families))
    if not cases:
        return In(x, EMPTY_SET)
    return cases[0] if len(cases) == 1 else Or(cases)


def family(a: Expr, q: Expr) -> Expr:
    """``a + q k``."""
    return Add((a, mul(q, K)))


# -- verification ----------------------------------------------------------------------
def timed_symbolic(a: Expr, b: Expr) -> bool | None:
    """The oracle's symbolic zero test with a time limit (``None`` on timeout)."""
    try:
        with time_limit(SYMBOLIC_SECONDS):
            return symbolic_equal(a, b)
    except OracleError:
        return None


def compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    """The comparison the pipeline uses for equations."""
    return equivalent(a, b, timed_symbolic, where)


def stored_form(value: Expr) -> tuple[str, Expr] | None:
    """The value's LaTeX and its parse (what ``--check`` will read), or
    ``None`` when the printed form does not parse back to the same value."""
    latex = to_latex(value)
    try:
        back = parse_latex(latex).expr
    except ParseError:
        return None
    if compare(value, back, ()).status is not VStatus.PASSED:
        return None
    return latex, back


def weakest(statuses: Sequence[VStatus]) -> VStatus:
    order = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
    return min(statuses, key=order.index, default=VStatus.PASSED)


@dataclass(frozen=True)
class Verdict:
    """incal's checks of a candidate set."""

    ok: bool
    confirmed_by: tuple[str, ...]
    status: str
    notes: tuple[str, ...]


def verify_set(goal: Eq, x: Sym, found: Expr, giac: Expr | str) -> Verdict:
    """Substitution, the certificate and agreement with Giac (module doc, 3.)."""
    notes: list[str] = []
    read = solution_families(found, x)
    values = None if read is None else [*read[0], *(family(a, q) for a, q in read[1])]
    statuses: list[VStatus] = []
    diff = difference(goal)
    for v in values or ():
        check = compare(substitute(diff, {x: v}), Int(0), ())
        if check.status not in OK:
            return Verdict(
                False, (), "", (f"{to_latex(v)} is not shown to solve it: {check.method}",)
            )
        statuses.append(check.status)
    confirmed: list[str] = []
    cert = same_solutions(goal, found, x, compare)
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
        agree = same_solutions(found, giac, x, compare)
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
def ask_sympy(goal: Eq, x: Sym) -> Expr | str:
    """SymPy's solved statement, or why there is none."""
    try:
        found = solve_real(goal, x, SYMPY_SECONDS)
    except OracleTimeoutError:
        return "SymPy: no answer in time"
    except (OracleError, ValueError, TypeError, NotImplementedError) as err:
        return f"SymPy: {err}"[:160]
    if solution_families(found, x) is None and found != In(x, REALS):
        return f"SymPy's answer is not a set of values: {to_latex(found)}"
    return found


_GIAC: list[GiacEngine] = []
"""The Giac engine of this process (started on first use)."""


def giac_engine() -> GiacEngine:
    if not _GIAC:
        multiprocessing.util.Finalize(None, close_giac, exitpriority=10)
        _GIAC.append(GiacEngine(start_seconds=START_SECONDS))
    return _GIAC[0]


def close_giac() -> None:
    for running in _GIAC:
        running.close()
    _GIAC.clear()


def ask_giac(goal: Eq, x: Sym) -> Expr | str:
    """Giac's set as a solved statement, or why there is none."""
    engine = giac_engine()
    if engine.spec.executable() is None:
        return "Giac is not installed"
    names = {x: GIAC_NAME}
    printer = GiacPrinter(names)
    try:
        call = f"solve({printer.print(goal.lhs)}={printer.print(goal.rhs)},{GIAC_NAME})"
    except PrintError as err:
        return f"Giac: {err}"
    periodic = any(isinstance(n, Apply) and n.fn in TRIG for _, n in goal.walk())

    def script(m: Markers) -> str:
        head, n = m.head, m.nonce
        pre, suf = f'"{head}"+"{n}:"', f'":{n}>>"'
        setting = f"all_trig_solutions:={int(periodic)}:;"
        return "\n".join(
            [
                f'print("{head}"+"{n}:begin>>"):;',
                setting,
                f"try {{ incalq{n}:={call}; incals{n}:=string(incalq{n}); }} "
                f'catch(incale{n}) {{ incals{n}:="!error"; print(incale{n}); }}:;',
                "all_trig_solutions:=0:;",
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
    return read_giac_list(answer, x, engine)


def read_giac_list(text: str, x: Sym, engine: GiacEngine) -> Expr | str:
    """``list[a,b]`` or ``[a,b]`` as a solved statement."""
    whole = text.strip().removeprefix("list")
    if not (whole.startswith("[") and whole.endswith("]")):
        return f"Giac's answer is not a list: {text[:80]}"
    items = split_top_level(whole[1:-1])
    if items == [GIAC_NAME]:
        return In(x, REALS)
    reader = engine.reader({x: GIAC_NAME, K: GIAC_K})
    values: list[Expr] = []
    for item in items:
        if "rootof" in item:
            return "Giac answers with rootof"
        try:
            v = reader.read(re.sub(r"\bn_\d+\b", GIAC_K, item))
        except ReadError as err:
            return f"Giac: {err.detail}"[:160]
        if x in v.free_symbols() or any(isinstance(n, Dec) for _, n in v.walk()):
            return f"Giac's value {item[:60]} is not an exact number"
        if any(isinstance(n, Apply) and n.fn in ("re", "im", "conj") for _, n in v.walk()):
            return f"Giac's value {item[:60]} is not a plain real number"
        values.append(v)
    statement = solution_set(values, x)
    if solution_families(statement, x) is None:
        return f"Giac's answer is not a list of values and families: {text[:80]}"
    return statement


def split_top_level(text: str) -> list[str]:
    """Split at commas outside brackets."""
    if not text.strip():
        return []
    parts: list[str] = []
    depth, start = 0, 0
    for i, ch in enumerate(text):
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append(text[start:i].strip())
            start = i + 1
    parts.append(text[start:].strip())
    return parts


TRIG = ("sin", "cos", "tan", "cot", "sec", "csc")


# -- solving and checking one problem -------------------------------------------------------
def solve_problem(p: Problem) -> Outcome:
    """Ask both oracles and accept SymPy's set if the checks pass it."""
    goal, x = read_equation(p.latex)
    found = ask_sympy(goal, x)
    if isinstance(found, str):
        return Outcome(p.id, False, notes=[found])
    read = solution_families(found, x)
    stored: list[str] = []
    families: list[Family] = []
    for v in read[0] if read is not None else ():
        form = stored_form(v)
        if form is None:
            return Outcome(p.id, False, notes=[f"{to_latex(v)} does not read back"])
        stored.append(form[0])
    for a, q in read[1] if read is not None else ():
        start, period = stored_form(a), stored_form(q)
        if start is None or period is None:
            return Outcome(p.id, False, notes=[f"{to_latex(family(a, q))} does not read back"])
        families.append((start[0], period[0]))
    giac = ask_giac(goal, x)
    verdict = verify_set(goal, x, found, giac)
    return Outcome(
        p.id,
        verdict.ok,
        values=None if read is None else tuple(stored),
        all_real=read is None,
        confirmed_by=verdict.confirmed_by,
        notes=list(verdict.notes),
        status=verdict.status,
        families=tuple(families),
    )


def check_problem(p: Problem) -> Outcome:
    """Verify a stored set: substitution, then the certificate, or Giac
    again when the set was confirmed by Giac alone."""
    if p.values is None and not p.all_real:
        return Outcome(p.id, False, notes=["no stored set"])
    goal, x = read_equation(p.latex)
    values = None if p.all_real else [parse_latex(v).expr for v in p.values or ()]
    families = [(parse_latex(a).expr, parse_latex(q).expr) for a, q in p.families]
    found = solution_set(values, x, families)
    giac: Expr | str = "Giac not asked"
    if "certificate" not in p.confirmed_by:
        giac = ask_giac(goal, x)
    verdict = verify_set(goal, x, found, giac)
    needed = ("certificate",) if "certificate" in p.confirmed_by else p.confirmed_by
    ok = verdict.ok and bool(needed) and all(c in verdict.confirmed_by for c in needed)
    return Outcome(
        p.id,
        ok,
        values=p.values,
        all_real=p.all_real,
        confirmed_by=p.confirmed_by,
        notes=list(verdict.notes),
        status=verdict.status,
        families=p.families,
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
                if (p.values is not None or p.all_real) and not recompute:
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
_MANAGED_KEYS = ("oracle", "oracle_values", "oracle_all_real", "oracle_families", "confirmed_by")


def toml_string(s: str) -> str:
    """A TOML literal string when possible (LaTeX keeps single backslashes)."""
    if "'" not in s and "\n" not in s:
        return f"'{s}'"
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def managed_lines(out: Outcome) -> list[str]:
    """The managed keys of an accepted outcome, in a fixed order."""
    lines = ['oracle = "sympy"']
    if out.all_real:
        lines.append("oracle_all_real = true")
    else:
        lines.append("oracle_values = [" + ", ".join(map(toml_string, out.values or ())) + "]")
    if out.families:
        pairs = (f"[{toml_string(a)}, {toml_string(q)}]" for a, q in out.families)
        lines.append("oracle_families = [" + ", ".join(pairs) + "]")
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
    n = len(o.values or ())
    if o.families:
        m = len(o.families)
        return f"{m} famil{'y' if m == 1 else 'ies'}" + (f" + {n} values" if n else "")
    return "none" if n == 0 else ("1 value" if n == 1 else f"{n} values")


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
def _ensure_hash_seed() -> None:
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


def versions() -> str:
    """The oracles' versions (starts Giac once)."""
    from incal.oracle import version as sympy_version  # noqa: PLC0415 - only for --versions

    found = [sympy_version(), giac_engine().version() or "giac (not installed)"]
    close_giac()
    return ", ".join(found)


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
            what = "x in R" if out.all_real else "{" + ", ".join(out.values or ()) + "}"
            if out.families:
                what += " + " + ", ".join(f"{a} + ({q})k" for a, q in out.families)
            detail = out.status if out.ok else "; ".join(out.notes)
            print(f"{mark} {out.id:<8} {out.seconds:5.1f}s  {what}  [{detail}]", flush=True)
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
