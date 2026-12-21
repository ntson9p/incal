r"""Oracle answers for the system corpus (work package P4.7, docs/12 §4).

A development tool, not engine code. For every problem of a system corpus
(``tests/corpora/systems_v1.toml``) it

1. parses the LaTeX with :func:`incal.parse.parse_latex` and routes it with
   task ``solve`` (:func:`incal.router.route`): a system of equations, with
   its unknowns in the router's order;
2. asks SymPy for the real solutions (:func:`incal.oracle.solve_system`:
   ``linsolve`` for a linear system, its free unknowns the later ones;
   ``solve`` over real symbols otherwise) and Giac
   (``solve([e1, e2, …], [x, y, …])``) through a warm Giac process of
   :mod:`incal.oracle.engines`. Giac answers with a list of points, each a
   list of values in the unknowns' order; a value that is its own unknown
   marks that unknown free, and ``[]`` means no solution. Each value is
   read with incal's own grammar (:mod:`incal.oracle.engines.syntax`); a
   floating-point number, a ``rootof`` or a value with ``re``/``im`` is no
   answer;
3. accepts SymPy's solutions, in the form that is stored (each equation
   ``u = value`` printed with :func:`incal.present.latex.to_latex` and
   parsed back; a free unknown is left out), only when

   * every solution satisfies every equation of the system: the
     difference of the sides is shown to be 0 (an identity in the free
     unknowns), and both sides have a real value at the solution (at 50
     digits, the free unknowns at sample numbers); and
   * it is confirmed in at least one of two ways (``confirmed_by``):
     ``certificate``, incal's system certificates
     (:func:`incal.verify.systems.same_system_solutions`; exact for linear
     systems) prove the system and the solutions equivalent; ``giac``,
     Giac's solutions are the same (the same verifier);

   and no check fails: a solution that does not satisfy an equation, a
   failed certificate, or Giac solutions that the verifier shows to
   differ, drops the problem;
4. writes ``oracle``, ``oracle_solutions`` (each solution as its list of
   equations; ``[]`` when there is none) and ``confirmed_by`` back into the
   TOML file, next to the problem's other keys.

Problems that already store verified solutions keep them (``--recompute``
asks the oracles again). ``--check`` only verifies what is stored (the
solutions satisfy the system, and the certificate or Giac again) and
exits with status 1 on any problem without verified solutions.

Engine output is read with incal's own grammar into IR, never with
``eval``/``sympify``/``parse_expr``, and nothing is accepted before the
verifier passes it. Runs are deterministic: the tool re-executes itself with
``PYTHONHASHSEED=0``, works in file order and writes the file in file order.

Usage (from ``engine/``)::

    python tools/system_corpus_check.py [CORPUS] [--check] [--jobs N]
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

import mpmath
from equation_corpus_check import (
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
from incal.corpus import reference_solutions
from incal.ir.build import system_answer
from incal.ir.nodes import And, Apply, Dec, Eq, Expr, Int, Rat, Sym
from incal.ir.subst import substitute
from incal.oracle import OracleError, OracleTimeoutError, solve_system, time_limit
from incal.oracle.engines.base import PrintError
from incal.oracle.engines.giac import GiacPrinter
from incal.oracle.engines.process import Markers, ProcessError, payload
from incal.oracle.engines.syntax import ReadError
from incal.parse import ParseError, parse_latex
from incal.present.latex import to_latex
from incal.router import RouteError, route
from incal.verify.evaluate import mp_value
from incal.verify.relations import difference
from incal.verify.systems import same_system_solutions, system_points

DEFAULT_CORPUS = Path(__file__).resolve().parents[1] / "tests" / "corpora" / "systems_v1.toml"
SYMPY_SECONDS = 60.0
"""SymPy's time for one system."""
PROBLEM_SECONDS = 300.0
"""Time for one whole problem."""
DPS = 50
"""Digits for the check that both sides have a real value."""
SAMPLES = (Rat(3, 7), Rat(-5, 3))
"""The values given to free unknowns for that check."""


# -- problems ------------------------------------------------------------------------------
@dataclass(frozen=True)
class Problem:
    """A corpus problem with whatever reference it stores."""

    id: str
    latex: str
    category: str = ""
    difficulty: str = ""
    oracle: str | None = None
    solutions: tuple[tuple[str, ...], ...] | None = None
    confirmed_by: tuple[str, ...] = ()


@dataclass
class Outcome:
    """What the tool decided for one problem."""

    id: str
    ok: bool
    solutions: tuple[tuple[str, ...], ...] | None = None
    free: int = 0
    """How many unknowns are free (0 for a finite list of solutions)."""
    confirmed_by: tuple[str, ...] = ()
    notes: list[str] = field(default_factory=list)
    status: str = ""
    """The weakest verification status of the accepted solutions and how."""
    kept: bool = False
    seconds: float = 0.0


def load_problems(path: Path) -> list[Problem]:
    """The problems of a corpus file, in file order."""
    data = tomllib.loads(path.read_text("utf-8"))
    out: list[Problem] = []
    for raw in data.get("problem", []):
        solutions = raw.get("oracle_solutions")
        out.append(
            Problem(
                id=str(raw["id"]),
                latex=str(raw["latex"]),
                category=str(raw.get("category", "")),
                difficulty=str(raw.get("difficulty", "")),
                oracle=raw.get("oracle"),
                solutions=None
                if solutions is None
                else tuple(tuple(str(e) for e in s) for s in solutions),
                confirmed_by=tuple(str(s) for s in raw.get("confirmed_by", ())),
            )
        )
    return out


def read_system(latex: str) -> tuple[Expr, tuple[Sym, ...]]:
    """The system and its unknowns, as the pipeline routes task ``solve``."""
    problem = route(parse_latex(latex).expr, "solve")
    if problem.kind != "system" or not problem.unknowns:
        raise ValueError("not a system of equations")
    return problem.goal, problem.unknowns


def stored_solutions(answer: Expr, unknowns: tuple[Sym, ...]) -> tuple[tuple[str, ...], ...] | str:
    """The solutions of a solved form in LaTeX, each its equations ``u =
    value`` (a free unknown left out), or why they do not read back."""
    points = system_points(answer, unknowns)
    if points is None:
        return f"{to_latex(answer)} is not a list of solutions"
    out: list[tuple[str, ...]] = []
    for point in points:
        equations: list[str] = []
        for u, v in zip(unknowns, point, strict=True):
            if v is None:
                continue
            item = Eq(u, v)
            latex = to_latex(item)
            try:
                back = parse_latex(latex).expr
            except ParseError:
                return f"{latex} does not parse"
            if back != item and (
                not isinstance(back, Eq)
                or back.lhs != u
                or compare(back.rhs, v, ()).status is not VStatus.PASSED
            ):
                return f"{latex} does not read back"
            equations.append(latex)
        out.append(tuple(equations))
    return tuple(out)


def free_count(answer: Expr, unknowns: tuple[Sym, ...]) -> int:
    points = system_points(answer, unknowns) or []
    return max((sum(v is None for v in p) for p in points), default=0)


# -- verification ----------------------------------------------------------------------
@dataclass(frozen=True)
class Verdict:
    """incal's checks of candidate solutions."""

    ok: bool
    confirmed_by: tuple[str, ...]
    status: str
    notes: tuple[str, ...]


def satisfied(goal: Expr, answer: Expr, unknowns: tuple[Sym, ...]) -> list[VStatus] | str:
    """Every solution satisfies every equation (module doc, 3.): the
    statuses of the checks, or why one does not hold."""
    points = system_points(answer, unknowns)
    if points is None:
        return f"{to_latex(answer)} is not a list of solutions"
    equations = goal.items if isinstance(goal, And) else (goal,)
    statuses: list[VStatus] = []
    for point in points:
        mapping: dict[Expr, Expr] = {
            u: v for u, v in zip(unknowns, point, strict=True) if v is not None
        }
        free = [u for u, v in zip(unknowns, point, strict=True) if v is None]
        shown = to_latex(system_answer([point], unknowns))
        for eq in equations:
            if not isinstance(eq, Eq):
                return "not a system of equations"
            check = compare(substitute(difference(eq), mapping), Int(0), ())
            if check.status not in OK:
                return f"{shown} is not shown to satisfy {to_latex(eq)}: {check.method}"
            statuses.append(check.status)
            for sample in SAMPLES:
                numbers: dict[Expr, Expr] = dict.fromkeys(free, sample)
                at = {**{u: substitute(v, numbers) for u, v in mapping.items()}, **numbers}
                if not all(_real(substitute(side, at)) for side in (eq.lhs, eq.rhs)):
                    return f"a side of {to_latex(eq)} has no real value at {shown}"
    return statuses


def _real(e: Expr) -> bool:
    with mpmath.workdps(DPS):
        v = mp_value(e, {})
        if v is None:
            return False
        tol = mpmath.mpf(10) ** (-DPS // 2) * max(1, abs(v))
        return bool(mpmath.isfinite(v)) and abs(mpmath.im(v)) <= tol


def verify_solutions(
    goal: Expr, unknowns: tuple[Sym, ...], found: Expr, giac: Expr | str
) -> Verdict:
    """Substitution, the certificate and agreement with Giac (module doc, 3.)."""
    notes: list[str] = []
    statuses = satisfied(goal, found, unknowns)
    if isinstance(statuses, str):
        return Verdict(False, (), "", (statuses,))
    confirmed: list[str] = []
    cert = same_system_solutions(goal, found, unknowns, compare)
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
        agree = same_system_solutions(found, giac, unknowns, compare)
        if agree.status is VStatus.FAILED:
            return Verdict(False, (), "", (f"Giac finds other solutions: {to_latex(giac)}",))
        if agree.status in OK:
            confirmed.append("giac")
            statuses.append(agree.status)
        else:
            notes.append(f"Giac's {to_latex(giac)} is not shown the same ({agree.method})")
    if not confirmed:
        return Verdict(False, (), "", tuple(notes))
    status = f"{weakest(statuses).value}: {'+'.join(confirmed)}"
    return Verdict(True, tuple(confirmed), status, tuple(notes))


# -- oracles -------------------------------------------------------------------------------
def ask_sympy(goal: Expr, unknowns: tuple[Sym, ...]) -> Expr | str:
    """SymPy's solved form, or why there is none."""
    try:
        return solve_system(goal, unknowns, SYMPY_SECONDS)
    except OracleTimeoutError:
        return "SymPy: no answer in time"
    except (OracleError, ValueError, TypeError, NotImplementedError) as err:
        return f"SymPy: {err}"[:160]


def giac_names(unknowns: tuple[Sym, ...]) -> dict[Sym, str]:
    return {u: f"incalr{i}" for i, u in enumerate(unknowns)}


def giac_call(goal: Expr, unknowns: tuple[Sym, ...]) -> str:
    """``solve([…], […])`` for Giac."""
    names = giac_names(unknowns)
    printer = GiacPrinter(names)
    items = goal.items if isinstance(goal, And) else (goal,)
    sent: list[str] = []
    for item in items:
        if not isinstance(item, Eq):
            raise PrintError(f"Giac is not asked about {type(item).__name__}")
        sent.append(f"({printer.print(item.lhs)})=({printer.print(item.rhs)})")
    return f"solve([{','.join(sent)}],[{','.join(names[u] for u in unknowns)}])"


def ask_giac(goal: Expr, unknowns: tuple[Sym, ...]) -> Expr | str:
    """Giac's solutions as a solved form, or why there are none."""
    engine = giac_engine()
    if engine.spec.executable() is None:
        return "Giac is not installed"
    try:
        call = giac_call(goal, unknowns)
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
        return read_giac_points(answer, unknowns)
    except ReadError as err:
        return f"Giac: {err.detail}"[:160]
    except ValueError as err:
        return f"Giac: {err}"[:160]


def read_giac_points(text: str, unknowns: tuple[Sym, ...]) -> Expr:
    """``list[[a,b],[c,d]]`` as a solved form (``ValueError`` when it is not
    one): a value that is its own unknown marks it free."""
    whole = text.strip().removeprefix("list")
    if not (whole.startswith("[") and whole.endswith("]")):
        raise ValueError(f"the answer is not a list: {text[:80]}")
    reader = giac_engine().reader(giac_names(unknowns))
    points: list[list[Expr | None]] = []
    for written in split_top_level(whole[1:-1]):
        item = written.strip().removeprefix("list")
        if not (item.startswith("[") and item.endswith("]")):
            raise ValueError(f"a solution is not a list: {item[:80]}")
        texts = split_top_level(item[1:-1])
        if len(texts) != len(unknowns):
            raise ValueError(f"a solution has {len(texts)} values: {item[:80]}")
        if "rootof" in item:
            raise ValueError("Giac answers with rootof")
        values = [reader.read(t) for t in texts]
        point: list[Expr | None] = [
            None if v == u else v for u, v in zip(unknowns, values, strict=True)
        ]
        free = {u for u, v in zip(unknowns, point, strict=True) if v is None}
        for v in point:
            if v is None:
                continue
            if any(isinstance(n, Dec) for _, n in v.walk()):
                raise ValueError(f"not an exact number: {to_latex(v)}")
            if any(isinstance(n, Apply) and n.fn in ("re", "im", "conj") for _, n in v.walk()):
                raise ValueError(f"not a plain real number: {to_latex(v)}")
            if not set(v.free_symbols()) <= free:
                raise ValueError(f"a value uses an unknown that is not free: {to_latex(v)}")
        points.append(point)
    return system_answer(points, unknowns)


# -- solving and checking one problem -------------------------------------------------------
def solve_problem(p: Problem) -> Outcome:
    """Ask both oracles and accept SymPy's solutions if the checks pass them."""
    goal, unknowns = read_system(p.latex)
    found = ask_sympy(goal, unknowns)
    if isinstance(found, str):
        return Outcome(p.id, False, notes=[found])
    solutions = stored_solutions(found, unknowns)
    if isinstance(solutions, str):
        return Outcome(p.id, False, notes=[solutions])
    giac = ask_giac(goal, unknowns)
    verdict = verify_solutions(goal, unknowns, found, giac)
    return Outcome(
        p.id,
        verdict.ok,
        solutions=solutions,
        free=free_count(found, unknowns),
        confirmed_by=verdict.confirmed_by,
        notes=list(verdict.notes),
        status=verdict.status,
    )


def check_problem(p: Problem) -> Outcome:
    """Verify stored solutions: substitution, then the certificate, or Giac
    again when the solutions were confirmed by Giac alone."""
    if p.solutions is None:
        return Outcome(p.id, False, notes=["no stored solutions"])
    goal, unknowns = read_system(p.latex)
    found = reference_solutions(p.solutions, unknowns)
    giac: Expr | str = "Giac not asked"
    if "certificate" not in p.confirmed_by:
        giac = ask_giac(goal, unknowns)
    verdict = verify_solutions(goal, unknowns, found, giac)
    needed = ("certificate",) if "certificate" in p.confirmed_by else p.confirmed_by
    ok = verdict.ok and bool(needed) and all(c in verdict.confirmed_by for c in needed)
    return Outcome(
        p.id,
        ok,
        solutions=p.solutions,
        free=free_count(found, unknowns),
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
                if p.solutions is not None and not recompute:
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
_MANAGED_KEYS = ("oracle", "oracle_solutions", "confirmed_by")


def managed_lines(out: Outcome) -> list[str]:
    """The managed keys of an accepted outcome, in a fixed order."""
    solutions = ", ".join("[" + ", ".join(map(toml_string, s)) + "]" for s in out.solutions or ())
    return [
        'oracle = "sympy"',
        f"oracle_solutions = [{solutions}]",
        "confirmed_by = [" + ", ".join(f'"{c}"' for c in out.confirmed_by) + "]",
    ]


def write_back(path: Path, outcomes: dict[str, Outcome]) -> int:
    """Replace the managed keys of every problem with accepted solutions;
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
    if o.free:
        return "free unknowns"
    n = len(o.solutions or ())
    return "none" if n == 0 else ("1 solution" if n == 1 else f"{n} solutions")


def summary(
    problems: Sequence[Problem], outcomes: Sequence[Outcome], seconds: float, check: bool
) -> str:
    """A plain-text summary: counts, confirmations, kinds of answers, failures."""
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
    lines.append("answers: " + ", ".join(f"{k} {v}" for k, v in sorted(kinds.items())))
    lines.append("verification: " + ", ".join(f"{k} {v}" for k, v in sorted(statuses.items())))
    if check:
        lines.append(f"checked stored solutions: {len(outcomes)}")
    else:
        kept = sum(o.kept for o in outcomes)
        lines.append(f"kept stored solutions: {kept}; asked the oracles: {len(outcomes) - kept}")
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
    """A Markdown table for the corpus notes: how each category's solutions
    were confirmed and what they are."""
    by_id = {o.id: o for o in outcomes}
    rows: dict[str, Counter[str]] = {}
    for p in problems:
        o = by_id[p.id]
        c = rows.setdefault(p.category, Counter())
        c["problems"] += 1
        for how in o.confirmed_by if o.ok else ("dropped",):
            c[how] += 1
        if o.ok:
            c["kind:" + kind(o)] += 1
    kinds = sorted(
        {k for c in rows.values() for k in c if k.startswith("kind:")},
        key=lambda k: (k != "kind:none", k == "kind:free unknowns", k),
    )
    cols = ["problems", "certificate", "giac", "dropped", *kinds]
    names = [c.removeprefix("kind:") for c in cols]
    out = ["| category | " + " | ".join(names) + " |", "|---|" + "---:|" * len(cols)]
    for cat, c in rows.items():
        out.append(f"| {cat} | " + " | ".join(str(c[k]) for k in cols) + " |")
    return "\n".join(out)


# -- main -------------------------------------------------------------------------------------
def ensure_hash_seed() -> None:
    """Re-execute with ``PYTHONHASHSEED=0``: SymPy's output (and so the
    stored solutions) depends on string hashing."""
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
    parser.add_argument("--check", action="store_true", help="only verify the stored solutions")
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
            what = " or ".join("(" + ", ".join(s) + ")" for s in out.solutions or ()) or "none"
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
