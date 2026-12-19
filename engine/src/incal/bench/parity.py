"""The parity dashboard (docs/13 §1 and §6): verified-solve and optimal-form
rates per engine and for the portfolio, on the Rubi-suite sample.

For every problem of a sample file (``tests/corpora/rubi_sample_v1.toml``,
built by ``tools/rubi_sample.py``) the runner records

* ``steps``: the native rules alone (``solve(…, use_oracle=False)``); a
  full step-by-step solution counts, and its answer is graded;
* every engine of the portfolio and the portfolio's choice, from **one**
  portfolio run in complete mode (every engine's answer verified by
  :mod:`incal.verify`, docs/13 §3.5);
* ``incal``: what a user gets: the native answer when the rules finish,
  else the portfolio's.

**Grades** (after Abbasi's grading of the Rubi benchmark, docs/13 §1):
``A`` a verified answer at most twice the size (weighted leaf count,
:func:`~incal.oracle.engines.portfolio.leaf_count`) of Rubi's optimal
antiderivative; ``B`` larger; ``C`` it uses complex numbers or special
functions that the optimal answer and the integrand do without; ``V``
verified, but the optimal answer has no IR form to compare with; ``F`` no
verified answer.
"""

from __future__ import annotations

import html
import json
import os
import select
import statistics
import subprocess
import sys
import time
import tomllib
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from incal.bench.mathematica import MathematicaError, names, read, to_ir
from incal.ir.nodes import SPECIAL_FUNCTIONS, Add, Apply, Const, ConstKind, Expr, Integral, Sym

GRADES = ("A", "B", "C", "V", "F")
NATIVE_SECONDS = 20.0
"""Wall-clock limit of the native rules on one problem. The rules' own
budget counts work, not time; on large symbolic integrands one unit of work
can be slow, so the runner enforces this limit by killing a helper process."""
NATIVE_MEMORY = 4 << 30
"""Address-space limit of the helper process (bytes)."""


@dataclass(frozen=True)
class SampleProblem:
    """One problem of a sample file."""

    id: str
    latex: str
    source: str
    rubi_steps: int
    optimal: str
    rename: str
    optimal_leaf_count: int | None

    @property
    def stratum(self) -> str:
        """The suite's chapter: ``1 Algebraic functions`` …"""
        return self.source.split("/", 1)[0]


def load_sample(path: Path) -> list[SampleProblem]:
    """Read a sample file."""
    data = tomllib.loads(path.read_text("utf-8"))
    out: list[SampleProblem] = []
    for raw in data.get("problem", []):
        leaves = raw.get("optimal_leaf_count")
        out.append(
            SampleProblem(
                id=str(raw["id"]),
                latex=str(raw["latex"]),
                source=str(raw.get("source", "")),
                rubi_steps=int(raw.get("rubi_steps", 0)),
                optimal=str(raw.get("optimal", "")),
                rename=str(raw.get("rename", "")),
                optimal_leaf_count=None if leaves is None else int(leaves),
            )
        )
    return out


@dataclass
class Cell:
    """One problem × one column."""

    grade: str = "F"
    status: str = "none"
    """``verified``, ``full_steps``, ``rejected``, a no-answer reason …"""
    leaf_count: int | None = None
    seconds: float | None = None
    detail: str = ""


@dataclass
class Row:
    """The results for one problem."""

    id: str
    stratum: str
    rubi_steps: int
    optimal_leaf_count: int | None
    cells: dict[str, Cell] = field(default_factory=dict)


def optimal_ir(p: SampleProblem) -> Expr | None:
    """Rubi's optimal antiderivative in IR (``None`` if it has none)."""
    if p.optimal_leaf_count is None:
        return None
    rename = dict(pair.split("=", 1) for pair in p.rename.split())
    try:
        node = read(p.optimal)
        symbols = {n: Sym(rename.get(n, n)) for n in sorted(names(node))}
        return to_ir(node, symbols)
    except MathematicaError:
        return None


def grade(answer: Expr, integrand: Expr, optimal: Expr | None) -> str:
    """The grade of a verified answer (see the module docstring)."""
    if optimal is None:
        return "V"
    allowed = _special(optimal) | _special(integrand)
    if _special(answer) - allowed:
        return "C"
    if _complex(answer) and not _complex(optimal) and not _complex(integrand):
        return "C"
    from incal.oracle.engines.portfolio import leaf_count  # noqa: PLC0415

    return "A" if leaf_count(answer) <= 2 * leaf_count(optimal) else "B"


def _special(e: Expr) -> set[str]:
    return {n.fn for _, n in e.walk() if isinstance(n, Apply) and n.fn in SPECIAL_FUNCTIONS}


def _complex(e: Expr) -> bool:
    return any(isinstance(n, Const) and n.kind is ConstKind.I for _, n in e.walk())


def _without_constant(answer: Expr, problem: Expr) -> Expr:
    """``F + C`` → ``F`` (``C`` a symbol the problem does not have)."""
    known = problem.free_symbols()
    if isinstance(answer, Add):
        terms = [t for t in answer.terms if not (isinstance(t, Sym) and t not in known)]
        if len(terms) == 1:
            return terms[0]
        return Add(tuple(terms))
    return answer


class _Native:
    """The native rules in a helper process (:mod:`incal.bench.native_worker`),
    killed and restarted when a problem takes longer than
    :data:`NATIVE_SECONDS`."""

    def __init__(self) -> None:
        self.proc: subprocess.Popen[str] | None = None

    def _start(self) -> subprocess.Popen[str]:
        return subprocess.Popen(
            [sys.executable, "-m", "incal.bench.native_worker", str(NATIVE_MEMORY)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        )

    def solve(self, latex: str) -> tuple[str, str | None]:
        if self.proc is None or self.proc.poll() is not None:
            self.proc = self._start()
        proc = self.proc
        assert proc.stdin is not None and proc.stdout is not None
        try:
            proc.stdin.write(json.dumps(latex) + "\n")
            proc.stdin.flush()
            ready, _, _ = select.select([proc.stdout], [], [], NATIVE_SECONDS)
            line = proc.stdout.readline() if ready else ""
        except (BrokenPipeError, OSError):
            line = ""
        if line:
            record = json.loads(line)
            return str(record["status"]), record.get("answer")
        proc.kill()
        proc.wait()
        self.proc = None
        return "timeout", None

    def close(self) -> None:
        if self.proc is not None:
            self.proc.kill()
            self.proc.wait()
            self.proc = None


_NATIVE = _Native()


def solve_row(p: SampleProblem) -> Row:
    """Run every column on one problem."""
    from incal.oracle.engine import Task  # noqa: PLC0415
    from incal.oracle.engines import portfolio  # noqa: PLC0415
    from incal.parse import parse_latex  # noqa: PLC0415

    row = Row(p.id, p.stratum, p.rubi_steps, p.optimal_leaf_count)
    goal = parse_latex(p.latex).expr
    assert isinstance(goal, Integral)
    optimal = optimal_ir(p)

    # the native rules alone
    t0 = time.perf_counter()
    native = Cell()
    native.status, answer_latex = _NATIVE.solve(p.latex)
    if native.status == "full_steps" and answer_latex is not None:
        try:
            answer = _without_constant(parse_latex(answer_latex).expr, goal)
            native.grade = grade(answer, goal.expr, optimal)
            native.leaf_count = _leaves(answer)
        except Exception as err:  # recorded, not hidden
            native.grade = "V"
            native.detail = f"answer not read back: {err}"[:200]
    native.seconds = round(time.perf_counter() - t0, 3)
    row.cells["steps"] = native

    # every engine, and the portfolio's choice, from one complete run
    result = portfolio.solve(Task("integral.indefinite", goal.expr, goal.var), complete=True)
    for e in portfolio.default_portfolio().available("integral.indefinite"):
        row.cells[e.name] = Cell(status="none")
    for v in result.verified:
        row.cells[v.engine] = Cell(
            grade=grade(v.answer, goal.expr, optimal),
            status="verified",
            leaf_count=v.leaf_count,
            seconds=round(v.candidate.seconds, 3),
        )
    for r in result.rejected:
        row.cells[r.engine] = Cell(
            status="rejected", seconds=round(r.candidate.seconds, 3), detail=r.reason[:200]
        )
    for n in result.no_answers:
        row.cells[n.engine] = Cell(
            status=n.reason, seconds=round(n.seconds, 3), detail=n.detail[:200]
        )
    chosen = result.chosen
    best = Cell(status="none", seconds=round(result.seconds, 3))
    if chosen is not None:
        best = Cell(
            grade=grade(chosen.answer, goal.expr, optimal),
            status=f"verified ({chosen.engine})",
            leaf_count=chosen.leaf_count,
            seconds=round(result.seconds, 3),
        )
    row.cells["portfolio"] = best
    row.cells["incal"] = native if native.status == "full_steps" else best
    return row


def _leaves(e: Expr) -> int:
    from incal.oracle.engines.portfolio import leaf_count  # noqa: PLC0415

    return leaf_count(e)


def _solve_safely(p: SampleProblem) -> Row:
    try:
        return solve_row(p)
    except (KeyboardInterrupt, SystemExit):
        raise
    except BaseException as err:  # one problem never stops the run (a stray alarm included)
        row = Row(p.id, p.stratum, p.rubi_steps, p.optimal_leaf_count)
        row.cells["incal"] = Cell(status="crash", detail=repr(err)[:200])
        return row


def run(
    problems: Sequence[SampleProblem],
    *,
    jobs: int = 1,
    progress: Callable[[int, int, Row], None] | None = None,
) -> list[Row]:
    """Solve every problem (in ``jobs`` worker processes), in file order;
    ``progress(done, total, row)`` is called as each row arrives."""
    rows: list[Row] = []
    if jobs <= 1:
        results: Iterator[Row] = (_solve_safely(p) for p in problems)
        for row in results:
            rows.append(row)
            if progress is not None:
                progress(len(rows), len(problems), row)
        return rows
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for row in pool.map(_solve_safely, problems, chunksize=1):
            rows.append(row)
            if progress is not None:
                progress(len(rows), len(problems), row)
    return rows


# -- summaries ---------------------------------------------------------------------------------
def columns(rows: Sequence[Row]) -> list[str]:
    """Column order: incal, steps, portfolio, then the engines by name."""
    first = ["incal", "steps", "portfolio"]
    rest = sorted({c for r in rows for c in r.cells} - set(first))
    return first + rest


@dataclass(frozen=True)
class Summary:
    """Rates of one column over a set of rows."""

    problems: int
    solved: int
    """Problems with a verified answer (for ``steps``: full steps)."""
    graded: int
    """Problems whose optimal answer has an IR form."""
    grades: dict[str, int]
    median_seconds: float | None

    @property
    def solved_rate(self) -> float:
        return self.solved / self.problems if self.problems else 0.0

    @property
    def optimal_rate(self) -> float:
        """Grade A among the problems with an optimal answer in IR."""
        return self.grades.get("A", 0) / self.graded if self.graded else 0.0


def summarize(rows: Sequence[Row], column: str) -> Summary:
    cells = [r.cells.get(column, Cell()) for r in rows]
    solved = sum(1 for c in cells if c.grade != "F")
    graded_rows = [r for r in rows if r.optimal_leaf_count is not None]
    grades = Counter(r.cells.get(column, Cell()).grade for r in graded_rows)
    times = [c.seconds for c in cells if c.seconds is not None and c.grade != "F"]
    return Summary(
        problems=len(rows),
        solved=solved,
        graded=len(graded_rows),
        grades={g: grades.get(g, 0) for g in GRADES},
        median_seconds=round(statistics.median(times), 3) if times else None,
    )


def strata(rows: Sequence[Row]) -> list[str]:
    return sorted({r.stratum for r in rows})


def to_json(rows: Sequence[Row], meta: dict[str, Any]) -> str:
    cols = columns(rows)
    payload = {
        "meta": meta,
        "summary": {c: asdict(summarize(rows, c)) for c in cols},
        "rows": [asdict(r) for r in rows],
    }
    return json.dumps(payload, indent=1, ensure_ascii=False) + "\n"


def from_json(text: str) -> tuple[list[Row], dict[str, Any]]:
    """The rows and meta data of a :func:`to_json` file."""
    data = json.loads(text)
    rows = [
        Row(
            id=r["id"],
            stratum=r["stratum"],
            rubi_steps=r["rubi_steps"],
            optimal_leaf_count=r["optimal_leaf_count"],
            cells={name: Cell(**cell) for name, cell in r["cells"].items()},
        )
        for r in data["rows"]
    ]
    return rows, dict(data["meta"])


def timed_out(row: Row) -> bool:
    """Whether any column of ``row`` ran out of time (worth a re-run on a
    quiet machine: the time limits are wall-clock)."""
    return any(c.status == "timeout" for c in row.cells.values())


def merged(old: Sequence[Row], new: Sequence[Row]) -> list[Row]:
    """``old`` with the rows of ``new`` in place of those with the same id,
    then the rows of ``new`` that ``old`` does not have (a resumed run)."""
    fresh = {r.id: r for r in new}
    known = {r.id for r in old}
    return [fresh.get(r.id, r) for r in old] + [r for r in new if r.id not in known]


def _pct(x: float) -> str:
    return f"{100 * x:.1f}%"


def to_markdown(rows: Sequence[Row], meta: dict[str, Any]) -> str:
    cols = columns(rows)
    out = [
        f"# Parity dashboard: {meta.get('title', 'Rubi sample')}",
        "",
        f"{len(rows)} problems; engines: {meta.get('engines', '')}; "
        f"{meta.get('seconds', '')} s per engine, complete mode. "
        "Generated by `incal parity run`.",
        "",
        "| column | verified (full steps for `steps`) | grade A (optimal form) "
        "| B | C | V | median s |",
        "|---|---|---|---|---|---|---|",
    ]
    for c in cols:
        s = summarize(rows, c)
        out.append(
            f"| {c} | {s.solved} ({_pct(s.solved_rate)}) | {s.grades['A']} of {s.graded} "
            f"({_pct(s.optimal_rate)}) | {s.grades['B']} | {s.grades['C']} | {s.grades['V']} "
            f"| {s.median_seconds if s.median_seconds is not None else '–'} |"
        )
    out += ["", "## Verified answers by chapter", ""]
    out.append("| chapter | problems | " + " | ".join(cols) + " |")
    out.append("|---|---|" + "---|" * len(cols))
    for st in strata(rows):
        part = [r for r in rows if r.stratum == st]
        cells = " | ".join(_pct(summarize(part, c).solved_rate) for c in cols)
        out.append(f"| {st} | {len(part)} | {cells} |")
    return "\n".join(out) + "\n"


_COLORS = {"A": "#d8f0d8", "B": "#fff2c8", "C": "#ffe0c0", "V": "#e0e8f8", "F": "#f8d8d8"}


def to_html(rows: Sequence[Row], meta: dict[str, Any]) -> str:
    cols = columns(rows)
    esc = html.escape
    parts = [
        "<!DOCTYPE html><html><head><meta charset='utf-8'>",
        f"<title>{esc(str(meta.get('title', 'Parity dashboard')))}</title>",
        "<style>body{font:14px system-ui,sans-serif;margin:24px}"
        "table{border-collapse:collapse;margin:12px 0}td,th{border:1px solid #ccc;"
        "padding:3px 6px;text-align:left}code{font-size:12px}</style></head><body>",
        f"<h1>{esc(str(meta.get('title', 'Parity dashboard')))}</h1>",
        f"<p>{len(rows)} problems. Grades: A optimal form (at most twice Rubi's optimal size), "
        "B larger, C unneeded complex numbers or special functions, V verified (no optimal "
        "answer in IR to compare), F no verified answer.</p>",
        "<table><tr><th>column</th><th>verified</th><th>A</th><th>B</th><th>C</th><th>V</th>"
        "<th>median s</th></tr>",
    ]
    for c in cols:
        s = summarize(rows, c)
        parts.append(
            f"<tr><td>{esc(c)}</td><td>{s.solved} ({_pct(s.solved_rate)})</td>"
            f"<td>{s.grades['A']} ({_pct(s.optimal_rate)})</td><td>{s.grades['B']}</td>"
            f"<td>{s.grades['C']}</td><td>{s.grades['V']}</td>"
            f"<td>{s.median_seconds if s.median_seconds is not None else '–'}</td></tr>"
        )
    parts.append("</table><h2>By chapter (verified)</h2><table><tr><th>chapter</th><th>n</th>")
    parts += [f"<th>{esc(c)}</th>" for c in cols]
    parts.append("</tr>")
    for st in strata(rows):
        part = [r for r in rows if r.stratum == st]
        parts.append(f"<tr><td>{esc(st)}</td><td>{len(part)}</td>")
        parts += [f"<td>{_pct(summarize(part, c).solved_rate)}</td>" for c in cols]
        parts.append("</tr>")
    parts.append("</table><h2>Problems</h2><table><tr><th>id</th>")
    parts += [f"<th>{esc(c)}</th>" for c in cols]
    parts.append("</tr>")
    for r in rows:
        parts.append(f"<tr><td><code>{esc(r.id)}</code></td>")
        for c in cols:
            cell = r.cells.get(c, Cell())
            tip = esc(f"{cell.status} {cell.detail}".strip())
            parts.append(
                f"<td style='background:{_COLORS.get(cell.grade, '#fff')}' title='{tip}'>"
                f"{esc(cell.grade)}</td>"
            )
        parts.append("</tr>")
    parts.append("</table></body></html>")
    return "".join(parts) + "\n"


def environment() -> dict[str, Any]:
    """Engine versions, for the record."""
    from incal.oracle.engines import portfolio  # noqa: PLC0415

    pf = portfolio.default_portfolio()
    return {
        "engines": ", ".join(e.name for e in pf.available("integral.indefinite")),
        "versions": {e.name: e.version() for e in pf.available("integral.indefinite")},
        "seconds": pf.seconds,
        "cpus": os.cpu_count(),
    }


__all__ = [
    "GRADES",
    "Cell",
    "Row",
    "SampleProblem",
    "Summary",
    "environment",
    "grade",
    "load_sample",
    "run",
    "summarize",
    "to_html",
    "to_json",
    "to_markdown",
]
