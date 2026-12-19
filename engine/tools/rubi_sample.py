"""Build the stratified Rubi-suite sample (docs/13 §6, roadmap Phase 2).

    python tools/rubi_sample.py SUITE_DIR tests/corpora/rubi_sample_v1.toml

``SUITE_DIR`` is a checkout of the Rubi test suite
(https://github.com/RuleBasedIntegration/MathematicaSyntaxTestSuite, MIT).

**Strata.** Every file of the suite (a Rubi section, or one of the
"independent" textbook collections) gets ``MIN_PER_FILE`` problems, and
the rest of ``--total`` is shared in proportion to the files' sizes
(largest remainders). Within a file, entries are taken in the order of a
hash of their text (deterministic, independent of their position).

**Checks.** An entry is taken only if

* its integrand has an IR form (:mod:`incal.bench.rubi`), and the LaTeX we
  print for the problem is read back by :mod:`incal.parse` to the same
  function (the benchmark tests the real input path);
* when its optimal antiderivative has an IR form, its derivative equals
  the integrand (complex principal values, numerically); whether it is
  also real where the integrand is real is recorded (``optimal_real``).

Entries that fail a check are counted, not taken; the counts are printed.
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from pathlib import Path

from incal.bench.rubi import Entry, Prepared, SuiteError, entry_key, prepare, read_file
from incal.core.steps import VStatus
from incal.ir.nodes import Derivative, Integral
from incal.oracle.engines.portfolio import leaf_count
from incal.parse import ParseError, parse_latex
from incal.present.latex import to_latex
from incal.verify import antiderivative, equivalent

MIN_PER_FILE = 2
DEFAULT_TOTAL = 1200


@dataclass(frozen=True)
class Taken:
    """A sampled problem, ready to write."""

    id: str
    latex: str
    prepared: Prepared
    optimal_latex: str
    optimal_leaf_count: int | None
    optimal_check: str
    optimal_real: bool | None


def _label(path: str) -> str:
    """``1 Algebraic functions/…/1.1.1.2 (a+b x)^m.m`` → ``1.1.1.2``;
    ``0 Independent test suites/Apostol Problems.m`` → ``0-apostol``."""
    name = path.rsplit("/", 1)[-1].removesuffix(".m")
    first = name.split(" ", 1)[0]
    if first.replace(".", "").isdigit():
        return first
    chapter = path.split(" ", 1)[0]
    word = "".join(ch for ch in name.split(" ", 1)[0].lower() if ch.isalnum())
    return f"{chapter}-{word}"


def check(p: Prepared) -> Taken | str:
    """Run the checks on one prepared entry: the sample entry, or why not."""
    problem = Integral(p.integrand, p.var)
    latex = to_latex(problem)
    try:
        parsed = parse_latex(latex).expr
    except ParseError as err:
        return f"latex not read back: {err.message[:60]}"
    if not isinstance(parsed, Integral) or parsed.var != p.var:
        return "latex read back as another problem"
    same = equivalent(parsed.expr, p.integrand)
    if same.status in (VStatus.FAILED, VStatus.UNKNOWN):
        return f"latex read back as another function ({same.status.value})"
    optimal_latex = ""
    leaves: int | None = None
    status = "none"
    real: bool | None = None
    if p.optimal is not None:
        derivative = equivalent(Derivative(p.optimal, p.var), p.integrand)
        if derivative.status == VStatus.FAILED:
            return "optimal answer does not differentiate to the integrand"
        status = derivative.status.value
        optimal_latex = to_latex(p.optimal)
        leaves = leaf_count(p.optimal)
        real = antiderivative(p.integrand, p.optimal, p.var).status != VStatus.FAILED
    e = p.entry
    return Taken(
        id=f"rubi-{_label(e.path)}-{e.index:04d}",
        latex=latex,
        prepared=p,
        optimal_latex=optimal_latex,
        optimal_leaf_count=leaves,
        optimal_check=status,
        optimal_real=real,
    )


@dataclass(frozen=True)
class FileJob:
    root: Path
    path: Path
    quota: int


def eligible(root: Path, path: Path) -> list[Entry]:
    """The file's entries whose integrand has an IR form, in sampling order."""
    out: list[Entry] = []
    for e in read_file(root, path):
        try:
            prepare(e)
        except SuiteError:
            continue
        out.append(e)
    return sorted(out, key=entry_key)


def sample_file(job: FileJob) -> tuple[list[Taken], Counter[str]]:
    """Take up to ``job.quota`` checked problems from one file."""
    taken: list[Taken] = []
    rejected: Counter[str] = Counter()
    for e in eligible(job.root, job.path):
        if len(taken) == job.quota:
            break
        result = check(prepare(e))
        if isinstance(result, str):
            rejected[result] += 1
        else:
            taken.append(result)
    return taken, rejected


def _count(args: tuple[Path, Path]) -> int:
    return len(eligible(*args))


def quotas(sizes: list[int], total: int) -> list[int]:
    """``MIN_PER_FILE`` each (at most the file's size), the rest in
    proportion to the sizes by largest remainders."""
    base = [min(MIN_PER_FILE, n) for n in sizes]
    left = max(0, total - sum(base))
    room = [n - b for n, b in zip(sizes, base, strict=True)]
    whole = sum(room)
    if whole == 0:
        return base
    shares = [left * r / whole for r in room]
    extra = [int(s) for s in shares]
    order = sorted(range(len(sizes)), key=lambda k: (-(shares[k] - extra[k]), k))
    for k in order[: left - sum(extra)]:
        extra[k] += 1
    return [b + min(x, r) for b, x, r in zip(base, extra, room, strict=True)]


def _lit(text: str) -> str:
    """A TOML literal string."""
    if "'" in text or "\n" in text:
        raise ValueError(f"cannot write {text!r} as a literal string")
    return f"'{text}'"


def write(path: Path, taken: list[Taken], commit: str) -> None:
    lines = [
        "# Stratified sample of the Rubi integration test suite (docs/13 §6).",
        "# Generated by tools/rubi_sample.py; do not edit by hand.",
        "#",
        "# Problems and optimal antiderivatives from",
        "# https://github.com/RuleBasedIntegration/MathematicaSyntaxTestSuite",
        f"# (commit {commit}), MIT License, Copyright (c) 2018 Rule-based Integration;",
        "# see LICENSE-rubi-test-suite next to this file.",
        "#",
        "# Fields: latex (the problem as incal reads it), source/entry/line (where",
        "# it is in the suite), rubi_steps (Rubi's rule applications), the",
        "# integrand and optimal answer as written in the suite, rename (suite",
        "# symbol = incal symbol), and, when the optimal answer has an IR form,",
        "# optimal_latex, optimal_leaf_count, optimal_check (its derivative is",
        "# the integrand) and optimal_real (it is real where the integrand is).",
        "",
        'title = "Rubi test suite sample v1"',
        'family = "integral"',
    ]
    for t in taken:
        e = t.prepared.entry
        lines += [
            "",
            "[[problem]]",
            f'id = "{t.id}"',
            f"latex = {_lit(t.latex)}",
            f"source = {_lit(e.path)}",
            f"entry = {e.index}",
            f"line = {e.line}",
            f"rubi_steps = {e.steps}",
            f"integrand = {_lit(e.integrand)}",
            f"variable = {_lit(e.var)}",
            f"optimal = {_lit(e.optimal)}",
            f"rename = {_lit(' '.join(f'{a}={b}' for a, b in t.prepared.rename))}",
        ]
        if t.optimal_leaf_count is not None:
            lines += [
                f"optimal_latex = {_lit(t.optimal_latex)}",
                f"optimal_leaf_count = {t.optimal_leaf_count}",
                f'optimal_check = "{t.optimal_check}"',
                f"optimal_real = {'true' if t.optimal_real else 'false'}",
            ]
        else:
            lines.append(_lit_note(t.prepared.optimal_note))
    path.write_text("\n".join(lines) + "\n", "utf-8")


def _lit_note(note: str) -> str:
    clean = note.replace("'", "").replace("\n", " ")
    return f"optimal_note = '{clean}'"


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("suite", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--total", type=int, default=DEFAULT_TOTAL)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--commit", default="unknown", help="the suite's git commit")
    args = p.parse_args(argv)

    root = args.suite.resolve()
    files = sorted(root.rglob("*.m"), key=lambda q: q.relative_to(root).as_posix())
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        sizes = list(pool.map(_count, [(root, f) for f in files]))
        jobs = [FileJob(root, f, q) for f, q in zip(files, quotas(sizes, args.total), strict=True)]
        results = list(pool.map(sample_file, jobs))
    taken = [t for batch, _ in results for t in batch]
    rejected: Counter[str] = Counter()
    for _, r in results:
        rejected.update(r)
    ids = [t.id for t in taken]
    if len(set(ids)) != len(ids):
        print("duplicate ids", file=sys.stderr)
        return 1
    write(args.output, taken, args.commit)
    with_optimal = sum(1 for t in taken if t.optimal_leaf_count is not None)
    print(f"{len(files)} files, {sum(sizes)} eligible entries; {len(taken)} taken")
    print(f"optimal answer with an IR form: {with_optimal}")
    for reason, n in rejected.most_common():
        print(f"  rejected {n}: {reason}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
