"""The ``incal`` command line (docs/09 §2): the main development tool."""

from __future__ import annotations

import argparse
import json
import sys
from collections.abc import Sequence
from pathlib import Path

from incal import engine_version
from incal.present.schema import SolutionDoc, StepDoc
from incal.router import TASKS


def main(argv: Sequence[str] | None = None) -> int:
    """Entry point; returns the exit code."""
    parser = _parser()
    args = parser.parse_args(argv)
    handler = getattr(args, "handler", None)
    if handler is None:
        parser.print_help()
        return 2
    result: int = handler(args)
    return result


def _parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="incal", description="Step-by-step math solver.")
    p.add_argument("--version", action="version", version=f"incal {engine_version()}")
    sub = p.add_subparsers()

    solve = sub.add_parser("solve", help="solve one problem")
    _problem_args(solve)
    solve.add_argument("--json", action="store_true", help="print the Solution JSON")
    solve.add_argument("--all", action="store_true", help="also show trivial steps")
    solve.set_defaults(handler=_cmd_solve)

    explain = sub.add_parser("explain", help="write an HTML report for one problem")
    _problem_args(explain)
    explain.add_argument("--html", type=Path, required=True, help="output file")
    explain.set_defaults(handler=_cmd_explain)

    corpus = sub.add_parser("corpus", help="corpus runs").add_subparsers()
    run = corpus.add_parser("run", help="solve a corpus file")
    run.add_argument("file", type=Path)
    run.add_argument("--html", type=Path, help="write the HTML review report")
    run.add_argument("--golden", type=Path, help="directory of approved solutions")
    run.add_argument(
        "--update-golden", action="store_true", help="overwrite the golden files with this run"
    )
    run.add_argument(
        "--diff", action="store_true", help="report only new and changed problems (needs --golden)"
    )
    run.add_argument(
        "--check-golden",
        action="store_true",
        help="fail if any solution differs from its golden file",
    )
    run.add_argument("--json", type=Path, help="write all solutions as one JSON file")
    run.add_argument(
        "--fingerprint",
        type=Path,
        help="write the statuses, answers and rules of the full solutions (determinism checks)",
    )
    run.add_argument("--jobs", type=int, default=1, metavar="N", help="solve in N worker processes")
    run.add_argument("--timings", action="store_true", help="record timings")
    run.add_argument("--complete", action="store_true", help=_COMPLETE_HELP)
    run.add_argument(
        "--check-answers",
        action="store_true",
        help="fail if an answer is not shown equal to the corpus reference "
        "(limit and equation corpora)",
    )
    run.add_argument(
        "--no-unknown-steps",
        action="store_true",
        help="fail if a step could not be checked (verification unknown)",
    )
    run.add_argument(
        "--p95-ms",
        type=float,
        metavar="MS",
        help="fail if the 95th-percentile time per problem exceeds MS (implies --timings)",
    )
    run.set_defaults(handler=_cmd_corpus_run)

    parity = sub.add_parser("parity", help="parity dashboard (docs/13)").add_subparsers()
    prun = parity.add_parser("run", help="run the engines on a benchmark sample")
    prun.add_argument("file", type=Path, help="a sample file (tools/rubi_sample.py)")
    prun.add_argument("--jobs", type=int, default=1, metavar="N", help="worker processes")
    prun.add_argument("--limit", type=int, metavar="K", help="only every K-th problem")
    prun.add_argument("--json", type=Path, help="write every result as JSON")
    prun.add_argument("--html", type=Path, help="write the dashboard page")
    prun.add_argument("--markdown", type=Path, help="write the summary tables")
    prun.add_argument(
        "--merge",
        type=Path,
        metavar="JSON",
        help="start from an earlier run's JSON and re-run only the selected rows",
    )
    prun.add_argument("--only", metavar="IDS", help="only these problem ids (comma-separated)")
    prun.add_argument(
        "--retry-timeouts",
        action="store_true",
        help="with --merge: re-run the rows where a column ran out of time",
    )
    prun.add_argument(
        "--resume",
        action="store_true",
        help="with --merge: run only the rows the earlier run does not have (an interrupted run)",
    )
    prun.set_defaults(handler=_cmd_parity_run)
    return p


def _problem_args(p: argparse.ArgumentParser) -> None:
    p.add_argument("latex", help="the problem in LaTeX")
    p.add_argument("--task", default="auto", choices=TASKS)
    p.add_argument("--locale", default="en")
    p.add_argument("--timings", action="store_true", help="include timings")
    p.add_argument("--no-oracle", action="store_true", help="do not consult the answer engines")
    p.add_argument("--complete", action="store_true", help=_COMPLETE_HELP)


_COMPLETE_HELP = "wait for every answer engine (answers then do not depend on timing)"


def _solve(args: argparse.Namespace) -> SolutionDoc:
    from incal.pipeline import solve  # noqa: PLC0415 - keep --help fast

    return solve(
        args.latex,
        args.task,
        args.locale,
        timings=args.timings,
        use_oracle=not args.no_oracle,
        complete=args.complete,
    )


def _cmd_solve(args: argparse.Namespace) -> int:
    doc = _solve(args)
    if args.json:
        print(json.dumps(doc, indent=2, ensure_ascii=False))
    else:
        print(render_text(doc, show_trivial=args.all))
    return 0 if doc["answer"] is not None else 1


def render_text(doc: SolutionDoc, show_trivial: bool = False) -> str:
    """A terminal rendering: problem, answer, numbered steps."""
    lines = [f"Problem: {doc['problem']['text'] or doc['problem']['input']}"]
    if "error" in doc:
        lines.append(f"Error:   {doc['error']}")
    if doc["answer"] is not None:
        v = doc["verification"]
        lines.append(f"Answer:  {doc['answer']['text']}")
        lines.append(f"Status:  {doc['status']} (verification: {v['status']}, {v['method']})")
    else:
        lines.append(f"Status:  {doc['status']}")
    for a in doc["assumptions"]:
        lines.append(f"Assumed: {a['message']}")
    for c in doc["conditions"]:
        lines.append(f"Condition: {c['text']}")
    if doc["steps"]:
        lines.append("Steps:")
        _step_lines(doc["steps"], lines, show_trivial, depth=1)
    return "\n".join(lines)


def _step_lines(steps: Sequence[StepDoc], out: list[str], show_trivial: bool, depth: int) -> None:
    for s in steps:
        if s["level"] == "trivial" and not show_trivial:
            continue
        indent = "  " * depth
        number = s["id"].removeprefix("s")
        mark = "" if s["verification"]["status"] != "failed" else "  [VERIFICATION FAILED]"
        out.append(f"{indent}{number}. {s['title_text']}{mark}")
        out.append(f"{indent}   {s['before_text']}  =  {s['after_text']}")
        _step_lines(s["children"], out, show_trivial, depth + 1)


def _cmd_explain(args: argparse.Namespace) -> int:
    from incal.report import render_solution_html  # noqa: PLC0415

    doc = _solve(args)
    args.html.write_text(render_solution_html(doc), "utf-8")
    print(f"wrote {args.html}")
    return 0


CHECKPOINT_ROWS = 50
"""A parity run writes its JSON every this many rows (when ``--json`` is given)."""


def _cmd_parity_run(args: argparse.Namespace) -> int:
    from incal.bench import parity  # noqa: PLC0415

    problems = parity.load_sample(args.file)
    if args.limit:
        problems = problems[:: args.limit]
    order = {p.id: i for i, p in enumerate(problems)}
    old: list[parity.Row] = []
    meta: dict[str, object] = {}
    if args.merge is not None:
        old, meta = parity.from_json(args.merge.read_text("utf-8"))
    wanted: set[str] | None = None
    if args.only:
        wanted = {i.strip() for i in args.only.split(",") if i.strip()}
    if (args.retry_timeouts or args.resume) and args.merge is None:
        print("--retry-timeouts and --resume need --merge", file=sys.stderr)
        return 2
    if args.retry_timeouts:
        wanted = (wanted or set()) | {r.id for r in old if parity.timed_out(r)}
    if args.resume:
        done_ids = {r.id for r in old}
        wanted = (wanted or set()) | {p.id for p in problems if p.id not in done_ids}
    if wanted is not None:
        problems = [p for p in problems if p.id in wanted]
    if old:
        previous = meta.get("reruns")
        reruns = previous if isinstance(previous, list) else []
        meta = {**meta, "reruns": [*reruns, {"rows": len(problems), **parity.environment()}]}
    else:
        meta = {"title": f"Parity dashboard: {args.file.stem}", **parity.environment()}

    finished: list[parity.Row] = []

    def progress(done: int, total: int, row: parity.Row) -> None:
        best = row.cells.get("incal", parity.Cell())
        print(f"[{done}/{total}] {row.id}: {best.grade} ({best.status})", file=sys.stderr)
        finished.append(row)
        if args.json is not None and done % CHECKPOINT_ROWS == 0 and done < total:
            # a long run that is stopped keeps its rows: --merge it with --resume
            partial = parity.merged(old, finished) if old else finished
            args.json.write_text(parity.to_json(partial, meta), "utf-8")

    rows = parity.run(problems, jobs=args.jobs, progress=progress)
    if old:
        rows = parity.merged(old, rows)
        rows.sort(key=lambda r: order.get(r.id, len(order)))  # file order
    if args.json is not None:
        args.json.write_text(parity.to_json(rows, meta), "utf-8")
    if args.html is not None:
        args.html.write_text(parity.to_html(rows, meta), "utf-8")
    markdown = parity.to_markdown(rows, meta)
    if args.markdown is not None:
        args.markdown.write_text(markdown, "utf-8")
    print(markdown)
    return 0


def _cmd_corpus_run(args: argparse.Namespace) -> int:
    from incal.corpus import (  # noqa: PLC0415
        answer_issues,
        dump_solution,
        fingerprint,
        load_corpus,
        load_golden,
        percentile,
        problems_with_issues,
        run_corpus,
        unknown_step_issues,
        write_golden,
    )
    from incal.report import classify, render_corpus_html  # noqa: PLC0415

    if (args.diff or args.check_golden or args.update_golden) and args.golden is None:
        print("--diff, --check-golden and --update-golden need --golden DIR", file=sys.stderr)
        return 2
    corpus = load_corpus(args.file)
    timings = args.timings or args.p95_ms is not None
    entries = run_corpus(corpus.problems, timings=timings, jobs=args.jobs, complete=args.complete)
    golden = load_golden(args.golden) if args.golden is not None else None

    if args.html is not None:
        html = render_corpus_html(entries, title=corpus.title, golden=golden, diff_only=args.diff)
        args.html.write_text(html, "utf-8")
        print(f"wrote {args.html}")
    if args.json is not None:
        payload = [json.loads(dump_solution(e["solution"])) for e in entries]
        args.json.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", "utf-8")
    if args.fingerprint is not None:
        prints = json.dumps(fingerprint(entries), indent=1, ensure_ascii=False)
        args.fingerprint.write_text(prints + "\n", "utf-8")

    counts: dict[str, int] = {}
    for e in entries:
        counts[e["solution"]["status"]] = counts.get(e["solution"]["status"], 0) + 1
    summary = ", ".join(f"{k} {v}" for k, v in sorted(counts.items()))
    print(f"{corpus.title}: {len(entries)} problems: {summary}")

    code = 0
    issues = problems_with_issues(corpus.problems, entries)
    for issue in issues:
        print(f"ISSUE {issue}", file=sys.stderr)
    if issues:
        code = 1
    if args.no_unknown_steps:
        unchecked = unknown_step_issues(corpus.problems, entries)
        for issue in unchecked:
            print(f"UNKNOWN {issue}", file=sys.stderr)
        if unchecked:
            code = 1
    if args.check_answers:
        checked, wrong = answer_issues(corpus.problems, entries)
        for issue in wrong:
            print(f"ANSWER {issue}", file=sys.stderr)
        print(f"answers checked against the references: {checked}, not shown equal: {len(wrong)}")
        if wrong or not checked:
            code = 1
    if args.p95_ms is not None:
        p50, p95 = percentile(entries, 50), percentile(entries, 95)
        print(f"time per problem: p50 {p50:.0f} ms, p95 {p95:.0f} ms (budget {args.p95_ms:.0f} ms)")
        if p95 > args.p95_ms:
            print(f"LATENCY p95 {p95:.0f} ms is over the budget", file=sys.stderr)
            code = 1
    if golden is not None and args.check_golden:
        changed = [
            e["id"] for e in entries if classify(e["solution"], golden.get(e["id"])) != "unchanged"
        ]
        for pid in changed:
            print(f"GOLDEN {pid}: differs from the approved solution", file=sys.stderr)
        if changed:
            code = 1
    if args.update_golden and args.golden is not None:
        n = write_golden(args.golden, entries)
        print(f"updated {n} golden file(s) in {args.golden}")
    return code


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
