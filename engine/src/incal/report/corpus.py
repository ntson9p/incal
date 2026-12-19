"""HTML report of a corpus run, with an optional diff against golden files."""

from __future__ import annotations

import re
from collections.abc import Mapping, Sequence
from typing import Final, TypedDict

from incal.present.schema import SolutionDoc
from incal.report.diff import DiffState, changed_fields, classify, step_marks
from incal.report.render import (
    SOLUTION_STATUSES,
    esc,
    has_verification_failure,
    render_page,
    render_solution_body,
    status_chip,
    status_label,
    tex,
    verification_badge,
)


class CorpusEntry(TypedDict):
    """One problem of a corpus run."""

    id: str
    family: str
    solution: SolutionDoc
    elapsed_ms: float | None


DIFF_STATES: Final[tuple[DiffState, ...]] = ("new", "changed", "unchanged")
_ANCHOR_UNSAFE = re.compile(r"[^A-Za-z0-9._:-]")


def _anchors(ids: Sequence[str]) -> list[str]:
    """Element ids for problems: sanitized, unique, deterministic."""
    used: set[str] = set()
    out: list[str] = []
    for pid in ids:
        base = "p-" + _ANCHOR_UNSAFE.sub("_", pid)
        anchor, n = base, 1
        while anchor in used:
            n += 1
            anchor = f"{base}-{n}"
        used.add(anchor)
        out.append(anchor)
    return out


# --------------------------------------------------------------------------- #
# Summary table


class _Counts:
    __slots__ = ("diff", "failures", "other", "problems", "status")

    def __init__(self) -> None:
        self.problems = 0
        self.status = dict.fromkeys(SOLUTION_STATUSES, 0)
        self.other = 0
        self.failures = 0
        self.diff: dict[DiffState, int] = dict.fromkeys(DIFF_STATES, 0)

    def add(self, entry: CorpusEntry, state: DiffState | None) -> None:
        self.problems += 1
        status = entry["solution"]["status"]
        if status in self.status:
            self.status[status] += 1
        else:
            self.other += 1
        if has_verification_failure(entry["solution"]):
            self.failures += 1
        if state is not None:
            self.diff[state] += 1


def _cell(value: int, *, bad_if_positive: bool = False) -> str:
    if value == 0:
        return '<td class="zero">0</td>'
    if bad_if_positive:
        return f'<td class="bad">{value}</td>'
    return f"<td>{value}</td>"


def _summary_table(
    results: Sequence[CorpusEntry], states: Sequence[DiffState | None], *, with_diff: bool
) -> str:
    per_family: dict[str, _Counts] = {}
    total = _Counts()
    for entry, state in zip(results, states, strict=True):
        per_family.setdefault(entry["family"], _Counts()).add(entry, state)
        total.add(entry, state)
    show_other = total.other > 0

    head = ["Family", "Problems", *(status_label(s) for s in SOLUTION_STATUSES)]
    if show_other:
        head.append("other status")
    head.append("verification failures")
    if with_diff:
        head.extend(DIFF_STATES)

    def row(first_cell: str, counts: _Counts) -> str:
        cells = [first_cell, f"<td>{counts.problems}</td>"]
        cells.extend(_cell(counts.status[s]) for s in SOLUTION_STATUSES)
        if show_other:
            cells.append(_cell(counts.other))
        cells.append(_cell(counts.failures, bad_if_positive=True))
        if with_diff:
            cells.extend(_cell(counts.diff[d]) for d in DIFF_STATES)
        return "<tr>" + "".join(cells) + "</tr>"

    body = "".join(
        row(f'<th scope="row">{esc(family)}</th>', per_family[family])
        for family in sorted(per_family)
    )
    return (
        '<table class="summary"><thead><tr>'
        + "".join(f'<th scope="col">{esc(h)}</th>' for h in head)
        + f"</tr></thead><tbody>{body}</tbody>"
        + f"<tfoot>{row('<td>Total</td>', total)}</tfoot></table>"
    )


# --------------------------------------------------------------------------- #
# Problems


def _changed_summary(old: SolutionDoc, new: SolutionDoc) -> str:
    items: list[str] = []
    for key in changed_fields(old, new):
        if key == "status":
            items.append(
                f"status ({esc(status_label(old['status']))} → {esc(status_label(new['status']))})"
            )
        elif (
            key == "verification" and old["verification"]["status"] != new["verification"]["status"]
        ):
            items.append(
                f"verification ({esc(old['verification']['status'])} → "
                f"{esc(new['verification']['status'])})"
            )
        else:
            items.append(esc(key))
    return f'<p class="changed-fields"><strong>Changed:</strong> {", ".join(items)}.</p>'


def _problem(
    entry: CorpusEntry, anchor: str, state: DiffState | None, golden: SolutionDoc | None
) -> str:
    doc = entry["solution"]
    failed = has_verification_failure(doc)
    classes = ["problem"]
    if failed:
        classes.append("has-failure")
    if state is not None:
        classes.append(f"ds-{state}")
    is_open = failed or state in {"new", "changed"}

    problem = doc["problem"]
    summary = [
        f'<code class="pid">{esc(entry["id"])}</code>',
        f'<span class="fam">{esc(entry["family"])}</span>',
        status_chip(doc["status"]),
        verification_badge(doc["verification"]),
    ]
    if state is not None:
        summary.append(f'<span class="chip ds-{state}">{state}</span>')
    if entry["elapsed_ms"] is not None:
        summary.append(f'<span class="elapsed">{entry["elapsed_ms"]:.1f} ms</span>')
    # Input that did not parse is shown as source: typesetting it would fail.
    problem_tex = (
        tex(problem["latex"], text=problem["text"])
        if problem["latex"]
        else f'<code class="src">{esc(problem["input"])}</code>'
    )
    summary.append(f'<span class="ptex">{problem_tex}</span>')

    if state == "changed" and golden is not None:
        old_marks, new_marks = step_marks(golden["steps"], doc["steps"])
        body = (
            _changed_summary(golden, doc)
            + '<div class="sbs">'
            + '<div class="col golden"><h4>Approved (golden)</h4>'
            + render_solution_body(golden, marks=old_marks)
            + "</div>"
            + '<div class="col new"><h4>New</h4>'
            + render_solution_body(doc, marks=new_marks)
            + "</div></div>"
        )
    else:
        body = render_solution_body(doc)

    return (
        f'<details class="{" ".join(classes)}" id="{esc(anchor)}"{" open" if is_open else ""}>'
        f"<summary>{' '.join(summary)}</summary>"
        f'<div class="pbody">{body}</div></details>'
    )


def render_corpus_html(
    results: Sequence[CorpusEntry],
    *,
    title: str,
    golden: Mapping[str, SolutionDoc] | None = None,
    diff_only: bool = False,
) -> str:
    """A self-contained HTML report of a corpus run.

    A summary table (families × statuses, verification failures) comes first,
    then every problem as an expandable section in input order. With
    ``golden`` (problem id → approved solution) each problem is classified as
    new / changed / unchanged by :func:`~incal.report.solution_fingerprint`;
    changed ones show the approved and the new solution side by side.
    ``diff_only`` keeps only new and changed problems (the summary still
    counts the whole run).
    """
    if diff_only and golden is None:
        msg = "diff_only=True needs golden solutions to compare with"
        raise ValueError(msg)

    states: list[DiffState | None] = [
        classify(e["solution"], golden.get(e["id"])) if golden is not None else None
        for e in results
    ]
    families = {e["family"] for e in results}
    sub = [
        f"{len(results)} problem{'s' if len(results) != 1 else ''} in {len(families)} "
        f"famil{'ies' if len(families) != 1 else 'y'}"
    ]
    missing: list[str] = []
    if golden is not None:
        missing = sorted(set(golden) - {e["id"] for e in results})
        counts = {d: sum(1 for s in states if s == d) for d in DIFF_STATES}
        sub.append(
            f"compared with {len(golden)} approved solutions: {counts['new']} new, "
            f"{counts['changed']} changed, {counts['unchanged']} unchanged, "
            f"{len(missing)} missing from this run"
        )

    parts = [
        f'<header class="page"><h1>{esc(title)}</h1><p class="sub">{" · ".join(sub)}</p></header>',
        "<main>",
        "<h2>Summary</h2>",
        _summary_table(results, states, with_diff=golden is not None),
    ]
    if missing:
        parts.append(
            '<p class="missing"><strong>Approved but missing from this run:</strong> '
            + "".join(f"<code>{esc(m)}</code>" for m in missing)
            + "</p>"
        )

    shown = [
        (entry, anchor, state)
        for entry, anchor, state in zip(
            results, _anchors([e["id"] for e in results]), states, strict=True
        )
        if not diff_only or state in {"new", "changed"}
    ]
    parts.append("<h2>Problems</h2>")
    if diff_only:
        if shown:
            parts.append(
                f'<p class="muted">Showing the {len(shown)} new and changed problems '
                f"of {len(results)}.</p>"
            )
        else:
            parts.append(
                '<p class="muted">No changes: every problem matches its approved solution.</p>'
            )
    elif not results:
        parts.append('<p class="muted">No problems.</p>')
    for entry, anchor, state in shown:
        parts.append(
            _problem(entry, anchor, state, golden.get(entry["id"]) if golden is not None else None)
        )
    parts.append("</main>")

    versions: list[str] = []
    for entry in results:
        version = entry["solution"]["engine_version"]
        if version not in versions:
            versions.append(version)
    engines = ", ".join(f"<code>{esc(v)}</code>" for v in versions) or "none"
    footer = f"Generated by incal.report; engine {engines}."
    return render_page(title=title, body="\n".join(parts), footer=footer)
