"""HTML rendering of one Solution document and of the page shell (docs/09 §3).

Every string taken from a Solution document goes through :func:`esc` before it
reaches the page. Math is written as escaped element text and rendered in the
browser by the inlined KaTeX; without JavaScript the LaTeX source stays
readable. The output depends only on the input (and on the input's order).
"""

from __future__ import annotations

import html
from collections.abc import Mapping, Sequence
from typing import Final, get_args

from incal.present.schema import (
    SCHEMA_ID,
    AnswerDoc,
    AssumptionDoc,
    MathDoc,
    SolutionDoc,
    SolutionStatus,
    StepDoc,
    VerificationDoc,
    VerificationStatus,
)
from incal.report.assets import load_assets
from incal.report.diff import StepMark, iter_steps

SOLUTION_STATUSES: Final[tuple[str, ...]] = get_args(SolutionStatus)
VERIFICATION_STATUSES: Final[tuple[str, ...]] = get_args(VerificationStatus)

_VERIFICATION_SYMBOLS: Final[Mapping[str, str]] = {
    "passed": "✓",
    "numeric": "≈",
    "unknown": "?",
    "failed": "✗",
}
_STEP_MARK_LABELS: Final[Mapping[str, str]] = {
    "add": "new step",
    "mod": "changed",
    "del": "removed",
}
_KNOWN_KINDS: Final[frozenset[str]] = frozenset(
    {"rewrite", "goal", "subproblem", "group", "gap", "info", "check"}
)
_KNOWN_LEVELS: Final[frozenset[str]] = frozenset({"major", "minor", "trivial"})


def esc(text: str) -> str:
    """Escape text for HTML element content and quoted attribute values."""
    return html.escape(text, quote=True)


def status_label(status: str) -> str:
    """Human label of a solution status (``full_steps`` → ``full steps``)."""
    return status.replace("_", " ")


def status_chip(status: str) -> str:
    """A coloured chip for a solution status."""
    css = status if status in SOLUTION_STATUSES else "other"
    return f'<span class="chip st-{css}">{esc(status_label(status))}</span>'


def verification_badge(verification: VerificationDoc) -> str:
    """A coloured badge for a verification status; the method is its tooltip."""
    status = verification["status"]
    css = status if status in VERIFICATION_STATUSES else "unknown"
    symbol = _VERIFICATION_SYMBOLS.get(status, "?")
    label = status.upper() if status == "failed" else status
    return (
        f'<span class="badge v-{css}" title="{esc(verification["method"])}">'
        f"{symbol} {esc(label)}</span>"
    )


def tex(latex: str, *, display: bool = False, text: str | None = None) -> str:
    """One math expression, rendered by KaTeX from the element's text content."""
    if not latex:
        return '<span class="empty">—</span>'
    tooltip = f' title="{esc(text)}"' if text else ""
    if display:
        return f'<div class="tex display"{tooltip}>{esc(latex)}</div>'
    return f'<span class="tex"{tooltip}>{esc(latex)}</span>'


def prose(text: str, *, tag: str = "span", css: str = "", key: str | None = None) -> str:
    """Localized text with inline ``\\(…\\)`` math (rendered by auto-render).

    ``key`` (the Fluent message key) becomes the tooltip.
    """
    classes = f"prose {css}".strip()
    tooltip = f' title="{esc(key)}"' if key else ""
    return f'<{tag} class="{classes}"{tooltip}>{esc(text)}</{tag}>'


def has_verification_failure(doc: SolutionDoc) -> bool:
    """Whether the answer or any step failed verification."""
    return doc["verification"]["status"] == "failed" or any(
        step["verification"]["status"] == "failed" for step in iter_steps(doc["steps"])
    )


def _failed_step_ids(doc: SolutionDoc) -> list[str]:
    return [s["id"] for s in iter_steps(doc["steps"]) if s["verification"]["status"] == "failed"]


# --------------------------------------------------------------------------- #
# Step tree


def _render_step(step: StepDoc, marks: Mapping[str, StepMark]) -> tuple[str, bool]:
    """Return the step's HTML and whether it must be open (to reveal a failure
    or a diff mark in itself or below)."""
    rendered = [_render_step(child, marks) for child in step["children"]]
    status = step["verification"]["status"]
    mark = marks.get(step["id"])
    force_open = status == "failed" or mark is not None or any(f for _, f in rendered)
    level = step["level"] if step["level"] in _KNOWN_LEVELS else "minor"
    kind = step["kind"] if step["kind"] in _KNOWN_KINDS else "info"
    vcss = status if status in VERIFICATION_STATUSES else "unknown"

    classes = ["step", f"lvl-{level}", f"kind-{kind}", f"v-{vcss}"]
    if mark is not None:
        classes.append(f"dm-{mark}")
    is_open = level == "major" or force_open

    summary = [
        f'<span class="sid">{esc(step["id"])}</span>',
        prose(step["title"], css="stitle", key=step["title_key"]),
        verification_badge(step["verification"]),
    ]
    if mark is not None:
        summary.append(f'<span class="chip dmark dm-{mark}">{_STEP_MARK_LABELS[mark]}</span>')
    summary.append(
        f'<code class="rule">{esc(step["rule_id"])}</code> '
        f'<span class="kindlvl">{esc(step["kind"])} · {esc(step["level"])}</span>'
    )

    body: list[str] = []
    if step["explanation"]:
        body.append(prose(step["explanation"], tag="p", css="expl", key=step["explanation_key"]))
    if step["method_note"]:
        body.append(f'<p class="note">Method note: <code>{esc(step["method_note"])}</code></p>')
    if step["before"] or step["after"]:
        body.append(
            '<div class="xform">'
            f"{tex(step['before'], display=True, text=step['before_text'])}"
            '<span class="arrow" aria-label="becomes">→</span>'
            f"{tex(step['after'], display=True, text=step['after_text'])}"
            "</div>"
        )
    if step["bindings"]:
        items = "".join(
            f'<span class="binding">{tex(name)} = {tex(value)}</span>'
            for name, value in step["bindings"].items()
        )
        body.append(f'<div class="kv bindings"><span class="k">Bindings</span>{items}</div>')
    if step["conditions"]:
        items = "".join(f'<span class="cond">{tex(c)}</span>' for c in step["conditions"])
        body.append(f'<div class="kv conditions"><span class="k">Conditions</span>{items}</div>')
    body.append(
        f'<p class="vline">Verification: {verification_badge(step["verification"])} '
        f"{esc(step['verification']['method'])}</p>"
    )
    if rendered:
        body.append('<div class="children">' + "".join(h for h, _ in rendered) + "</div>")

    out = (
        f'<details class="{" ".join(classes)}" data-step-id="{esc(step["id"])}"'
        f"{' open' if is_open else ''}>"
        f"<summary>{' '.join(summary)}</summary>"
        f'<div class="sbody">{"".join(body)}</div>'
        "</details>"
    )
    return out, force_open


def render_steps(steps: Sequence[StepDoc], marks: Mapping[str, StepMark] | None = None) -> str:
    """The step tree as nested ``<details>`` (major steps open)."""
    if not steps:
        return '<p class="muted">No steps.</p>'
    return (
        '<div class="steps">' + "".join(_render_step(s, marks or {})[0] for s in steps) + "</div>"
    )


# --------------------------------------------------------------------------- #
# One solution


def _row(label: str, content: str) -> str:
    return f'<tr><th scope="row">{esc(label)}</th><td>{content}</td></tr>'


def _none() -> str:
    return '<span class="muted">none</span>'


def _assumptions(items: Sequence[AssumptionDoc]) -> str:
    if not items:
        return _none()
    lis = "".join(
        f"<li>{prose(a['message'])} "
        f'<span class="vmethod">— chosen <code>{esc(a["chosen"])}</code> · '
        f"<code>{esc(a['id'])}</code> · <code>{esc(a['message_key'])}</code></span></li>"
        for a in items
    )
    return f'<ul class="assumptions">{lis}</ul>'


def _math_with_text(item: MathDoc, *, display: bool) -> str:
    return (
        f"{tex(item['latex'], display=display, text=item['text'])} <code>{esc(item['text'])}</code>"
    )


def _answer(answer: AnswerDoc | None) -> str:
    if answer is None:
        return '<span class="muted">no answer</span>'
    parts = [
        tex(answer["latex"], display=True, text=answer["text"]),
        f"<code>{esc(answer['text'])}</code>",
    ]
    if answer["alt_forms"]:
        alts = "".join(f"<li>{_math_with_text(m, display=False)}</li>" for m in answer["alt_forms"])
        parts.append(
            f'<div class="alt"><span class="muted">Alternative forms</span><ul>{alts}</ul></div>'
        )
    return "".join(parts)


def _conditions(items: Sequence[MathDoc]) -> str:
    if not items:
        return _none()
    return (
        "<ul>" + "".join(f"<li>{_math_with_text(m, display=False)}</li>" for m in items) + "</ul>"
    )


def _timings(timings: Mapping[str, float]) -> str:
    return (
        '<span class="timings">'
        + " · ".join(f"{esc(name)} {value:.1f} ms" for name, value in timings.items())
        + "</span>"
    )


def render_solution_body(doc: SolutionDoc, *, marks: Mapping[str, StepMark] | None = None) -> str:
    """The solution without page chrome: facts table, then the step tree."""
    problem = doc["problem"]
    parts: list[str] = [
        '<div class="solution">',
        '<div class="sol-head">',
        status_chip(doc["status"]),
        verification_badge(doc["verification"]),
        f'<span class="vmethod">{esc(doc["verification"]["method"])}</span>',
        "</div>",
    ]

    failures: list[str] = []
    if doc["verification"]["status"] == "failed":
        failures.append("the answer")
    failed_steps = _failed_step_ids(doc)
    if failed_steps:
        noun = "step" if len(failed_steps) == 1 else "steps"
        failures.append(f"{noun} " + ", ".join(esc(s) for s in failed_steps))
    if failures:
        parts.append(
            f'<div class="alert" role="alert">✗ Verification FAILED: {"; ".join(failures)}.</div>'
        )
    if "error" in doc:
        parts.append(
            '<div class="warn"><strong>Error:</strong> '
            f'<span class="errorbox">{esc(doc["error"])}</span></div>'
        )
    if doc["schema"] != SCHEMA_ID:
        parts.append(
            f'<div class="warn">Schema <code>{esc(doc["schema"])}</code> is not '
            f"<code>{esc(SCHEMA_ID)}</code>; some fields may be missing.</div>"
        )

    rows = [
        _row(
            "Input",
            f'<code class="src">{esc(problem["input"])}</code>'
            + ("" if doc["status"] == "invalid_input" else tex(problem["input"], display=True)),
        ),
        _row(
            "Parsed",
            tex(problem["latex"], display=True, text=problem["text"])
            + f"<code>{esc(problem['text'])}</code>",
        ),
        _row("Task", f"<code>{esc(problem['task'])}</code>"),
        _row("Assumptions", _assumptions(doc["assumptions"])),
        _row("Answer", _answer(doc["answer"])),
        _row("Conditions", _conditions(doc["conditions"])),
        _row(
            "Engine",
            f"<code>{esc(doc['engine_version'])}</code> · <code>{esc(doc['schema'])}</code> · "
            f"hash <code>{esc(problem['hash'])}</code>",
        ),
    ]
    if "timings_ms" in doc:
        rows.append(_row("Timings", _timings(doc["timings_ms"])))
    parts.append('<table class="facts"><tbody>' + "".join(rows) + "</tbody></table>")

    step_count = sum(1 for _ in iter_steps(doc["steps"]))
    parts.append(f'<h3>Steps <span class="muted">({step_count})</span></h3>')
    parts.append(render_steps(doc["steps"], marks))
    parts.append("</div>")
    return "".join(parts)


# --------------------------------------------------------------------------- #
# Page shell


def render_page(*, title: str, body: str, footer: str) -> str:
    """A complete, self-contained HTML document around ``body``.

    ``title`` is escaped here; ``body`` and ``footer`` must already be HTML
    built from escaped strings.
    """
    assets = load_assets()
    csp = (
        "default-src 'none'; "
        f"script-src {' '.join(assets.script_hashes)}; "
        "style-src 'unsafe-inline'; font-src data:; img-src data:; "
        "base-uri 'none'; form-action 'none'"
    )
    scripts = "".join(f"<script>{s}</script>\n" for s in assets.scripts)
    return (
        "<!DOCTYPE html>\n"
        '<html lang="en">\n<head>\n'
        '<meta charset="utf-8">\n'
        f'<meta http-equiv="Content-Security-Policy" content="{esc(csp)}">\n'
        '<meta name="viewport" content="width=device-width, initial-scale=1">\n'
        '<meta name="generator" content="incal.report">\n'
        f"<title>{esc(title)}</title>\n"
        f"<style>{assets.css}</style>\n"
        "</head>\n<body>\n"
        '<noscript><p class="noscript">JavaScript is off: math is shown as LaTeX source.</p>'
        "</noscript>\n"
        f"{body}\n"
        f'<footer class="page">{footer} Math rendered by KaTeX {esc(assets.katex_version)} '
        "(MIT License, embedded in this file).</footer>\n"
        f"{scripts}"
        "</body>\n</html>\n"
    )


def render_solution_html(solution: SolutionDoc, *, title: str | None = None) -> str:
    """A self-contained HTML review page for one solution."""
    problem = solution["problem"]
    page_title = title if title is not None else f"incal: {problem['text'] or problem['input']}"
    body = (
        f'<header class="page"><h1>{esc(page_title)}</h1></header>\n'
        f"<main>{render_solution_body(solution)}</main>"
    )
    footer = (
        f"Generated by incal.report from engine <code>{esc(solution['engine_version'])}</code>."
    )
    return render_page(title=page_title, body=body, footer=footer)
