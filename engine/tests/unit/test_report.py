"""Tests for the static HTML review report (incal.report, docs/09 §3)."""

from __future__ import annotations

import base64
import copy
import hashlib
import json
import os
import re
import subprocess
import sys
from html import escape
from html.parser import HTMLParser
from importlib import resources
from pathlib import Path

import pytest

from incal.present.schema import SolutionDoc, StepDoc
from incal.report import (
    VOLATILE_KEYS,
    CorpusEntry,
    classify,
    render_corpus_html,
    render_solution_html,
    solution_fingerprint,
)
from incal.report.diff import iter_steps, step_marks

DATA = Path(__file__).resolve().parents[1] / "data"
PAYLOAD = "</script><script>alert(1)</script>"
# XML namespace identifiers inside the KaTeX bundle (createElementNS); never fetched.
NAMESPACE_URIS = {"http://www.w3.org/2000/svg", "http://www.w3.org/1998/Math/MathML"}
ALLOWED_TAGS = {
    "html", "head", "meta", "title", "style", "body", "noscript", "header", "main", "footer",
    "h1", "h2", "h3", "h4", "p", "div", "span", "code", "strong", "ul", "li",
    "table", "thead", "tbody", "tfoot", "tr", "th", "td", "details", "summary", "script",
}  # fmt: skip


# --------------------------------------------------------------------------- #
# Helpers


class Page(HTMLParser):
    """Start tags, the text of ``.tex`` elements and ``<script>`` bodies of a page."""

    def __init__(self, source: str) -> None:
        super().__init__(convert_charrefs=True)
        self.tags: list[tuple[str, dict[str, str | None]]] = []
        self.tex_texts: list[str] = []
        self.scripts: list[str] = []
        self._tex: list[str] | None = None
        self._script: list[str] | None = None
        self.feed(source)
        self.close()

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attributes = dict(attrs)
        self.tags.append((tag, attributes))
        if tag == "script":
            self._script = []
        elif "tex" in (attributes.get("class") or "").split():
            self._tex = []

    def handle_endtag(self, tag: str) -> None:
        if tag == "script" and self._script is not None:
            self.scripts.append("".join(self._script))
            self._script = None
        elif self._tex is not None:
            self.tex_texts.append("".join(self._tex))
            self._tex = None

    def handle_data(self, data: str) -> None:
        if self._script is not None:
            self._script.append(data)
        elif self._tex is not None:
            self._tex.append(data)

    def find(self, tag: str, **attrs: str) -> list[dict[str, str | None]]:
        return [
            a for t, a in self.tags if t == tag and all(a.get(k) == v for k, v in attrs.items())
        ]

    def steps_open(self) -> list[tuple[str, bool]]:
        """(step id, open) for every step ``<details>``, in document order."""
        return [
            (a["data-step-id"] or "", "open" in a)
            for t, a in self.tags
            if t == "details" and "data-step-id" in a
        ]


def load_sample() -> SolutionDoc:
    doc: SolutionDoc = json.loads((DATA / "sample_solution.json").read_text(encoding="utf-8"))
    return doc


@pytest.fixture
def sample() -> SolutionDoc:
    return load_sample()


def step(doc: SolutionDoc, step_id: str) -> StepDoc:
    for s in iter_steps(doc["steps"]):
        if s["id"] == step_id:
            return s
    raise KeyError(step_id)


def entry(pid: str, family: str, doc: SolutionDoc, elapsed: float | None = 1.0) -> CorpusEntry:
    return {"id": pid, "family": family, "solution": doc, "elapsed_ms": elapsed}


def with_status(doc: SolutionDoc, status: str) -> SolutionDoc:
    out = copy.deepcopy(doc)
    out["status"] = status  # type: ignore[typeddict-item]
    return out


def summary_rows(page: str) -> dict[str, list[str]]:
    """Summary table: first cell → the other cells' text."""
    table = re.search(r'<table class="summary">(.*?)</table>', page, re.S)
    assert table is not None
    rows: dict[str, list[str]] = {}
    for row in re.findall(r"<tr>(.*?)</tr>", table.group(1), re.S):
        cells = re.findall(r"<t[hd][^>]*>(.*?)</t[hd]>", row, re.S)
        rows[cells[0]] = cells[1:]
    return rows


def details_section(page: str, anchor: str) -> str:
    """The HTML of one problem section, up to the next problem or the end of <main>."""
    start = page.index(f'id="{anchor}"')
    ends = [
        i
        for i in (page.find('<details class="problem', start), page.find("</main>", start))
        if i >= 0
    ]
    return page[start : min(ends)]


# --------------------------------------------------------------------------- #
# One solution


def test_structure_contains_problem_answer_and_every_step(sample: SolutionDoc) -> None:
    out = render_solution_html(sample)
    page = Page(out)
    problem = sample["problem"]
    assert escape(problem["input"]) in out
    assert problem["latex"] in page.tex_texts
    assert escape(problem["text"]) in out
    assert f"<code>{problem['task']}</code>" in out
    assert escape(sample["assumptions"][0]["message"]) in out
    assert sample["answer"] is not None
    assert sample["answer"]["latex"] in page.tex_texts
    ids = [s["id"] for s in iter_steps(sample["steps"])]
    assert [sid for sid, _ in page.steps_open()] == ids
    for s in iter_steps(sample["steps"]):
        assert f'<span class="sid">{escape(s["id"])}</span>' in out
        assert escape(s["title"]) in out
        assert escape(s["explanation"]) in out
        assert f'<code class="rule">{s["rule_id"]}</code>' in out
        # before/after go into element text, as LaTeX source (no-JS fallback).
        assert s["before"] in page.tex_texts
        assert s["after"] in page.tex_texts
    assert 'Steps <span class="muted">(7)</span>' in out


def test_default_and_explicit_title(sample: SolutionDoc) -> None:
    assert "<title>incal: d/dx(3*x^2 + 5*x - 7)</title>" in render_solution_html(sample)
    out = render_solution_html(sample, title="Review & check")
    assert "<title>Review &amp; check</title>" in out
    assert "<h1>Review &amp; check</h1>" in out


def test_major_steps_open_minor_and_trivial_closed(sample: SolutionDoc) -> None:
    opened = dict(Page(render_solution_html(sample)).steps_open())
    levels = {s["id"]: s["level"] for s in iter_steps(sample["steps"])}
    assert opened == {sid: level == "major" for sid, level in levels.items()}
    assert opened["s1.2"] is False  # minor
    assert opened["s2.1"] is False  # trivial


def test_verification_badges(sample: SolutionDoc) -> None:
    out = render_solution_html(sample)
    assert '<span class="badge v-passed" title="answer agrees with oracle' in out
    assert '<span class="badge v-numeric" title="50-digit evaluation at 6 points">≈ numeric' in out
    assert "v-failed" not in out.split("<body>", 1)[1]
    assert 'role="alert"' not in out


def test_failed_step_is_impossible_to_miss(sample: SolutionDoc) -> None:
    doc = copy.deepcopy(sample)
    step(doc, "s1.2.1")["verification"] = {"status": "failed", "method": "differs at x = 2"}
    step(doc, "s2.1")["verification"] = {"status": "unknown", "method": "not checked"}
    out = render_solution_html(doc)
    page = Page(out)
    assert '<span class="badge v-failed" title="differs at x = 2">✗ FAILED</span>' in out
    assert '<span class="badge v-unknown" title="not checked">? unknown</span>' in out
    assert '<div class="alert" role="alert">✗ Verification FAILED: step s1.2.1.</div>' in out
    failed = page.find("details", **{"data-step-id": "s1.2.1"})
    assert failed and "v-failed" in (failed[0]["class"] or "").split()
    opened = dict(page.steps_open())
    # The failed step and its closed (minor) ancestor are forced open.
    assert opened["s1.2.1"] and opened["s1.2"] and opened["s1"]
    assert opened["s2.1"] is False


def test_bindings_conditions_alt_forms_timings_error(sample: SolutionDoc) -> None:
    doc = copy.deepcopy(sample)
    s = step(doc, "s1.1")
    s["bindings"] = {"u": "x", "dv": "e^{x}\\,dx"}
    s["conditions"] = ["x \\neq 0"]
    s["method_note"] = "method-integration-by-parts"
    assert doc["answer"] is not None
    doc["answer"]["alt_forms"] = [{"latex": "5 + 6x", "text": "5 + 6*x"}]
    doc["conditions"] = [{"latex": "x > 0", "text": "x > 0"}]
    doc["timings_ms"] = {"parse": 3.0, "steps": 140.25}
    doc["error"] = "budget <exceeded>"
    out = render_solution_html(doc)
    texts = Page(out).tex_texts
    for latex in ("u", "x", "dv", "e^{x}\\,dx", "x \\neq 0", "5 + 6x", "x > 0"):
        assert latex in texts
    assert texts.index("dv") == texts.index("u") + 2  # bindings keep the input's order
    assert "Method note: <code>method-integration-by-parts</code>" in out
    assert "parse 3.0 ms · steps 140.2 ms" in out
    assert "budget &lt;exceeded&gt;" in out


def test_highlight_classes_have_distinct_backgrounds(sample: SolutionDoc) -> None:
    out = render_solution_html(sample)
    colours = [
        re.search(rf"\.hl-{n} \{{ background: (#[0-9a-f]{{6}}); \}}", out) for n in range(1, 7)
    ]
    assert all(colours)
    assert len({m.group(1) for m in colours if m}) == 6


# --------------------------------------------------------------------------- #
# Security, self-containment, determinism


def _poison(doc: SolutionDoc) -> SolutionDoc:
    """Put the payload into every user-controllable string of ``doc``."""
    out = copy.deepcopy(doc)
    out["problem"]["input"] = PAYLOAD
    out["problem"]["latex"] = PAYLOAD
    out["problem"]["text"] = PAYLOAD
    out["problem"]["task"] = PAYLOAD
    out["assumptions"][0]["message"] = PAYLOAD
    out["assumptions"][0]["chosen"] = PAYLOAD
    assert out["answer"] is not None
    out["answer"]["latex"] = PAYLOAD
    out["answer"]["alt_forms"] = [{"latex": PAYLOAD, "text": PAYLOAD}]
    out["conditions"] = [{"latex": PAYLOAD, "text": PAYLOAD}]
    out["verification"]["method"] = '"><img src=x onerror=alert(1)>'
    out["error"] = PAYLOAD
    out["timings_ms"] = {PAYLOAD: 1.0}
    out["schema"] = PAYLOAD
    s = step(out, "s1.2")
    s["id"] = '"><script>alert(1)</script>'
    s["rule_id"] = PAYLOAD
    s["title"] = PAYLOAD
    s["explanation"] = PAYLOAD
    s["method_note"] = PAYLOAD
    s["before"] = PAYLOAD
    s["after_text"] = '" onmouseover="alert(1)'
    s["bindings"] = {PAYLOAD: PAYLOAD}
    s["conditions"] = [PAYLOAD]
    return out


def _assert_no_injection(out: str) -> None:
    page = Page(out)
    assert len(page.find("script")) == 3  # KaTeX, auto-render, report.js
    assert {tag for tag, _ in page.tags} <= ALLOWED_TAGS
    for tag, attrs in page.tags:
        assert not any(name.startswith("on") for name in attrs), (tag, attrs)
    markup = out[: out.index("<script>/*! KaTeX ")]  # the page before the inlined scripts
    assert "<script>alert(1)" not in markup
    assert "<img" not in markup
    assert escape(PAYLOAD) in out


def test_solution_strings_cannot_inject_markup(sample: SolutionDoc) -> None:
    doc = _poison(sample)
    out = render_solution_html(doc, title=PAYLOAD)
    _assert_no_injection(out)
    assert f"<title>{escape(PAYLOAD)}</title>" in out
    # LaTeX is still delivered to KaTeX verbatim, as text.
    assert PAYLOAD in Page(out).tex_texts


def test_corpus_strings_cannot_inject_markup(sample: SolutionDoc) -> None:
    poisoned = _poison(sample)
    results = [entry(PAYLOAD, PAYLOAD, poisoned), entry("ok", "f", sample)]
    out = render_corpus_html(
        results, title=PAYLOAD, golden={PAYLOAD: sample, "gone" + PAYLOAD: sample}
    )
    _assert_no_injection(out)


def test_output_is_self_contained(sample: SolutionDoc) -> None:
    out = render_solution_html(sample)
    page = Page(out)
    urls = set(re.findall(r"""https?://[^\s"'<>)\\]+""", out))
    assert urls <= NAMESPACE_URIS
    assert "<link" not in out and "@import" not in out
    assert not [a for _, a in page.tags if "src" in a or "href" in a]
    css_urls = re.findall(r"url\(([^)]{0,30})", out)
    assert css_urls and all(u.startswith("data:font/woff2;base64,") for u in css_urls)
    assert len(css_urls) == 20  # one woff2 per KaTeX font face, no woff/ttf
    assert ".woff)" not in out and ".ttf)" not in out
    version = (resources.files("incal.report") / "vendor" / "katex" / "VERSION").read_text()
    assert f"KaTeX {version.strip()}" in out
    assert "Permission is hereby granted, free of charge" in out  # MIT notice travels along


def test_csp_pins_the_inlined_scripts(sample: SolutionDoc) -> None:
    page = Page(render_solution_html(sample))
    csp = page.find("meta", **{"http-equiv": "Content-Security-Policy"})[0]["content"] or ""
    assert "default-src 'none'" in csp and "font-src data:" in csp
    hashes = re.findall(r"'sha256-([^']+)'", csp)
    assert len(page.scripts) == 3
    for body in page.scripts:
        digest = base64.b64encode(hashlib.sha256(body.encode("utf-8")).digest()).decode("ascii")
        assert digest in hashes


def test_katex_options(sample: SolutionDoc) -> None:
    script = Page(render_solution_html(sample)).scripts[2]
    assert "throwOnError: false" in script
    assert 'strict: "ignore"' in script
    assert 'ctx.command === "\\\\htmlClass"' in script
    assert 'delimiters: [{ left: "\\\\(", right: "\\\\)", display: false }]' in script
    assert "el.textContent" in script and ".innerHTML" not in script


def test_vendored_katex_files() -> None:
    root = resources.files("incal.report") / "vendor" / "katex"
    assert re.fullmatch(r"\d+\.\d+\.\d+\n", (root / "VERSION").read_text())
    assert (root / "LICENSE").read_text().startswith("The MIT License (MIT)")
    for name in ("katex.min.js", "katex.min.css"):
        assert (root / name).is_file()
    assert (root / "contrib" / "auto-render.min.js").is_file()
    fonts = [p.name for p in (root / "fonts").iterdir()]
    assert len(fonts) == 20 and all(f.endswith(".woff2") for f in fonts)


def test_rendering_is_deterministic(sample: SolutionDoc) -> None:
    assert render_solution_html(sample) == render_solution_html(load_sample())
    results = [entry("a", "f", sample), entry("b", "g", with_status(sample, "unsolved"))]
    golden = {"a": sample, "z": sample}
    first = render_corpus_html(results, title="t", golden=golden)
    assert first == render_corpus_html(copy.deepcopy(results), title="t", golden=dict(golden))


def test_rendering_is_independent_of_hash_seed() -> None:
    code = (
        "import copy, hashlib, json, sys\n"
        "from incal.report import render_corpus_html\n"
        "doc = json.load(open(sys.argv[1], encoding='utf-8'))\n"
        "other = copy.deepcopy(doc); other['status'] = 'timeout'\n"
        "results = [{'id': f'p{i}', 'family': f'fam{i % 4}', 'elapsed_ms': i / 3,\n"
        "            'solution': doc if i % 2 else other} for i in range(12)]\n"
        "golden = {f'p{i}': doc for i in range(0, 16, 3)}\n"
        "out = render_corpus_html(results, title='seed', golden=golden)\n"
        "print(hashlib.sha256(out.encode()).hexdigest())\n"
    )
    digests = set()
    for seed in ("0", "1", "12345"):
        env = {**os.environ, "PYTHONHASHSEED": seed}
        run = subprocess.run(
            [sys.executable, "-c", code, str(DATA / "sample_solution.json")],
            capture_output=True,
            text=True,
            env=env,
            check=True,
        )
        digests.add(run.stdout.strip())
    assert len(digests) == 1


# --------------------------------------------------------------------------- #
# Fingerprint and diff helpers


def test_fingerprint_ignores_volatile_keys_and_key_order(sample: SolutionDoc) -> None:
    timed = copy.deepcopy(sample)
    timed["timings_ms"] = {"parse": 3.0, "steps": 140.0}
    assert "timings_ms" in VOLATILE_KEYS
    assert solution_fingerprint(timed) == solution_fingerprint(sample)
    timed["timings_ms"] = {"parse": 99.0}
    assert solution_fingerprint(timed) == solution_fingerprint(sample)
    reordered: SolutionDoc = json.loads(
        json.dumps(sample), object_pairs_hook=lambda p: dict(reversed(p))
    )
    assert solution_fingerprint(reordered) == solution_fingerprint(sample)
    fp = solution_fingerprint(timed)
    assert "timings_ms" not in json.loads(fp)
    assert fp == json.dumps(
        json.loads(fp), sort_keys=True, ensure_ascii=False, separators=(",", ":")
    )


def test_fingerprint_sees_content_changes(sample: SolutionDoc) -> None:
    changed = copy.deepcopy(sample)
    step(changed, "s2.1")["explanation"] = "Adding \\(0\\) changes nothing."
    assert solution_fingerprint(changed) != solution_fingerprint(sample)
    assert classify(changed, sample) == "changed"
    assert classify(sample, copy.deepcopy(sample)) == "unchanged"
    assert classify(sample, None) == "new"


def test_step_marks_align_steps_by_id(sample: SolutionDoc) -> None:
    new = copy.deepcopy(sample)
    step(new, "s1.2.2")["after"] = "6x"
    new["steps"][1]["children"] = []  # drop s2.1
    extra = copy.deepcopy(step(new, "s1.1"))
    extra["id"] = "s1.3"
    new["steps"][0]["children"].append(extra)
    old_marks, new_marks = step_marks(sample["steps"], new["steps"])
    assert old_marks == {"s1.2.2": "mod", "s2.1": "del"}
    assert new_marks == {"s1.2.2": "mod", "s1.3": "add"}


# --------------------------------------------------------------------------- #
# Corpus report


def test_corpus_summary_counts(sample: SolutionDoc) -> None:
    failed = copy.deepcopy(sample)
    step(failed, "s2.1")["verification"]["status"] = "failed"
    answer_failed = with_status(sample, "answer_only")
    answer_failed["verification"]["status"] = "failed"
    results = [
        entry("d1", "diff.basic", sample),
        entry("d2", "diff.basic", with_status(sample, "partial_steps")),
        entry("d3", "diff.basic", failed),
        entry("i1", "int.parts", with_status(sample, "unsolved"), None),
        entry("i2", "int.parts", with_status(sample, "timeout")),
        entry("i3", "int.parts", answer_failed),
        entry("a1", "alg.linear", with_status(sample, "invalid_input")),
    ]
    out = render_corpus_html(results, title="Corpus")
    rows = summary_rows(out)
    header = next(iter(rows))
    assert rows[header] == [
        "Problems", "full steps", "partial steps", "answer only", "unsolved",
        "invalid input", "timeout", "verification failures",
    ]  # fmt: skip
    # Families are sorted; columns: problems, 6 statuses, verification failures.
    assert list(rows)[1:] == ["alg.linear", "diff.basic", "int.parts", "Total"]
    assert rows["alg.linear"] == ["1", "0", "0", "0", "0", "1", "0", "0"]
    assert rows["diff.basic"] == ["3", "2", "1", "0", "0", "0", "0", "1"]
    assert rows["int.parts"] == ["3", "0", "0", "1", "1", "0", "1", "1"]
    assert rows["Total"] == ["7", "2", "1", "1", "1", "1", "1", "2"]
    assert out.count('<td class="bad">') == 3
    assert "7 problems in 3 families" in out
    # Every problem is an expandable section, in input order; failures are open.
    problems = re.findall(r'<details class="(problem[^"]*)" id="([^"]+)"( open)?>', out)
    assert [pid for _, pid, _ in problems] == [
        "p-d1",
        "p-d2",
        "p-d3",
        "p-i1",
        "p-i2",
        "p-i3",
        "p-a1",
    ]
    assert {pid for _, pid, is_open in problems if is_open} == {"p-d3", "p-i3"}
    assert all("has-failure" in cls for cls, pid, _ in problems if pid in {"p-d3", "p-i3"})
    assert '<span class="elapsed">1.0 ms</span>' in out
    assert "new" not in rows[header]


def test_corpus_anchors_are_unique_and_safe(sample: SolutionDoc) -> None:
    out = render_corpus_html(
        [entry("a b", "f", sample), entry("a_b", "f", sample), entry("a b", "f", sample)], title="t"
    )
    assert re.findall(r'<details class="problem[^"]*" id="([^"]+)"', out) == [
        "p-a_b",
        "p-a_b-2",
        "p-a_b-3",
    ]


def test_empty_corpus(sample: SolutionDoc) -> None:
    out = render_corpus_html([], title="Nothing")
    assert "0 problems in 0 families" in out and "No problems." in out
    assert summary_rows(out)["Total"] == ["0"] * 8


@pytest.fixture
def diff_run(sample: SolutionDoc) -> tuple[list[CorpusEntry], dict[str, SolutionDoc]]:
    """a: unchanged (only volatile keys differ), b: changed, c: new; d: approved, missing."""
    golden_a = copy.deepcopy(sample)
    golden_a["timings_ms"] = {"parse": 1.0}
    run_a = copy.deepcopy(sample)
    run_a["timings_ms"] = {"parse": 7.5}
    run_a["engine_version"] = "0.2.0+rules.2027.01.0"
    run_b = copy.deepcopy(sample)
    assert run_b["answer"] is not None
    run_b["answer"]["latex"] = "5 + 6x"
    step(run_b, "s1.2.1")["explanation"] = "We move the factor \\(3\\) out."
    results = [
        entry("a", "diff.basic", run_a),
        entry("b", "diff.basic", run_b),
        entry("c", "diff.chain", copy.deepcopy(sample)),
    ]
    golden = {"d": sample, "b": sample, "a": golden_a}
    return results, golden


def test_diff_mode_classifies_new_changed_unchanged(
    diff_run: tuple[list[CorpusEntry], dict[str, SolutionDoc]],
) -> None:
    results, golden = diff_run
    out = render_corpus_html(results, title="Diff", golden=golden)
    problems = re.findall(r'<details class="problem ds-(\w+)" id="p-(\w)"( open)?>', out)
    assert problems == [("unchanged", "a", ""), ("changed", "b", " open"), ("new", "c", " open")]
    rows = summary_rows(out)
    assert rows[next(iter(rows))][-3:] == ["new", "changed", "unchanged"]
    assert rows["diff.basic"][-3:] == ["0", "1", "1"]
    assert rows["diff.chain"][-3:] == ["1", "0", "0"]
    assert rows["Total"][-3:] == ["1", "1", "1"]
    assert "compared with 3 approved solutions: 1 new, 1 changed, 1 unchanged, 1 missing" in out
    assert "Approved but missing from this run:</strong> <code>d</code>" in out
    assert out.count('<div class="sbs">') == 1


def test_diff_only_shows_new_and_changed_side_by_side(
    diff_run: tuple[list[CorpusEntry], dict[str, SolutionDoc]],
) -> None:
    results, golden = diff_run
    out = render_corpus_html(results, title="Diff", golden=golden, diff_only=True)
    ids = re.findall(r'<details class="problem[^"]*" id="p-(\w)"', out)
    assert ids == ["b", "c"]
    assert "Showing the 2 new and changed problems of 3." in out
    assert summary_rows(out)["Total"][-3:] == ["1", "1", "1"]  # summary covers the whole run

    changed = details_section(out, "p-b")
    assert "<strong>Changed:</strong> answer, steps." in changed
    golden_col = changed.index('<div class="col golden"><h4>Approved (golden)</h4>')
    new_col = changed.index('<div class="col new"><h4>New</h4>')
    assert golden_col < new_col
    assert changed.index(">6x + 5</div>", golden_col) < new_col  # approved answer, left
    assert changed.index(">5 + 6x</div>", new_col) > new_col  # new answer, right
    # The changed step is marked in both trees, and its closed (minor) parent opens.
    page = Page(changed)
    marked = [
        a
        for _, a in page.tags
        if "dm-mod" in (a.get("class") or "").split() and "data-step-id" in a
    ]
    assert [a["data-step-id"] for a in marked] == ["s1.2.1", "s1.2.1"]
    assert [is_open for sid, is_open in page.steps_open() if sid == "s1.2"] == [True, True]
    assert [is_open for sid, is_open in page.steps_open() if sid == "s2.1"] == [False, False]

    # New problems are shown as a single solution.
    assert '<div class="sbs">' not in details_section(out, "p-c")


def test_diff_only_with_no_changes(sample: SolutionDoc) -> None:
    out = render_corpus_html(
        [entry("a", "f", sample)], title="t", golden={"a": sample}, diff_only=True
    )
    assert "No changes: every problem matches its approved solution." in out
    assert '<details class="problem' not in out


def test_diff_only_requires_golden(sample: SolutionDoc) -> None:
    with pytest.raises(ValueError, match="golden"):
        render_corpus_html([entry("a", "f", sample)], title="t", diff_only=True)
