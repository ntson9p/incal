"""Static, self-contained HTML review report (docs/09 §3, docs/12 §4).

Renders Solution documents (:mod:`incal.present.schema`) for human review:
one problem, or a corpus run with a summary table and an optional diff
against approved golden solutions. Each call returns one HTML file with
KaTeX (vendored, MIT) inlined; viewing it needs no network.
"""

from __future__ import annotations

from incal.report.corpus import CorpusEntry, render_corpus_html
from incal.report.diff import VOLATILE_KEYS, DiffState, classify, solution_fingerprint
from incal.report.render import render_solution_html

__all__ = [
    "VOLATILE_KEYS",
    "CorpusEntry",
    "DiffState",
    "classify",
    "render_corpus_html",
    "render_solution_html",
    "solution_fingerprint",
]
