# incal engine

The `incal` Python library: LaTeX in, verified answer and human-style steps
out, with no LLM at runtime. See the [project README](../README.md) and the
[design documents](../docs/README.md).

## Quick start

```bash
uv venv .venv && uv pip install -p .venv -e ".[dev]"
.venv/bin/incal solve '\frac{d}{dx}\left(3x^2+5x-7\right)'
.venv/bin/incal solve '\frac{d}{dx}\sqrt{x}' --json
.venv/bin/incal explain '\frac{d^2}{dx^2}x^5' --html one.html
.venv/bin/incal corpus run tests/corpora/derivatives_phase0.toml --html report.html \
    --golden tests/golden/derivatives_phase0 --diff
.venv/bin/pytest
```

From Python:

```python
from incal.pipeline import solve

doc = solve(r"\frac{d}{dx}\left(3x^2+5x-7\right)")
doc["status"], doc["answer"]["latex"]   # ('full_steps', '6x + 5')
```

`solve` returns the Solution document (`incal.solution/1`,
[docs/09](../docs/09-api-cli-and-report.md)): status, answer, assumptions,
conditions, verification and the step tree.

## Package map

| Package | What it does |
|---|---|
| `incal.parse` | LaTeX → IR plus the assumptions made while reading it |
| `incal.ir` | immutable expression nodes (no auto-evaluation), paths, matcher, normal forms |
| `incal.router` | parsed expression + task → goal |
| `incal.core` | rules, goal rules, strategy combinators, search, the step tree |
| `incal.solvers` | one package per kind of problem: `derivative`, `integral`, `limit`, `equation`, `inequality`, `system`, `iteration`, `analysis`, `identity`, `sums`, `series`, `taylor`, `expansions`, `recurrences` |
| `incal.algebra` | clean-up rules (Simplify) |
| `incal.verify` | checks every step and answer: proofs (induction, exact expansions, enclosures, certificates) where there is one, else exact rational sampling and 50-digit evaluation |
| `incal.oracle` | answer engines behind adapters; the only place that imports SymPy |
| `incal.present` | LaTeX/text printers, Fluent messages, Solution document |
| `incal.report` | static HTML review report (vendored KaTeX), golden-file diff |
| `incal.pipeline` | `solve()`: parse → route → steps → verify → oracle → document |
| `incal.cli` | the `incal` command |

## Review workflow

1. `incal corpus run FILE --golden DIR --diff --html report.html` shows only
   new and changed solutions, side by side with the approved ones.
2. After reviewing the HTML, `--update-golden` approves them; commit the
   changed golden JSON files with the rendered report attached to the PR.
3. CI runs the corpus with `--check-golden`: any unreviewed change fails.

## Checks (as in CI)

```bash
.venv/bin/ruff check src tests tools && .venv/bin/ruff format --check src tests tools
.venv/bin/mypy
.venv/bin/python tools/check_policy.py
.venv/bin/pytest --cov=incal
```
