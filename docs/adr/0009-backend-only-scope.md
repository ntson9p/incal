# ADR-0009: Backend core only; no GUI; LaTeX-only input; English first

**Status:** Accepted (product owner, 2026-12-19)

## Context
The project is built by one developer with AI coding agents. The product
owner wants to focus entirely on the backend core and skip (or radically
simplify) any front end or graphical math input.

## Decision
v1 deliverables are:

1. **`incal` Python library** — parse, solve, verify, present.
2. **CLI** — `incal solve`, `incal explain` (text, JSON, or a static HTML
   report).
3. **HTTP API** — a thin FastAPI service exposing the same functions.
4. **Static HTML report** — a single self-contained file per solution (or per
   corpus run) rendered with KaTeX. It exists so humans can *review step
   quality*; it is not a product UI and has no input editor.

Not in v1: web app, MathLive/visual editor, graphs rendering (solutions only
carry graph *specifications* in JSON), mobile apps, accessibility features of
a UI, and every input format other than **LaTeX strings**. Explanations are
**English only**, but all text still goes through message keys so other
languages can be added without code changes.

## Consequences
- + All effort goes into the parts that make the product valuable: parsing,
  rules, strategies, verification, explanation text.
- + Simpler operations: one container, no front-end build pipeline.
- − Users must supply LaTeX themselves until a client exists (acceptable for
  an API-first core; editors such as MathLive can be added by any client
  later).
- The API's response format (LaTeX with `\htmlClass` highlight markup,
  localized text, graph specs) is designed so a future client needs no engine
  change.
