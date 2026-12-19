# ADR-0005: Own LaTeX parser with explicit ambiguity rules

**Status:** Accepted

## Context
Spike on 40 typical inputs ([results](../../research/spikes/README.md)):
SymPy's ANTLR backend gave the intended reading for 26 and was silently wrong
for 12 (including accepting `x -` as `x`); the Lark backend (1.15rc3) got 25,
was silently wrong or evaluated eagerly for 7 (`\log_2 8 → 3`), and no backend
treats `e`/`i` as constants.

## Decision
Write a Pratt parser producing a raw presentation tree, followed by a
rule-based interpretation pass that outputs IR plus a list of assumptions with
alternatives. The ambiguity table in [04](../04-latex-input.md) is the
specification. SymPy's parsers and CortexJS are kept as differential-testing
oracles.

## Consequences
- + Correct constants, no eager evaluation, no silent drops, explainable
  assumptions, one interpretation pass shared by future input formats.
- − 6–8 engineer-weeks for a robust first version; ongoing maintenance.

## Alternatives
- SymPy Lark backend with patches (still evaluates and misreads constants).
- CortexJS Compute Engine parser (best available, but TypeScript and pre-1.0
  with fast churn).
