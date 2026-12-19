# CLAUDE.md — conventions for agents working on incal

incal is the backend of a step-by-step math solver: LaTeX in → verified
answer + human-style steps out. Read `docs/00-executive-summary.md` first;
the design lives in `docs/` and decisions in `docs/adr/`.

## Absolute rules

- **No LLM at runtime.** The engine must never call a model, import an AI SDK
  (`openai`, `anthropic`, `transformers`, `torch`, …) or use the network.
  LLMs are for development only (ADR-0001, ADR-0010).
- **Never `sympify`, `eval`, `exec` or `parse_expr` user strings.** User input
  goes only through `incal.parse`.
- **SymPy only behind `incal.oracle`.** Rules, steps and presentation use
  `incal.ir`, which never auto-simplifies (ADR-0004).
- **Expected answers in tests come from oracles** (SymPy/Giac/FriCAS) or a
  human, never from an agent's own reasoning.
- **Determinism:** no iteration over unordered sets of expressions in output
  paths; random checks use the seed derived from the problem hash.
- **Every step must verify.** Do not weaken verification to make a test pass;
  `simplify(...) == 0` is never the only check.

## Rules and texts

- One rule = id (`family.name`), pattern/goal + guard, cost, level, message
  key(s), optional method note. Guards must state every side condition
  (`n ≠ −1`, positivity for log rules, interval for trig substitutions).
- Explanations are Fluent message keys in `locales/en/*.ftl`; short,
  present tense, "we", say *why* for non-obvious choices.
- Golden step trees change only with a rendered HTML diff attached to the PR.

## Workflow

- One work package per branch/PR (docs/12-development-workflow.md §2).
- CI gates: ruff, mypy --strict, tests, corpus verification (0 failures),
  coverage non-regression, determinism, latency budget, banned imports.
- New dependencies need an ADR. License: AGPL-3.0-or-later.
