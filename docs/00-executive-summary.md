# 00 · Executive summary

**Goal.** A Symbolab-like solver: LaTeX in → verified answer + human-style
step-by-step solution out, for as many problem types as possible, with **no
LLM** anywhere in the core.

## The recommended solution in one picture

```mermaid
flowchart LR
    IN[LaTeX<br/>from MathLive editor or API] --> PARSE[Own LaTeX parser<br/>→ own expression IR<br/>+ reported assumptions]
    PARSE --> ROUTE[Router:<br/>which task?]
    ROUTE --> STEP[Step engine<br/>rules + strategies + search<br/>one plug-in per problem family]
    ROUTE --> ORACLE[Answer engines<br/>SymPy · Giac · FriCAS]
    STEP --> VERIFY[Verifier<br/>every step + final answer]
    ORACLE --> VERIFY
    VERIFY --> OUT[Solution JSON<br/>KaTeX steps · highlights ·<br/>localized text · graphs]
```

## Decisions

| Topic | Decision | Why |
|---|---|---|
| Core approach | Deterministic rules and strategies; template text | Requirement; reproducible and verifiable ([ADR-0001](adr/0001-deterministic-rule-based-core.md)) |
| Deployment | Server API + web front end; mobile later on the same API | Your choice ([ADR-0002](adr/0002-server-side-solver.md)) |
| Language & CAS | Python 3.13 + **SymPy ≥ 1.15** | Largest permissive CAS; built-in integration step trees ([ADR-0003](adr/0003-python-sympy-core.md)) |
| Representation | **Own expression tree** that never auto-simplifies | SymPy rewrites the problem before we can explain it ([ADR-0004](adr/0004-own-expression-ir.md)) |
| Input | **Own LaTeX parser** with an explicit ambiguity table and user-visible assumptions | SymPy's parsers misread `e`, `i`, drop input silently, evaluate eagerly ([ADR-0005](adr/0005-own-latex-parser.md)) |
| Correctness | **Two engines + mandatory verification** of every step and answer | Bugs exist in every CAS; we found one ([ADR-0008](adr/0008-two-engines-and-verification.md)) |
| Licensing | Open source; GPL components allowed → **Giac** as a second oracle; AGPL proposed for `incal` | Your choice ([ADR-0006](adr/0006-open-source-gpl.md)) |
| Order | Derivatives → integrals → limits, then equations, series/ODEs, linear algebra, K-12 | Your choice ([ADR-0007](adr/0007-calculus-first.md)) |
| Front end | TypeScript, **MathLive** input (users never need to type LaTeX), **KaTeX** rendering with MathML, function-plot graphs | All MIT; the same family of tools Symbolab uses |

## Evidence gathered (December 2026)

- **Integration steps:** SymPy 1.15rc3's `manualintegrate` gave complete,
  textbook-style step trees for **81/81** representative integrals in 13.7 s
  total (SymPy 1.14: 70/81 in 49 s, plus one **wrong** antiderivative caught by
  our derivative check). → [spike](../research/spikes/README.md)
- **LaTeX parsing:** on 40 typical inputs, SymPy's ANTLR parser was silently
  wrong 12 times; the improved Lark parser 7 times; neither knows `e`/`i`. →
  [spike](../research/spikes/README.md)
- **Breadth reference:** on a 106,812-integral benchmark, Rubi (rule-based,
  MIT, ~7,500 rules) solves 93%, FriCAS 77%, Giac 58%, SymPy 42%. Rubi is the
  path to breadth for integration *with* steps. →
  [research](research/01-cas-and-step-engines.md)
- **No open library gives limit steps**, so the limit solver is native. →
  [research](research/01-cas-and-step-engines.md)
- **How the industry does it:** Wolfram|Alpha and Photomath use hand-written
  human-style rules, separate from the answer algorithms. →
  [research](research/03-step-generation-methods.md)

## Input formats

LaTeX stays the core format. Add **plain-text calculator syntax** early
(3–4 engineer-weeks, high demand). Everything else (MathML 2–3 wk, OCR 3–5 wk +
running cost, …) waits for demand. → [08](08-input-formats-cost.md)

## Plan

v1.0 (derivatives, integrals, limits) in roughly **7–9 months** with 2–3
engineers, then breadth phases. → [10](10-roadmap.md)

## Biggest risks

Steps that are correct but not human-like; the long tail of unsolved
problems; wrong answers; Python performance. Each has a mitigation built into
the architecture. → [11](11-risks.md)
