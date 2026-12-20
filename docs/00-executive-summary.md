# 00 · Executive summary

**Goal.** A solver *backend* as good as Symbolab **and Wolfram|Alpha** in
mathematics, or better: LaTeX in → verified answer + human-style
step-by-step solution out, for as many problem types as possible, with **no
LLM** anywhere in the product.

## The recommended solution in one picture

```mermaid
flowchart LR
    IN[LaTeX<br/>via HTTP API or CLI] --> PARSE[Own LaTeX parser<br/>→ own expression IR<br/>+ reported assumptions]
    PARSE --> ROUTE[Router:<br/>which task?]
    ROUTE --> STEP[Step engine<br/>rules + strategies + search<br/>one plug-in per problem family]
    ROUTE --> ORACLE["Answer-engine portfolio<br/>SymPy · FriCAS · Giac · Maxima · PARI/GP"]
    STEP --> VERIFY[Verifier<br/>every step + final answer]
    ORACLE --> VERIFY
    VERIFY --> OUT[Solution JSON<br/>LaTeX steps · highlights ·<br/>English text · alternate forms]
    OUT --> REP[Static HTML report<br/>for reviewing steps]
```

## Decisions

| Topic | Decision | Record |
|---|---|---|
| Core approach | Deterministic rules and strategies; template text; no LLM at runtime | [ADR-0001](adr/0001-deterministic-rule-based-core.md) |
| Product surface | **Backend only**: Python library, CLI, HTTP API, static HTML review report; no GUI, no visual math input | [ADR-0009](adr/0009-backend-only-scope.md) |
| Deployment | Server-side solver behind a versioned JSON API; one container + SQLite to start | [ADR-0002](adr/0002-server-side-solver.md) |
| Language & CAS | Python 3.13 + **SymPy ≥ 1.15** | [ADR-0003](adr/0003-python-sympy-core.md) |
| Representation | **Own expression tree** that never auto-simplifies | [ADR-0004](adr/0004-own-expression-ir.md) |
| Input | **LaTeX only** in v1, through an **own parser** with an explicit ambiguity table and reported assumptions | [ADR-0005](adr/0005-own-latex-parser.md), [08](08-input-formats-cost.md) |
| Correctness | **Two engines + mandatory verification** of every step and answer | [ADR-0008](adr/0008-two-engines-and-verification.md) |
| Wolfram\|Alpha parity | All of Wolfram\|Alpha's *mathematics*; one solution per query; no plots; LaTeX + `task` field | [ADR-0011](adr/0011-wolfram-alpha-math-parity.md), [13](13-wolfram-alpha-parity.md) |
| Answer breadth | **Portfolio of open engines** (SymPy, FriCAS, Giac, Maxima, later PARI/GP); every candidate verified, the best form chosen. Rubi was measured as a step source and is not used at runtime for now | [ADR-0012](adr/0012-oracle-portfolio.md), [ADR-0016](adr/0016-no-runtime-rubi-provider.md) |
| License | **AGPL-3.0-or-later**; GPL components allowed → **Giac** as a second oracle | [ADR-0006](adr/0006-open-source-gpl.md) |
| Order of work | Derivatives → integrals → limits, then equations and optimization, series/sums/ODEs/transforms, linear algebra and complex analysis, number theory and special functions, statistics and K-12 | [ADR-0007](adr/0007-calculus-first.md), [10](10-roadmap.md) |
| Language of explanations | English first; all text via message keys, so translations need no code change | [ADR-0009](adr/0009-backend-only-scope.md) |
| Team & process | One developer + AI coding agents; LLMs at development time only, guarded by CI | [ADR-0010](adr/0010-agent-assisted-development.md), [12](12-development-workflow.md) |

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
- **Wolfram|Alpha-level answers are reachable with open engines:** on the
  same benchmark Mathematica solves 97.4%; the union of open engines
  including Rubi solves **98.3%**, 83% without Rubi. ODEs stay the largest gap
  (SymPy 71.5% vs Mathematica 95.4%). →
  [research 05](research/05-open-source-answer-parity.md)
- **Our portfolio spike** (88 hard problems; SymPy, Rubi port, Maxima, Giac,
  FriCAS): the union solved **87**, SymPy alone 79. SymPy and FriCAS returned
  3 wrong answers between them, and verification caught all 3. →
  [spike 3](../research/spikes/README.md#spike-3-multi-engine-portfolio)
- **No open library gives limit steps**, so the limit solver is native. →
  [research](research/01-cas-and-step-engines.md)
- **How the industry does it:** Wolfram|Alpha and Photomath use hand-written
  human-style rules, separate from the answer algorithms. →
  [research](research/03-step-generation-methods.md)

## Input formats

LaTeX only in v1. If another format is added later, **plain-text calculator
syntax** has the best value (3–4 engineer-weeks); MathML (2–3 wk), photo OCR
(3–5 wk + running cost) and others wait for demand. →
[08](08-input-formats-cost.md)

## Plan

v1.0 (derivatives, integrals, limits; verified; behind an API) in roughly
**7–9 months** for one developer with AI agents. Symbolab-like breadth takes
roughly 15–18 months, Wolfram|Alpha-level breadth in mathematics roughly
19–24 months. The bottleneck is review time, so Phase 0
builds the review tools (HTML step diffs, corpus reports, CI gates) first. →
[10](10-roadmap.md), [12](12-development-workflow.md)

## Biggest risks

Steps that are correct but not human-like; subtle bugs in agent-written rules;
the long tail of unsolved problems; wrong answers; Python performance; bus
factor of one; the remaining answer gap to Mathematica (ODEs, PDEs); running
several engines; the Rubi port. Each has a mitigation built into the architecture or the
workflow. → [11](11-risks.md)
