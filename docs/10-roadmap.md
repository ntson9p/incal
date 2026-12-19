# 10 · Roadmap

## Planning assumptions

- **One developer** working with AI coding agents
  ([ADR-0010](adr/0010-agent-assisted-development.md)); **backend only**
  ([ADR-0009](adr/0009-backend-only-scope.md)); LaTeX input; English text.
- Agents write most code, tests, rule templates and corpora. The developer
  designs the contracts, reviews, and judges mathematical correctness and step
  quality. **The binding constraint is the developer's review time, not code
  writing.** The [development workflow](12-development-workflow.md) is built
  to make review fast (automatic gates, rendered step diffs).
- Durations below are **estimates with wide uncertainty**. Re-estimate after
  Phase 1 using measured velocity (rules merged per week, review hours per
  rule family).

```mermaid
gantt
    dateFormat  YYYY-MM-DD
    axisFormat  %b %Y
    section v1 calculus backend
    P0 Contracts and foundations    :p0, 2027-01-04, 6w
    P1 Parser, derivatives, algebra :p1, after p0, 8w
    P2 Integrals                    :p2, after p1, 10w
    P3 Limits                       :p3, after p2, 8w
    v1.0 calculus backend           :milestone, after p3, 0d
    section breadth
    P4 Equations and functions      :p4, after p3, 8w
    P5 Series, ODEs, Laplace        :p5, after p4, 10w
    P6 Linear algebra, multivariable, complex :p6, after p5, 10w
    P7 K-12, statistics, more languages, plain text :p7, after p6, 8w
```

v1.0 (derivatives, integrals, limits — verified, with steps, behind an API)
lands roughly **6–8 months** after the start; broad Symbolab-like coverage
roughly **15–20 months** after the start.

## Phase 0 — Contracts and foundations (≈ 4–6 weeks)

The contracts everything else is generated against. **Review these by hand
with the most care**; mistakes here multiply.

| Deliverable | Notes |
|---|---|
| Repo skeleton, CI (lint, `mypy --strict`, tests, determinism check), `CLAUDE.md` | conventions agents must follow |
| `incal.ir`: nodes, paths, printer (LaTeX + text), basic matcher | [03](03-math-core-ir.md) |
| `incal.core`: rule registry, goal rules, strategy combinators, simple best-first search, step-tree schema | [05](05-step-engine.md) |
| `incal.verify` v1: exact-rational and high-precision sampling | [07](07-verification-and-quality.md) |
| `incal.oracle.sympy_adapter` (pinned SymPy ≥ 1.15) | readability normalizations |
| `incal.present` + Fluent messages (English) | |
| `incal.report` static HTML report with diff mode; `incal` CLI; corpus runner; golden-file workflow | the review tools come **first** |

Exit criteria

- A hand-written derivative rule set (power, sum, constant multiple) runs end
  to end: LaTeX → steps → verified → HTML report.
- The verifier catches 100% of a set of deliberately wrong steps.
- CI proves determinism (two runs, byte-identical output).

## Phase 1 — Parser, derivatives, algebra core (≈ 6–8 weeks)

| Deliverable | Agent-parallel work packages |
|---|---|
| LaTeX parser v1: normalizer, tokenizer, Pratt parser, every row of the ambiguity table, errors | one package per ambiguity group; differential tests against SymPy's parsers |
| Derivative solver: all rules, higher order, at a point, tangent/normal, implicit, logarithmic, partial | one package per rule group + corpus of 500 problems |
| Algebra sub-steps: fractions, like terms, distribution, exponent/log rules, basic factoring, target-directed "Simplify" | one package per rule group |
| `incal_service`: FastAPI, worker pool with limits, SQLite cache and unsolved log | small |

Exit criteria: ≥ 98% full steps on the 500-problem derivative corpus; 0
verification failures; p95 < 2 s; developer review of 50 rendered solutions.

## Phase 2 — Integrals (≈ 8–10 weeks)

| Deliverable | Agent-parallel work packages |
|---|---|
| Adapter: SymPy `manualintegrate` rule tree → `incal` steps | ≈ 60 rule classes → templates, in parallel |
| Native rules for the most used methods (substitution, parts, partial fractions) | per method |
| Definite and improper integrals with continuity/singularity checks, symmetry shortcuts, numeric fallback | |
| Giac oracle bridge and cross-checks | |
| **Rubi provider spike** | three agents build the three candidates (Symja sidecar, `rubi-integrate`, own compiler prototype) in parallel against the same benchmark; the developer picks |

Exit criteria: ≥ 95% full steps on a ~1,000-problem textbook integral corpus;
measured coverage on a stratified Rubi-suite sample; 0 verification failures;
p95 < 4 s.

## Phase 3 — Limits (≈ 6–8 weeks) → v1.0

Native limit solver ([06 §3](06-solvers-by-domain.md)): substitution,
factor/cancel, conjugates, dominant terms, standard limits, indeterminate
powers, L'Hôpital with guards, series, squeeze, one-sided limits, sequences.

Exit criteria: ≥ 90% full steps on a 500-problem limit corpus; 0 verification
failures; the developer (optionally with a teacher) rates 50 random calculus
solutions ≥ 4/5. **v1.0: public API for derivatives, integrals and limits.**

## Phase 4 — Equations and functions (≈ 8 weeks)

Equations of all kinds, inequalities, systems, function analysis (domain,
range, asymptotes, extrema, concavity), applications of derivatives and
integrals (area, volume, arc length).

## Phase 5 — Series, ODEs, Laplace (≈ 8–10 weeks)

Taylor/Maclaurin, convergence tests, sums; first- and second-order ODEs via
`classify_ode` + templates; initial-value problems; Laplace and inverse
Laplace.

## Phase 6 — Linear algebra, multivariable, complex numbers (≈ 8–10 weeks)

Matrices with row-operation steps, determinants, inverses, eigen problems,
vectors; partial derivatives, gradients, iterated integrals; complex numbers.

## Phase 7 — K-12 breadth, statistics, languages, plain text (≈ 8 weeks)

Pre-algebra and arithmetic with K-12 conventions (mixed numbers), statistics,
additional explanation languages, and (optionally) plain-text calculator input
([08](08-input-formats-cost.md)).

## Continuous work (every phase)

- Weekly: triage `incal stats` (unsolved / partial / failed) → new rule work
  packages for agents.
- Every merge: automatic gates ([12](12-development-workflow.md)).
- Monthly: review 50 random rendered solutions; upgrade dependencies behind
  adapters, gated by the corpora.
