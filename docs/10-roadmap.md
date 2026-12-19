# 10 · Roadmap

Effort figures are **estimates for planning**, assuming a core team of
**2–3 engineers** comfortable with Python and some computer algebra, plus a
front-end engineer from Phase 1 and a part-time math teacher who writes and
reviews golden solutions. Calendar time scales roughly inversely with team
size, but not below about half of these figures.

```mermaid
gantt
    dateFormat  YYYY-MM-DD
    axisFormat  %b %Y
    section v1 calculus slice
    P0 Foundations                 :p0, 2027-01-04, 6w
    P1 Derivatives + algebra + MVP :p1, after p0, 10w
    P2 Integrals                   :p2, after p1, 12w
    P3 Limits                      :p3, after p2, 10w
    v1.0 public launch             :milestone, after p3, 0d
    section breadth
    P4 Equations & functions       :p4, after p3, 12w
    P5 Series, ODEs, Laplace       :p5, after p4, 12w
    P6 Linear algebra, multivariable, OCR/mobile :p6, after p5, 14w
    P7 K-12, statistics, tutor mode :p7, after p6, 12w
```

## Phase 0 — Foundations (≈ 4–6 weeks)

Deliverables

- Monorepo (`engine/`, `service/`, `web/`), CI, code style, license files.
- `incal.ir`: nodes, paths, printer (LaTeX + text), basic pattern matcher.
- `incal.parse` v1: normalizer, tokenizer, Pratt parser, interpretation rules
  for calculus notation (§2 of [04](04-latex-input.md)), errors.
- `incal.oracle.sympy_adapter` (IR ↔ SymPy, readability normalizations).
- `incal.verify` v1: exact-rational and high-precision random-point checks.
- `incal.core`: step model, rule registry, strategy combinators, simple search.
- `incal.present` v1: LaTeX with highlights, Fluent messages (English).
- `incal explain` CLI; golden-file test workflow.

Exit criteria

- Parse → IR → LaTeX → parse round-trip on a 500-input corpus; every row of
  the ambiguity table tested.
- The verifier catches 100% of a set of deliberately wrong steps.

## Phase 1 — Derivatives, algebra core, web MVP (≈ 8–10 weeks)

Deliverables

- Derivative solver: all rules of [06 §1](06-solvers-by-domain.md), higher
  order, at a point, tangent/normal lines, implicit, logarithmic, partial.
- Algebra sub-steps: fractions, like terms, distribution, exponent/log rules,
  basic factoring, target-directed "Simplify".
- `incal_service`: FastAPI, worker pool with resource limits, Redis cache,
  unsolved-problem logging.
- Web MVP: MathLive input, live interpretation, KaTeX steps view with
  highlights, function graphs.
- Optional: plain-text calculator input ([08](08-input-formats-cost.md)).

Exit criteria

- ≥ 98% full steps on a 500-problem derivative corpus; 0 verification failures.
- p95 latency < 2 s on that corpus.

## Phase 2 — Integrals (≈ 10–12 weeks)

Deliverables

- Adapter: SymPy `manualintegrate` rule tree → `incal` steps, templates for
  all rule classes; readable-answer normalization.
- Native rules for the most frequent methods (substitution, parts, partial
  fractions) with better explanations.
- Definite and improper integrals with continuity/singularity checks,
  symmetry shortcuts, numeric fallback.
- Giac oracle service; cross-checks in the verifier.
- **Rubi provider spike** (2–3 weeks inside the phase): compare Symja sidecar,
  `rubi-integrate`, and an own compiler; adopt one behind the provider
  interface.

Exit criteria

- ≥ 95% full steps on a ~1,000-problem textbook integral corpus.
- Measured coverage on a stratified sample of the Rubi suite (target set
  after the spike).
- 0 verification failures; p95 < 4 s.

## Phase 3 — Limits (≈ 8–10 weeks) → v1.0 launch

Deliverables

- Native limit solver ([06 §3](06-solvers-by-domain.md)): substitution,
  factor/cancel, conjugates, dominant terms, standard limits, indeterminate
  powers, L'Hôpital with guards, series, squeeze, one-sided, sequences.
- L'Hôpital and algebraic methods offered as alternatives.

Exit criteria

- ≥ 90% full steps on a 500-problem limit corpus; 0 verification failures.
- Teacher rating ≥ 4/5 average on 50 random calculus solutions.
- **v1.0 public launch: derivatives, integrals, limits.** (≈ 7–9 months
  after start with 2–3 engineers.)

## Phase 4 — Equations and functions (≈ 10–12 weeks)

Equations of all kinds, inequalities, systems, function analysis (domain,
range, asymptotes, extrema, concavity), applications (area, volume, arc
length, optimization set-ups).

## Phase 5 — Series, ODEs, Laplace (≈ 10–12 weeks)

Taylor/Maclaurin, convergence tests, sums; first- and second-order ODEs via
`classify_ode` + templates; IVPs; Laplace and inverse Laplace.

## Phase 6 — Linear algebra, multivariable, OCR and mobile (≈ 14 weeks)

Matrices with row-operation steps, eigen problems, vectors; partial
derivatives, gradients, iterated integrals; complex numbers. Mobile app on the
same API with photo input (self-hosted OCR model).

## Phase 7 — K-12 breadth, statistics, tutor mode (≈ 12 weeks)

Pre-algebra and arithmetic with K-12 conventions (mixed numbers), statistics,
more explanation languages, and an optional "check my steps" mode using the
rules' inverse/buggy twins.

## Continuous work (every phase)

- Weekly triage of the unsolved / partial-steps log → new rules.
- Monthly teacher review of random solutions.
- Dependency upgrades (SymPy, Giac) behind adapters, gated by the corpora.
