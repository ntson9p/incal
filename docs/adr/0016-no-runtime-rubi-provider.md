# ADR-0016: No Rubi provider at runtime for now; groundwork first

**Status:** Accepted (product owner, 2026-12-20: "Groundwork, no provider",
then "Groundwork, then Phase 3")

## Context
The design planned Rubi's ~7,500 integration rules as tier T2 of the
integral solver, behind a provider interface, with the implementation
chosen by a Phase 2 spike (docs/06 §2.1, docs/10). Three agents built the
three candidates and measured them on the same 1,200-problem sample of
Rubi's test suite ([research/spikes/rubi](../../research/spikes/rubi/README.md)):

| | verified | cost and risk |
|---|---:|---|
| Symja sidecar (Java, LGPL) | 33.5% | JVM of ~450 MB per worker; step traces only through one release's private internals; one maintainer |
| `rubi-integrate` (Python, MIT) | 23.3% | half the sample times out at 8 s; 1 GB and a minute to start per worker; pre-alpha |
| own compiler of the rule files | 6.5% (471 rules) | 195–390 person-days for all rules, mostly emulating Mathematica's evaluator |

At the same time the parity dashboard v1
([research/parity/rubi_sample_v1.md](../../research/parity/rubi_sample_v1.md))
showed that the oracle portfolio already verifies 57.6% of the sample, and
that each candidate adds only 2–3% verified answers to it. Rubi's value
for incal is therefore **steps** (L3) on the ~40% of the sample that has
an engine's answer with an L1 check derivation, not answers. And every
candidate needs the same missing pieces first: 431 of the 879 Rubi
answers incal can read are not real for some parameter signs, and 321
have no form in incal's IR at all (elliptic integrals, ₂F₁, AppellF1).

## Decision
- **No Rubi engine runs at runtime** in Phases 2 and 3: not Symja, not
  `rubi-integrate`, not a compiled rule set. No new runtime dependency.
- **Groundwork first (Phase 2.5, before Phase 3).** Work that every
  candidate needs and that also raises the portfolio's answers:
  1. special functions in the IR: elliptic integrals (incomplete and
     complete, all three kinds), Gauss's ₂F₁, the incomplete gamma
     function, `E_n`, digamma; with numeric evaluation, derivatives,
     LaTeX in and out, and readers for every engine and for Rubi's
     Mathematica answers;
  2. real forms for engine answers that the verifier rejects as not real;
  3. Maxima's sign questions ("is a positive?") answered case by case,
     each case verified under its conditions (ADR-0015).
- **Steps on the long tail** stay L1 check derivations; the native rules
  grow from the dashboard's failures.
- **Kept for later:** the provider interface (docs/05) and the spike's
  assets in `research/spikes/rubi` (the rule-file reader and the step
  bridge of the compiler spike; the measurements). They are research
  code, not part of the engine.

## Consequences
- Native full steps on the Rubi sample stay at 16.5% until the native
  rules grow; answers on it are expected to rise with the groundwork,
  measured by the next dashboard run.
- Revisit when the groundwork is done: compiling a narrow Rubi pack
  (binomial and quadratic-trinomial integrands, ~1,200 rules, 50–90
  person-days by the spike's estimate) if the share of answer-only rows
  justifies it.
- docs/02, docs/06 §2.1, docs/10 and docs/13 no longer plan compiled Rubi
  rules as the source of integration steps.
