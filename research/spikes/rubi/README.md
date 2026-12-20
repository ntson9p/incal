# Rubi provider spike (Phase 2): three candidates, one benchmark

docs/10 (Phase 2) asks three agents to build the three Rubi candidates of
docs/06 §2.1 against the same benchmark, and the developer to pick one.
This page compares them. Each candidate's own report has the details:

| Candidate | Report | Problems run |
|---|---|---|
| 1. Symja sidecar (Java, LGPL, contains a Rubi port) | [symja/RESULTS.md](symja/RESULTS.md) | every 3rd problem (400) |
| 2. `rubi-integrate` (Python, MIT, pre-alpha port) | [rubi_integrate/RESULTS.md](rubi_integrate/RESULTS.md) | all 1,200 |
| 3. Our own compiler of Rubi's rule files | [compiler/RESULTS.md](compiler/RESULTS.md) | all 1,200 (471 rules compiled) |

**Benchmark.** `engine/tests/corpora/rubi_sample_v1.toml`: 1,200 problems
drawn from Rubi's test suite (MIT), stratified by chapter. Every answer
goes through incal's verifier (its derivative must be the integrand, and
it must be real wherever the integrand is real; ADR-0015 conditions) and
is graded against Rubi's optimal antiderivative (A: at most twice the
optimal leaf count; B: larger; C: needless complex or special functions;
F: no verified answer).

## Results

| | Symja 3.2.0 | `rubi-integrate` 0.0.3 | own compiler (spike) |
|---|---|---|---|
| verified | **33.5%** (134/400) | 23.3% (280/1,200) | 6.5% (78/1,200); 34 of the 64 problems in its sections |
| grade A among verified | 97% | 96% | 88% |
| time-outs at 8 s | 17.5% | **51.5%** | 0.3% |
| answers the verifier rejects | 68 | 105 (1 was a verifier false alarm, fixed since) | 18 |
| … of which the derivative is wrong | 4 (Symja bugs) | 0 | 0 |
| … not real for some parameter signs (as Rubi's own answer usually is) | 64 | 104 | 18 |
| cold start / memory per worker | 7 s CPU / 450 MB (JVM) | 60 s / 965 MB | none (in-process) |
| step trace | only through private internals of one release | `return_trace`: rule ids and sub-integrals | every rule application is an incal step; 944 of 948 verify |
| licence | LGPL-3.0 (separate process) | MIT | MIT (Rubi's rules) |
| maintenance | one maintainer; pin a release | one author, 0.0.x, no repository; loses 227 rules under SymPy 1.15 | ours alone (Rubi itself will not be updated) |
| cost to finish | ADR + sidecar ops; L3 steps tied to Symja internals | not viable at runtime | **195–390 person-days** for all rules; 50–90 for the binomial/trinomial pack |
| own recommendation | not as the step provider; at most an extra answer engine | not as the runtime provider; reuse its MIT codegen and utilities as a reference | do not build the full compiler in Phase 2; keep the reader and the step bridge |

## The ceiling every candidate shares

Rubi's own optimal answers are the upper bound for a Rubi provider, and
they do not pass incal's verifier on most of the sample:

- 321 of the 1,200 have no form in incal's IR (hypergeometric, elliptic,
  Appell and other special functions);
- 431 of the remaining 879 are **not real** for some real values of the
  parameters where the integrand is real (Mathematica's conventions:
  `ArcTanh` beyond ±1, `Log` without absolute value, `ArcTan` of
  expressions real only for some signs);
- that leaves **448 (37%)** that verify as they stand.

So any Rubi provider first needs three pieces of work that do not depend
on the candidate:

1. **real forms**: a verified step that turns a complex-valued form into a
   real one (`\operatorname{artanh} u = \frac12\ln\left|\frac{1+u}{1-u}\right|`
   beyond ±1, `\ln u → \ln|u|`), or a case split on the sign of a
   parameter (ADR-0015 already verifies answers under conditions);
2. **special functions in the IR**: `{}_2F_1`, elliptic integrals,
   `F_1`, with numeric evaluation, derivatives and LaTeX;
3. **trace → steps**: the compiler spike's step bridge (`bridge.py`)
   turns a list of rule applications into incal steps that the verifier
   checks, and its reader (`mma.py`, `ruleset.py`) parses all 7,431 rules.
   Explanation texts per rule family (~150–250 families) are the large
   part, and are the same for every candidate.

## What a candidate adds over the portfolio

The portfolio (FriCAS, Giac, Maxima and SymPy, each answer verified) and
the native rules already verify **691 of the 1,200** problems
([parity dashboard v1](../../parity/rubi_sample_v1.md)). On the problems
each candidate ran:

| Candidate | problems | candidate verified | incal A or B | candidate A or B where incal is not | candidate A where incal is B | incal A or B where the candidate is not |
|---|---:|---:|---:|---:|---:|---:|
| Symja 3.2.0 | 400 | 134 | 221 | 12 (3%) | 19 | 101 |
| `rubi-integrate` | 1,200 | 280 | 662 | 26 (2%) | 28 | 414 |
| own compiler (471 rules) | 1,200 | 78 | 662 | 0 | 8 | 584 |

So **a Rubi provider adds 2–3% more answers**; its value is steps (L3)
on the problems that today get an engine's answer with an L1 check, and a
better form on a few more. Where incal fails, Rubi's own answer is
usually out of reach too:

| Rubi's optimal answer | problems | incal verifies | incal fails |
|---|---:|---:|---:|
| real and verifiable | 448 | 383 | 65 |
| not real for some parameter signs | 431 | 306 | 125 |
| no form in incal's IR (elliptic, ₂F₁, AppellF1, "unintegrable") | 321 | 2 | 319 |
| **total** | 1,200 | 691 | 509 |

The 321 answers without an IR form need EllipticF (129), EllipticE
(103), Hypergeometric2F1 (72), EllipticPi (25) and AppellF1 (15); 64 are
problems Rubi itself cannot do. **Special functions in the IR are the
largest single gap in answers (63% of incal's failures), whatever the
provider.**

## Decision

The developer chose (2026-12-20, [ADR-0016](../../../docs/adr/0016-no-runtime-rubi-provider.md)):
no Rubi provider at runtime for now, and the groundwork above first
(special functions in the IR, real forms, Maxima's sign questions),
before Phase 3. A compiled narrow pack is to be revisited afterwards.
