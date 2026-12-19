# Parity dashboard v1: the Rubi test-suite sample

Phase 2 exit criterion (docs/10): "measured coverage on a stratified
Rubi-suite sample" and "parity dashboard v1: verified-solve and
optimal-form rates per engine and for the portfolio on that sample".

**Run.** 2026-12-19, main at `f578989`, 4 worker processes on a shared
4-core machine. FriCAS 1.3.10, Giac 1.9.0, Maxima 5.46.0, SymPy 1.14.0;
8 s per engine, "complete" mode (every engine runs on every problem).
Sample: `engine/tests/corpora/rubi_sample_v1.toml`, 1,200 problems from
Rubi's integration test suite (MIT), stratified by chapter. Reproduce:

```bash
cd engine
incal parity run tests/corpora/rubi_sample_v1.toml --jobs 4 \
  --json parity.json --html parity.html --markdown parity.md
# an interrupted run continues with: --merge parity.json --resume --json parity.json
```

**Columns.** `incal` is what a user gets: native steps when they verify,
else the best verified engine answer. `steps` is the native rules alone.
`portfolio` is the engines alone. A row counts as verified only if the
answer passes incal's verifier (derivative equal to the integrand, real
wherever the integrand is real, under ADR-0015 conditions). Grades
compare the answer with Rubi's optimal antiderivative where it has an IR
form (879 rows): A at most twice its leaf count, B larger, C needless
complex or special functions.

**Times are not production latencies.** Complete mode waits for every
engine; the service stops at the first good answer. The `incal` median
includes the native search and the wait for all four engines on a loaded
machine.

## Results

| column | verified (full steps for `steps`) | grade A (optimal form) | B | C | V | median s |
|---|---|---|---|---|---|---|
| incal | 691 (57.6%) | 509 of 879 (57.9%) | 153 | 27 | 0 | 4.875 |
| steps | 198 (16.5%) | 186 of 879 (21.2%) | 12 | 0 | 0 | 1.227 |
| portfolio | 684 (57.0%) | 503 of 879 (57.2%) | 152 | 27 | 0 | 6.315 |
| fricas | 625 (52.1%) | 387 of 879 (44.0%) | 216 | 20 | 0 | 0.085 |
| giac | 511 (42.6%) | 325 of 879 (37.0%) | 161 | 23 | 0 | 0.059 |
| maxima | 358 (29.8%) | 278 of 879 (31.6%) | 73 | 5 | 0 | 0.049 |
| sympy | 143 (11.9%) | 117 of 879 (13.3%) | 22 | 4 | 0 | 0.503 |

### Verified answers by chapter

| chapter | problems | incal | steps | portfolio | fricas | giac | maxima | sympy |
|---|---|---|---|---|---|---|---|---|
| 0 Independent test suites | 43 | 95.3% | 67.4% | 95.3% | 93.0% | 86.0% | 74.4% | 53.5% |
| 1 Algebraic functions | 363 | 64.7% | 20.4% | 64.7% | 57.6% | 54.5% | 35.0% | 23.1% |
| 2 Exponentials | 16 | 81.2% | 37.5% | 81.2% | 68.8% | 68.8% | 43.8% | 25.0% |
| 3 Logarithms | 51 | 51.0% | 15.7% | 51.0% | 49.0% | 43.1% | 27.5% | 11.8% |
| 4 Trig functions | 395 | 54.2% | 12.4% | 53.9% | 52.4% | 35.4% | 28.4% | 3.5% |
| 5 Inverse trig functions | 87 | 36.8% | 16.1% | 32.2% | 23.0% | 20.7% | 18.4% | 0.0% |
| 6 Hyperbolic functions | 108 | 57.4% | 10.2% | 56.5% | 52.8% | 41.7% | 19.4% | 5.6% |
| 7 Inverse hyperbolic functions | 113 | 48.7% | 6.2% | 47.8% | 38.1% | 31.9% | 23.0% | 2.7% |
| 8 Special functions | 24 | 54.2% | 0.0% | 54.2% | 54.2% | 16.7% | 12.5% | 12.5% |

## Against the baseline

The first run (main at `f6c11f3`, before ADR-0015 conditions, FriCAS case
lists, the oracle time-limit fix and the L1 checks) stopped after 741
rows. On those 741 rows:

| | baseline | v1 |
|---|---:|---:|
| A | 285 | 346 |
| B | 56 | 91 |
| C | 6 | 7 |
| F | 394 | 297 |
| A or B | 46% | **59%** |
| native full steps | 128 | 142 |

No row lost its grade: 58 went from F to A, 38 from F to B, 3 from B to A.

## Where incal fails, and why

| Rubi's optimal answer | problems | incal verifies | incal fails |
|---|---:|---:|---:|
| real and verifiable | 448 | 383 (85%) | 65 |
| not real for some parameter signs | 431 | 306 (71%) | 125 |
| no form in incal's IR | 321 | 2 | 319 |
| total | 1,200 | 691 | 509 |

- **Special functions** are 63% of the failures. Rubi's answers there use
  EllipticF (129), EllipticE (103), Hypergeometric2F1 (72), EllipticPi
  (25) and AppellF1 (15); 64 are problems Rubi cannot do either. The
  engines also answer with functions incal cannot read yet: FriCAS's
  Weierstrass and elliptic functions, Maxima's incomplete gamma and
  `expintegral_e`, SymPy's `hyper`.
- **Maxima asks a sign question** ("is a positive?") on 197 rows (16%)
  and gives no answer there; on 61 of them no other engine answers
  either.
- On the 431 rows where Rubi's own answer is not real, incal still finds
  a real, verified answer for 306 (71%): Rubi's answers follow
  Mathematica's conventions (`ArcTanh` beyond ±1, `Log` without absolute
  value), the verifier does not accept those, and FriCAS's case lists and
  ADR-0015 conditions often give a real answer instead.
- **Steps.** Native rules give full steps on 198 rows (16.5%); every
  other verified row is an engine's answer with an L1 check derivation.
  The Rubi provider spike (research/spikes/rubi) is about this gap.
