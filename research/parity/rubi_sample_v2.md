# Parity dashboard v2: the Rubi test-suite sample

Phase 2.5 exit criterion (docs/10): "dashboard v2 on the same sample with
no row lost". Dashboard v1: [rubi_sample_v1.md](rubi_sample_v1.md).

**Run.** 2026-12-20, main at `631fcc9` (after the Phase 2.5 work packages
P2.5a special functions in the IR, P2.5b Maxima's sign questions as
cases, P2.5c real forms, P2.5d sampling on narrow real domains), 3 worker
processes on a shared 4-core machine that was running other jobs.
FriCAS 1.3.10, Giac 1.9.0, Maxima 5.46.0, SymPy 1.14.0; 8 s per engine,
"complete" mode. Same sample and settings as v1. Reproduce:

```bash
cd engine
incal parity run tests/corpora/rubi_sample_v1.toml --jobs 3 \
  --json parity.json --html parity.html --markdown parity.md
```

Columns and grades are those of v1. Rubi's optimal answer now has an IR
form on 1,105 rows (879 in v1): the special functions of P2.5a (elliptic
integrals, ₂F₁, incomplete Γ, Eₙ, ψ) make 226 more of them readable, so
the grade columns count more rows than in v1. Times are not production
latencies (complete mode waits for every engine).

## Results

| column | verified (full steps for `steps`) | grade A (optimal form) | B | C | V | median s |
|---|---|---|---|---|---|---|
| incal | 748 (62.3%) | 562 of 1105 (50.9%) | 156 | 28 | 0 | 2.143 |
| steps | 201 (16.8%) | 187 of 1105 (16.9%) | 14 | 0 | 0 | 0.374 |
| portfolio | 744 (62.0%) | 564 of 1105 (51.0%) | 150 | 28 | 0 | 2.707 |
| fricas | 666 (55.5%) | 410 of 1105 (37.1%) | 233 | 21 | 0 | 0.049 |
| giac | 540 (45.0%) | 337 of 1105 (30.5%) | 178 | 23 | 0 | 0.04 |
| maxima | 510 (42.5%) | 369 of 1105 (33.4%) | 124 | 15 | 0 | 0.051 |
| sympy | 152 (12.7%) | 123 of 1105 (11.1%) | 25 | 4 | 0 | 0.131 |

### Verified answers by chapter

| chapter | problems | incal | steps | portfolio | fricas | giac | maxima | sympy |
|---|---|---|---|---|---|---|---|---|
| 0 Independent test suites | 43 | 95.3% | 67.4% | 95.3% | 93.0% | 86.0% | 81.4% | 53.5% |
| 1 Algebraic functions | 363 | 68.3% | 21.2% | 68.3% | 60.3% | 55.4% | 52.3% | 23.7% |
| 2 Exponentials | 16 | 81.2% | 37.5% | 81.2% | 68.8% | 68.8% | 56.2% | 25.0% |
| 3 Logarithms | 51 | 51.0% | 15.7% | 51.0% | 49.0% | 43.1% | 39.2% | 11.8% |
| 4 Trig functions | 395 | 61.3% | 12.4% | 61.3% | 57.2% | 39.0% | 41.5% | 4.6% |
| 5 Inverse trig functions | 87 | 46.0% | 16.1% | 43.7% | 28.7% | 29.9% | 25.3% | 3.4% |
| 6 Hyperbolic functions | 108 | 62.0% | 10.2% | 61.1% | 57.4% | 44.4% | 31.5% | 5.6% |
| 7 Inverse hyperbolic functions | 113 | 51.3% | 6.2% | 50.4% | 39.8% | 31.9% | 27.4% | 2.7% |
| 8 Special functions | 24 | 54.2% | 0.0% | 54.2% | 54.2% | 20.8% | 20.8% | 12.5% |

## Against v1

Verified rows, row by row:

| column | v1 | v2 | rows won | rows lost |
|---|---:|---:|---:|---:|
| incal | 691 | 748 | 57 | **0** |
| steps (full) | 198 | 201 | 3 | **0** |
| portfolio | 684 | 744 | 60 | **0** |
| fricas | 625 | 666 | 41 | 0 |
| giac | 511 | 540 | 29 | 0 |
| maxima | 358 | 510 | 152 | 0 |
| sympy | 143 | 152 | 10 | 1 |

- **No row lost** for what a user gets (`incal`), for the native steps or
  for the portfolio. SymPy's one lost row (`rubi-0-hearn-0203`) is a
  timeout: 6.9 s in v1, past the 8 s limit on the loaded machine in v2.
- **Maxima** verifies 152 more rows: its sign questions ("is a
  positive?") are now answered case by case, each case verified under
  its conditions (P2.5b, ADR-0015).
- **Grades** of `incal` on the rows graded in both runs: 36 went from F to
  A, 20 from F to B, 19 from B to A. Two went from A to B
  (`rubi-1.2.1.3-2295`, `rubi-1.2.2.5-0102`): the native rules now give
  full steps there, and their answer is longer than the Maxima answer
  shown in v1 (404 leaves against 49, 935 against 196). incal shows the
  steps when they verify; ending such a solution with the shorter verified
  form is future work.
- Rows whose Rubi answer has no form in incal's IR: 321 in v1, 95 in v2.
  Of those 95, Rubi cannot do 66 either (`Unintegrable`,
  `CannotIntegrate`), 15 use AppellF1 and 10 are conditional (`If`);
  incal verifies 2 of them.

The 452 rows still unverified are the next inputs: FriCAS's Weierstrass
forms (P2.5e), and native rules grown from the failures (docs/10).
