## Totals (1200 problems)

| | count |
|---|---|
| attempted | 1200 |
| answered (an antiderivative read back into IR) | 404 (33.7%) |
| verified (PASSED/NUMERIC) | 280 (23.3%) |
| — of them after the ln u → ln\|u\| repair | 44 |
| wrong (FAILED) | 105 (8.8%) |
| — FAILED: not real | 104 |
| — FAILED: derivative differs | 1 |
| — FAILED but right as a complex antiderivative (all symbols complex) | 104 |
| — FAILED (not real) where Rubi's own optimal answer is not real either (`optimal_real = false`) | 102 |
| — FAILED (not real) where the optimal answer is real | 2 |
| — FAILED (not real), optimal answer has no IR form | 0 |
| unverified (UNKNOWN) | 19 (1.6%) |
| — UNKNOWN, but the complex check passes | 19 |
| no answer: timeout | 618 |
| no answer: unevaluated | 63 |
| no answer: unreadable | 115 |

Verification statuses of answers: {'numeric': 280, 'failed': 105, 'unknown': 19}

Grades over all 1200: A 269, B 5, C 6, V 0, F 920
Grades over the 879 with an optimal answer in IR: A 269, B 5, C 6, V 0, F 599

## Time (seconds, wall clock, under contention)

| | n | median | p95 | max |
|---|---|---|---|---|
| per problem (all, incl. 8 s timeouts) | 1200 | 8.06 | 8.15 | 8.23 |
| per verified problem | 280 | 3.96 | 7.55 | 8.05 |
| rubi_integrate call in the child (answered or unevaluated) | 582 | 3.99 | 7.46 | 7.98 |
| verification in the parent | 404 | 0.03 | 0.14 | 1.11 |

Child peak RSS (MB): median 969, p95 981, max 991
Worker start: import 0.44 s, rule load 64.93 s, ready after 70.77 s, RSS 964.8 MB, hashseed 0
Worker start: import 0.41 s, rule load 64.97 s, ready after 70.28 s, RSS 964.8 MB, hashseed 0
Worker restarts during the run: 0

## By chapter

| chapter | n | answered | verified | FAILED | UNKNOWN | timeout | grade A (of graded) |
|---|---|---|---|---|---|---|---|
| 0 Independent test suites | 43 | 39 (90.7%) | 34 (79.1%) | 5 | 0 | 1 | 33 (78.6%) |
| 1 Algebraic functions | 363 | 123 (33.9%) | 79 (21.8%) | 42 | 2 | 191 | 78 (30.0%) |
| 2 Exponentials | 16 | 13 (81.2%) | 7 (43.8%) | 6 | 0 | 2 | 7 (46.7%) |
| 3 Logarithms | 51 | 18 (35.3%) | 14 (27.5%) | 4 | 0 | 31 | 14 (29.8%) |
| 4 Trig functions | 395 | 95 (24.1%) | 65 (16.5%) | 20 | 10 | 236 | 64 (24.8%) |
| 5 Inverse trig functions | 87 | 32 (36.8%) | 20 (23.0%) | 9 | 3 | 39 | 20 (30.8%) |
| 6 Hyperbolic functions | 108 | 33 (30.6%) | 20 (18.5%) | 11 | 2 | 55 | 17 (20.0%) |
| 7 Inverse hyperbolic functions | 113 | 39 (34.5%) | 30 (26.5%) | 7 | 2 | 59 | 27 (29.3%) |
| 8 Special functions | 24 | 12 (50.0%) | 11 (45.8%) | 1 | 0 | 4 | 9 (60.0%) |

## No answer: details

- timeout: no answer within 8 s — 618
- unevaluated: Unintegrable — 55
- unreadable: unsupported:  HypergeometricPFQ — 39
- unreadable: unsupported:  EllipticF — 37
- unreadable: unsupported:  EllipticE — 22
- unevaluated: CannotIntegrate — 8
- unreadable: unsupported:  EllipticPi — 6
- unreadable: unsupported:  mathematica Gamma with 2 argument(s) has no IR fo — 6
- unreadable: unsupported:  AppellF1 — 4
- unreadable: unsupported:  PolyGamma — 1

Rules on the winning path (verified answers): median 5.0, p95 10, max 22
Non-rule labels in matched rules (e.g. DeactivateTrig): 220
Rubi's own step count (suite) for those problems: median 3.0

## FAILED answers

- `rubi-0-bondarenko-0017` (not real; complex check: numeric): the antiderivative is not real at x=-80/7, where the integrand is
- `rubi-0-bronstein-0001` (not real; complex check: numeric): the antiderivative is not real at x=7/2, where the integrand is
- `rubi-0-hearn-0211` (not real; complex check: numeric): the antiderivative is not real at a=-3, b=19/8, k=20/7, r=22/7, where the integrand is
- `rubi-0-jeffrey-0004` (not real; complex check: numeric): the antiderivative is not real at p=-5/3, q=5/3, r=2, x=-3/4, where the integrand is
- `rubi-0-timofeev-0178` (not real; complex check: numeric): the antiderivative is not real at x=-14/5, where the integrand is
- `rubi-1.1.1.2-0409` (not real; complex check: numeric): the antiderivative is not real at a=-23/9, b=3/2, x=7/4, where the integrand is
- `rubi-1.1.1.2-0540` (not real; complex check: numeric): the antiderivative is not real at b=-3, x=-3, where the integrand is
- `rubi-1.1.1.2-1533` (not real; complex check: numeric): the antiderivative is not real at b=11/5, x=-8/5, where the integrand is
- `rubi-1.1.1.3-0730` (not real; complex check: numeric): the antiderivative is not real at a=2, b=4, c=-2/5, k=8/5, x=13/4, where the integrand is
- `rubi-1.1.1.3-1748` (not real; complex check: numeric): the antiderivative is not real at A=24/7, B=14/5, a=1, b=23/9, c=1/2, k=-13/4, x=-27/7, where the integrand is
- `rubi-1.1.1.3-2225` (not real; complex check: numeric): the antiderivative is not real at A=14/9, B=-14/5, a=4, b=2, c=-19/9, k=11/3, x=3, where the integrand is
- `rubi-1.1.2.2-0288` (not real; complex check: numeric): the antiderivative is not real at a=-7/2, b=8/3, x=11/3, where the integrand is
- `rubi-1.1.2.3-0022` (not real; complex check: numeric): the antiderivative is not real at a=1/2, b=-4, c=2/3, k=5/3, x=27/8, where the integrand is
- `rubi-1.1.2.3-0084` (not real; complex check: numeric): the antiderivative is not real at a=-16/5, b=28/9, c=-1, k=3, x=4, where the integrand is
- `rubi-1.1.2.3-0153` (not real; complex check: numeric): the antiderivative is not real at a=-20/9, b=9/4, c=-7/8, x=3/4, where the integrand is
- `rubi-1.1.2.3-0301` (not real; complex check: numeric): the antiderivative is not real at x=1/3, where the integrand is
- `rubi-1.1.2.4-0513` (not real; complex check: numeric): the antiderivative is not real at A=-10/7, B=4/7, a=-1/3, b=4/3, x=12/5, where the integrand is
- `rubi-1.1.2.4-0547` (not real; complex check: numeric): the antiderivative is not real at A=2, B=-7/2, a=-27/7, b=3/2, x=-11/3, where the integrand is
- `rubi-1.1.2.5-0060` (not real; complex check: numeric): the antiderivative is not real at a=-7/3, b=4/5, c=2, k=-3, l=2, m=11/3, x=3, where the integrand is
- `rubi-1.1.2.8-0004` (not real; complex check: numeric): the antiderivative is not real at A=1/2, B=6/5, a=-1/4, b=5/7, x=-3, where the integrand is
- `rubi-1.1.3.2-0750` (not real; complex check: numeric): the antiderivative is not real at a=-1/2, c=19/9, x=3, where the integrand is
- `rubi-1.1.3.2-1664` (not real; complex check: numeric): the antiderivative is not real at a=-7/8, b=3/2, x=9/4, where the integrand is
- `rubi-1.1.3.2-1665` (not real; complex check: numeric): the antiderivative is not real at a=2, b=-3/2, x=4, where the integrand is
- `rubi-1.1.3.2-1755` (not real; complex check: numeric): the antiderivative is not real at a=-3, b=5/3, x=1/8, where the integrand is
- `rubi-1.1.3.2-1989` (not real; complex check: numeric): the antiderivative is not real at a=5/4, b=5/9, x=4, where the integrand is
- `rubi-1.1.3.2-2064` (not real; complex check: numeric): the antiderivative is not real at a=13/8, b=10/7, x=-3/2, where the integrand is
- `rubi-1.1.3.2-2191` (not real; complex check: numeric): the antiderivative is not real at a=-18/5, b=2/3, x=5/2, where the integrand is
- `rubi-1.1.3.2-2195` (not real; complex check: numeric): the antiderivative is not real at a=-1, b=-16/5, x=3/2, where the integrand is
- `rubi-1.1.3.4-0507` (not real; complex check: numeric): the antiderivative is not real at a=3/2, b=-2, c=16/5, k=-24/7, x=10/3, where the integrand is
- `rubi-1.1.3.4-0804` (not real; complex check: numeric): the antiderivative is not real at a=-5/2, b=1/3, c=15/4, k=8/3, x=-2, where the integrand is
- `rubi-1.1.3.4-0878` (not real; complex check: numeric): the antiderivative is not real at a=-11/3, b=1/7, c=1/3, k=-14/5, n=11/3, x=7/2, where the integrand is
- `rubi-1.1.4.2-0093` (not real; complex check: numeric): the antiderivative is not real at a=-9/5, b=3, x=11/7, where the integrand is
- `rubi-1.2.1.1-0026` (not real; complex check: numeric): the antiderivative is not real at b=5/3, x=-26/9, where the integrand is
- `rubi-1.2.1.1-0089` (not real; complex check: numeric): the antiderivative is not real at a=4/3, b=7/9, x=8/3, where the integrand is
- `rubi-1.2.1.1-0100` (not real; complex check: numeric): the antiderivative is not real at a=1, b=-1, x=-3/2, where the integrand is
- `rubi-1.2.1.1-0123` (not real; complex check: numeric): the antiderivative is not real at x=1, where the integrand is
- `rubi-1.2.1.2-2408` (not real; complex check: numeric): the antiderivative is not real at a=4, b=-26/9, c=5/6, k=-20/7, x=11/3, where the integrand is
- `rubi-1.2.2.2-0234` (not real; complex check: numeric): the antiderivative is not real at b=4, c=-9/4, x=1/2, where the integrand is
- `rubi-1.2.2.2-0938` (not real; complex check: numeric): the antiderivative is not real at a=-1/3, b=5/4, c=11/5, x=15/4, where the integrand is
- `rubi-1.2.3.2-0299` (not real; complex check: numeric): the antiderivative is not real at x=12/5, where the integrand is
- `rubi-1.2.3.2-0301` (not real; complex check: numeric): the antiderivative is not real at x=11/7, where the integrand is
- `rubi-1.2.3.2-0614` (not real; complex check: numeric): the antiderivative is not real at a=-1/5, b=4, c=3, k=8/3, l=31/9, x=-3, where the integrand is
- `rubi-1.2.4.2-0050` (not real; complex check: numeric): the antiderivative is not real at a=-7/3, b=-9/4, c=7/2, x=17/5, where the integrand is
- `rubi-1.3.2-0293` (not real; complex check: numeric): the antiderivative is not real at a=9/4, b=-18/7, c=-20/9, k=-3, x=-4, where the integrand is
- `rubi-1.3.2-0469` (not real; complex check: numeric): the antiderivative is not real at a=-4, b=-7/9, c=-3, k=9/4, x=11/3, where the integrand is
- `rubi-1.3.2-0570` (not real; complex check: numeric): the antiderivative is not real at x=-4, where the integrand is
- `rubi-1.3.2-0585` (not real; complex check: numeric): the antiderivative is not real at x=-13/6, where the integrand is
- `rubi-2.1-0041` (not real; complex check: numeric): the antiderivative is not real at a=2/3, b=-4, c=35/9, k=-1/6, l=1/7, m=-13/6, x=-24/7, where the integrand is
- `rubi-2.2-0004` (not real; complex check: numeric): the antiderivative is not real at a=-3, b=19/5, c=4, k=11/3, x=-13/8, where the integrand is
- `rubi-2.3-0062` (not real; complex check: failed): the antiderivative is not real at a=13/4, b=-5/2, c=8/3, x=1/5, where the integrand is
- `rubi-2.3-0185` (not real; complex check: numeric): the antiderivative is not real at a=-8, b=32/3, c=-304/9, n=-16, x=30, where the integrand is
- `rubi-2.3-0261` (not real; complex check: numeric): the antiderivative is not real at a=-16, b=-16, c=128/5, k=-128/3, l=-12, x=32/5, where the integrand is
- `rubi-2.3-0664` (not real; complex check: numeric): the antiderivative is not real at x=4, where the integrand is
- `rubi-3.1.4-0144` (not real; complex check: numeric): the antiderivative is not real at a=-11/4, b=-11/4, c=32/9, k=7/2, l=5/2, n=16/7, x=2, where the integrand is
- `rubi-3.4-0316` (not real; complex check: numeric): the antiderivative is not real at a=-2, b=5/6, c=3, k=-1/2, l=-4, p=5/4, x=4, where the integrand is
- `rubi-3.4-0358` (not real; complex check: numeric): the antiderivative is not real at a=19/5, b=3/2, c=2, k=10/3, l=-1, n=-3/2, p=8/3, x=2, where the integrand is
- `rubi-3.5-0195` (not real; complex check: numeric): the antiderivative is not real at a=-3, b=-3, x=2, where the integrand is
- `rubi-4.1.10-0155` (not real; complex check: numeric): the antiderivative is not real at a=-5/3, b=5/2, c=10/3, k=-3, l=10/3, m=19/9, x=-3, where the integrand is
- `rubi-4.1.11-0083` (not real; complex check: numeric): the antiderivative is not real at a=-19/8, b=2/5, c=-4, k=-3, x=4/3, where the integrand is
- `rubi-4.1.11-0090` (not real; complex check: numeric): the antiderivative is not real at a=-3/4, b=4/9, c=3/7, k=-13/6, x=7/2, where the integrand is
- `rubi-4.1.12-0090` (not real; complex check: numeric): the antiderivative is not real at a=8/3, b=25/9, c=-5/2, k=-28/9, x=-3, where the integrand is
- `rubi-4.1.7-0318` (not real; complex check: numeric): the antiderivative is not real at a=4/3, b=-4, x=6/5, where the integrand is
- `rubi-4.1.7-0447` (not real; complex check: numeric): the antiderivative is not real at a=2/3, b=-11/3, c=-14/9, k=3/2, x=13/6, where the integrand is
- `rubi-4.2.1.1-0043` (not real; complex check: numeric): the antiderivative is not real at a=7/2, c=13/6, x=8/3, where the integrand is
- `rubi-4.2.2.1-0285` (not real; complex check: numeric): the antiderivative is not real at a=-2/3, c=15/4, x=-15/4, where the integrand is
- `rubi-4.2.7-0098` (not real; complex check: numeric): the antiderivative is not real at a=20/7, b=7/8, n=-1, x=3/2, where the integrand is
- `rubi-4.3.2.1-0396` (not real; complex check: numeric): the antiderivative is not real at a=34/9, b=31/8, x=3, where the integrand is
- `rubi-4.4.7-0033` (not real; complex check: numeric): the antiderivative is not real at a=-24/7, b=14/5, c=2, k=24/7, x=11/9, where the integrand is
- `rubi-4.4.7-0036` (not real; complex check: numeric): the antiderivative is not real at a=-1/3, b=7/3, c=13/7, k=7/2, x=-4, where the integrand is
- `rubi-4.5.1.2-0095` (not real; complex check: numeric): the antiderivative is not real at a=-28/9, b=7/5, c=3/5, x=-3, where the integrand is
- `rubi-4.5.2.1-0149` (not real; complex check: numeric): the antiderivative is not real at a=-5/2, b=1/4, c=1, k=-7/3, l=-10/3, x=3/8, where the integrand is
- `rubi-4.5.7-0067` (not real; complex check: numeric): the antiderivative is not real at a=-1/2, b=8/3, c=-4, k=-1/3, x=-10/3, where the integrand is
- `rubi-4.5.7-0263` (not real; complex check: numeric): the antiderivative is not real at a=-35/9, b=23/6, c=3, k=5/2, x=-8/3, where the integrand is
- `rubi-4.6.1.2-0015` (not real; complex check: numeric): the antiderivative is not real at a=-16/9, x=-3/2, where the integrand is
- `rubi-4.6.11-0010` (not real; complex check: numeric): the antiderivative is not real at a=-2, b=26/7, c=7/5, k=3, x=7/6, where the integrand is
- `rubi-4.7.7-0265` (not real; complex check: numeric): the antiderivative is not real at a=1/5, b=2/7, x=3/4, where the integrand is
- `rubi-4.7.7-0446` (not real; complex check: numeric): the antiderivative is not real at a=10/3, b=-3/4, c=-5/3, x=11/3, where the integrand is
- `rubi-5-514a-0411` (not real; complex check: numeric): the antiderivative is not real at a=2/3, b=13/8, c=-1/4, x=19/6, where the integrand is
- `rubi-5.1.2-0018` (not real; complex check: numeric): the antiderivative is not real at a=-4/3, x=1/4, where the integrand is
- `rubi-5.1.2-0157` (not real; complex check: numeric): the antiderivative is not real at a=8/5, b=13/7, c=-7/3, x=-1/3, where the integrand is
- `rubi-5.1.2-0163` (not real; complex check: numeric): the antiderivative is not real at a=19/7, b=-3/2, c=-4/7, x=5/7, where the integrand is
- `rubi-5.1.5-0127` (not real; complex check: numeric): the antiderivative is not real at a=1/8, b=-1/3, x=2, where the integrand is
- `rubi-5.1.5-0239` (not real; complex check: numeric): the antiderivative is not real at a=-25/7, b=22/9, c=3/2, k=-10/7, x=4/5, where the integrand is
- `rubi-5.1.5-0407` (not real; complex check: numeric): the antiderivative is not real at a=7/3, b=-8/9, c=-13/7, x=1/2, where the integrand is
- `rubi-5.3.4-0180` (not real; complex check: numeric): the antiderivative is not real at a=2, c=4, x=1/5, where the integrand is
- `rubi-5.6.2-0030` (not real; complex check: numeric): the antiderivative is not real at a=-18/5, b=4, x=19/9, where the integrand is
- `rubi-6.1.7-0036` (not real; complex check: numeric): the antiderivative is not real at a=-3, b=-4/3, c=-23/6, k=-13/4, x=4/5, where the integrand is
- `rubi-6.1.7-0350` (not real; complex check: numeric): the antiderivative is not real at x=7/2, where the integrand is
- `rubi-6.2.1-0007` (not real; complex check: numeric): the antiderivative is not real at a=-4, b=-18/5, c=11/9, k=11/4, x=4, where the integrand is
- `rubi-6.2.5-0213` (not real; complex check: numeric): the antiderivative is not real at a=5/2, x=25/9, where the integrand is
- `rubi-6.3.7-0128` (not real; complex check: numeric): the antiderivative is not real at a=-3/2, b=5/3, c=-5/3, k=17/6, x=-11/9, where the integrand is
- `rubi-6.4.2-0134` (not real; complex check: numeric): the antiderivative is not real at x=13/8, where the integrand is
- `rubi-6.5.2-0074` (not real; complex check: numeric): the antiderivative is not real at a=48/5, b=-80/9, c=44/3, k=-100/9, l=-8, n=20/3, x=-29/2, where the integrand is
- `rubi-6.6.7-0020` (not real; complex check: numeric): the antiderivative is not real at x=18/7, where the integrand is
- `rubi-6.7.1-0295` (not real; complex check: numeric): the antiderivative is not real at a=1, b=-13/9, x=17/6, where the integrand is
- `rubi-6.7.1-0790` (not real; complex check: numeric): the antiderivative is not real at A=4, C=-7/2, a=3, b=-3, c=-13/4, x=5/2, where the integrand is
- `rubi-6.7.1-0885` (derivative differs; complex check: numeric): derivatives differ at a=-10/9, b=4, c=3, k=4/3, x=2: 2963044870.02967 ≠ 2963044871.0764
- `rubi-7.1.2-0046` (not real; complex check: numeric): the antiderivative is not real at a=17/8, x=-17/7, where the integrand is
- `rubi-7.2.2-0055` (not real; complex check: numeric): the antiderivative is not real at a=15/4, x=2/5, where the integrand is
- `rubi-7.3.2-0152` (not real; complex check: numeric): the antiderivative is not real at a=-8/7, b=14/9, c=2, x=-28/9, where the integrand is
- `rubi-7.3.3-0021` (not real; complex check: numeric): the antiderivative is not real at a=3/2, b=11/3, c=-8/7, x=3/4, where the integrand is
- `rubi-7.3.7-0353` (not real; complex check: numeric): the antiderivative is not real at a=5/3, b=-5/8, c=27/7, k=4, l=3/2, x=-1/2, where the integrand is
- `rubi-7.4.2-0603` (not real; complex check: numeric): the antiderivative is not real at a=-1, c=17/7, x=5/4, where the integrand is
- `rubi-7.6.2-0032` (not real; complex check: numeric): the antiderivative is not real at a=10/7, x=5/3, where the integrand is
- `rubi-8.1-0042` (not real; complex check: numeric): the antiderivative is not real at a=4/3, b=-11/7, c=-1, k=3, n=-11/7, x=-11/3, where the integrand is
