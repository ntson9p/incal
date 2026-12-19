# Rubi provider spike — candidate 1: Symja sidecar

Phase 2 spike ([docs/10](../../../../docs/10-roadmap.md),
[docs/06 §2.1](../../../../docs/06-solvers-by-domain.md), [docs/13 §3.7](../../../../docs/13-wolfram-alpha-parity.md),
risks R7/R19 in [docs/11](../../../../docs/11-risks.md)). Candidate: Symja
(`org.matheclipse:matheclipse-core`, which contains a Java port of Rubi) as a
JVM sidecar behind a line protocol. Measured on the Rubi-suite sample
`engine/tests/corpora/rubi_sample_v1.toml` with incal's own reader, verifier
and grader (`incal.bench.mathematica`, `incal.verify.antiderivative` with the
portfolio's `ln u → ln|u|` repair, `incal.bench.parity.grade`), exactly as the
portfolio treats an engine.

## TL;DR

* **Symja 3.2.0 (newest release) verifies 134 of 400 problems (33.5 %)**
  (every 3rd problem of the sample). 76 % of the problems get an answer, but
  for 23 % it uses functions incal's IR cannot read (2F1, elliptic, Appell),
  for 17 % it fails verification (64 of 68 because it is not real for some
  parameter signs — exactly like Rubi's own optimal answer in 63 of those
  64), and 17.5 % time out at 8 s CPU. Verified answers are optimal-sized: grade A on
  129 of 133 graded (97 %).
* Against what is reachable at all: Rubi's *own* optimal antiderivative passes
  incal's verifier on only 152 of these 400 problems (it is non-real for some
  parameters on 143, outside the IR on 105). Symja verifies **115 of those 152
  (76 %)**.
* 4 answers are genuinely wrong (derivative differs). The rule trace shows
  where: in two, a Rubi rule fires because Symja's `PolynomialQ` wrongly
  calls `√(polynomial)` a polynomial; in one, a rule combines correct
  sub-results wrongly; one comes from Symja's non-Rubi fallback. incal's verifier catches all
  four, and step-by-step checking pinpoints the faulty rule application.
* The unreleased Symja master (3.3.0-SNAPSHOT, 2026-12-15) is clearly better on
  the same 200 problems: **83 vs 69 verified (41.5 % vs 34.5 %)**, no
  verified answer lost, 0 wrong derivatives (3.2.0: 4), timeouts 11 vs 29 —
  but it is unreleased and starts slower (12.7 s CPU).
* **Steps:** yes, with work. Symja 3.2.0 has no step API, but its rewrite-rule
  trace (`Config.TRACE_REWRITE_RULE` plus a step listener, and one reflective
  hook to learn the rule number) gives every Rubi rule that fired: rule
  number, integral, instantiated right-hand side, result (median 5 rule
  applications per problem; Rubi's suite: 4). 98 of the 145 readable steps
  in a 40-problem sample verify; the rest fail for the same reasons as whole
  answers (non-real forms, the two wrong answers). Master adds `TraceForm` with rule numbers and Rubi's own
  `ShowSteps` texts — human-oriented text, interleaved with non-Rubi methods
  and internal derivative checks, and with different rule numbers.
* Operational cost: JVM + 57 jars (41 MB), cold start ~7 s CPU (7–26 s wall
  on the shared machine), 420–470 MB RSS per worker, a restart after 24 of
  70 timeouts (the interrupt is cooperative).
* **Recommendation: do not adopt Symja as the Rubi *step* provider; keep it
  only as a possible extra answer engine.** Details in
  [Recommendation](#recommendation).

## What was built

| file | what |
|---|---|
| `pom.xml`, `src/main/java/org/incal/spike/SymjaSidecar.java` | the sidecar: Maven project pinned to `matheclipse-core:3.2.0`; one request per line (`INT`/`TRACE`, id, integrand, variable — the suite's Mathematica text), `Integrate[f, x]` per request in a fresh `EvalEngine` on a worker thread, answer printed in InputForm on one line between `<<<BEGIN id` / `END>>> id` |
| `run_symja.py` | the parent: two worker processes, each owning one JVM; reads answers with `incal.bench.mathematica` and the problem's rename map; verifies against the integrand incal parses from the problem's LaTeX; grades; writes JSONL |
| `summarize.py` | the tables below from the JSONL |
| `trace_steps.py`, `trace_summary.py` | step lists from the `TRACE` command, each step checked by `incal.verify`; statistics over a subset |
| `head/HeadTraceForm.java` | ten-line driver used to print `TraceForm` output from a Symja master build |
| `settings.xml` | Maven settings: Maven Central through Google's mirror (`repo1.maven.org` answered HTTP 429 here) |
| `results/` | raw results (JSONL, meta, logs, summaries), step examples |

Build output and the local Maven repository live outside git
(`mvn -s settings.xml -Dmaven.repo.local=$SCRATCH/m2 -Dspike.out=$SCRATCH/target package`).

### Two Symja pitfalls found on the way

1. **Mathematica syntax silently breaks Rubi.** Symja 3.2.0 registers its
   built-ins in its relaxed (lower-case) symbol table only. Parsed with
   `new EvalEngine(false)` (case-sensitive Mathematica syntax), `Sin`,
   `Sqrt`, `Log` become plain user symbols, and `Integrate[Sin[x]^5, x]` or
   `Integrate[x^5/Sqrt[5+x^2], x]` stay unevaluated or end in a stray
   `Rubi`subst[...]` — no error. Relaxed syntax, on the other hand, folds
   case (`A` = `a`; `e` is read as `E`). The sidecar therefore parses the
   suite text case-sensitively, re-looks-up every symbol in head position in
   the relaxed table (`Sin` → built-in `Sin`), renames every leaf symbol to a
   fresh lower-case name that keeps Mathematica's canonical order
   (`a → zzaq0`, `A → zzaq1`), evaluates in a relaxed engine and renames back
   for the output.
2. **The time limit must be CPU time.** The 4-core machine was shared with
   the developer's parity run and two other agents (load average 7–16).
   With an 8 s *wall* limit, 7 of the first 12 pilot problems timed out. The
   sidecar therefore limits the **CPU time of its worker thread** to 8 s
   (`ThreadMXBean`), caps wall time at 64 s, interrupts the worker, and exits
   (the parent restarts the JVM) when the worker ignores the interrupt for
   10 s. Wall times below are inflated by the contention; CPU times are not.
   Symja's internal time limits are wall-clock (`$TimeLimit` = 8 s around
   Rubi's simplifications in 3.2.0, a 45 s budget for the Rubi rules on
   master), so heavy contention can still change an answer's *form*.

## Metrics — Symja 3.2.0, every 3rd problem (400 of 1,200)

The full sample would have taken ~2 h on the shared machine; every 3rd
problem (indices 0, 3, 6, …; `--every 3 --offset 0`) took 39 min with two
workers. Raw data: `results/symja-3.2.0_every3.jsonl`.

| metric | count | share of attempted |
|---|---:|---:|
| attempted | 400 | 100% |
| answered (no `Integrate` left) | 304 | 76.0% |
| – answer read into IR | 213 | 53.2% |
| – answer outside incal's IR (2F1 38, EllipticE/F/Pi 36, AppellF1 13, other 4) | 91 | 22.8% |
| **verified** (PASSED/NUMERIC; 19 after the `ln u → ln\|u\|` repair) | **134** | **33.5%** |
| wrong (FAILED) | 68 | 17.0% |
| unverified (UNKNOWN: "0 valid sample points") | 11 | 2.8% |
| not answered: unevaluated | 26 | 6.5% |
| not answered: timeout (8 s CPU) | 70 | 17.5% |
| grade A | 129 | 32.2% |
| grade B | 3 | 0.8% |
| grade C | 1 | 0.2% |
| grade V | 1 | 0.2% |
| grade A among verified answers with an optimal IR form | 129 / 133 | 97.0% |

How much of this is reachable at all with incal's current IR and verifier
(from the sample's `optimal_real` / `optimal_leaf_count`):

| problems in the 400 | count | Symja answered | Symja verified |
|---|---:|---:|---:|
| Rubi's optimal answer has an IR form and passes the real-check | 152 | – | **115 (75.7%)** |
| optimal answer has an IR form but is not real for some parameters | 143 | – | 18 (12.6%) |
| optimal answer has no IR form (special functions) | 105 | 73 | 1 |

So a perfect Rubi provider would verify about 152/400 = 38 % today; the rest
needs either case splits on parameter signs (real forms) or IR support for
2F1/elliptic functions. That ceiling applies to any provider that returns
Rubi's forms, so to all three candidates of this spike.

Verified rate per chapter:

| chapter | attempted | answered | verified | wrong | unverified | verified rate |
|---|---:|---:|---:|---:|---:|---:|
| 0 Independent test suites | 15 | 14 | 12 | 2 | 0 | 80.0% |
| 1 Algebraic functions | 121 | 90 | 37 | 17 | 0 | 30.6% |
| 2 Exponentials | 5 | 5 | 2 | 3 | 0 | 40.0% |
| 3 Logarithms | 17 | 11 | 4 | 5 | 0 | 23.5% |
| 4 Trig functions | 132 | 100 | 41 | 17 | 6 | 31.1% |
| 5 Inverse trig functions | 29 | 22 | 12 | 3 | 3 | 41.4% |
| 6 Hyperbolic functions | 36 | 29 | 11 | 10 | 0 | 30.6% |
| 7 Inverse hyperbolic functions | 37 | 28 | 12 | 10 | 2 | 32.4% |
| 8 Special functions | 8 | 5 | 3 | 1 | 0 | 37.5% |

Chapter 9 (Miscellaneous) has no problems in the sample.

### Time, memory, size

| | value |
|---|---|
| Symja CPU per problem, all 400 | median 1.19 s, p95 8.01 s (the limit), mean 2.61 s |
| Symja CPU per problem, answered only | median 0.89 s, p95 5.25 s |
| Symja wall per problem, all 400 (contended machine, load 7–16) | median 3.57 s, p95 34.5 s |
| incal verification per answer | median 0.08 s, p95 0.44 s |
| JVM cold start to first answer (JVM + Symja init + Rubi rule load + one warm-up integral) | 6.4–9.6 s **CPU**; 6.6–25.6 s wall under contention (26 starts; wall ≈ CPU on an idle machine) |
| JVM restarts (worker ignored the interrupt after a timeout) | 24 of 70 timeouts |
| peak RSS per JVM (`VmHWM`, `-Xmx1500m -XX:+UseSerialGC`) | 470 MB and 422 MB |
| jars | 57 runtime jars, 41.5 MB (matheclipse-core 8.3 MB, -external 2.8 MB, -parser 0.2 MB; fastutil 6.5 MB, guava 3.0 MB, trove4j 2.5 MB, choco-solver 2.1 MB, hipparchus modules 3.1 MB, …) plus a Java 21 runtime |
| determinism | see [Determinism](#determinism) |

## Wrong answers (all caught by verification)

68 answers FAILED: **4 have the wrong derivative** — genuine Symja bugs — and
**64 are not real somewhere the integrand is real** (valid only for some signs
of the parameters, e.g. `ArcTanh[√c √(a+bx³)/(√a √(c+dx³))]/(√a √c)`). For 63
of those 64 Rubi's own optimal answer is not real there either (sample field
`optimal_real = false`): Symja reproduces Rubi's form, and incal's verifier
rejects it by design (docs/13 §3.5). All 68 are listed with the verifier's
counter-example in `results/symja-3.2.0_every3.summary.md`.

The four genuine errors, with what the rule trace (`results/trace_examples.md`)
shows about their origin:

| id | integrand (suite) | Symja's answer | verifier | origin (from the trace) |
|---|---|---|---|---|
| rubi-1.1.2.8-0006 | `(A + B*x)*Sqrt[a + b*x^2]/x^2` | `-(A*Sqrt[a + b*x^2] + B*x*Sqrt[a + b*x^2])/x + ((A*b*x)/Sqrt[a + b*x^2] + (b*B*x^2)/Sqrt[a + b*x^2] + B*Sqrt[a + b*x^2])*Log[x]` | derivatives differ at A=-12/5, B=9/5, a=1, b=-4/5, x=1/2 | Rubi only applies its normalisation rule 186 three times and gives up; the answer comes from Symja's non-Rubi fallback, which the trace does not cover (in trace mode the integral even stays unevaluated, see [Steps](#steps)) |
| rubi-1.2.2.2-0234 | `Sqrt[b*x^2 + c*x^4]/x^2` | `-Sqrt[b*x^2 + c*x^4]/x` | derivatives differ at b=2/3, c=31/9, x=4 | one Rubi rule, 1588 (closed form of `∫ P·Q^m` for polynomials `P`, `Q`), fires with `P = Sqrt[b x² + c x⁴]`, `Q = x`: its guard `PolyQ[P, x]` holds because Symja 3.2.0's `PolynomialQ[Sqrt[b*x^2 + c*x^4], x]` returns `True` |
| rubi-1.3.1-0055 | `1/(1 + 4*x + 4*x^2 + 4*x^4)` | a sum of four `ArcTan`/`Log` terms in `Sqrt[5]` (see JSONL) | derivatives differ at x=19/9 | 13 Rubi rule applications, 10 verify. Both applications of rule 634 (split `(d+ex)/(a+bx+cx²)` into a log and an arctan part) fail although their sub-steps (628, 618, 204) verify — the arctan coefficient comes out as −16√(14+6√5) where +16(3+√5) is right — and the top rule 2069 (substitution for a quartic) fails although its sub-results verify. Oddly the parent 1169 of the two 634s verifies: the recorded tree is not a complete account of the evaluation |
| rubi-1.3.2-0293 | `1/(d + e*x + f*Sqrt[a + e^2/f^2*x^2])` | `Log[d + e*x + f*Sqrt[a + (e^2*x^2)/f^2]]/e` | derivatives differ at a=15/8, x=1 (d, e, f = b, c, k in incal) | Rubi rule 33 (`∫ (a + b u)^m` for *linear* `u`) fires with `u = e x + f √(a + e²x²/f²)`: same core bug, `PolynomialQ`/`LinearQ` return `True` for it |

So none of the four is a bug in Rubi's rules: two come from a bug in Symja's
core `PolynomialQ` (true for `Sqrt` of a polynomial; Rubi's guards
`PolyQ`/`LinearQ` rely on it — fixed on master, checked), one from wrong
arithmetic inside rule applications, one from Symja's own non-Rubi code. Symja master gives none of these four wrong answers (three now
fail only the real-check, like Rubi's optimal; one is a `RootSum` incal
cannot read).

## Steps

### What Symja 3.2.0 exposes

Symja 3.2.0 has no "show steps" API for `Integrate`. What it has:

* `Config.TRACE_REWRITE_RULE` + `EvalEngine.setStepListener(...)`: in trace
  mode every evaluation step is reported to an `IEvalStepListener`; for a
  pattern rule `PatternMatcherAndEvaluator` reports
  `add(integral, instantiated RHS, {Integrate, "RewriteRule"})` before the
  RHS is evaluated, and appends the evaluated result to that hint list only if
  the rule's condition held. `setUp`/`tearDown` bracket each rule, so the
  applications nest.
* **No rule number.** The sidecar wraps the private list of Integrate rules
  (`RulesData.fPatternDownRules`, by reflection) so that its iterator
  records the rule it hands out; the rule reports its rewrite right after its
  left-hand side matched, so the recorded rule is the one that fired. This
  works, but it depends on private internals of one release.
* Rule numbers are Symja's sequential numbering of its Rubi port (6,746
  Integrate rules in 3.2.0; e.g. `Sin[x]^5` fires rule 2633 in 3.2.0 and rule
  3126 on master — they are not Rubi's own section numbers and change
  between Symja versions).
* Rubi's plumbing is visible as rules too (`DeactivateTrig`,
  `ExpandIntegrand`, `IntSum`), and Rubi-internal forms (`§sin`, `Subst`,
  `Dist`, `Simp`, conditions after `/;`) appear in the instantiated RHS.

Three examples (rendered by `trace_steps.py`; full output with the matched
rule patterns in `results/trace_examples.md`). "incal:" is
`incal.verify.antiderivative(step integrand, step result)`:

**rubi-0-apostol-0040** `∫ x⁵/√(5+x²) dx` (Rubi: 3 steps)

- rule 266: `∫ x^5/Sqrt[5+x^2] dx` → `1/2 Subst[∫ 1/(x^(1-(1+5)/2) Sqrt[5+x]) dx, x, x^2]` (substitution u = x²) — result `25√(5+x²) − 10/3 (5+x²)^{3/2} + (5+x²)^{5/2}/5`; incal: NUMERIC
  - rule 43 (plumbing): `∫ x^2/Sqrt[5+x] dx` → `∫ ExpandIntegrand[x^2/Sqrt[5+x]] dx`; incal: NUMERIC
    - rule 13 (plumbing): `∫ (25/√(5+x) − 10√(5+x) + (5+x)^{3/2}) dx` → `IntSum[…]` — result `50√(5+x) − 20/3 (5+x)^{3/2} + 2/5 (5+x)^{5/2}`; incal: NUMERIC

**rubi-4.1.9-0015** `∫ cos x/(−6 + sin x + sin²x) dx` (Rubi: 4 steps)

- rule 2562 (plumbing): `DeactivateTrig` — result `Log[2 − Sin x]/5 − Log[3 + Sin x]/5`; incal: NUMERIC
  - rule 3258: `∫ cos x/(−6 + sin x + sin²x) dx` → `Subst[∫ 1/(−6 + x + x²) dx, x, Sin x]` (u = sin x); incal: NUMERIC
    - rule 616: `∫ 1/(−6 + x + x²) dx` → `−1/q ∫ 1/(1/2 + q/2 + x) dx + 1/q ∫ 1/(1/2 − q/2 + x) dx`, q = √25 (partial fractions) — result `Log[2 − x]/5 − Log[3 + x]/5`; incal: NUMERIC after `ln u → ln|u|`
      - rule 31: `∫ 1/(3 + x) dx` → `Log[3 + x]`; incal: NUMERIC after `ln u → ln|u|`
      - rule 31: `∫ 1/(−2 + x) dx` → `Log[2 − x]`; incal: NUMERIC after `ln u → ln|u|`

**rubi-3.3-0022** `∫ 1/(a + b ln(c (d+ex)ⁿ))² dx` (Rubi: 4 steps)

- rule 2389: → `1/e Subst[∫ 1/(a + b Log[c x^n])^2 dx, x, d + e x]` (u = d + ex); incal: NUMERIC
  - rule 2297 (lower the power, by parts): `∫ (a + b Log[c x^n])^{−2} dx` → `x (a + b Log[c x^n])^{−1}/(b n (1−2)) − 1/(b n (1−2)) ∫ (a + b Log[c x^n])^{−1} dx`; incal: NUMERIC
    - rule 2300: `∫ 1/(a + b Log[c x^n]) dx` → `x/(n (c x^n)^{1/n}) Subst[∫ E^{x/n}/(a + b x) dx, x, Log[c x^n]]`; incal: NUMERIC
      - rule 2178: `∫ E^{x/n}/(a + b x) dx` → `E^{−a/(b n)} Ei((a + b x)/(b n))/b`; incal: NUMERIC

The trace is a tree of (integral, rule, rewritten form, result) — exactly the
shape of an incal step tree — and in these three every step verifies (the
inert `§sin` integrals are read as `sin`).

**Trace statistics** on every 30th problem (40 problems, `trace_summary.py`,
raw data `results/trace_every30.jsonl`):

| trace statistic | value |
|---|---:|
| problems traced | 40 |
| trace mode: answered / unevaluated / timeout (8 s CPU) | 29 / 3 / 8 |
| answered with at least one Rubi rule | 29 (all) |
| same status and answer text as in normal mode | 38 / 40 (2 more timeouts: tracing costs ~1.5× CPU) |
| rule applications per answered problem (median, max) | 5, 16 |
| … without Rubi's plumbing rules (median) | 3 |
| Rubi's own step count in the suite for the same problems (median) | 4 |
| rule applications in total | 179 |
| … whose integral and result incal can read | 145 (30 have elliptic or 2F1 results, 4 Rubi-internal forms) |
| … verified (PASSED/NUMERIC, incl. the `ln u → ln\|u\|` repair) | 98 |
| … FAILED: not real where the step's integrand is real | 29 |
| … FAILED: derivative differs | 4 (all inside the two wrong answers of this subset) |
| … UNKNOWN (no valid sample point) | 14 |
| problems whose answer verifies: every readable step verifies | 13 of 14 (the 14th has one non-real intermediate step) |

So a step tree is available for every answer that comes out of the Rubi
port, the granularity is close to Rubi's own step count, and the steps are
as verifiable as the answers: the failures are the same two classes as for
whole answers (non-real forms, and genuine errors — which step-level checking
localises to one or a few rule applications).

Two caveats from the same runs: (1) the trace is not entirely faithful —
for rubi-1.1.2.8-0006 normal mode returns a (wrong, non-Rubi) answer while
trace mode returns the integral unevaluated, so trace and answer have to
come from the same evaluation; (2) answers produced by Symja's non-Rubi
stages have no trace at all (`x*ArcTan[x]`: no rule fires; none of the 40
sampled answers was of that kind).

### What the unreleased Symja master adds

Built from `axkr/symja_android_library` master at
`b4e0fe34b906f96d9c511f2d161ef6d9996b8f97` (2026-12-15, version
3.3.0-SNAPSHOT; the build needed Error Prone removed from the POM).
`TraceForm(Integrate(...), level)` prints a step tree; Rubi rules carry
their number, condition and general shape from Rubi's `ShowSteps` rule set
(`rubi/rubi_steps.tsv.gz`, packed in the jar), with a TeXForm rendering:

```
Rubi integration rule 3126. If IGtQ[(n-1)/(2),0], rewrite Integrate(Sin(c+d*x)^n,x)
as (-1/d)*subst(Integrate(Expand((1-x^2)^(1/2*(n-1)),x),x),x,Cos(c+d*x)).
Integrate(Sin(x)^5,x) -> -Integrate(1-2*u^2+u^4,u)
  Substituting u = Cos(x).
  Integrate the polynomial term by term, each $x^n$ giving $\frac{x^{n+1}}{n+1}$.
  Integrate(u^4-2*u^2+1,u) -> u-2/3*u^3+u^5/5
```

But (all in `results/head_traceform.txt`): for `x^5/Sqrt(5+x^2)` master
answers by its own "Chebyshev method for binomial differentials" and
interleaves ~40 lines of derivative steps from internal checks; for
`Cos(x)/(-6+Sin(x)+Sin(x)^2)` Rubi rule 3752 substitutes `u = Sin(x)/g$287`
(an internal `With` variable leaks into the text) and a non-Rubi rational
stage ("Factor the square-free denominator …") finishes the job; for
`x^2 E^(2x)` the three Rubi by-parts rules are surrounded by repeated
`D(2*x,x)` steps; and rule 49 appears twice for `(a+b x)^2/x^2`. It is a
human-readable text format on an unreleased branch, not a stable machine
interface.

#### Master vs 3.2.0 on the same 200 problems

To see where Symja is heading, master was run on every 6th problem (a subset
of the 400 above, same harness, same 8 s CPU limit, 2 workers, same machine
load). Raw data: `results/symja-master-b4e0fe34_every6.jsonl`.

| every 6th problem (200) | Symja 3.2.0 | Symja master b4e0fe34 |
|---|---:|---:|
| answered | 157 (78.5%) | 181 (90.5%) |
| – read into IR | 116 | 141 |
| **verified** | **69 (34.5%)** | **83 (41.5%)** |
| verified where Rubi's optimal answer is verifiable (77) | 57 (74.0%) | 66 (85.7%) |
| wrong: derivative differs | 4 | 0 |
| wrong: not real where the integrand is real | 38 | 52 |
| unverified | 5 | 6 |
| unevaluated | 14 | 8 |
| timeout (8 s CPU) | 29 | 11 |
| grade A among graded | 65 / 68 | 78 / 81 |
| CPU per problem, median / p95 | 1.17 s / 8.01 s | 1.14 s / 8.00 s |
| JVM restarts after a stuck timeout | 10 | 0 |
| cold start (CPU / wall under load) | 6.4–9.6 s / 7–26 s | 12.7 s / 32–35 s |
| peak RSS per JVM | 422–470 MB | 573–586 MB |
| runtime jars | 57, 41.5 MB | 50, 42.8 MB |

Every problem 3.2.0 verifies, master verifies too (14 gained, 0 lost);
`1/(a + b*Sqrt[c + d*x])`, unevaluated in 3.2.0, is solved. Master is a
better Symja — but unreleased, built here from a source snapshot.

### How hard are verified incal steps from this?

* **Shape: easy.** Each fired rule is one node: integral → rewritten form →
  result, with children for the integrals in the rewritten form. Each node is
  checkable on its own by incal's verifier (differentiate the node's result).
* **Expressions: moderate.** The integrals and results are Mathematica text
  that `incal.bench.mathematica` reads; the rewritten forms contain Rubi
  internals (`Subst`, `Dist`, `Simp`, `ExpandIntegrand`, `FreeFactors`,
  `Rt`, `With`/`Module` locals, `§sin`) that need a small translation layer
  into incal step kinds (substitution, linearity, expansion, partial
  fractions, reduction formula, table lookup).
* **Explanations: the hard part, and Symja does not solve it.** incal needs
  one message key per rule family with *why*; 3.2.0 gives only rule numbers
  in Symja's own numbering. Mapping them to Rubi's sections is a lookup table
  per Symja release (master ships Rubi's ShowSteps texts, which would help).
* **Coverage of steps is not coverage of answers.** Symja's `Integrate` runs
  its own methods before and after Rubi (piecewise/abs handling,
  `x^n f(x)` by parts, `Apart`, `TrigToExp`, on master also the Chebyshev
  method and a rational stage), so a Symja answer is not always a Rubi
  derivation (`x*ArcTan[x]` in 3.2.0 fires no Rubi rule at all and comes back
  as `1/6*x^2*(3*ArcTan[x] + (-3*(x^2 - x*ArcTan[x]))/x^3)`).
* **Coupling.** The 3.2.0 trace needs reflection into private fields and a
  global static flag; master renamed the flag (`Config.TRACE_REWRITE_RULE`
  no longer exists) and renumbered the rules. Every Symja upgrade is a
  re-validation of the step adapter.

## Determinism

Re-running 3.2.0 on every 30th problem (40 problems, a subset of the 400; one
worker, `results/symja-3.2.0_every30_rerun.jsonl`) gave the identical status
and byte-identical answer text for 39 of 40; one problem that had hit the
8 s CPU limit (8.0 s) answered in 7.0 s CPU on the rerun. So Symja itself is
deterministic in practice here, but its time limits are not:

* our limit is CPU time, so a problem near the limit can flip between
  "timeout" and "answer" with machine load and JIT state;
* inside Symja 3.2.0, Rubi's simplification steps run under
  `TimeConstrained` with a **wall-clock** limit (`$TimeLimit`, 8 s); master
  uses wall-clock budgets for the whole Rubi stage (45 s, scaled by
  `symja.timeScale`). Under load these can change which form is returned.

For incal this means a Symja answer must be cached by problem hash (and the
Symja version) rather than recomputed per request, otherwise the CI
determinism gate can flake.

## Licences

| component | licence |
|---|---|
| `matheclipse-core`, `-parser`, `-external` (incl. the Rubi port) | LGPL-3.0 (POMs and readme: "parser, external, core are published under LGPL"; the GPL modules `gpl`, `api`, `io` are not used) |
| Rubi rules (upstream) | MIT |
| third-party jars | Apache-2.0 (Hipparchus, Guava, commons-*, LogicNG, Jackson, fastutil, …), MIT (apfloat, slf4j, ascii-table, args4j), BSD-3 (Choco, Kryo, Janino, ANTLR runtime, Pebble), EPL-1.0/Apache-2.0 (Paguro), EPL-2.0/LGPL-2.1 (JGraphT), LGPL-2.1 (trove4j), EPL-2.0/GPL-2.0-with-CPE (jakarta.annotation) |

What it means for AGPL-3.0-or-later incal (ADR-0006 already allows Symja):

* As a **separate process** talking over pipes, Symja is a separate program;
  the licences do not combine. Even linked, LGPL-3.0 is GPLv3 plus extra
  permissions and GPLv3 §13 lets it be combined with AGPLv3 code.
* When incal **distributes** the sidecar (container image, release archive):
  ship the LGPL/MIT/Apache/BSD/EPL notices, and the corresponding source of
  the LGPL jars (or a written offer); unmodified Maven Central jars make that
  a link plus the sources jars. `NOTICE` needs the list above.
* If incal **patches** Symja (likely: the parser/rename shim lives in the
  sidecar, but bug fixes would be in Symja), the modified Symja must be
  offered under LGPL-3.0 to recipients. LGPL has no network clause, but
  incal's own AGPL §13 `/v1/source` endpoint should simply include the
  sidecar and any patched Symja.
* No new copyleft beyond what ADR-0006 accepted; a new runtime dependency
  (JVM + Symja) still needs its own ADR (CLAUDE.md).

## Packaging and operations

* A Java 21 runtime in the image (the full OpenJDK 21 here is 287 MB; a
  `jlink`-trimmed runtime would be much smaller, not measured) + 41.5 MB of
  jars + the 13 KB sidecar jar. The dependency
  list could be trimmed (Choco, JGraphT, Jackson, MFL are not needed for
  `Integrate`), but that is untested and Symja loads many built-ins
  eagerly at start.
* A warm pool like FriCAS/Giac/Maxima (`engines/process.py`): ~7 s CPU to
  start a JVM (Symja's init plus building Rubi's 6,746 Integrate rules from
  Java code), ~450 MB RSS each, restart after a stuck timeout (24 of 70
  timeouts here) and periodically.
* Thread-safety: each request needs its own `EvalEngine` on its own thread
  with a large stack (64 MB here); rule data and symbol tables are global,
  so one JVM serves one request at a time.
* Interruption is cooperative (Symja polls the thread's interrupt flag only
  at some points of evaluation); `Thread.stop` no longer works in Java 21, so
  a computation that does not poll can only be stopped by killing the JVM
  (24 restarts in 400 problems with 3.2.0, none with master).
* The relaxed/strict-syntax pitfall above would have to be covered by
  adapter tests, as would the 2-argument `Gamma`, `Indeterminate`, and the
  special functions incal's reader rejects.

## Maintenance risk and version pinning

* **Single maintainer, very active.** Symja is essentially one person's
  project (Axel Kramer); master moves fast — since 3.2.0 it gained a new
  step system (`TraceForm` with Rubi texts), wall-clock budgets for
  `Integrate` with a `symja.timeScale` factor, a renumbered Rubi port, and
  renamed or removed `Config` fields.
* **Few releases.** Releases are years apart until recently: 2.0.0
  (2022-03), 3.0.0 (2023-11), 3.1.1 (2026-02), 3.2.0 (2026-04-30). Pinning to a release is easy
  (`matheclipse-core:3.2.0` + Maven's dependency tree, or a vendored jar set
  with checksums); pinning to master means building from a commit
  (4 min with Maven here) and owning that build.
* **Results move between versions.** master answers
  `1/(a + b*Sqrt[c + d*x])` (3.2.0: unevaluated) and solves
  `x^5/Sqrt[5+x^2]` with a different method; rule numbers differ. Every
  upgrade needs the parity run and the step-adapter tests again.
* **Rubi itself is frozen** (R19): Symja's port is a machine translation of
  Rubi's rules plus Symja-specific utility functions. Its bugs — here a core
  `PolynomialQ` bug behind two of the four wrong answers — are fixed
  upstream at the maintainer's pace (this one is fixed on master, not yet
  released) or by us in a fork.

## Recommendation

**Do not adopt Symja as incal's Rubi step provider.** Use it, if at all, as
an optional extra *answer* engine in the portfolio (behind the existing
verification), and only if the portfolio parity run shows that it adds
verified answers the other engines lack.

Reasons:

1. **Answers:** 33.5 % verified on the sample (76 % of the problems where
   Rubi's own answer is verifiable); master 41.5 % on half of it. Good forms
   (97 % grade A) but not Rubi-level coverage: 17.5 % timeouts, 6.5 %
   unevaluated, and 4 genuinely wrong answers (Symja core bugs and non-Rubi
   code paths, all caught by verification).
2. **Steps:** the rule trace exists only through private internals of one
   release (3.2.0) or as an unreleased human-oriented text format (master);
   rule numbers are Symja's and change between versions; Symja mixes in
   non-Rubi methods without rule traces. An L3 step pipeline built on it
   would be coupled to one maintainer's internals.
3. **Cost:** a JVM per worker (~7 s CPU start, ~450 MB), cooperative
   interruption with JVM restarts, wall-clock budgets inside Symja that make
   answers depend on machine load (see Determinism), and a new runtime
   dependency with an ADR.
4. **What is reusable regardless of the decision:** the measurement shows the
   real ceiling for *any* Rubi provider under incal's verifier (≈ 38 % of the
   sample until incal handles parameter-sign case splits and 2F1/elliptic
   functions), the step-tree shape (integral → rule → rewritten form →
   result, every node independently verifiable), and the Symja traces as a
   cross-check for whichever compiler/port is chosen.

If the developer still wants Symja in the portfolio: pin a release (3.2.0
today; the first release containing master's fixes would be worth +7 points
on this sample), never an unpinned master; keep the parse/rename shim and
CPU-time limit from `SymjaSidecar.java`; run it as a warm pool with
restart-on-timeout; and cache answers by problem hash so that
load-dependent answers cannot change between runs.

## Reproduce

All commands from the repository root; `$SCRATCH` is any directory outside
git. Python runs with the engine's virtualenv and `PYTHONPATH=engine/src`.

```sh
# build the sidecar (Symja 3.2.0 from Maven Central via Google's mirror)
mvn -s research/spikes/rubi/symja/settings.xml -f research/spikes/rubi/symja/pom.xml \
    -Dmaven.repo.local=$SCRATCH/m2 -Dspike.out=$SCRATCH/target package
CP="$SCRATCH/target/symja-sidecar-0.1.0.jar:$SCRATCH/target/lib/*"
# benchmark: every 3rd problem, 2 workers, 8 s CPU per problem (~40 min here)
PYTHONPATH=engine/src engine/.venv/bin/python research/spikes/rubi/symja/run_symja.py \
    --classpath "$CP" --out $SCRATCH/every3.jsonl --every 3 --offset 0 --workers 2
engine/.venv/bin/python research/spikes/rubi/symja/summarize.py $SCRATCH/every3.jsonl
# determinism rerun: every 30th problem
PYTHONPATH=engine/src engine/.venv/bin/python research/spikes/rubi/symja/run_symja.py \
    --classpath "$CP" --out $SCRATCH/every30.jsonl --every 30 --workers 1
# step lists (SYMJA_RUBI_SOURCES: unpacked matheclipse-core-3.2.0-sources.jar,
# .../org/matheclipse/core/integrate/rubi; optional, shows rule patterns)
PYTHONPATH=engine/src engine/.venv/bin/python research/spikes/rubi/symja/trace_steps.py \
    --classpath "$CP" rubi-0-apostol-0040 rubi-4.1.9-0015 rubi-3.3-0022
# trace statistics
PYTHONPATH=engine/src engine/.venv/bin/python research/spikes/rubi/symja/trace_steps.py \
    --classpath "$CP" --seconds 8 --every 30 --jsonl $SCRATCH/trace30.jsonl
engine/.venv/bin/python research/spikes/rubi/symja/trace_summary.py $SCRATCH/trace30.jsonl $SCRATCH/every3.jsonl
```

Symja master: clone `axkr/symja_android_library`, check out `b4e0fe34`,
reduce the parent POM's modules to `matheclipse-parser`,
`matheclipse-external`, `matheclipse-core`, drop the Error Prone compiler
plugin and the `matheclipse-logging` test dependency from the core POM,
`mvn -DskipTests install`, compile `SymjaSidecar.java` against the resulting
jars (it sets the trace flag by reflection so the same source compiles
against both versions), and pass that classpath to `run_symja.py`.

The 3.2.0 benchmark and rerun used a sidecar jar built from an earlier
revision of `SymjaSidecar.java` that differs only in the `TRACE` path; the
committed source was used for the traces and the master run.
