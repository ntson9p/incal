# Rubi spike, candidate 3: our own compiler (Rubi rules → incal rules)

Phase 2 spike (docs/10-roadmap.md; docs/06 §2.1, docs/13 §3.7, docs/11 R7/R19).
Time box: about 3 hours of agent time. Rubi source: `RuleBasedIntegration/Rubi`
at commit `61e9c18` (2024-02-22, `PacletInfo.m` version **4.17.3.0**).

**In one paragraph.** A reader for all of Rubi's rule files was easy: all
198 loaded files parse, giving 7,431 `Int` rules. Compiling a subset was
also feasible. 471 rules (chapter 1.1.1 plus the sections it hands work to)
run on a mini Mathematica kernel, a matcher and about 60 utility functions.
Every rule application becomes an incal `Step`, and incal's verifier checks
each one. On the 64 sample problems of the compiled sections, the prototype
answers **45** and **34 verify**, 30 of them in Rubi's optimal form (grade A).
Of the 948 steps it produced across the whole sample, 944 verify numerically.
The bar is "every step verifies", and three things stop the prototype from
reaching it:

- Rubi's answers are complex-valued or valid on one interval only.
- Mathematica's normal forms have to be emulated.
- The utility library is large.

Producing the full compiler means re-implementing much of Mathematica's
evaluator under Rubi's 7,431 rules, plus about 320 utility functions. My
estimate is **195–390 person-days**. **Recommendation: do not build the full
compiler in Phase 2.** Keep the reader and rule database, which are cheap and
already done, to turn any rule trace into verified incal steps. Revisit a
narrow native rule pack only if neither external candidate can give a trace.

## 1. What was built

All files are in this folder. They import incal but are not wired into the engine.

| File | Lines | What it does |
|---|---:|---|
| `mma.py` | 363 | Tokenizer and Pratt parser for Mathematica InputForm, producing a FullForm tree. Handles nested comments, `\[Star]`, juxtaposition, `[[ ]]`, `'`, `!`, `&`, and patterns `a_`, `a_.`, `x_Symbol`, `__`. |
| `ruleset.py` | 338 | Reads `Rubi.m`'s load order and the rule files in both formats (single-line and `(* ::Code:: *)`), including `If[TrueQ[$LoadShowSteps], …]`. Rules get ids such as `rubi.1.1.1.2.17`. Also reads helper predicates defined inside rule files (`IntLinearQ`, `IntBinomialQ`, …) and writes the statistics in `stats.json`. |
| `kernel.py` | 534 | A mini Mathematica evaluator. It implements canonical order and Plus/Times/Power auto-simplification (numbers, radicals, `I`, like terms, `E^Log[u]`). It also does numeric `PossibleZeroQ` (mpmath, seeded points). |
| `matcher.py` | 182 | Lazy pattern matcher. Supports Flat/Orderless (including subset matching for non-last blanks), `Optional` defaults (Plus 0, Times 1, Power 1), `Condition`, `PatternTest`, `Alternatives` and head tests. |
| `rubi.py` | 1,206 | The integrator, the rule-application loop and about 60 utilities. Utilities include FreeQ, EqQ/NeQ, IGtQ…, PosQ/NegQ (PosAux), Rt, Dist/Star, Subst, ExpandIntegrand (two of its cases), ExpandToSum, FracPart/IntPart, IntSum, Coeff, Expon, SimplerQ, … The loop tries rules in load order, evaluates `With`/`Module` lexically, keeps `Int`/`Subst` inert and solves them recursively. |
| `bridge.py` | 291 | Converts IR ↔ kernel. Adds a real-form pass (`ln u` → `ln\|u\|`, `artanh` → `ln\|…\|/2`). Builds one incal `Step` per rule application, plus back-substitution steps. |
| `solve.py`, `bench.py`, `examples.py` | 335 | Solve one integral, benchmark the sample, render step lists. |

Raw outputs:

- `results.json`: every problem of the sample, run with the final code.
- `bench.log`: the run log.
- `stats.json`: reader statistics.
- `examples.md`: four complete step lists.

How to run, from this folder:

```
PYTHONPATH=../../../../engine/src:. RUBI_DIR=<Rubi checkout>/Rubi python bench.py --all --workers 2
```

Two notes on choices made during the build:

- **The 9.1 rules.** Rubi 4.17.3's load list does not include its
  integrand-simplification rules, such as `Int[a_*u_] := a*Int[u]` and
  `Int[u_] := IntSum[u]` for sums. These are in
  `9 Miscellaneous/9.1 Integrand simplification rules.m`, which is in the
  repository but not loaded. I loaded that file (28 rules) before the subset,
  as Rubi's "integrand simplification" layer. I did not investigate where
  4.17.3 does this work instead.
- **Left-hand sides are evaluated.** Mathematica evaluates them when the rules
  are defined: `1/((a+bx)(c+dx))` becomes a product of powers, and `Sqrt` becomes
  `Power[…, 1/2]`. Without this step, many rules never match.

**No engine source was changed.**

## 2. The chosen subset and why

The subset is these sections, loaded in Rubi's order (471 rules, 6.3% of the 7,431):

| Section | Rules | Role |
|---|---:|---|
| 9.1 integrand simplification | 28 | constant factors, sums, signs, degenerate binomials |
| 1.1.1.1 (a+bx)^m | 5 | base cases (`x^m`, `1/x`, `1/(a+bx)`) |
| 1.1.1.2 (a+bx)^m (c+dx)^n | 40 | **covered**: reduction formulas, arcsin/arcosh/artanh cases |
| 1.1.1.3 (a+bx)^m (c+dx)^n (e+fx)^p | 73 | **covered**: three linear factors, partial fractions |
| 1.1.1.4 (a+bx)^m (e+fx)^p (c+dx)^n (…)^q | 48 | **covered** |
| 1.1.2.1 (a+bx²)^p | 33 | 1.1.1 rules hand off here (e.g. √(1−x)√(1+x) → √(1−x²)) |
| 1.1.2.2 (cx)^m (a+bx²)^p | 40 | same |
| 1.1.3.1 (a+bxⁿ)^p | 70 | substitutions x = t^k land here |
| 1.1.3.2 (cx)^m (a+bxⁿ)^p | 115 | same |
| 1.2.1.1 (a+bx+cx²)^p | 19 | products of two linears become quadratics |

Why this subset:

- 1.1.1 ("linear binomial products") is where chapter 1 bottoms out. Rational
  functions and simple radicals of textbook integrals end up here.
- Its rules use a modest set of utilities, so in three hours it can reach
  answers end to end that verify.
- The other sections are included only because the 1.1.1 rules call into them.

The sample's chapter 1.1.1 has 71 problems. Seven of them come from sections
1.1.1.5–1.1.1.7, which were **not** compiled. The fair denominator for the
compiled sections is therefore **64** problems. Both denominators are shown below.

## 3. Measurements

Sample: `engine/tests/corpora/rubi_sample_v1.toml`, 1,200 problems.

Run settings:

- 2 worker processes; wall time 155 s for the whole sample.
- Time limit 30 s per covered problem and 10 s for the others, with a hard
  stop at the limit + 30 s.

Two verification statuses are reported for each final answer:

- **"Verified"** means the final answer passes incal's **unconditional**
  `verify.antiderivative`, the same check the other candidates use.
- **"Cond-ok"** means it verifies under the sign assumptions that Rubi's
  `PosQ`/`NegQ` tests made during the run. The prototype records these as
  conditions.

| Set | Problems | Attempted | Answered | Verified | Wrong | of which cond-ok | Unverified | A | B | C | V | Median s | p95 s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Compiled sections 1.1.1.1–1.1.1.4** | 64 | 64 | **45** (70%) | **34** (53%) | 10 | 8 | 1 | 30 | 4 | 0 | 0 | 0.54 | 3.52 |
| Chapter 1.1.1 (includes 1.1.1.5–7, not compiled) | 71 | 71 | 45 (63%) | 34 (48%) | 10 | 8 | 1 | 30 | 4 | 0 | 0 | 0.60 | 3.52 |
| Rest of the sample (other sections, tried anyway) | 1,129 | 1,129 | 53 (4.7%) | 44 (3.9%) | 8 | 7 | 1 | 39 | 5 | 0 | 0 | 0.06 | 0.28 |
| **Whole sample** | 1,200 | 1,200 | 98 (8.2%) | 78 (6.5%) | 18 | 15 | 2 | 69 | 9 | 0 | 0 | 0.06 | 0.47 |

Notes on the table:

- **Attempted.** Every problem is handed to the compiler. "In scope" means
  the 64 problems above. Outside the subset, the prototype fails fast with
  "no rule" (median 0.06 s).
- **Answered outside the subset.** These come from sections whose integrals
  reduce to subset rules: 1.1.3.2 (22), 1.1.2.2 (5), 1.2.1.x (10), 1.2.2/1.2.3
  (4), 1.3.x (3), 1.1.4.2 (1), one trig/log problem in 4.7.5, and 7 textbook
  problems from chapter 0 (Apostol, Stewart, Timofeev, Moses), all grade A.
- **Timings.** Times for answered problems only: median 0.49 s and p95
  2.78 s on the compiled sections. Rules are tried linearly; there is no index.

Outcome counts on the 64 in-scope problems:

| Outcome | Count | Reason |
|---|---:|---|
| answered | 45 | |
| no IR form | 11 | Rubi's answer contains EllipticF/E or Hypergeometric2F1, which incal IR lacks |
| no rule | 5 | |
| time limit | 3 | |

Outcome counts on the rest of the sample:

| Outcome | Count | Reason |
|---|---:|---|
| no rule | 1,018 | |
| no kernel form | 45 | the integrand contains functions the bridge does not translate |
| no IR form | 11 | the answer has no IR form |
| errors | 2 | `RecursionError` in the kernel (`rubi-1.1.2.2-0288`, `rubi-1.1.3.2-0750`): compiler bugs, recorded and not answered |

Utilities that were hit at run time but are not implemented:

| Utility | Problems |
|---|---:|
| `InverseFunctionQ` | 13 |
| `PerfectSquareQ` | 2 |
| `SplitProduct` | 1 |
| `ExpandIntegrand` (non-polynomial case) | 1 |

### Step verification

Every rule application is a REWRITE step, and incal's `verify_step` checks
it. The step's `before` is the integral. Its `after` is the rule's right-hand
side, with inner integrals still unevaluated.

| Steps | Count |
|---|---:|
| total | 948 |
| verified numerically (50-digit evaluation at 6 points) | 943 |
| verified symbolically | 1 |
| **failed** | **2** |
| unknown | 2 |

What the steps are made of:

- 528 (56%) are real Rubi rules.
- 360 (38%) are bookkeeping rules from 9.1: pulling out constant factors,
  splitting sums, signs.
- 60 (6%) are back-substitution steps for `Subst`.
- Median length is 9 steps per answered problem in scope (maximum 38).

**A compiler bug caught by step verification and fixed.** In an earlier run,
`rubi-1.1.1.3-0362` came out wrong. The step for rule `1.1.1.3.17` failed
verification, which pointed straight to the cause. My `ExpandIntegrand` had
split `(k x)^m` into `k^m x^m`. I fixed it by always expanding in powers of
the linear factor. This is the argument for verifying each step:
the bug was located at the exact rule, not just "wrong answer".

### Wrong and unverified answers: all of them

None of the remaining 18 wrong answers is a known compiler bug. They fall
into three groups.

1. **Correct only under Rubi's syntactic sign assumptions (15 problems).**
   Each fails the unconditional check but verifies under the recorded
   conditions. In scope: `1.1.1.2-0540`, `-0409`; `1.1.1.3-1773`, `-0730`,
   `-2225`, `-0590`, `-1748`, `-0600`. Rest of the sample: `1.1.3.2-1664`,
   `-1665`, `-1755`, `-1989`; `1.2.1.1-0089`; `1.2.1.3-1826`; `1.2.2.2-0488`.
   - `PosQ[u]` is a *syntactic* test (`PosAux`): a symbol counts as positive,
     and so does a sum whose first term is positive. The rule then emits, for
     example, `arctan(√a√x/√b)`, which is right only when a/b > 0. The other
     sign gives an `artanh` form from a different rule.
   - Rubi itself gives the same one-interval answers. I did not check them
     against Mathematica's Rubi output, because no Mathematica is available.
   - To meet incal's standard, each of these rules needs a case split, or
     conditions shown to the user (docs/13 §3.5).
2. **Answers that are complex where the integrand is real (3 problems).**
   - `1.1.1.2-1533`: rule `1.1.1.2.21` gives `ArcCosh[b x/a]/b`. It is right up
     to the constant iπ/b, but not real for bx < −a. The **step fails**.
   - `1.1.1.3-3029`: rule `1.1.1.3.20` uses principal-branch fractional powers;
     the derivative is not real at some points. The **step fails**.
   - `1.3.2-0570`: √x/√(1+x) is real for x < −1, as a ratio of two imaginary
     numbers. Rubi's `arsinh √x + √x √(1+x)` (also its optimal answer) is not
     real there.
   - Fixing these needs per-rule real forms. A generic post-pass is unsafe:
     incal's arcosh → ln rewrite gave a wrong-sign step on `1533` and was
     dropped.
3. **Unverified (2 problems).**
   - `1.1.1.3-0815`: rule `9.1.23` puts a piecewise-constant
     `FracPart`/`IntPart` factor in front of an integral, which the verifier
     cannot differentiate ("cannot differentiate an indefinite integral
     here"). 298 rules use `FracPart`.
   - `1.1.2.2-0570`: ∫1/√(−9−4x²) has an integrand that is nowhere real, so
     there are 0 valid sample points.

**Grade B (9 problems).** Typical cases are `1.1.1.3-1273`, `-1272`,
`-1302` and `-1023`. They are large polynomial products. My `Simp` is an
identity-or-expand approximation, while Rubi's `Simp`/`SimplifyAntiderivative`
are about 830 lines of Mathematica.

### Three example step lists

All four examples are in full, with rule texts, in `examples.md`. In each,
the step explanation is the Rubi rule itself.

**`rubi-1.1.1.2-1067`**: ∫√(1+x)/√(1−x) dx. Three steps, all verified, and the
answer is exactly Rubi's optimal form.

1. `rubi.1.1.1.2.19` (reduction on n): ∫√(1+x)/√(1−x) dx = ∫ 1/(√(1−x)√(1+x)) dx − √(1−x)√(1+x)
2. `rubi.1.1.1.2.8` (b c + a d = 0): ∫ 1/(√(1−x)√(1+x)) dx = ∫ 1/√(1−x²) dx
3. `rubi.1.1.2.1.17`: ∫ 1/√(1−x²) dx = arcsin x

Answer: arcsin x − √(1−x)√(1+x).

**`rubi-1.1.1.2-0393`**: ∫ x/(a+bx)^{1/3} dx. Seven steps, all verified, and the
answer is the optimal form.

1. `rubi.1.1.1.2.12`: expand in powers of a+bx → ∫ ((a+bx)^{2/3}/b − a/(b(a+bx)^{1/3})) dx
2. `rubi.9.1.13`: split the sum
3. `rubi.9.1.10`: sign
4. `rubi.9.1.12`: pull out a/b
5. `rubi.1.1.1.1.4`: ∫(a+bx)^{−1/3} dx = 3(a+bx)^{2/3}/(2b)
6. `rubi.9.1.12`: pull out 1/b
7. `rubi.1.1.1.1.4`: ∫(a+bx)^{2/3} dx = 3(a+bx)^{5/3}/(5b)

Answer: 3(a+bx)^{5/3}/(5b²) − 3a(a+bx)^{2/3}/(2b²).

**`rubi-1.1.1.3-0197`**: ∫ (c+kx)³/(x³(a+bx)) dx. Eleven steps, all verified.

- Step 1 is the partial fraction expansion (`rubi.1.1.1.3.17` via `ExpandIntegrand`).
- Steps 2, 3, 4, 6, 8 and 10 are bookkeeping (`9.1.*`).
- Steps 5, 7, 9 and 11 are base cases: `1/(a+bx)` → `ln|a+bx|/b`, `x^{-3}`, `1/x`, `x^{-2}`.

The answer verifies, but its coefficients carry nested fractions such as
`b³(c³ − a³k³/b³ − …)/a³`. This shows what a missing `Simp` costs in the
displayed steps.

**Failure example `rubi-1.1.1.2-1533`**: ∫ 1/(√(−2+bx)√(2+bx)) dx. Rule
`1.1.1.2.21` gives `arcosh(bx/2)/b`, and the step **fails** verification:
the result is not real at b = −7/2, x = 13/5, where the integrand is real.

## 4. Reader statistics: what the full compiler would face

Source: `stats.json`, produced by `python ruleset.py --json stats.json`.

- **198 rule files, 7,431 `Int` rules, 0 parse failures.**
- **Rules per chapter:**

  | Chapter | Rules |
  |---|---:|
  | 1 Algebraic | 2,709 |
  | 2 Exponentials | 125 |
  | 3 Logarithms | 334 |
  | 4 Trig | 2,080 |
  | 5 Inverse trig | 667 |
  | 6 Hyperbolic | 390 |
  | 7 Inverse hyperbolic | 712 |
  | 8 Special functions | 307 |
  | 9 Miscellaneous | 107 |

  Largest sections: 1.2.1.2 (137), 1.1.2.8 (123), 1.2.3.4 (120),
  1.1.3.2 (115), 1.2.1.3 (113). The full per-section table is in `stats.json`.
- **The utility library.** `IntegrationUtilityFunctions.m` has about 4,400
  non-comment lines, **322 function names** and about 760 definition clauses.
  The rules call **187 distinct utility heads** directly; the rest are reached
  through other utilities. The biggest families, by non-comment lines:

  | Family | Lines |
  |---|---:|
  | `FunctionOf*`/`SubstFor*`/`Subst` | ~880 |
  | inert-trig and trig helpers (`UnifyInertTrigFunction` alone ~230) | ~880 |
  | `Simp`/`SimplifyAntiderivative`/`FixSimplify`/`Normalize*`/`RemoveContent` | ~830 |
  | `ExpandIntegrand` family (~190 of them in `ExpandIntegrand` itself) | ~310 |
  | `BinomialParts`/`TrinomialParts` | ~150 |
  | `Rt`/`RtAux`/`PosAux` | ~120 |

- **How often rules use each utility.** The figure is the number of rules
  that use the head:

  | Utility | Rules |
  |---|---:|
  | FreeQ | 7,305 |
  | EqQ | 3,116 |
  | NeQ | 2,526 |
  | IntegerQ | 2,180 |
  | IGtQ | 1,692 |
  | GtQ | 1,456 |
  | LtQ | 1,233 |
  | **Subst** | 1,170 |
  | With | 998 |
  | **Star** | 881 |
  | **Dist** | 153 |
  | **Simp** | 738 |
  | ILtQ | 600 |
  | **ExpandIntegrand** | 435 |
  | **Rt** | 408 |
  | PolyQ | 399 |
  | **ExpandToSum** | 352 |
  | **FracPart** | 298 |
  | **Simplify** | 248 |
  | **PosQ** | 248 |
  | Unintegrable | 242 |
  | IntPart | 219 |
  | Coeff | 211 |
  | **SimplifyIntegrand** | 167 |
  | NegQ | 162 |
  | FreeFactors | 158 |
  | IntHide | 153 |
  | Expon | 124 |
  | Module | 115 |
  | D | 112 |
  | **ActivateTrig** | 111 |
  | PolynomialQuotient | 108 |
  | PolynomialRemainder | 95 |
  | **SubstFor\*** | 72 |
  | ExpandTrigReduce | 60 |
  | ExpandTrig | 50 |
  | DerivativeDivides | 28 |

  Bold marks the costly ones. Rules and utilities also lean on Mathematica
  built-ins: `Simplify`, `FullSimplify`, `Together`, `Factor`, `Apart`,
  `Expand`, `PolynomialGCD`, `Discriminant`, `TrigReduce`/`TrigExpand`,
  `FunctionExpand`.
- **Special functions in right-hand sides.** The figure is the number of rules:

  | Function | Rules |
  |---|---:|
  | PolyLog | 77 |
  | ProductLog | 44 |
  | EllipticF | 43 |
  | Hypergeometric2F1 | 42 |
  | EllipticE | 40 |
  | Erf | 38 |
  | FresnelS | 38 |
  | FresnelC | 38 |
  | Erfi | 30 |
  | Gamma | 25 |
  | EllipticPi | 22 |
  | CoshIntegral | 22 |
  | SinhIntegral | 21 |
  | SinIntegral | 21 |
  | … | |

  incal IR has none of these yet. On the in-scope set alone, 11 of 64
  problems were lost because of that.

## 5. Full-cost estimate

The estimate is in person-days for an AI-agent-assisted solo developer.

**What the spike shows about the shape of the work.** The rules themselves
are the cheap part. The parser handled all 7,431 rules within the first hour
of the spike. A rule's guard and right-hand side translate mechanically. The
expensive part is what the rules **presuppose**:

- Mathematica's evaluator: canonical order, automatic simplification, exact
  radicals and complex numbers, Flat/Orderless/Optional matching, evaluated
  left-hand sides, and rule order.
- About 320 utility functions written in that language.

Rule matching is sensitive to normal forms. If my kernel writes `-a*b`
where Mathematica writes `-(a*b)`, or `Sqrt[2]/2` where Mathematica writes
`1/Sqrt[2]`, a different rule fires or none does. In the spike, most of the
debugging time went to exactly this: evaluated left-hand sides, Flat subset
matching, radical normal forms and `0^0`.

The spike's rate cannot be extrapolated linearly. It reached 70% answered on
its sections within ~3 hours only because it chose the sections with the
lightest utilities, and approximated those utilities (`Simp` ≈ identity;
`ExpandIntegrand` covers a handful of its cases).

| # | Work item | Low | High |
|---|---|---:|---:|
| 1 | Reader and rule database: harden `mma.py`, round-trip tests on all 7,431 rules, pinned Rubi version, MIT notice | 3 | 5 |
| 2 | Mathematica normal-form kernel: Plus/Times/Power auto-simplification, canonical order, exact radicals/complex numbers, numeric `PossibleZeroQ`; differential tests against reference outputs | 15 | 30 |
| 3 | Matcher and dispatch: Flat/Orderless/OneIdentity, `Optional` defaults, `Condition`/`PatternTest`, evaluated left-hand sides, DownValues ordering, a discrimination-net/MatchPy-style index (linear scan of 471 rules already costs 0.5 s median), compiled matchers | 12 | 25 |
| 4 | Utilities, simple: predicates and accessors (FreeQ, EqQ, IGtQ, PolyQ, LinearQ, SumQ, … about 150 names) | 10 | 20 |
| 5 | Utilities, medium: `BinomialParts`/`TrinomialParts` and the *MatchQ families, `Rt`/`RtAux`, `PosQ`/`PosAux`, `FracPart`/`IntPart`, `Coeff`/`Expon` with symbolic coefficients, `SimplerQ`, `RemoveContent`, `NiceSqrtQ`, … (about 120 names) | 25 | 45 |
| 6 | Utilities, hard families: `Simp`/`SimplifyAntiderivative`/`FixSimplify` (~830 lines), `ExpandIntegrand` (~310), `FunctionOf*`/`SubstFor*` (~880), inert-trig helpers (~880) | 40 | 80 |
| 7 | Mathematica built-ins those utilities use, over symbolic coefficients: `Simplify`, `Together`, `Factor`, `Apart`, `PolynomialGCD`/`Quotient`, `Discriminant`, `TrigReduce`/`TrigExpand`. Results must land in Mathematica's normal form for matching to continue. SymPy is allowed only behind `incal.oracle` and gives different forms. | 15 | 30 |
| 8 | Real form and branches: ln\|·\|, real forms of artanh/arcoth/arcosh, per rule (a generic pass gave a wrong step); fractional powers of negative bases; turning `PosQ`/`NegQ` choices into conditions or case splits (15 of 18 wrong answers) | 10 | 25 |
| 9 | incal IR and verifier: ~40 special functions (numeric evaluation, derivative, LaTeX); piecewise-constant factors (`FracPart`, 298 rules) in `derivative_view`. **Mostly shared with any Rubi-based candidate.** | 15 | 30 |
| 10 | Step texts and presentation: Fluent templates per rule family (~150–250 families), merging the 38% bookkeeping steps, simplified coefficients in displayed steps, human review | 20 | 40 |
| 11 | Corpus triage to parity on the full Rubi test suite (tens of thousands of problems): differential debugging of kernel and utility divergences, the long tail | 30 | 60 |
| | **Total** | **195** | **390** |

Reasoning behind the ranges:

- **Items 2, 6, 7 and 11 dominate.** They amount to re-implementing a
  subset of Mathematica faithfully enough that 7,431 order-sensitive rules
  pick the same branch as in Mathematica.
- **Low end.** It assumes agents translate utilities almost mechanically,
  and that SymPy-based built-ins can be normalized into the kernel's forms
  cheaply.
- **High end.** It assumes the usual long tail of a semantics port.
- **Prior attempts.** Norman & Jeffrey's Reduce port reached ~7% (R19).
  SymPy's MatchPy-based port (GSoC 2017–18) never left experimental status
  and was later removed from SymPy. Both stalled on these same items.
- **Not included:** maintenance. Rubi will not be updated again (R19), so we
  would be the only maintainers of the translated semantics.

Cheaper scopes, if a compiler is ever wanted:

| Scope | Rules | Share of all rules | Estimate |
|---|---:|---:|---|
| Chapters 1–3 (algebraic, exponentials, logarithms), no trig | 3,168 | 43% | 120–220 person-days |
| Binomial and quadratic-trinomial pack (1.1.1, 1.1.2, 1.2.1) | about 1,200 | | 50–90 person-days |

The narrow pack covers most textbook rational and radical integrals. Its
cost assumes items 8–10 are done once for all candidates.

**How verification and step texts scale.** Per-step verification is cheap
and scales well: 948 steps, numeric checks, no special effort. Its limits are
the IR's limits:

- special functions;
- piecewise-constant factors;
- integrands that are nowhere real;
- Rubi's interval-only answers, which need conditions.

Step texts do not come "for free" (docs/13 §3.7 L3). Three problems:

- The raw rule is not a human explanation.
- 38% of steps are bookkeeping.
- Coefficients need `Simp` before they are readable.

## 6. Risks

| Risk | Where it shows up |
|---|---|
| **R7/R19 confirmed, in a specific form** | The cost of fidelity to Mathematica's semantics dominates. It grows with every chapter, and trig (2,080 rules) brings the inert-trig machinery. |
| **Semantic drift** | Small normal-form differences change which rule fires. Verification catches wrong results, but drift shows up as unanswered problems, grade B, or answers on the wrong branch. |
| **Branches and realness** | 15 of 18 wrong answers are right only under syntactic sign tests, and 3 are complex where the integrand is real. This affects **every Rubi-based candidate**, not only the compiler. |
| **Verifier gaps** | Piecewise-constant factors, special functions, nowhere-real integrands. |
| **Performance** | No index yet. With 7,431 rules, linear dispatch is not viable. Recursion depth showed up as 2 `RecursionError`s. |
| **Rule order** | I used the load order as the DownValues order. Mathematica sometimes reorders definitions by specificity; I did not audit this. |
| **Determinism** | Fine. Rule order is a list, kernel sorting is total (FullForm strings), and numeric checks use fixed seeds. |
| **Licence** | Rubi is MIT and compatible with AGPL-3.0-or-later; the notice must be kept. |

## 7. Recommendation

**Do not choose the compiler as the Phase 2 Rubi provider.** The approach is
sound: each Rubi rule becomes a verified incal step, and step verification
located a real compiler bug at the exact rule. But the cost is 195–390
person-days, dominated by emulating Mathematica rather than by Rubi's rules.

**Keep two assets from the spike:**

- **The reader** (`mma.py`, `ruleset.py`). It parses the whole rule base
  into ids, guards and right-hand sides, and it costs nothing more.
- **The step bridge** (`bridge.build_steps`). It turns a list of rule
  applications into incal steps that the verifier checks.

**If an external candidate exposes its rule trace,** these two assets give
incal L3 steps from that candidate's answers for a few weeks of work:
templates per rule family, conditions from sign tests, and real-form
handling.

**Revisit compiling a narrow native pack** (1.1.1, 1.1.2 and 1.2.1, about
1,200 rules, 50–90 person-days) only if two things hold:

- neither external candidate can give a rule trace;
- items 8–9 (real forms and branch conditions, special-function IR,
  piecewise-constant verification) have already been done for the chosen
  provider.

**Independent of the choice, update docs/13 §3.7.** "Rubi rules compiled
into incal rules (steps for free)" is optimistic. The steps need family
templates, merged bookkeeping steps and branch conditions.
