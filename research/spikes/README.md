# Feasibility spikes

Small, throw-away experiments that test the riskiest assumptions behind the
architecture. Each script writes a Markdown results file next to it.

```bash
python -m venv .venv && .venv/bin/pip install "sympy==1.15.0rc3" lark "antlr4-python3-runtime==4.11.1"
.venv/bin/python integral_steps_spike.py > integral_steps_results_sympy115rc3.md
.venv/bin/python latex_parse_spike.py   > latex_parse_results_sympy115rc3.md
```

Results were produced on 2026-12-19 with SymPy 1.14.0 (latest stable) and
SymPy 1.15.0rc3 (release candidate, 2026-11-17).

Spike 3 also needs the engines (Ubuntu 24.04 packages) and the Rubi port:

```bash
sudo apt-get install maxima maxima-share fricas xcas pari-gp
.venv/bin/pip install "rubi-integrate==0.0.3"
.venv/bin/python portfolio/portfolio_spike.py > portfolio/portfolio_results.md
```

## Spike 1: can SymPy's `manualintegrate` give textbook integration steps?

Script: [`integral_steps_spike.py`](integral_steps_spike.py). Corpus: 81
first/second-year calculus antiderivatives in 8 textbook sections (basic,
u-substitution, parts, trig integrals, trig substitution, partial fractions,
rationalizing/misc, non-elementary).

| | SymPy 1.14.0 | SymPy 1.15.0rc3 |
|---|---|---|
| Complete step tree (no `DontKnowRule`) | 70 / 81 (86%) | **81 / 81 (100%)** |
| Antiderivative verified by differentiation | 69 symbolic, **1 wrong** | 80 symbolic + 1 numeric only |
| Time for the whole corpus | 49 s (slowest 20 s, 1 timeout) | **13.7 s** (slowest 4.7 s) |

Full tables: [1.14](integral_steps_results.md), [1.15rc3](integral_steps_results_sympy115rc3.md).

**Findings**

1. **SymPy ≥ 1.15 is a good base for integration steps.** Every textbook
   problem got a full derivation (u-substitution, parts, cyclic parts, trig
   substitution, partial fractions, rewrites), mostly the method a teacher
   would use. Pin `sympy>=1.15`.
2. **Results must be verified independently.** SymPy 1.14 returned
   `Piecewise((sqrt(x**2-1) - acos(1/x), (x > -1) & (x < 1)))` for
   `∫ sqrt(x²-1)/x dx`: defined only where the integrand is *not* real. The
   derivative check caught it. `integrate()` returned a complex-valued
   `Piecewise` for the same problem, which is correct but useless to a
   student. Verification and "student-friendly form" checks are therefore
   first-class pipeline stages, not tests.
3. **Representation matters.** 1.14 failed `∫ 1/cos²x dx` but knows
   `∫ sec²x dx`: SymPy auto-canonicalizes `sec²x` to `cos(x)**-2`. The step
   engine needs its own expression tree with *no automatic evaluation* and
   its own normalization rules, using SymPy only behind an adapter.
4. **Symbolic `simplify()` is not a reliable zero test** (`sin 3x cos 5x`
   needed the numeric fallback). Use high-precision random-point evaluation
   as the main check, with symbolic simplification as a bonus.
5. **Latency is acceptable for a server**, but the long tail needs per-request
   timeouts and process isolation (1.14 hit a 20 s timeout on one problem).

## Spike 2: is SymPy's `parse_latex` usable as the input parser?

Script: [`latex_parse_spike.py`](latex_parse_spike.py). Corpus: 40 valid
LaTeX inputs typical of a solver UI plus 2 invalid ones. A human scored each
output against the intended meaning.

| Outcome on the 40 valid inputs | ANTLR (1.14 and 1.15) | Lark 1.14 | Lark 1.15rc3 |
|---|---|---|---|
| Intended reading | 26 | 18 | **25** |
| Ambiguity reported (all readings returned) | 0 | 6 | 4 |
| Silently wrong, or evaluated away | **12** | 8 | 7 |
| Rejected with an error | 2 | 8 | 4 |
| Invalid input `x -` | **accepted as `x`** | rejected | rejected |

Full tables: [1.14](latex_parse_results.md), [1.15rc3](latex_parse_results_sympy115rc3.md).

**Findings**

1. **No backend treats `e` as Euler's number or `i` as the imaginary unit**
   (`e^{i\pi}` → `e**(pi*i)` with two free symbols). For a solver this is a
   wrong problem, not a cosmetic issue.
2. **Eager evaluation destroys the problem before we can explain it:**
   Lark turns `\log_2 8` into `3`, `\det[…]` into `-2`, `2\frac12` into `1`.
   A step-by-step product must parse into an *unevaluated* tree.
3. **ANTLR fails silently** (`x -` → `x`; `(x^3+2x)'` drops the prime;
   `\operatorname{sech}` becomes a product of letters). Unacceptable.
4. Lark 1.15 is much better and reports ambiguity (`\sin x y`, `f(x+1)`,
   `a(b+c)`), but still lacks `\partial`, `\iint`, primes for derivatives and
   ODE notation (`y''`).
5. **Decision:** write our own LaTeX parser (Pratt parser + semantic
   disambiguation pass) that outputs our own unevaluated AST and an explicit
   list of assumptions. Keep both SymPy backends (and CortexJS Compute Engine)
   as *differential-testing oracles* in CI.

## Spike 3: multi-engine portfolio

Can several open engines together give Wolfram|Alpha-level answers, and how
often do they return wrong answers?

Script: [`portfolio/portfolio_spike.py`](portfolio/portfolio_spike.py).

**Setup**
- **Problems:** 88, in five groups: 32 hard antiderivatives, 18 definite and
  improper integrals (one divergent), 13 infinite sums, 5 finite symbolic
  sums and 20 limits.
- **Engines:** SymPy 1.15.0rc3, `rubi-integrate` 0.0.3 (antiderivatives
  only), Maxima 5.46 with `maxima-share`, Giac 1.9 and FriCAS 1.3.10.
- **Time limit:** 30 s per problem per engine.
- **Checking:**
  - Antiderivatives: differentiated, then compared at exact rational points of
    both signs, at 50 digits.
  - Sums with a variable upper limit: compared exactly for several *n*.
  - Everything else: compared with a reference value.
  - Every reference value first passed an independent mpmath check (quad,
    quadosc, nsum, point probes).

| Problems | SymPy | Rubi | Maxima | Giac | FriCAS | **Portfolio (union)** |
|---|---|---|---|---|---|---|
| Antiderivatives (32) | 30 | **32** | 31 | 31 | 32 | **32** |
| Definite and improper integrals (18) | 12 | — | 16 | 11 | 8 | **17** |
| Infinite sums (13) | 13 | — | 13 | 12 | 5 | **13** |
| Finite symbolic sums (5) | 4 | — | 5 | 4 | 4 | **5** |
| Limits (20) | 20 | — | 20 | 20 | 19 | **20** |
| **Total (88)** | 79 | 32/32 | 85 | 78 | 68 | **87** |
| Wrong answers returned | 2 | 0 | 0 | 0 | 1 | caught by verification |
| Median time per solved problem | 0.03 s | 0.45 s | 0.23 s | 0.04 s | 0.09 s | |

The Maxima, Giac and FriCAS times include starting the process for every
problem. Full table: [`portfolio_results.md`](portfolio/portfolio_results.md).

**Findings**

1. **The portfolio beats every single engine.**
   - The union solved 87 of 88. SymPy alone solved 79.
   - SymPy alone failed on `∫√(tan x) dx` and on 6 of the 18 definite
     integrals: one wrong answer, four with no answer, one timeout. Two of
     them were `∫₀^∞ x³/(eˣ−1) dx = π⁴/15` (only Giac solved it) and
     `∫₀¹ ln(1+x)/(1+x²) dx = (π/8) ln 2` (only Maxima).
   - Nothing solved `∫₀^π x sin x/(1+cos²x) dx = π²/4`, which needs the
     x → π − x symmetry trick. It is a case for our own rules.
   - No engine is best everywhere. FriCAS is strong on antiderivatives but
     has no infinite symbolic sums. Maxima is strongest on definite integrals
     and sums. Giac is the fastest.
2. **Engines return wrong answers, so verification is required.**

   | Engine | Problem | Returned | Correct |
   |---|---|---|---|
   | SymPy | `∫ 1/(x√(x²−1)) dx` | a `Piecewise` that is a correct antiderivative only for x > 1 | an antiderivative also valid for x < −1 |
   | SymPy | `∫₀¹ ln x/(1+x) dx` | −π²/12 + 2iπ ln 2 (spurious imaginary part) | −π²/12 |
   | FriCAS | `∫₀^{2π} dx/(cos x + 2)` | π/√3 (a discontinuous antiderivative was used) | 2π/√3 |
   | Giac | `∫₀¹ dx/√(x(1−x))` | `[π/16+π/16, 3.14158…]`: a wrong exact part next to a correct numeric part | π |

   Giac's answer is counted as "not parsed", not as wrong. Every one of these
   was caught.
3. **Most "wrong answers" in the first run were bugs in our harness.** The
   first run reported 10 wrong answers, and 7 of them came from the harness:
   - floating-point sample points near poles lost digits to cancellation;
   - engines' refusals (Maxima: "integral is divergent"; FriCAS: "pole in
     path of integration") were read as answers;
   - the derivative of `|x|` was taken with a complex variable.

   Other harness problems made engines look weaker than they are:
   - Maxima's `simplify_sum` was missing (it is in `maxima-share`);
   - FriCAS has no infinite symbolic sums (fixed with a partial sum plus a
     limit);
   - Maxima prints factorials postfix (`n!`).

   These are now requirements for the adapters and the verifier
   ([13 §3.2, §3.5](../../docs/13-wolfram-alpha-parity.md)): exact rational
   sample points, high precision, engine-specific readers and normalization.
4. **Rubi outside Mathematica already works on hard textbook integrals.**
   `rubi-integrate` (pre-alpha) solved all 32 antiderivatives, with no wrong
   answers. It is slower (median 0.45 s) and only covers integration. This
   supports the Rubi route for integration with steps, still to be decided by
   the Phase 2 spike on a large stratified sample.
5. **Use PARI/GP for number theory.**

   | Number | SymPy `factorint` | PARI/GP `factor` |
   |---|---|---|
   | 2¹²⁸+1 | 3.32 s | 0.03 s |
   | 50-digit semiprime | 31.59 s | 0.47 s |

**Caveat.** This is a small, hand-picked set, chosen to probe known
strengths and weaknesses. It is evidence for the design, not a benchmark of
record. Phase 2 measures the portfolio on thousands of problems
([13 §6](../../docs/13-wolfram-alpha-parity.md#6-measuring-parity-within-licence-terms)).

## Spike 4: which Rubi provider? (Phase 2)

Three candidates, each built by an agent and measured on the same
1,200-problem sample of Rubi's test suite: a Symja sidecar, the
`rubi-integrate` Python port, and our own compiler of Rubi's rule files.
Comparison and the shared ceiling: [`rubi/README.md`](rubi/README.md);
each candidate's report is next to it. In short, no candidate is cheap,
and each adds only 2–3% verified answers over the oracle portfolio
([parity dashboard v1](../parity/rubi_sample_v1.md)); Rubi's value for
incal is steps.

Also measured in Phase 2: SymPy's `manualintegrate` as a step source on
the rows the native rules miss ([`manualintegrate/RESULTS.md`](manualintegrate/RESULTS.md)).
