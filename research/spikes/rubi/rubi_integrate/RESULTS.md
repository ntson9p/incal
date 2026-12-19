# Rubi provider spike: `rubi-integrate` (Python port)

Candidate 2 of the Rubi provider spike (docs/06 §2.1, docs/10 Phase 2,
docs/11 R7/R19): [`rubi-integrate`](https://pypi.org/project/rubi-integrate/)
0.0.3 on PyPI (MIT, "Development Status :: 2 - Pre-Alpha"), driven from
`incal` through a subprocess worker. Measured on the full stratified sample
`engine/tests/corpora/rubi_sample_v1.toml` (1,200 problems), 2026-12-19.

## Verdict

**Do not adopt `rubi-integrate` as the T2 provider.** In incal's 8 s
budget it verifies **280 of 1,200 problems (23.3%)**. **618 (51.5%) time
out**: the pure-Python matcher needs about 0.9 s per rule application, and
Rubi's derivations in this sample have a median of 5 steps. Each warm worker
holds about 1 GB of memory and needs about a minute to load its rules. The
stack is four 0.0.x packages from one author with no repository link, and it
already loses 227 rules under SymPy 1.15.0rc3.

The answers it does give can be trusted. As far as our checks can tell,
not one of its 404 answers is a wrong antiderivative:

* 280 verified;
* 104 are not real where the integrand is real. 103 of them pass the
  complex check (their derivative is the integrand), and the last one is
  term for term Rubi's optimal answer. 102 of the 104 are problems where
  Rubi's own optimal answer is not real either;
* 19 could not be checked (all pass the complex check);
* 1 is a false alarm of our verifier.

The trace (`return_trace`) is enough to rebuild a step tree. The port's MIT
rule files and code generator are worth reusing if we build our own Rubi
compiler (candidate 3).

## 1. Setup

* **Isolated venv**: `/tmp/claude-0/s/933203307685/scratchpad/rubi/rubi_integrate/venv`,
  CPython 3.13.18, from the 0.0.3 sdist. It is not added to
  `engine/pyproject.toml`.
* **Worker** ([`worker.py`](worker.py)) runs in that venv. It does not
  import `incal`.
  * At start-up it imports `rubi_integrate` and runs one integral, which
    loads all 7,707 rules and builds the matcher.
  * It then becomes a **zygote**. Every problem runs in a `fork()`-ed child
    under an address-space limit (the zygote's size + 3 GiB). The child is
    killed with SIGKILL at the deadline: **8 s of wall-clock time**, as for
    the other engines.
  * A timeout therefore costs one fork (about 0.09 s with tree building and
    printing), not a one-minute rule reload. Every problem also starts from
    the same state, so no cache carries over between problems.
  * The adapter kills and restarts the whole worker if it misses
    deadline + 10 s. This never happened in the run.
* **Input**: the parent serializes the IR integrand to a JSON tree
  ([`adapter.py`](adapter.py) `to_json`). The worker rebuilds it from a
  whitelist of node kinds and functions: no `sympify`/`parse_expr`/`eval`
  of strings.
  * Symbols are renamed as for the other engines (`incalr0`, …). The
    integration variable is always `x`, because the generated rules are
    written for `Symbol('x')`.
  * The SymPy symbols carry no assumptions, as Mathematica symbols carry
    none.
* **Output**: our own Mathematica InputForm printer, fully parenthesized.
  SymPy's `mathematica_code` is lossy: it prints `elliptic_f` as
  `EllipticE`, and `lowergamma` and `sign` in lower case. The answer is read
  back with `incal.bench.mathematica.read`/`to_ir`.
  * `Int`, `CannotIntegrate` or `Unintegrable` left in the result, or
    `zoo`/`nan`, means no answer.
  * A head outside the table is printed as `Unknown$…`, which the reader
    rejects.
* **Verification and grading** ([`run.py`](run.py)) are identical to the
  portfolio's check of an engine answer: `incal.verify.antiderivative`, then
  the `ln u → ln|u|` repair (`checks.abs_logs`) re-verified in full. Grading
  uses `incal.bench.parity.grade`.
  * Each FAILED or UNKNOWN answer is also re-checked with every symbol
    complex (the "complex check"). This only separates "wrong" from "right
    in Mathematica's sense but not real"; it is not counted as verified.
* **Run**: two shards (problem index mod 2), each with one worker:
  `PYTHONHASHSEED=0`, at most two integrating processes at a time.
  * Wall time: 63 minutes for the 1,200 problems.
  * The machine was shared: load average 8–15 on 4 cores, from other agents
    and the parity run. `top` showed each of our children at about 75% of a
    core. A later rerun measured CPU time (§2): main-run wall times are close
    to CPU times. All times below are wall-clock under this load.
  * Worker CPU times (`cpu_seconds`, `child_cpu`) were added after the main
    run had started. Only the follow-up runs have them.

Reproduce:

```bash
uv venv --python 3.13 $DIR/venv && uv pip install --python $DIR/venv/bin/python rubi-integrate==0.0.3
PYTHONPATH=engine/src engine/.venv/bin/python research/spikes/rubi/rubi_integrate/run.py \
    --shard 0/2 --hashseed 0 --out results/shard0.jsonl      # and --shard 1/2
python3 research/spikes/rubi/rubi_integrate/summarize.py results/rubi_sample_v1.jsonl
```

(`RUBI_SPIKE_DIR` or `RUBI_VENV_PYTHON` point the adapter at the venv.)

## 2. Metrics

| metric | value |
|---|---|
| attempted | 1,200 |
| answered (an antiderivative read back into IR) | 404 (33.7%) |
| **verified** (PASSED/NUMERIC) | **280 (23.3%)**; 44 of them after the ln\|u\| repair; all NUMERIC (no symbolic check, as in the default portfolio) |
| wrong (FAILED) | 105 (8.8%): **0 wrong antiderivatives** (see §3) |
| unverified (UNKNOWN) | 19 (1.6%): too few sample points where the integrand is real, e.g. `(-a-bx)^n` with symbolic `n`; all 19 pass the complex check |
| no answer: timeout (8 s) | **618 (51.5%)** |
| no answer: unreadable (answer outside the IR: `EllipticF/E/Pi` 65, `HypergeometricPFQ` 39, `Gamma[a, x]` 6, `AppellF1` 4, `PolyGamma` 1) | 115 (9.6%) |
| no answer: `Unintegrable`/`CannotIntegrate` | 63 (5.3%); 56 of them are among the 66 sample problems that Rubi itself cannot do |
| errors, crashes, worker restarts | 0 |
| grades over the 879 problems with an optimal answer in IR | **A 269 (30.6%)**, B 5, C 6, F 599 |
| median s per problem (all; timeouts count 8 s) | 8.06 (p95 8.15) |
| median s per answered problem | 4.32 |
| median s per verified problem | 3.96 (p95 7.55) |
| `rubi_integrate` call alone (answered or unevaluated) | median 3.99, p95 7.46 |
| median s per rule application (verified problems) | 0.89 |
| verification in the parent | median 0.03 s, p95 0.14 s |
| cold start (import + load all rules + build matcher) | import 0.4 s (4.1 s on the very first import, while bytecode is compiled); rule load 51–65 s; ready after 56–71 s. `explain.py`, which also loads every rule object a second time, needs 97 s |
| memory | 965 MB RSS per warm worker after loading; forked children peak at 969 MB median, 991 MB max, mostly shared copy-on-write pages. 2 workers ≈ 2 GB |
| install size | venv 46 MB: SymPy 30 MB, `rubi_integrate` 5.7 MB, pydantic + core 7.3 MB, mpmath 2.1 MB, omnimatch 0.3 MB, sympy-wolfram 0.2 MB, sympy-matching 0.1 MB. Wheel 0.86 MB |

The C grades are not wrong answers. In every case the port leaves cancelling
`I`s unsimplified, for example `-I*(I*(1+tanh x)^(-1/2) + (I/2)√2 artanh(…))`;
Mathematica's Rubi distributes these away.

### Verified rate per chapter

| chapter | n | answered | verified | FAILED | UNKNOWN | timeout | grade A (of graded) |
|---|---|---|---|---|---|---|---|
| 0 Independent test suites | 43 | 39 (90.7%) | **34 (79.1%)** | 5 | 0 | 1 | 33 (78.6%) |
| 1 Algebraic functions | 363 | 123 (33.9%) | **79 (21.8%)** | 42 | 2 | 191 | 78 (30.0%) |
| 2 Exponentials | 16 | 13 (81.2%) | **7 (43.8%)** | 6 | 0 | 2 | 7 (46.7%) |
| 3 Logarithms | 51 | 18 (35.3%) | **14 (27.5%)** | 4 | 0 | 31 | 14 (29.8%) |
| 4 Trig functions | 395 | 95 (24.1%) | **65 (16.5%)** | 20 | 10 | 236 | 64 (24.8%) |
| 5 Inverse trig functions | 87 | 32 (36.8%) | **20 (23.0%)** | 9 | 3 | 39 | 20 (30.8%) |
| 6 Hyperbolic functions | 108 | 33 (30.6%) | **20 (18.5%)** | 11 | 2 | 55 | 17 (20.0%) |
| 7 Inverse hyperbolic functions | 113 | 39 (34.5%) | **30 (26.5%)** | 7 | 2 | 59 | 27 (29.3%) |
| 8 Special functions | 24 | 12 (50.0%) | **11 (45.8%)** | 1 | 0 | 4 | 9 (60.0%) |

### Coverage against derivation length

The step count is Rubi's own count, from the suite.

| Rubi steps | n | answered | verified | timeout |
|---|---|---|---|---|
| 1 | 99 | 32% | 26% | 8% |
| 2 | 138 | 55% | 45% | 24% |
| 3–4 | 324 | 51% | 35% | 33% |
| 5–8 | 394 | 28% | 17% | 64% |
| 9–16 | 192 | 11% | 6% | 86% |
| 17+ | 53 | 2% | 2% | 98% |

The port applies about as many rules as Rubi: the median ratio of the
port's rule applications to Rubi's steps is 1.0 on verified problems. At
about 0.9 s per application, little beyond 8 applications fits in 8 s.
Of Rubi's 99 one-step problems, 44 end in `Unintegrable` (Rubi's own
answer for most of them) and 15 have answers outside the IR. The textbook-heavy chapter 0 does best (79%), matching the
earlier portfolio spike, where the port solved 32/32 textbook antiderivatives
in 30 s.

### More time, determinism, SymPy 1.15

* **Longer limit.** Every 8th timeout (78 problems, in sample order) was run
  again with a 30 s limit.
  * **58 of 78 finished**: 47 answered, 10 with answers outside the IR,
    1 `Unintegrable`. 20 still timed out (median CPU 28.4 s when killed).
  * Of the 47 answers, **17 verified** (14 grade A, 1 B, 2 C). The other
    30 failed as "not real", and all 30 pass the complex check. Longer
    derivations produce more `ArcTanh`/`ArcTan` forms.
  * The finished problems needed 5.2–27.3 s of CPU (median 11.6 s).
    15 of the 78 needed ≤ 8 s of CPU: in the main run, contention cut them
    off at 8 s of wall time. Only 4 of those 15 verify. Scaled up, an idle
    machine would add about 30 verified answers in 8 s (≈ 26% instead of
    23%).
  * Scaled to all 618 timeouts, a 30 s budget would add roughly 135
    verified answers: about **35% verified instead of 23%**, at up to
    30 s per problem.
* **Determinism.** Every 20th problem (60) was run again with
  `PYTHONHASHSEED=1` instead of 0.
  * **Answers are identical**: 20 problems were answered in both runs, all
    with the same text. 34 more had the same non-answer status in both.
  * **The step order is not.** In 2 of the 20, `return_matched_rules`
    lists the same rules with sibling sub-integrals in a different order
    (`rubi-0-welz-0036`, `rubi-5.3.2-0069`). A provider must pin
    `PYTHONHASHSEED` or put the step tree in a canonical order.
  * 6 problems that timed out in the main run finished in 5.1–7.9 s here.
    This is wall-clock noise near the limit, not a different result.
  * The rerun recorded CPU time. Answered problems used a median of 2.9 s
    of CPU, and their main-run wall time was 0.97× that CPU time (median).
    The main-run times are close to CPU times. Contention mainly moved
    problems near the 8 s limit.
* **SymPy 1.15.0rc3.** Same package in a second venv
  (`venv115`): on every 40th problem (30), the results are **identical** to
  SymPy 1.14 (status, verification, answer text). But **3 rule modules fail
  to load**: 3.5 Miscellaneous logarithms (44 rules), 4.7.9 Active trig
  functions (104 rules) and 5.3.7 Miscellaneous inverse tangent (79 rules).
  * The cause is `AttributeError: 'int' object has no attribute
    '_xreplace'` in `sympy_wolfram.objects.With`.
  * The package only warns and goes on without these 227 rules.
  * Under 1.14 every module loads.
  * The package also imports SymPy's private `sympy.core.parameters._exp_is_pow`.

## 3. Wrong answers: all caught, none wrong

All 105 FAILED answers were rejected by the verifier. None of them is a
wrong antiderivative:

* **104: "the antiderivative is not real at …, where the integrand is"**.
  103 of them pass the complex check: their derivative is the integrand.
  The 104th, `rubi-2.3-0062` (`∫(a cˣ + b c⁻ˣ)⁻³`), is term for term Rubi's
  optimal answer; its complex check fails at a point near a pole, with a
  value of about 10⁵¹.
  * They use Mathematica's conventions: `Log[u]` without `Abs` where the
    ln|u| repair does not apply (the repair samples parameters at 3/2 only),
    and `ArcTanh` of arguments beyond ±1. Counts of the 104 that contain
    each function: `ArcTanh` 55, `Log` 23.
  * Also `ArcTan` (27) and `ArcSin` (9) of expressions that are real only
    for some signs of the parameters (Rubi answers for generic parameters),
    and `CosIntegral`/`CoshIntegral` of negative arguments (10 and 5).
  * **102 of the 104 are problems whose Rubi optimal antiderivative is not
    real either** (`optimal_real = false`): Symja or our own Rubi compiler
    would return the same forms.
  * In the sample, 431 of 879 optimal answers are not real where the
    integrand is real. Any Rubi provider needs a realification pass (ln u →
    ln|u|, artanh u → ½ ln|(1+u)/(1−u)|, Ci(u) → Ci(|u|), …), verified like
    the ln|u| repair.
  * **2 problems where the port is worse than Rubi's optimal answer:**
    * `rubi-4.7.7-0265` (`∫(a sec x + b tan x)^3`): the port writes
      `Log[-b + b Sin x]`, where Rubi writes `Log[1 - Sin x]`;
    * `rubi-7.1.2-0046` (`∫x²/arsinh(ax)`): the port writes
      `CosIntegral[I ArcSinh[a x]]`, where Rubi writes
      `CoshIntegral[ArcSinh[a x]]`.
* **1: "derivatives differ"** (`rubi-6.7.1-0885`, `∫e^{a+bx}cosh³(c+dx)`).
  This is a false alarm of our verifier:
  * The answer is algebraically the same as Rubi's optimal answer (checked
    term by term).
  * The failing sample point `b = 4, d = 4/3` lies on `b² = 9d²`, where
    both the answer and the optimal answer divide by zero. The two
    derivatives there are about 3·10⁹ and differ by about 1, from
    cancellation near the pole.
  * The complex check, at other points, passes.
  * `incal.verify` should skip sample points where the candidate's
    denominators vanish. This is a small engine issue, not fixed here.

The full list is in [Appendix A](#appendix-a-failed-answers).

## 4. Step traces

**`return_matched_rules=True`** returns `[(result, applied)]`. `applied` is
the flat list of rules accepted on the winning path, as
`(module title, rule number)`, plus pseudo-steps such as
`'DeactivateTrig/FunctionOfTrigOfLinearQ'` (220 of them in the verified
answers). The module title is the Rubi rule file, e.g.
`'1.1.1.2 (a+b x)^m (c+d x)^n'`, so each id maps to one rule of the Rubi
source. The list has no integrands and no results.

**`return_trace=True`** returns one record per rule *tried*:
`{depth, integrand: Int(f, x), rule, status}`, where status is `accepted`,
`rejected (cycle)`, `rejected (condition failed)` or
`candidate (non-clean)`.

* The records come innermost first. With `depth` they give the reduction
  tree and the sub-integral each rule was applied to.
* They do **not** give each rule's result. [`explain.py`](explain.py) gets
  it by re-applying the one rule to its sub-integral with a one-rule
  matcher. This worked for every step of the four examples.
* Full output: [`examples.md`](examples.md).

Rendered by hand from `examples.md` (rule section, rule number → what it
did):

**Example 1** `rubi-0-apostol-0040`: ∫ x⁵/√(5+x²) dx (Rubi: 3 steps; port: 5 rules, 2.7 s)

1. *1.1.2.2 (c x)^m (a+b x²)^p, rule 4* (`m` odd): substitute u = x², so
   ∫ x⁵/√(5+x²) dx = ½ ∫ u²/√(5+u) du.
2. *1.1.1.2 (a+b x)^m (c+d x)^n, rule 12* (`m` a positive integer): expand
   u²/√(5+u) = (5+u)^{3/2} − 10√(5+u) + 25/√(5+u).
3. *1.1.1.1 (a+b x)^m, rule 4* (power rule for a linear base, `m ≠ −1`),
   three times: ∫(5+u)^{3/2} du = ⅖(5+u)^{5/2}, ∫√(5+u) du = ⅔(5+u)^{3/2},
   ∫(5+u)^{−1/2} du = 2√(5+u).
4. Back-substitute u = x² (inside the `Subst` of step 1):
   ⅕(5+x²)^{5/2} − 10/3 (5+x²)^{3/2} + 25√(5+x²). This is Rubi's optimal
   answer, grade A.

**Example 2** `rubi-0-apostol-0031`: ∫ sin⁵x dx (Rubi: 2 steps; port: 4 rules + 1 pseudo-step, 0.9 s)

0. Pseudo-step: `sin` becomes an inert `InertSin` (Rubi's
   `Int[u] := Int[DeactivateTrig[u,x],x]`).
1. *4.1.1.1 (a+b sin)^n, rule 1* (odd power of sine): substitute u = cos x,
   so ∫ sin⁵x dx = −∫(1−u²)² du.
2. *1.1.2.1 (a+b x²)^p, rule 4* (`p` a positive integer): expand
   (1−u²)² = 1 − 2u² + u⁴.
3. *1.1.1.1 (a+b x)^m, rule 2* (power rule), twice: ∫u⁴ du = u⁵/5,
   ∫u² du = u³/3. ∫1 du = u is done by the port's linearity code, which is
   not a rule.
4. Result: −cos x + ⅔cos³x − ⅕cos⁵x.

**Example 3** `rubi-2.3-0661`: ∫ eˣ√(1+e^{2x}) dx (Rubi: 3 steps; port: 3 rules, 0.9 s)

1. *2.3 Miscellaneous exponentials, rule 57*: substitute u = eˣ, so the
   integral is ∫√(1+u²) du.
2. *1.1.2.1 (a+b x²)^p, rule 5* (reduction formula, `p > 0`):
   ∫√(1+u²) du = ½u√(1+u²) + ½∫du/√(1+u²).
3. *1.1.2.1 (a+b x²)^p, rule 16* (`a > 0`, `b > 0`):
   ∫du/√(1+u²) = arsinh u.
4. Result: ½eˣ√(1+e^{2x}) + ½ arsinh(eˣ).

(`examples.md` also has `∫x²/ln²(cx) dx`: a reduction rule 3.1.2 #6, the
substitution u = ln(cx) by rule 3.1.2 #9, and Ei by rule 2.1 #3.)

**How hard is it to turn these into verified incal steps?** The mechanics
are moderate, perhaps 1–2 weeks. The explanations are the large part, and
they are the same for every Rubi candidate.

* **Tree.** Take the step tree from `return_trace`: the accepted records
  with their depths. Recompute each rule's result as `explain.py` does, or
  patch the DFS to record it.
* **Conversion to IR.** Each result contains `Int[…]`, `Subst[Int[…], x, v]`
  and `Star`/`Dist`. These map to IR `Integral`, a substitution step
  (u = v, du = v′dx, back-substitution) and constant factors. The inert
  heads (`InertSin` …) must map back to `sin` ….
* **Verification.** Each Rubi rule is an identity ∫f = g + Σcᵢ∫hᵢ under
  side conditions, so every step can be checked with incal's step verifier
  (differentiate and compare). The conditions (`GtQ[a, 0]`, `PosQ[b]`,
  `IGtQ[m, 0]`, …) are in the rule objects and become the step's guard.
  Rubi's conventions (log without Abs, artanh beyond ±1) need the
  realification pass of §3 at the step level too.
* **Explanations.** Rubi has no prose for its 7,707 rules. Message keys
  would be needed per rule family: power rule, "substitute u = …",
  "expand", "reduction formula in p", "integrate by parts", definitions of
  special functions. This is the largest part of the work and is
  candidate-independent.
* **Port quirks to absorb.** Pseudo-steps (deactivation), unsimplified
  `I*(I*…)` forms, and `ExpandIntegrand` results that are not normalized.
  The rule numbering follows an older rule set than the Rubi repository we
  have (see §5).

## 5. Licences, packaging, operations, maintenance

**Licences.** All are permissive and compatible with AGPL-3.0-or-later; no
copyleft.

| package | version | licence | notes |
|---|---|---|---|
| rubi-integrate | 0.0.3 (2026-08-04) | MIT (port) + MIT (Rubi rules, © Albert Rich) | 207 rule modules, 7,707 rules; codegen from Rubi's `.m` files with SymPy's Mathematica parser |
| omnimatch | 0.0.3 (2026-09-11) | MIT (© Manuel Krebber for MatchPy, © F. Bonazzi) | fork of MatchPy (AC matching) |
| sympy-matching | 0.0.4 (2026-09-05) | MIT | |
| sympy-wolfram | 0.0.4 (2026-09-26) | MIT | Mathematica-style heads (`With`, `Subst`, …) |
| multiset | 2.1.1 | MIT | |
| sympy | 1.14.0 | BSD | same version as our engine venv |
| mpmath | 1.3.0 | BSD | |
| pydantic / pydantic-core | 2.14.4 / 2.50.5 | MIT | compiled (Rust) wheel; imported for one `BaseModel` |
| annotated-types, typing-inspection | 0.8.0, 0.4.5 | MIT | |
| typing-extensions | 4.16.0 | PSF-2.0 | |

**SymPy coupling.**

* The package requires `sympy` with no bounds. It works with SymPy 1.14.0,
  our version.
* It imports the private `sympy.core.parameters._exp_is_pow`, and
  `sympy_wolfram` breaks 3 rule modules (227 rules) under SymPy
  1.15.0rc3 (§2). Our plan moves to SymPy 1.15 for `manualintegrate`
  (spike 1).
* In-process use would tie our SymPy version to theirs. A separate venv
  (as here) avoids that, at the cost of a second SymPy install.

**Packaging and operations.**

* Pure Python apart from pydantic-core.
* Every warm worker costs about 1 GB of RAM and about 1 minute of CPU to
  start. One worker serves one problem at a time; parallelism means more
  workers and more gigabytes.
* The fork-per-problem zygote design makes timeouts cheap. Without
  `fork()` (Windows), every timeout would cost a 1-minute reload.
* The library itself calls `sympify` on its own constant strings
  (`S('2')` in utility code), never on our input. It has no network or
  subprocess code. The codegen uses `exec`/`eval`, but only when
  generating rules, never at runtime.
* Rule coverage against the Rubi repository we have (commit `61e9c18`, Feb
  2024: 221 rule files, about 8,490 `Int[` definitions): the port has 207
  modules and 7,707 rules, with different numbering in 1.2.1 (quadratic
  trinomials), 7.3 (arctanh) and 9.x, and fewer rules in chapters 1 (−365),
  7 (−363) and 9 (−67). It seems to follow an older Rubi release. Its
  codegen mentions verifying against Rubi 4.17.3.0.

**Maintenance risk: high.**

* Version 0.0.3, "Pre-Alpha"; the README still says "Version 0.0.2 is a
  pre-alpha snapshot".
* One copyright holder (Francesco Bonazzi) for rubi-integrate and its three
  own dependencies (omnimatch, sympy-matching, sympy-wolfram). All were
  first published in August 2026.
* rubi-integrate has had no release since 0.0.3 (2026-08-04), while its
  unpinned dependencies have moved on.
* The PyPI metadata has no project URL or issue tracker. The README refers
  to an `AGENTS.md` "at the repository root" that is not in the sdist.
* On the positive side, the sdist ships 11 test files and the code
  generator, so the rules can be regenerated.
* Rubi itself will not be updated again (R19), so the rule content is
  stable. The risk is in the matching stack and the SymPy coupling.

## 6. Recommendation

1. **Not as the runtime T2 provider.**
   * 23% verified (31% grade A among graded problems) in the 8 s budget.
     Half the sample times out, and so do 86–98% of the derivations longer
     than 8 Rubi steps.
   * The cause is structural: pure-Python AC matching over 7,700 rules at
     about 0.9 s per rule application. A faster machine or a longer budget
     would move the numbers (about 35% verified at 30 s, §2), but not near
     the ≈93% that docs/06 quotes for Rubi.
   * The 1 GB per worker, the 1-minute cold start and the single-author
     pre-alpha stack, already incompatible with SymPy 1.15, add operational
     risk on top.
2. **What it is good for.**
   * Its answers are trustworthy: none of the 404 is wrong as far as our
     checks tell.
   * Its rule trace maps one-to-one to Rubi's rule files.
   * For the **own-compiler** candidate, its MIT code generator
     (`codegen/parse_rubi_to_ffl.py`, `generate.py`, which use SymPy's
     Mathematica parser) and its ports of Rubi's utility functions
     (`utils/`, about 12,700 lines) are a head start, or at least a reference
     to test against.
   * As a **development-time** tool it can produce reference step traces
     for golden tests on short derivations.
3. **For whichever candidate wins.**
   * Rubi's answers fail incal's realness requirement on about half the
     sample (431 of 879 optimal answers). A verified realification pass is
     part of any Rubi provider, not specific to this port.
   * The step conversion (trace → IR steps → verification) and the
     per-family explanation texts are the same work for all three.

## Files

* [`worker.py`](worker.py): worker in the rubi venv (zygote + fork, JSON
  tree → SymPy whitelist, Mathematica printer).
* [`adapter.py`](adapter.py): parent side (`Engine`-like `solve`, IR → JSON
  serializer, answer reader).
* [`run.py`](run.py): benchmark runner; [`summarize.py`](summarize.py):
  tables.
* [`examples.py`](examples.py) + [`explain.py`](explain.py) →
  [`examples.md`](examples.md): step traces.
* `results/rubi_sample_v1.jsonl`: one line per problem (status,
  verification, grade, times, matched rules, answer text), plus `meta` lines
  with the worker start-up record.
* `results/timeouts30.jsonl`, `results/determinism_seed1.jsonl` and
  `results/sympy115.jsonl`: the follow-up runs. `results/summary.md` is the
  output of `summarize.py`.

## Appendix A: FAILED answers

All of them were caught by verification. "complex check" means the answer's
derivative equals the integrand with all symbols complex.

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
