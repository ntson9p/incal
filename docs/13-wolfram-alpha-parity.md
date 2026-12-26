# 13 · Wolfram|Alpha parity

The product goal is to be **as good as Symbolab and Wolfram|Alpha, or
better**. Scope and non-goals are set by
[ADR-0011](adr/0011-wolfram-alpha-math-parity.md): all of Wolfram|Alpha's
*mathematics*, one solution per query, no plots, LaTeX plus a `task` field.
This document describes how we get there. The evidence is in
[research 04](research/04-wolfram-alpha-math-gap.md) (what Wolfram|Alpha
does), [research 05](research/05-open-source-answer-parity.md) (what open
engines can do) and the [portfolio spike](../research/spikes/README.md#spike-3-multi-engine-portfolio).

## 1. What "as good as Wolfram|Alpha" means, measurably

Wolfram|Alpha is really three things, and we need a plan for each:

1. **An answer engine** (Mathematica): very broad and very strong.
2. **A step generator** (separate from the answer engine, behind the Pro
   paywall): narrower than the answers.
3. **An interpreter**: chooses one reading of the input and lets the user
   switch assumptions.

| Dimension | Wolfram\|Alpha | incal target | How we measure |
|---|---|---|---|
| Answer coverage | Mathematica: 97.4% of 106,812 integrals, 95.4% of 28,076 ODEs | ≥ Mathematica where the open portfolio allows (integrals, limits, sums, number theory, polynomial systems); a documented, shrinking gap elsewhere (ODEs, PDEs) | verified-solve rate per task on public suites (§6) |
| Answer form | 73.5% "grade A" (optimal form) on integrals | ≥ 85% grade A (Rubi alone reaches 84.7%; the open union reaches 90.4%) | leaf-size ratio against Rubi's published optimal antiderivatives |
| Correctness | no verification is shown | **every answer verified**, or clearly labelled unverified | verification log; wrong answers in corpora = 0 |
| Step coverage | Pro only; missing for hard, numeric and special-function results | steps for every task in the registry, free; at least a verification derivation for every oracle answer (§3.7) | step level per problem (L0–L3, §3.7) |
| Methods | method choice for some topics | alternative methods for the main families ([05](05-step-engine.md)) | count of tasks with ≥ 2 methods |
| Interpretation | silent ambiguity choices (`1/2x`, `6÷2x`) | explicit interpretation and assumptions, switchable through `overrides` ([04](04-latex-input.md)) | ambiguity-table tests |
| Numerics | arbitrary precision, number recognition | arbitrary precision; rigorous error bounds where possible; recognised closed forms labelled "conjectured" | numeric suites (§4) |
| Latency | 3–20 s budgets; "computation time exceeded" on the free tier | p95 < 3 s for the synchronous API; jobs up to 60 s | `incal stats` latency histograms |

## 2. Gap analysis by area

The "gap" is between the **open-source union** and Mathematica, from
[research 05 §11](research/05-open-source-answer-parity.md#11-gap-summary-by-area).
The phases are those of the [roadmap](10-roadmap.md).

| Area | Gap | Plan | Phase |
|---|---|---|---|
| Derivatives | none | own rules (100% steps) | 1 |
| Indefinite integrals | small with a Rubi port (98.3% union vs 97.4%), large without (83%) | FriCAS + Giac + Maxima + SymPy, native steps, L1 check derivations; Rubi measured, not at runtime ([ADR-0016](adr/0016-no-runtime-rubi-provider.md)) | 2 / 5 |
| Definite and improper integrals | moderate (conditions, branch cuts) | antiderivative + continuity checks; Maxima `defint`, SymPy `meijerint`; rigorous numeric value always | 2 |
| Limits and series | small | own limit rules; SymPy Gruntz, FriCAS MRV, Maxima, Giac; numeric confirmation | 3 / 5 |
| Equations, inequalities, systems | about even for polynomials; moderate for transcendental | own rules; SymPy `solveset`, Giac; later msolve | 4 |
| Sums, products, recurrences | moderate | own rules (telescoping, known series); Maxima `simplify_sum`/`zeilberger`, SymPy, Giac; FriCAS `guess` | 5 |
| ODEs | **large** (71.5% vs 95.4%; nonlinear 2nd order 18% vs 76%) | own methods (Kovacic, symmetry, Bessel/hypergeometric recognition) on top of SymPy; validated numeric solution as fallback | 5 / later |
| PDEs | very large | separable and first-order linear only; numeric otherwise | later |
| Integral transforms | moderate | tables + properties + partial fractions, each with its own check and no engine ([ADR-0021](adr/0021-integral-transforms.md), [ADR-0022](adr/0022-fourier-z-and-mellin.md)) | 5 |
| Linear algebra | none | own rules (row operations etc.); SymPy | 6 |
| Complex analysis, vector analysis | small–moderate | own rules; SymPy, Maxima | 6 |
| Number theory | none | own rules for steps; PARI/GP for answers | 7 |
| Special functions | small (numerics); breadth gaps (Mathieu, Heun) | mpmath, python-flint (Arb); rule tables for identities | 7 |
| Discrete math, logic, sets | small | own rules; SymPy, PARI/GP | 7 |
| Statistics, probability | small (no curated data needed) | own formulas, exact arithmetic; SymPy `stats` | 8 |
| Simplification ("alternate forms") | moderate (`FullSimplify` with assumptions) | candidates from several engines, proven equivalent, ranked (§3.6) | 2 onwards |

## 3. The oracle portfolio

One CAS is not enough: SymPy alone solves 42% of the integral benchmark. The
open-source **union** solves 98.3%, so the design runs **several engines and
keeps the best verified answer** ([ADR-0012](adr/0012-oracle-portfolio.md)).
Sage does the same with a first-answer-wins chain and no verification; we
add verification and ranking.

### 3.1 Engines

| Engine | Licence | How it runs | Strongest at | From phase |
|---|---|---|---|---|
| SymPy ≥ 1.15 | BSD-3 | in the worker process | broad baseline: limits (Gruntz), sums, series, ODEs, solving, matrices | 0 |
| Rubi rules 4.17.3 | MIT | measured in the Phase 2 spike; **not used at runtime** for now ([ADR-0016](adr/0016-no-runtime-rubi-provider.md)); its test suite grades our answers | indefinite integrals, optimal forms, steps | 2 (spike) / revisit |
| FriCAS ≥ 1.3 | BSD-3 | subprocess pool | integration (Risch, algebraic functions), MRV limits, finite sums, `guess` | 2 |
| Giac ≥ 1.9 | GPL-3+ | subprocess pool | fast integrals, sums, limits, solving | 2 |
| Maxima ≥ 5.46 (+ `maxima-share`) | GPL-2 | subprocess pool | definite integrals, `simplify_sum`, `zeilberger`, `solve_rec`, Laplace | 2 |
| PARI/GP ≥ 2.15 | GPL-2+ | `gp` subprocess pool (or `cypari2` in an isolated worker) | factorization, primality, number fields, polynomial roots, continued fractions | 7 |
| mpmath, python-flint (Arb) | BSD-3; MIT wrapper over LGPL-3 FLINT | in the worker process | arbitrary precision, rigorous intervals, special functions, PSLQ | 0 / 7 |
| *Candidates* (each needs an ADR): msolve (GPL-2), Reduce/Redlog (BSD), ore_algebra (GPL-2+), CADO-NFS (LGPL-2.1+) | | | polynomial systems, quantifier elimination, creative telescoping, huge factorizations | later |

**Licensing.** All engines are compatible with AGPL-3.0-or-later as separate
programs. The GPL engines run **as separate processes** that talk through
pipes. This keeps the licence boundary clear, which matters most for
Maxima's GPL-2 terms. It also isolates crashes and hangs.

### 3.2 Adapter contract

```python
class Engine(Protocol):
    name: str                       # "fricas"
    version: str                    # recorded in every solution
    def capabilities(self) -> frozenset[TaskId]: ...
    def solve(self, task: Task, budget: Budget) -> Candidate | NoAnswer: ...

@dataclass(frozen=True)
class Candidate:
    engine: str
    answer: Expr                    # incal.ir, never a SymPy object
    conditions: tuple[Condition, ...]   # e.g. "a > 0", "x ≠ 0"
    seconds: float
    raw: str                        # kept for the log, never shown
```

- **Printers:** `incal.ir` → each engine's input syntax (our own printers,
  round-trip tested).
- **Readers:** each engine's output → `incal.ir` through **our own small
  grammar per engine**. We never use `sympify`/`eval`, because engine output
  can echo user symbol names (CLAUDE.md rule).
- **Normalization table per engine.** The spike hit every one of these:
  `%e`/`%pi`/`%i`; `ln` vs `log`; `Gamma` vs `gamma`; FriCAS
  `dilog(z) = Li₂(1 − z)`; Maxima postfix `n!` and `li[2](…)`; Giac `e` and
  `i` as names; infinities (`inf`, `minf`, `+infinity`, `%plusInfinity`);
  unevaluated results (`'sum(…)`, `integrate(…)`, `integral(…)`); FriCAS
  `"failed"` unions; and missing library packages (Maxima's `simplify_sum`
  ships in `maxima-share`).
- **Missing capabilities are adapted.** For example, FriCAS has no infinite
  symbolic sums, so the adapter computes the closed partial sum and takes a
  limit. Each adaptation is unit-tested.

### 3.3 Process model

- **Warm pools:** each engine has a pool of pre-started processes sized to
  the CPU budget, and each process handles one problem at a time. A cold
  start costs up to a few tenths of a second per problem (in the spike, the
  median solve time *including* start-up was 0.04–0.23 s); warm pools avoid
  it.
- **Hard limits:** wall-clock kill of the whole process group, a memory
  rlimit, no network, and a read-only filesystem.
- **Recycling:** a process is restarted after *K* problems, after any timeout,
  and after any error. Maxima's `assume` facts and FriCAS's workspace leak
  state between problems.
- **Framing:** each request gets a unique marker so that banners, warnings
  and echoes cannot be mistaken for answers. The spike's `@@` marker is the
  minimal version of this.
- **Packaging:** one container image with the Debian/Ubuntu packages `maxima`,
  `maxima-share`, `fricas`, `xcas` (Giac) and `pari-gp`, about 500 MB
  installed, mostly FriCAS. `incal` without the image still works, using
  SymPy only; `GET /v1/version` lists the engines that are available.

### 3.4 Scheduling

```mermaid
flowchart LR
    T[Task] --> T0["Tier 0: step engine + own tables (< 200 ms)"]
    T0 -->|verified, textbook form| DONE[Select and present]
    T0 -->|no answer or poor form| T1["Tier 1: engines for this task, in parallel, per-engine budgets"]
    T1 --> V[Verify each candidate]
    V --> STOP{"Stop rule"}
    STOP -->|"top-priority engine verified, or all engines finished, or budget spent"| DONE
    STOP -->|otherwise| T1
```

- **Budgets:** each task has an entry in the registry (§5), for example
  "integral: 8 s synchronous, 60 s as a job". The global budget caps the sum.
- **Stop rule:** stop when the highest-priority engine for the task has
  returned a verified answer, or when every engine has finished, or when the
  budget is spent. Then cancel the rest.
- **Determinism:** selection (§3.6) is a pure function of the *set* of
  candidates. Timing can only change that set when an engine finishes near
  its budget edge. Each solution records `engines_answered`. Cache keys
  include engine versions. The corpus and the CI determinism gate run in
  `--complete` mode, which waits for every engine's full budget, so their
  output is byte-identical.

### 3.5 Verification per task

No candidate is accepted unverified. On 88 problems, SymPy and FriCAS
returned wrong answers, and Giac returned a wrong exact value next to a
correct numeric one. Every one was caught (§9).

| Task | Primary check | Secondary check |
|---|---|---|
| Antiderivative | d/dx F − f = 0 at random exact rational and high-precision points over the **whole** real domain (both signs), with a real-valued variable; an answer real only for some parameter values is checked, and shown, under conditions derived from it ([ADR-0015](adr/0015-answers-under-parameter-conditions.md)) | symbolic zero test; continuity of F on the intervals where it is used |
| Definite / improper integral | rigorous numeric integration (`acb.integral`) or two independent mpmath methods | singularity scan of the interval; divergence detection |
| Limit | numeric sequence towards the point at increasing precision, with extrapolation | two engines agree |
| Infinite sum or product | a proven convergence test first; then a proven enclosure: partial sums in interval arithmetic with a bound for the rest (`nsum` alone gave numbers for divergent series, [ADR-0019](adr/0019-sums-and-series.md) §6) | exact values for geometric and telescoping series |
| Finite sum, recurrence | induction: `S(n) - S(n-1)` is the n-th term, and the first value; exact check for many *n* when the terms depend on *n* | initial terms |
| Equation, system, inequality | exact substitution | completeness: root isolation for polynomials; sign-change scan otherwise; "may be incomplete" flag |
| ODE | substitution (`checkodesol`), initial conditions | numeric solution comparison |
| Transform | exact transform of the parts, else the integral at sample points and a bound for its growth; an inverse by the transform of the function ([ADR-0021](adr/0021-integral-transforms.md) §4); sums, contour means and strips for the others ([ADR-0022](adr/0022-fourier-z-and-mellin.md) §3) | table identities |
| Number theory | product of factors = N; primality certificates | — |
| Simplification, alternate form | equivalence test ([07](07-verification-and-quality.md)) | — |

### 3.6 Choosing the answer to show

The research shows that "shortest answer" alone picks the optimal form only
88.5% of the time. Most misses are needless complex numbers or special
functions. The score is therefore

`score = weighted leaf count + penalties`, with penalties for:

- `i` in a real problem;
- special functions that are not in the input when an elementary form exists;
- nested radicals;
- `log` without `|·|` where the domain needs it;
- **discontinuities on the real line** (for example Weierstrass-substitution
  antiderivatives that jump at x = π, which cause wrong definite integrals);
- unnecessary piecewise results.

Ties go to the task's engine priority. For integrals this is Rubi > FriCAS >
Giac > Maxima > SymPy, which reaches 89.6% grade A in the research data.
We prefer the form that the step engine reached, so the steps end exactly at
the displayed answer. Up to three other verified-equivalent forms become
"alternate forms".

### 3.7 From an answer to steps

Wolfram|Alpha often has an answer but no steps. Our rule is that **every
verified answer comes with steps**, at one of four levels:

| Level | Meaning | Source |
|---|---|---|
| L3 | full human method | step engine (native rules); a compiled Rubi pack is to be revisited after the groundwork ([ADR-0016](adr/0016-no-runtime-rubi-provider.md)) |
| L2 | method outline + verified intermediate results | traced oracles: SymPy `manualintegrate` rules, SymPy ODE hints (`classify_ode`), Gosper/Zeilberger certificates (the WZ certificate turns an identity into checkable rational-function algebra), PARI factorization ("ECM found p; check p·q = N") |
| L1 | answer + **verification derivation** | for any oracle answer we can fully explain the check: differentiate the antiderivative, substitute the solution into the ODE or equation, expand the partial-sum formula. These are tasks the step engine covers completely |
| L0 | answer only | not allowed for tasks in the registry |

Rubi deserves emphasis. Its ~7,400 rules are a step-by-step integration
system by construction (Rubi's own `ShowSteps` prints them). The Phase 2
spike ([research/spikes/rubi](../research/spikes/rubi/README.md)) measured
what that is worth in incal:

- **Steps are not free.** A rule application is a verifiable step (944 of
  948 verified in the compiler prototype), but 38% of the steps are
  bookkeeping, coefficients need simplifying, and each of ~150–250 rule
  families needs an explanation text.
- **Rubi's answers need real forms.** 431 of the 879 optimal answers incal
  can read are not real for some parameter signs (`ArcTanh` beyond ±1,
  `Log` without absolute value). Each needs a verified rewrite or a case
  split on a sign, whichever provider gives them.
- **No candidate is cheap.** Symja verifies 33.5% (JVM sidecar, LGPL, step
  traces only through one release's internals); `rubi-integrate` 23% (half
  the sample times out); our own compiler 195–390 person-days, mostly
  spent emulating Mathematica rather than translating rules.
- **Answers are not the gap.** On the problems each candidate ran, it adds
  2–3% verified answers over the portfolio. The gap is steps on the ~40% of
  the sample that has an engine's answer and an L1 check, and special
  functions in the IR (63% of the failures).

Decision ([ADR-0016](adr/0016-no-runtime-rubi-provider.md)): no Rubi
provider at runtime for now; the groundwork every candidate needs comes
first (Phase 2.5 in docs/10).

**L1 as built (Phase 2, indefinite integrals).** Every antiderivative an
engine supplies is shown as a `gap` step that names the engine. Under that
step there is a `check` derivation, "Check by differentiating"
(`incal.solvers.check`):

1. the derivative rules work out `d/dx` of the answer, step by step;
2. the simplifier's stages bring the result to the integrand. A sum of
   fractions in x with rational coefficients is put over a common
   denominator and cancelled instead;
3. where neither works, a last step says "This simplifies to the
   integrand".

The last step is verified like every other step, but its algebra is not
shown. Two things are still missing: a common denominator when the
coefficients are surds or parameters, and rewriting trigonometric terms.
In the probes so far:
- ∫x eˣ, ∫√(1−x²) and ∫x²/√(x²+4) end with the derivative steps alone;
- ∫1/(a+bx²) needs one reordering step;
- ∫1/(x³+1) needs a common denominator;
- ∫sec³x and ∫1/(x⁶+1) (with √3 coefficients) need the step that is not
  shown.

The same applies to an answer shown on its own (`answer_only`). The check
is skipped for answers larger than 400 nodes, and when the derivative
rules cannot finish. It is checked where the answer's conditions hold
(ADR-0015). A check that does not verify in full is dropped, so a check
never decides an answer.

**L2 from `manualintegrate`: measured, deferred.** I sampled 123 rows of
the Rubi sample where the native rules fail. SymPy's `integral_steps`
gives a complete rule tree (no `DontKnowRule`) for only 5 of them, within
8 s each. Only 1 of those 5 verifies. 26 rows time out.

An adapter would need about 60 rule-class templates and would add under 1%
coverage where it matters, so it is deferred. Steps for those rows come
from the Rubi provider (L3) or from check derivations (L1).

### 3.8 Portfolio v1 as built (Phase 2)

The first portfolio (`engine/src/incal/oracle/engines/`) has FriCAS, Giac,
Maxima and SymPy behind the contract of §3.2, for `integral.indefinite`
and `integral.definite`, and (P3.2) `limit`. Rubi joins in a later work
package.

**In the pipeline** (`incal.oracle.answers`): integrals ask the portfolio
wherever the rules leave one open: a `gap` step inside a derivation, or
the whole problem (`answer_only`). The pipeline checks the chosen answer
again and names its engine in the gap step and in the verification note
("gap closed by FriCAS", "Giac answer; …"). Every limit value comes from
the portfolio too (P3.2, below). Other tasks still ask SymPy.
`incal solve --complete` and `incal corpus run --complete` wait for every
engine; CI runs the integral corpus that way with all four engines
installed. On the 1,009-problem corpus this changed no native solution and
turned the two unsolved problems into verified answers (p95 0.5 s).

**Engines and output formats.** Every request is printed from IR with
every compound sub-expression in parentheses (no engine's precedence
matters) and with the problem's symbols renamed `incal<domain><k>`
(`incalr0`, `incalp1`): user names never reach an engine, and a
declaration made for a name is right for every later problem. Answers are
emitted by a helper defined at start-up as tagged lines of 150 characters
(`<<incal:NONCE:a0:…:NONCE>>`) between begin and end markers that the
engine assembles at run time, so echoed input, banners, prompts and line
wrapping can never be read as an answer.

| | Giac 1.9 | Maxima 5.46 | FriCAS 1.3.10 |
|---|---|---|---|
| Output | `string(r)`: linear input syntax | `string(r)` with `display2d: false` | `unparse(r::InputForm)` (Fortran, TeX, MathML and OpenMath were worse to read) |
| Errors | `try … catch`: status `!error` | `errcatch`; the error text is emitted | preset status strings, fresh variable names per request (a failed assignment leaves no stale value) |
| Questions | — | `retrieve` (the Lisp function that asks "Is n positive?") looks the question up in a table of replies; an unanswered one ends the run and is answered case by case (below) | — |
| Symbols | real by default; `assume(p > 0)`, `assume(n, integer)` | `declare(…, real)`, `assume(p > 0)`, `declare(n, integer)`, `forget(facts())` first | no assumption mechanism |
| Definite results | value, `±infinity`, `infinity` (unsigned: divergent) | value, `inf`/`minf`, `infinity` (divergent) | a union: value, list, `"failed"`, `"potentialPole"` (asked again with `"noPole"`) |
| Limit request | `limit(f, x, a[, 1\|-1])` | `limit(f, x, a[, plus\|minus])` | `limit(f::Expression(Integer), x = a[, "right"\|"left"])`, the union turned into a status string |
| Limit results | value, `±infinity`; `infinity` (unsigned); `undef`, `bounded_function(…)` (no limit); error "Unidirectional limits are distinct" (sides differ) | value, `inf`/`minf`; `infinity` (complex infinity); `und`, `ind` (no limit) | `value:` + value, `plusInfinity()`/`minusInfinity()`; `"failed"` (no limit); a record of two one-sided limits (sides differ) |

**Normalization tables** (`DIALECT` in each adapter; a name in no table is
`unsupported`, never guessed):

| IR | Giac | Maxima | FriCAS |
|---|---|---|---|
| e, π, i | `e`, `exp(1)`, `pi`, `i` | `%e`, `%pi`, `%i` (and `%phi`) | `%e`, `exp(1)`, `%pi`, `pi()`, `%i`, `complex(a, b)` |
| ln, log₁₀ | `ln`, `log`; `log10` | `log` | `log` |
| real root ∛a | `surd(a, 3)` (Giac's `a^(1/3)` is the principal root) | `a^(1/3)` (domain real) | `a^(1/3)`, `nthRoot(a, 3)` |
| `u/|u|` | `sign(u)` | `signum(u)` | — |
| Ei, Si, Ci, Shi, Chi, li | `Ei`, `Si`, `Ci`, —, —, `Li` | `expintegral_ei/si/ci/shi/chi/li` | `Ei`, `Si`, `Ci`, `Shi`, `Chi`, `li` |
| erf, erfc, erfi | `erf`, `erfc`, — | `erf`, `erfc`, `erfi` | `erf`, printed `1 − erf`, `erfi` |
| Γ, Fresnel S/C | `Gamma`, — | `gamma`, `fresnel_s/c` | `Gamma`, `fresnelS/C` |
| Li₂(z), Liₛ(z) | — | `li[2](z)`, `li[s](z)` | `dilog(1 − z)`, `polylog(s, z)` |
| F(φ\|m), E(φ\|m), Π(n; φ\|m) (parameter m = k²) | — | `elliptic_f(φ, m)`, `elliptic_e(φ, m)`, `elliptic_pi(n, φ, m)` | the sine of the amplitude: `ellipticF(z, m) = F(arcsin z\|m)`, `ellipticE(z, m)`, `ellipticPi(z, n, m)`; printed only for φ = arcsin z |
| K(m), E(m), Π(n\|m) | — | `elliptic_kc(m)`, `elliptic_ec(m)`, printed `elliptic_pi(n, %pi/2, m)` | `ellipticK(m)`, `ellipticE(m)`, printed `ellipticPi(1, n, m)` |
| ₂F₁(a, b; c; z) | — (`hypergeom` is not evaluated) | `hypergeometric([a, b], [c], z)` | `hypergeometricF([a, b], [c], z)` |
| Γ(a, x) (upper), γ(a, x) | `Gamma(a, x)`, `ugamma(a, x)`; `igamma(a, x)` = Γ(a) − Γ(a, x) | `gamma_incomplete(a, x)`, `gamma_incomplete_lower/_regularized/_generalized` | `Gamma(a, x)` |
| Eₙ(x) | — | `expintegral_e(n, x)`, `expintegral_e1(x)` | — |
| ψ(x), ψ⁽ⁿ⁾(x) | `Psi(x)`, `Psi(x, n)` (order last) | `psi[0](x)`, `psi[n](x)` | `digamma(x)`, `polygamma(n, x)` |
| ±∞ (whole answer) | `+infinity`, `-infinity` | `inf`, `minf` | `plusInfinity()`, `minusInfinity()` |
| unevaluated | `integrate(…)`, `undef` | `'integrate(…)` (noun), `und`, `ind` | `integral(…)`, `"failed"` |
| no IR form yet | `euler_gamma`, `when`/`piecewise`, `Heaviside`, `rootof`, `LambertW`, `Zeta` | `%gamma`, `%catalan`, `n!`, `rootsof`, `lambert_w`, other `hypergeometric` | `rootOf`, `rootSum`, `float`, Bessel and Weierstrass functions, other `hypergeometricF` |

The special-function conventions were measured against mpmath with the
engines' own float values, and `test_engines_live` pins them. FriCAS's
floats are wrong for `ellipticE` with m > 1 and for `ellipticPi` with
m < 0; only its symbolic answers are used. Mathematica's (Rubi's) names
read the same way (`incal.bench.mathematica`); `AppellF1` has no IR form,
because mpmath takes seconds per value.

Pitfalls handled: Giac's `[exact, numeric]` pair ("returning both": its
exact value failed its own check) is an error, not an answer; Maxima's
"Principal Value" and "defint: integral is divergent." are divergence
claims; Maxima's indefinite integrals run with `logabs: true`; FriCAS's
"pole in path of integration" is `unevaluated`; FriCAS's `"noPole"` values
are kept only if they verify (the §9 `π/√3` is rejected).

**Maxima's questions, answered case by case** (ADR-0015, addendum). When
`integrate` needs a fact about a parameter, Maxima asks: "Is a*b positive
or negative?", "Is k zero or nonzero?", "Is m equal to -1?". The adapter
reads the question with incal's own Maxima reader and runs `integrate`
again with each reply, depth first:

- `positive` (`u > 0`) before `negative` (`u < 0`), `nonzero` (`u ≠ 0`),
  and `no` to "equal to" (`u ≠ v`) or to "an integer" (no condition);
- each answer is a case with the conditions of its path, verified only
  where they hold (an inequality no point satisfies verifies nothing);
- other questions, and questions about the variable, end the search;
- at most 16 runs, 4 cases and 8 nested questions, within the 8 s per
  engine; a timeout keeps the cases found so far;
- definite integrals are not searched (a question there stays
  `unsupported`).

On the 197 problems of the Rubi sample where Maxima asks (8 s per engine,
complete mode), Maxima now verifies 128, up from 0. 17 of the 61 problems
with no verified answer now have one, and no problem got worse. The
portfolio now prefers Maxima's shorter conditional answer to FriCAS's or
Giac's on 48 problems. Of Maxima's other answers, 35 are noun forms after
the replies, 20 are rejected and 9 time out. 8 of the 20 rejected ones
verify with `logabs: false` (a follow-up).

**Process model as built.** One warm process per engine by default
(configurable), started in the background so a cold start that outlasts a
request still serves the next one. Each process runs in its own session
under `ulimit -v` (2 GiB) and `ulimit -t` (1200 s over its life), with an
empty private `HOME` and the C locale; a missed deadline or a cancellation
kills the whole process group. FriCAS is the exception to `ulimit -v`:
1.3.12, built with GCL 2.7 (Ubuntu 26.04), reserves its heap at start-up
(6.5 GB of address space for 58 MB resident) and aborts under a 4 GiB
limit, so its process group's resident memory is held to the 2 GiB
instead, measured every 0.2 s while it works. Processes are recycled after 25 problems
and after any timeout, cancellation or error. Not done here: a read-only
filesystem and OS-level network isolation (the engines make no network
calls; the container provides both).

**Verification as built** (§3.5), in the calling thread:

- *Antiderivatives:* the derivative check of [07](07-verification-and-quality.md).
  A candidate that fails only because a logarithm is not real (FriCAS and
  SymPy write `ln x` for `∫dx/x`) is repaired once — `ln u → ln|u|` for
  each logarithm whose argument is negative somewhere on the real line,
  and `Ci u → Ci|u|`, `Chi u → Chi|u|` the same way (FriCAS and Giac write
  `Ci(2x)` for `∫cos 2x/x dx`) — and verified again in full. Sample points
  at an edge of the integrand's real domain (x = ±1 for `√(1−x²)`) are
  skipped. An integrand written with `i` that is real nowhere
  (`∫dx/(a + ia tan x)`: a wide search finds no real value) leaves nothing
  to keep real; its derivatives are compared as complex values (principal
  branches). Without `i` this is not done, since sampling cannot rule out
  a narrow interval where the integrand is real (`√(1/100 − x²)`).
- *Definite integrals:* quadrature must agree on two node sets (the
  interval split at an irrational point): tanh-sinh returns 10³⁷–10⁷³ with a
  small error estimate for `∫₀^∞ cos x² dx` and across the pole of
  `∫₀^π tan x dx`. Where quadrature cannot certify a value, it is accepted
  only if **two engines agree** and a scan finds no non-integrable
  singularity in the interval (`|f| ~ |x−c|^{-p}`, p ≥ 0.95): Giac and
  Maxima both return the principal value 0 for `∫₀^π tan x dx`.
- *Divergence:* `±∞` answers and "divergent" claims are votes, and so is a
  singularity found by the scan when there is exactly one claim; two votes
  and no verified finite value make the integral divergent (`±∞` if all
  infinite answers agree on the sign).

**Ranking as built** (§3.6): weighted leaf count (Mathematica-style, big
integers weigh more, the index of `√` is free) plus 20 for `i` in a real
problem, 15 per special function not in the input when an elementary
verified answer exists, 6 per nested radical, 8 for `u/|u|` when the input
has no `|·|`, and 30 for a jump of an antiderivative on [−8, 8] where the
integrand is finite (Simpson's rule against `ΔF`, bisected to the jump).
Ties go to the priority FriCAS > Giac > Maxima > SymPy, then to a total
order on the answer.

**Measured** on the spike's 50 integrals plus three divergent ones
(`∫₀^π tan x`, `∫₋₁¹ dx/x`, `∫₁^∞ dx/x`), 8 s per engine, warm pools:

| | FriCAS | Giac | Maxima | SymPy | Portfolio |
|---|---|---|---|---|---|
| Answered (of 53) | 42 | 45 | 44 | 39 | — |
| Verified | 40 | 43 | 43 | 38 | 49 chosen + 4 divergent |
| Rejected | 2 | 2 | 1 | 1 | — |
| Median time, warm (s) | 0.03 | 0.02 | 0.02 | 0.09 | 0.08 (stop rule), 0.25 (complete) |
| Median time, cold start + solve (s) | 0.35 | 0.05 | 0.18 | — | — |

All six rejections are right: FriCAS's `π/√3`, SymPy's imaginary part on
`∫₀¹ ln x/(1+x)`, and the principal value 0 of `∫₀^π tan x` (FriCAS, Giac,
Maxima) and `∫₋₁¹ dx/x` (Giac). Not solved: `∫₀^π x sin x/(1+cos²x)` (no
engine) and `∫₀^∞ e^{−x} ln x = −γ` (Euler's constant has no IR form yet).

**Limits as built (P3.2).** `incal.oracle.answers.limit` asks the
portfolio for the task `limit` (a point, and a side `+`, `-` or none). The
adapters print the request like an integral's (a root with a symbolic
index goes as the principal power `u^{1/n}`; towards `±∞` no side is
sent) and read the result with the conventions in the table above. `±∞`
is a value. An unsigned or complex infinity (`divergent`), "no limit"
(`no_limit`: Giac `undef`, `bounded_function(…)`; Maxima `und`, `ind`;
FriCAS `"failed"`; SymPy's `NoLimitError`) and "the one-sided limits
differ" (`sides_differ`) are not values. "Does not exist" as an answer
comes from the limit layer's steps (P3.6); SymPy's "no limit" still
confirms them, the other engines' claims do not.

- *Scheduling:* priority SymPy > Giac > Maxima > FriCAS. SymPy answers
  first, in process; when its value passes the numeric check, no engine
  process is started. Otherwise the three engines run in parallel with the
  same 8 s budget, so a run in which SymPy times out can take two budgets.
  SymPy goes first because it answers almost every limit (523 of the 531
  corpus values), and starting three processes for each limit would add
  latency for nothing. The engines are fallbacks (SymPy has no value, or a
  wrong one) and confirmations (the numeric check cannot decide).
- *Verification:* a value must be a number or `±∞`, free of the variable,
  and real on a real problem. Then `equivalent(limit, value)` evaluates the
  limit numerically (§3.5): passed accepts it, failed rejects it. Where the
  evaluation cannot decide (`(\ln\ln x)/\ln x` at `∞` converges too slowly),
  the value is accepted only when at least two engines give it (the
  verifier finds them equal) and nothing speaks against it: no engine gives
  another value or one the check rules out, none says "no limit" or "the
  sides differ", none answers an unsigned infinity for a finite value,
  and at a finite point neither one-sided limit, evaluated numerically,
  contradicts it. Such a value is `numeric` with "agrees with …" in the
  portfolio's result (the solution's own check of it stays `unknown`, and
  names the engines), and it does not stop the run early.
- *Ranking:* priority first (every verified value is the same number), so
  SymPy's form is shown whenever it verifies, in complete mode too. The
  solution names the engine: "Giac answer; …", "steps; Giac agrees (…)",
  "SymPy, confirmed by Giac, Maxima, FriCAS answer; …".
- *Measured* on limits_v1 (531 problems, `--jobs 2`, after P3.6): 470 full
  steps, 61 answer only, 0 unsolved, 0 verification failures, no row worse
  and no answer changed. SymPy's value passes the numeric check on 59 of
  the 61 answer-only rows. The other two (`grow022`, `ser004`) used to be
  shown on SymPy's word with the check undecided; now Giac, Maxima and
  FriCAS confirm them. p95 0.51 s. With SymPy left out
  (`INCAL_ORACLE_ENGINES=giac,maxima,fricas`), the engines give the same
  value on every row: 57 answer-only values from Giac, 1 from Maxima, 2
  from Giac confirmed by Maxima and FriCAS; 452 step solutions agree with
  Giac, and the 18 that find "does not exist" stand on their own checks.
  Only `side023` is lost: its "does not exist" needs SymPy's
  confirmation. Measured again after P3.5c (480 full steps, 51 answer
  only, every engine): no row worse, no answer changed, p95 0.49 s; only
  `grow022` and `ser004` change, to the confirmation note. A full
  `--recompute` of
  `tools/limit_corpus_check.py`, which now asks the engines through these
  adapters, rewrites the corpus unchanged.

## 4. Numerics

Numerics is a Wolfram|Alpha strength that Symbolab lacks.

- **Arbitrary precision:** `\pi` to 1000 digits, the decimal value of every
  exact answer (mpmath, with guard digits), and rigorous enclosures with
  python-flint/Arb where the function is supported.
- **Exact algorithms with steps:** repeating decimals, continued fractions,
  base conversion, long division, Euclid's algorithm.
- **Number recognition:** mpmath `identify`/`pslq`/`findpoly` against a basis
  of constants (π, e, ln 2, ζ(3), Catalan, √k …). The result is labelled
  "possible closed form, agrees to N digits", never "exact".
- **Numerical methods by name:** Newton, bisection, secant, fixed point,
  trapezoid, Simpson, Euler, Runge–Kutta. Every iteration is a step, shown in
  a table.
- **Numeric fallback:** when no engine finds a closed form, return a rigorous
  numeric value and say so, instead of failing.

## 5. Task registry

Wolfram|Alpha supports hundreds of kinds of math query. Each of our kinds is
**one registry entry** that drives the router, the API (`GET /v1/tasks`), the
corpus coverage report and the docs:

```yaml
- id: integral.indefinite
  inputs: {expr: latex, var: optional}
  latex_forms: ['\int <expr> \, d<var>']
  output: antiderivative
  steps: incal.solvers.integral
  oracles: [rubi, fricas, giac, maxima, sympy]   # priority order
  verify: antiderivative
  budget_ms: {sync: 8000, job: 60000}
  phase: 2
- id: numbers.continued_fraction
  inputs: {expr: latex, terms: optional}
  output: continued_fraction
  steps: incal.solvers.numbers
  oracles: [pari, mpmath]
  verify: convergents
  budget_ms: {sync: 2000, job: 10000}
  phase: 7
```

Targets: about 40 tasks at v1.0 (calculus), about 150 by the end of Phase 8,
covering Wolfram|Alpha's mathematics categories except plots and curated
knowledge.

## 6. Measuring parity, within licence terms

| Suite | Content | Licence / status | Compare against |
|---|---|---|---|
| Rubi test suite | tens of thousands of integrals **with optimal antiderivatives** (90,745 of Abbasi's 106,812 come from it) | MIT (the `MathematicaSyntaxTestSuite` repository; notice kept next to the sample) | Rubi's optimal forms (grading); Abbasi's published Mathematica results |
| Abbasi integration database (Summer 2024) | 106,812 integrals, per-system results and grades | licence unknown — **ask the author before using or redistributing** | Mathematica per-problem pass/grade |
| Abbasi ODE database (2026) | 28,076 ODEs | licence unknown — ask | Mathematica, Maple per-problem pass |
| Wester problem set; Gruntz thesis examples | limits, simplification | check each source | published results |
| Own corpora | every task, generated or hand-written, expected answers from oracles | AGPL (ours) | portfolio and previous releases |

Rules:

- **Never** call the Wolfram|Alpha website or API from code, CI or scripts.
  Its terms forbid automated use and storing results. A human may run
  occasional manual spot checks and keep only their own notes.
- The **Free Wolfram Engine** may be used for local differential testing
  **only after written confirmation from Wolfram** that this counts as
  permitted "testing". Its outputs must never be committed or published.
- Mathematica comparisons use **published** per-problem results (Abbasi's
  reports) and only as pass/fail and grade numbers.
- The parity dashboard is `incal parity run <sample>` (Phase 2: the
  integral sample of the Rubi suite). It gives, per engine, for the
  portfolio, for the native rules and for what a user gets, the
  verified-solve rate, the optimal-form rate (grades A/B/C against Rubi's
  optimal answer) and the time, per chapter. A comparison with
  Mathematica's published per-problem results is to come.

**Dashboard v1** ([research/parity/rubi_sample_v1.md](../research/parity/rubi_sample_v1.md),
1,200 problems, 2026-12-19): incal verifies **691 (57.6%)**, 662 of them
in grade A or B; the native rules give full steps on 198 (16.5%). FriCAS
verifies 625, Giac 511, Maxima 358, SymPy 143. Of the 509 failures, 319
are problems whose Rubi answer has no form in incal's IR (elliptic
integrals, ₂F₁, AppellF1), 125 have a Rubi answer that is not real for
some parameter signs, and 65 have a real one that incal misses. On the
741 rows of the first, interrupted run, grade A or B went from 46% to 59%
with no row lost.

**Dashboard v2** ([research/parity/rubi_sample_v2.md](../research/parity/rubi_sample_v2.md),
2026-12-20, after Phase 2.5 P2.5a–d): incal verifies **748 (62.3%)**, no
row lost; native full steps on 201. FriCAS verifies 666, Giac 540, Maxima
510 (its sign questions now answered case by case), SymPy 152. Rubi's
optimal answer has an IR form on 1,105 rows (879 in v1).

## 7. Where we can beat Wolfram|Alpha

| Wolfram\|Alpha weakness ([research 04 §5](research/04-wolfram-alpha-math-gap.md)) | incal answer |
|---|---|
| Steps paywalled | AGPL, self-hostable, steps always included |
| Steps cover less than answers | the L1 rule: every answer has at least a verification derivation; compiled Rubi gives L3 for most integrals |
| No visible verification | every step and answer verified; the status is part of the output |
| Silent ambiguity choices | explicit interpretation plus `overrides` |
| Answers correct but not in textbook form (73.5% grade A) | ranked portfolio, target ≥ 85% grade A |
| Generic-case answers without conditions | conditions are part of `Candidate` and are shown (`n ≠ −1`, `a > 0`) |
| Timeouts on the free tier | self-hosted budgets; asynchronous jobs |
| Fragile LaTeX handling | own LaTeX parser with a real-world corpus ([04](04-latex-input.md)) |
| Restrictive terms (no caching, no automation) | open API, cacheable output |

## 8. Where parity is unrealistic, and what we do instead

| Area | Why | What we ship |
|---|---|---|
| Nonlinear and non-constant-coefficient ODEs | SymPy 18–33% vs Mathematica 76–95%; no other open solver is benchmarked | our own Kovacic, Lie-symmetry and special-function-form recognisers over time; meanwhile a validated numeric solution with a clear label |
| PDEs | no strong open solver | separable and first-order linear; numerics |
| Algebraic-function integrals (Blake/Trager cases) | Mathematica-only cluster | FriCAS; accept a gap; numeric definite values |
| Definite integrals that need generated conditions; exotic special functions (Mathieu, Heun) | engines lack them | rigorous numeric values + PSLQ recognition, labelled |
| `FullSimplify` with assumptions | decades of Mathematica heuristics | multi-engine candidates, proven equivalent, ranked; assumptions passed to every engine |
| Curated knowledge, units, plots, typed English | out of scope by [ADR-0011](adr/0011-wolfram-alpha-math-parity.md) | — |

## 9. Evidence: the portfolio spike

`research/spikes/portfolio/portfolio_spike.py` ran SymPy 1.15.0rc3,
`rubi-integrate` 0.0.3, Maxima 5.46, Giac 1.9 and FriCAS 1.3.10 on 88 problems
(antiderivatives, definite integrals, infinite and finite sums, limits). Each
engine had 30 s per problem. Every answer was checked independently, and
every reference value passed its own mpmath self-check.
[Full results](../research/spikes/portfolio/portfolio_results.md).

| Problems | SymPy | Rubi | Maxima | Giac | FriCAS | **Portfolio** |
|---|---|---|---|---|---|---|
| Antiderivatives (32) | 30 | **32** | 31 | 31 | 32 | **32** |
| Definite and improper (18) | 12 | — | 16 | 11 | 8 | **17** |
| Infinite sums (13) | 13 | — | 13 | 12 | 5 | **13** |
| Finite symbolic sums (5) | 4 | — | 5 | 4 | 4 | **5** |
| Limits (20) | 20 | — | 20 | 20 | 19 | **20** |
| **Total (88)** | 79 | 32/32 | 85 | 78 | 68 | **87** |

What this shows for the design:

1. **The union beats every single engine** (87 vs 79 for SymPy alone), and
   no engine is best everywhere. This is the reason for ADR-0012.
2. **Wrong answers are real.** SymPy gave an antiderivative valid only for
   x > 1 and a spurious imaginary part on `∫₀¹ ln x/(1+x) dx`. FriCAS gave π/√3
   instead of 2π/√3 for `∫₀^{2π} dx/(cos x + 2)`, the discontinuous
   antiderivative trap of §3.6. Verification is mandatory.
3. **Adapters are real work.** Seven of the first run's ten "wrong answers"
   were harness bugs: float sample points near poles, engine refusals read as
   answers, a missing `maxima-share`. This is why §3.2 and §3.5 insist on
   exact sample points and per-engine readers.
4. **Rubi without Mathematica already works on hard textbook integrals**
   (`rubi-integrate`: 32/32, no wrong answers).
5. **One integral was solved by nothing**: `∫₀^π x sin x/(1+cos²x) dx`, which
   needs the x → π − x symmetry trick. Our own rules will matter even with
   every engine running.
6. **PARI/GP is 70–100× faster than SymPy at factoring** (50-digit
   semiprime: 0.47 s vs 31.6 s).

## 10. Effort

Breadth work is spread over Phases 4–8 of the [roadmap](10-roadmap.md). The
portfolio itself is built in Phases 2–3 (FriCAS, Giac, Maxima adapters with
verification and selection) and grows with each family. The risks are
R16–R18 in [11](11-risks.md).
