# 07 · Verification, testing and quality

Without an LLM there is no "plausible but wrong" text generator in the loop,
but rules and CAS algorithms still have bugs. The spike found one directly:
SymPy 1.14 returned an antiderivative of `\frac{\sqrt{x^2-1}}{x}` that is
undefined everywhere the integrand is real
([spike](../research/spikes/README.md)). Verification is therefore a pipeline
stage, not just a test suite.

## 1. Runtime verification

### 1.1 Step-level checks

| Step kind | Check |
|---|---|
| Rewrite `A → B` | `A ≡ B` on the step's domain (see §1.3) |
| Goal step (decomposition) | the combination of sub-results satisfies the goal (e.g. for `∫f = F`: `F' ≡ f`) |
| Antiderivative | `\frac{d}{dx}F − f ≡ 0` — *not* `F = G` (antiderivatives can differ by a constant, and by different constants on different intervals) |
| Derivative | equals the oracle's derivative |
| Limit | equals the oracle's value; numeric approach along `a ± 10^{-2^k}` (or `±10^{2^k}`), each stage evaluated with `c` and `2c` extra digits per digit of `10^{2^k}` (`c` = 2, 4, …, 16) and kept when the two agree, settled or extrapolated to `10^{-30}`, or a sequence that keeps growing (`±∞`); a limit whose numerical value does not settle has none (`incal.verify.evaluate`) |
| Improper integral | `\int_a^\infty f = \lim_{t\to\infty}\int_a^t f` (and at a singular bound): same integrand and other bound, inward side, and the inner integral has a value by quadrature at points of the approach; `\lim A = \lim B`: `A ≡ B` at points of the approach (`t = 64/s^2`, `p ± s^2/64`); splitting at interior points: additivity with the points in order; `∞ + (-∞)`: no value (`incal.verify.limits`) |
| Definite integral | equals high-precision numeric quadrature (`mpmath.quad`) — catches FTC-across-a-singularity bugs |
| Equation step | the statement after it has the same real solutions in the unknown, shown by a certificate ([ADR-0017](adr/0017-equations-and-solution-sets.md) §3, `incal.verify.relations`): the same equation scaled by a nonzero number or a factor that is nonzero on the domain, the roots of a polynomial counted with Sturm's theorem, a zero product, a domain stated, candidates checked; for trigonometric equations the general solution (the solutions in one period counted and checked), a reciprocal function, division by a power of the cosine, and families compared by their residues modulo a common period; a step with no certificate is `unknown` |
| Equation answer | every value satisfies the original equation (exact or numeric) and none is missing: by Sturm's count for rational polynomials, else by agreement with the oracle's solution set; extraneous roots are removed in a visible step. A family `a + p k` is substituted with `k` an integer and compared with the oracle's families by residues |
| Inequality step and answer | as for equations, the same real solutions: for inequalities on rational functions the sign certificate decides it exactly, cell by cell between the critical points (Sturm isolation); a power, logarithm, root or absolute value outside is taken off with its domain; moving terms and dividing by a number are "scaled" (turned around for a negative number). The answer in interval notation is checked by the sign certificate, else at test numbers and against the oracle's set ([ADR-0017](adr/0017-equations-and-solution-sets.md) §3, §4) |
| System step and answer | the same real solutions `(x, y, …)`, by a certificate ([ADR-0017](adr/0017-equations-and-solution-sets.md) §6, `incal.verify.systems`): one unknown (the certificates above), item by item (an equation solved for an unknown or scaled), linear systems by the exact row spaces of their augmented matrices (a wrong step fails with a point that solves one side only), substitution of `u = E`, a combination of equations that can be undone, cases paired one to one. The answer: by these certificates (exact for linear systems), else every solution substituted into every equation (an identity in the free unknowns) and SymPy's solutions the same |
| Differential equation, answer | three checks without an engine ([ADR-0020](adr/0020-differential-equations.md) §5, `incal.verify.odes`, `incal.verify.ode_solutions`): the answer, put into the equation with the verifier's own derivatives, solves it (exact fractions, else 20 digits; a refusal needs 160 digits); it has the given values; no solution is missing (linear: `n` independent parts; first order: a listed solution through random points with every slope, and none unlisted among constants, envelopes and curves on which the constant has no value; also those that a family only comes near to, P5.14). A curve with the slope `p` as its parameter has `Y' = pX'` (`incal.verify.ode_parametric`). With a starting value also the interval: everything that the formula and the equation need is met on it, and at each end something fails (`incal.verify.ode_intervals`). A part without a real value (`\sqrt{-1}`) is refused before all other checks. For two functions (`incal.verify.ode_systems`): both equations, and as many independent constants as the system must have (the orders, or the degree of its determinant). A series (P5.13, `incal.verify.ode_series`): with a general term, all terms cancel in the equation as rational functions of `k`, which is a proof; first terms agree with the only solution for the starting values. Decimal values are followed twice in different ways, and every shown digit has to agree (`ode_numbers`). In a formula with rounded roots each decimal stands for one accurate number, which is found again (`ode_decimals`). A table of Euler's or the Runge–Kutta method is worked out again with the general scheme of these methods (`ode_tables`) |
| Differential equation, step | what the step says about the solutions (`incal.verify.ode_steps`): another form of the equation gives the same slope at every point; an equation of integrals gives it after differentiating; a substitution turns solutions into solutions; a relation or a formula solves the equation; the starting value, the constant and the interval are right. For a higher order: every root of the characteristic equation counts as often as it occurs; unknown coefficients solve the same linear equations; the Wronskian, `u'` and `u` of the variation of parameters fit; an equation of a lower order has the equation as its derivative. For a system (`incal.verify.ode_system_steps`): a combination of the equations, and a function put into the other one, are worked out again. For a series (`ode_series_steps`, `ode_frobenius_steps`, `ode_terms_steps`): both sides have the same powers for any coefficients, and the numbers found for the coefficients are those of a solution. A test changes every step on purpose, and none of the changed ones may pass |

### 1.2 Final answer

The step engine's answer and the oracle's answer must agree (two independent
derivations). If they disagree, the case is logged as an incident; the user
sees only what can be verified (usually the oracle's answer with an
"answer only" label, or "we couldn't verify this problem").

### 1.3 How equivalence is tested

Exact zero-testing is undecidable in general (Richardson's theorem), so we use
a layered approach, cheapest first:

1. **Exact random-point evaluation for rational functions.** Evaluate both
   sides at random *rational* points with exact arithmetic: no rounding at all.
   By the Schwartz–Zippel lemma, a few points make a false "equal" extremely
   unlikely. Covers all polynomial and partial-fraction steps.
2. **High-precision random-point evaluation** (mpmath, 30–50 digits) at 6–8
   points sampled inside the step's domain (respecting conditions such as
   `x > 1`), re-sampling near poles; relative tolerance. Points come from a seed
   derived from the problem hash, so results are deterministic. After these points the
   check looks on until the `u` of each `|u|` and `\sqrt{u^2}`, and each real letter, had
   both signs (`incal.verify.both_sides`): 6 points can by chance all be positive, and
   then `|x| = x` seems true.
3. **Interval arithmetic** (optional, python-flint/Arb) to prove
   "definitely not zero" and so reject a wrong step with certainty.
4. **Symbolic** check (`simplify(A − B) == 0`) as a bonus; never required,
   because `simplify` can fail on true identities (the spike's
   `\sin 3x\cos 5x` case).

Verification status per step: `passed` (exact or symbolic), `numeric`
(high-precision agreement only), `unknown`, `failed`.

### 1.4 Known pitfalls the verifier must handle

- **Branch cuts and domains:** `\sqrt{x^2} = |x|`, not `x`; `\ln(ab) = \ln a +
  \ln b` only for positive `a, b`; `\arcsin(\sin x) = x` only on
  `[−π/2, π/2]`. Sample points inside the declared domain; use complex points
  only for problems with complex semantics. An integrand written with `i`
  that is real nowhere (`\frac{1}{a + ia\tan x}`) is the one exception:
  with nothing to keep real, its derivatives are compared as complex values
  on principal branches ([13 §3.8](13-wolfram-alpha-parity.md#38-portfolio-v1-as-built-phase-2)).
- **Parts that have no real value** (`\frac{1}{0}`, `\ln(-1)`, `0^0`) look
  like constants, so every rule carries them along: `\int \frac{1}{0}\,dx`
  came out as `\frac{1}{0}x + C`, and the checks compare it with itself.
  Such problems are refused before solving
  ([04 §5.2](04-latex-input.md#52-parts-without-a-real-value)), and an answer
  with such a part is not shown. Each quotient, root, logarithm, power and
  function states what it needs of its argument
  (`incal.verify.real_values`). A part is reported only when that fails for
  **every** value of the letters: for a number, exactly or by 30, 60 and 90
  digits; for a polynomial, by its exact signs; otherwise by interval
  arithmetic over all reals. "Always 0" (`\sin^2 x + \cos^2 x - 1`) is the
  one numerical claim: 0 at eight places, near and far. In the same way the
  value of a limit or a definite integral with an `i` in it is not shown
  when it is real at none of these places (`i|a|`). What cannot be decided
  is not reported. A definite integral is refused only when interval
  arithmetic proves a short interval inside the bounds to be outside the real
  domain; a shorter one can be missed.
- **A formula that is `0/0` at the point is no derivative there.**
  `\frac{d}{dx}|x| = \frac{x}{|x|}` was tidied up to 0 at `x = 0`. The value
  is now looked at before it is tidied. This also refuses `\cos|x|` at 0,
  which has the derivative 0: finding it needs the definition as a limit.
- **Results valid on part of the domain** (the 1.14 bug above): if most sample
  points of the integrand's real domain give `nan` for the answer, fail.
- **Piecewise answers and parameters** (`n = −1` cases): sample each branch.
  An answer real only for some parameter values (`arctan(x√(ab)/a)/√(ab)`
  for `ab > 0`) is verified under conditions derived from it and shown
  with them ([ADR-0015](adr/0015-answers-under-parameter-conditions.md)).
  Conditions in the question (`a > 0` after a comma) restrict the values
  that are drawn in the same way, in every check of the solution.
- **Numerical cancellation** and points on special sets: use enough precision
  and several points. For a limit, one evaluation per stage is not enough:
  `\frac{\cos t - 1 + t^2/2}{t^4}` loses 512 digits at `t = 10^{-128}`,
  and `(1 + t^8) - 1` is exactly 0 until `1 + t^8` has 1024 digits. Each
  stage is evaluated twice, with more digits the second time, until the two
  agree, and an exact 0, or no value, counts only at the most digits.
  **Sample points must be exact rationals** handed to the evaluator. In
  the portfolio spike, 15-digit floats near poles of `sec⁵x` made correct
  antiderivatives look wrong.
- **Sample both signs and every component of the real domain.** SymPy's
  `∫ dx/(x√(x²−1))` is correct for x > 1 and wrong for x < −1.
- **Use real-valued variables for real problems.** For a complex symbol,
  `d/dx |x|` is not defined and the check errors out.
- **Engine refusals are not answers.** "Integral is divergent" and "pole in
  path of integration" are outcomes the adapters must recognise
  ([13 §3.2](13-wolfram-alpha-parity.md#32-adapter-contract)).
- **Engines' own mixed output.** Giac can return `[exact, numeric]` pairs
  whose exact part is wrong. Never take the first element blindly.
- **A formula for something that does not exist.** Giac and Maxima give a Laplace transform
  of `e^{t^2}`. A formula alone is no answer: the integral must be shown to exist, and the
  region belongs to the claim ([ADR-0021](adr/0021-integral-transforms.md) §4).
- **Test functions with special values hide mistakes.** A step with `y(0)` in it, checked for
  a function with `y(0) = 0`, passes with a wrong sign. Steps are checked with general
  functions, and only the step that puts the given values in is checked with these.
- **A formula that is right for all but one `n`.** `\int_0^\pi \sin x\cos nx\,dx` has the
  denominator `1-n^2`. A coefficient of a Fourier series is compared for every `n` up to a
  limit, and `n = 1` gets a value of its own (ADR-0022 §3).
- **Corners that nobody listed.** The first check of Fourier series cut a function at the zeros of
  `u` in `|u|`, but not at those inside: `|1-|x||` was accepted with the series of another
  function. Now the parts are found from the inside out, and a test compares them with values
  of the function.
- **An engine's strip or region.** SymPy's strip for `\cos x - 1` is wrong. The strip of a
  Mellin transform is measured on the function itself, next to 0 and for large `x`.

### 1.5 Policy

| Outcome | What the user sees |
|---|---|
| all steps `passed`/`numeric`, answer agrees with oracle | full solution, "verified" |
| some steps `unknown`, answer agrees | full solution; unknown steps marked subtly |
| a step `failed` | steps hidden from that point; verified oracle answer if available; incident logged |
| oracle and step engine disagree, no way to decide | "We couldn't verify an answer for this problem"; incident logged |

## 2. Test strategy (development time)

| Layer | What | Tooling |
|---|---|---|
| Unit | every rule (match/guard/result), every parser ambiguity rule | pytest |
| Property-based | random expression generators: `d/dx` of random expressions verifies; `∫ f'` returns something whose derivative is `f'`; print→parse round-trip | Hypothesis |
| Golden step trees | human-approved snapshots of full solutions for curated problems; any change shows up as a reviewable diff | pytest + snapshot files |
| Corpora | Rubi test suite (72,678 integrals with optimal antiderivatives, MIT); SymPy test problems (BSD); our own curated textbook-style sets per family (written in-house to avoid licensing problems); the 12000.org benchmark for comparison | nightly runner |
| Cross-CAS | random problems solved by SymPy, Giac and FriCAS; disagreements triaged | nightly |
| Parser | differential tests against SymPy Lark and CortexJS; fuzzing | CI |
| Performance | latency per family on fixed corpora; alert on regressions | CI benchmark job |

Licensing note on corpora: OpenStax and the Lample–Charton dataset are
non-commercial (CC BY-NC); fine for an open-source project's internal
evaluation, but check before redistributing derived data.

## 3. Quality metrics (reported by `incal corpus` and `incal stats`)

Per family and per release:

- **Coverage:** % full steps · % partial steps · % answer only · % unsolved.
- **Correctness:** verification failures (target: 0 shown to users);
  user-reported wrong answers.
- **Readability proxies:** number of major steps; answer size relative to
  Rubi's optimal antiderivative; special functions or complex numbers in
  answers to real textbook problems (should be 0).
- **Human rating:** each month a math teacher rates 50 random solutions on a
  rubric (correct · clear · appropriate method · not too long) — the only
  real measure of "human-like".
- **Latency:** p50 / p95 / timeout rate.

## 4. Release gates

A rule-base release ships only if: no verification failures on the corpora;
no coverage regression in any family; all golden diffs reviewed and approved;
latency budgets met.
