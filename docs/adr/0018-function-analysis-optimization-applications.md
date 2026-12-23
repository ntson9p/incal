# ADR-0018: Function analysis, optimization, applications and identity proofs

**Status:** Accepted (2026-12-22). The product owner chose the four
product defaults in §1, §5, §6 and §7 on 2026-12-22 (each the recommended
option). The technical contract is in force on the `phase-4` branch.

## Context
P4.9 is the last package of Phase 4 (docs/10): function analysis (domain,
range, parity, period, intercepts, asymptotes, extrema, concavity),
optimization in one and several variables with Lagrange multipliers,
applications of integrals (area, volume of revolution, arc length) and
proofs of trigonometric identities.

These problems differ from Phases 1–4.8 in two ways.

- **The answer is a claim about a function.** It is not a value or a
  solution set: "f is odd", "increasing on (−∞, −1)", "local maximum
  f(−1) = 2", "the range is [−2, ∞)", "V = 8π/3". Most answers have
  several parts (increasing *and* decreasing intervals, a maximum *and* a
  minimum).
- **The claims rest on theorems.** "f′ > 0 on (a, b), so f increases there"
  and "f′ changes from + to − at c, so f has a local maximum there" are
  inferences, not equalities. The verifier checks steps as `before ≡ after`
  (values) or as "same real solutions" (statements, ADR-0017). Neither
  covers an inference. A tangent line today rests on an end-to-end SymPy
  comparison for the way its verified pieces combine. P4.9 needs that
  combination checked by incal itself.

The v1 contract is frozen (docs/09 §1.3): tasks, rule ids and message keys
are open sets, and the solution schema may only gain optional fields.

## Decision

### 1. Tasks (a task per property; confirmed 2026-12-22)
One task per property, so each answer is one statement and the v1 schema
needs no new field:

| Area | Tasks |
|---|---|
| Function analysis | `domain`, `range`, `intercepts`, `parity`, `period`, `asymptotes`, `critical_points`, `monotonicity`, `extrema`, `concavity`, `inflection_points` |
| Optimization | `maximize`, `minimize` (also `critical_points` and `extrema` in several variables) |
| Applications | `area`, `volume`, `arc_length` |
| Identities | `prove` (also `auto` for an input written with `\equiv`) |

An overview of all properties in one answer (Wolfram|Alpha's page) is not
in P4.9; it can be built on these tasks later.

### 2. Inputs (docs/04 §4.6)
- **The function.** `f(x)=E` (any letter applied to one letter: `g(t)=…`),
  `y=E` or `E`. The function is called by its given name, else `f` (`g` if
  `E` contains `f`). The variable is the argument, else `x`, else `t`, else
  the only letter. For the tasks that take several variables
  (`critical_points`, `extrema`, `maximize`, `minimize`), `f(x,y)=E` or `E`
  with its letters as the variables, in the order `x, y, z, w` then
  alphabetical. Other letters (parameters, ADR-0017 §8) are not in P4.9:
  `route-analysis-parameters`.
- **An interval** after a comma restricts the variable: `a \le x \le b`,
  `a < x < b`, mixed, or one-sided (`x \ge 0`). The
  analysis tasks other than `parity` and `period`, and `maximize`,
  `minimize`, take one. A periodic function whose answer would be
  infinitely many intervals (`monotonicity`, `concavity`, `extrema` of
  `\sin x`) needs one: `route-analysis-periodic`
  ("give an interval such as `0 \le x \le 2\pi`"). Critical points,
  intercepts and asymptotes of periodic functions are given as families
  (`x = \frac{\pi}{2} + \pi k`, `k ∈ ℤ`); the range of a periodic
  function is its range on one period (P4.9c-4).
- **Constraints** (`maximize`, `minimize`): equations after the function,
  `xy,\ x+y=10`; several for several multipliers. Inequality constraints
  in several variables (KKT, linear programming) are not in P4.9.
- **Regions** (`area`, `volume`): curves `y=f(x)` (with lines `y=c`) and
  bounds `x=a`, `x=b` or `a \le x \le b`; or curves `x=g(y)` with `y`
  bounds (horizontal strips). Two curves without bounds enclose the region
  between their first and last intersections. One curve with bounds means
  the region between it and the axis (`y=0`, or `x=0` for `x=g(y)`), noted
  as an assumption. A region with three or more curves is not in P4.9.
- **The axis** (`volume`, §6): `\text{about } y=-1` (any line `y=c` or
  `x=c`); without it, the x-axis.
- **Arc length**: `y=f(x),\ a \le x \le b` (or `x=g(y)`, `c \le y \le d`).
- **Identities**: `L = R` with task `prove`, or `L \equiv R` (also under
  `auto`); one variable.

### 3. Answers: claims in the IR
A new IR node `Claim(kind, items)` is a statement with a fixed meaning and
a fixed English phrase (the printer writes the phrase in `\text{…}`, as
it writes `\text{ or }` today). An answer with several parts is a `Tuple`
with the hint `parts`, printed with `;\ `; the items of a claim are
separated by `,\ `. The kinds:

| Kind | Printed (examples) |
|---|---|
| `even`, `odd`, `neither` | `f \text{ is odd}`; `f \text{ is neither even nor odd}` |
| `period` | `\text{period: } \pi` |
| `x_intercepts`, `y_intercept` | `\text{x-intercepts: } (-1, 0),\ (1, 0)`; `\text{y-intercept: } (0, -1)` |
| `vertical_asymptotes`, `horizontal_asymptotes`, `slant_asymptotes` | `\text{vertical asymptote: } x = 1`; `\text{slant asymptote: } y = x + 1` |
| `increasing`, `decreasing`, `constant` | `\text{increasing on } (-\infty, -1),\ (1, \infty)` |
| `concave_up`, `concave_down` | `\text{concave up on } (0, \infty)` |
| `local_max`, `local_min`, `saddle` | `\text{local maximum: } f(-1) = 2`; `\text{saddle point: } (0, 0)` |
| `inflection_points` | `\text{inflection point: } (0, 0)` |
| `maximum`, `minimum` | `\text{maximum: } f(-1) = 2,\ f(2) = 2` |
| `identity`, `not_identity` | `\frac{1-\cos 2x}{\sin 2x} \equiv \tan x`; `\sin 2x \not\equiv 2\sin x` |
| `counterexample` | `\text{counterexample: } x = \frac{\pi}{2},\ 0 \neq 2` |
| `about` (input only) | `\text{about } y = -1` |

A claim with nothing listed prints the kind's "no" phrase
(`\text{no vertical asymptotes}`, `\text{no maximum}`). Labels are
singular or plural by count. Intervals are listed with commas,
never as a union, because f increasing on two intervals is not increasing
on their union (`\frac{1}{x}`). Other answers are the usual statements:
`domain` is `x \in S` (the inequality form as an alternate form),
`range` is `f(x) \in S`, `critical_points` is `x = -1 \text{ or } x = 1`
(the system form in several variables), `area`, `volume` and `arc_length`
are `A = …`, `V = …`, `L = …`. Corpora check an answer by splitting it on
`;\ ` and the phrases of this table (as they split on `\text{ or }` today)
and parsing the math between them. The parser reads only the two phrases
that are inputs, `\text{about }` and `\equiv`; any other `\text{…}` is
`parse-unsupported-text`.

### 4. Verification: facts and claims
A derivation for these tasks is a chain of **facts** about the problem's
function, ending in **claims**.

- **Definitions.** The verifier is given the problem's definitions
  (`f(x) := E`, and `A`, `V`, `L` for applications). Before a step is
  checked, `f(a)` becomes `E` at `a`, and `f'(a)`, `f''(a)`,
  `\frac{\partial f}{\partial x}` become the verifier's own derivatives
  (`incal.verify.intervals.derivative`, which does not use the solvers).
  Then ordinary steps are checked as before: values by equality, statements
  (`f'(x) > 0` ⇔ `x \in S`) by the same-solution certificates in the
  variable, limits by the limit checks.
- **Facts.** The verifier keeps the facts that verified steps establish:
  the set where `f'` (or `f''`) is positive, negative or zero, a value
  `f(c) = v`, a one-sided limit or a limit at `±∞`. It can also compute
  facts itself: the domain (`domain_conditions`, extended to `\arcsin`,
  `\arccos` and `u^v`), derivatives, and for rational functions the exact
  sign cells of `f'` and `f''` (Sturm's theorem, `incal.verify.signs`).
- **Claims.** A step whose result is a claim, and the answer, are checked
  by the **claim certificate** of its kind, from the function and the
  facts only, never from the step's own reasoning. A claim whose facts are
  missing is `unknown`, and an `unknown` answer is not given.

The certificates, by kind:

- **Domain:** `x \in S` has the same real solutions as the domain
  conditions (and the interval).
- **Intercepts:** the x-intercepts are the solutions of `f(x) = 0` (the
  equation certificates); the y-intercept is `(0, f(0))` when 0 is in the
  domain, decided exactly.
- **Parity:** even or odd when `f(-x) ≡ ±f(x)` where both are defined and
  the domain is symmetric (`x` and `-x` give the same domain conditions);
  neither with a witness `a`: `f(-a) ≠ ±f(a)` (exact or with a 50-digit
  margin), or `a` in the domain and `-a` not.
- **Period:** `T` is a period when `f(x + T) ≡ f(x)` and the domain is
  invariant. It is the smallest when no `T/p` (`p` prime) is a period,
  each shown by a witness point, for every prime up to a bound: for `f`
  continuous on ℝ, a smaller period `T_0` satisfies `T_0 \ge 2Δ/M` (`M`
  an interval-arithmetic bound of `|f'|` on `[0, T]`, `Δ` a difference of
  two values), so `T/T_0 \le TM/(2Δ)`; when the domain leaves out
  families of points, every period is a multiple of their spacing `d`,
  so `T/T_0` divides `T/d`.
- **Critical points:** the answer has the same solutions as "`x` in the
  domain, and `f'(x) = 0` or `f'` undefined".
- **Monotonicity, concavity:** from the sign sets of `f'` (`f''`) on the
  domain: the claimed intervals are the maximal open intervals where `f`
  is strictly increasing (decreasing), the sign sets joined across a
  single point where `f` is continuous (`x^3` increases on ℝ).
- **Local extrema, inflection points:** each claimed point is inside the
  domain, `f` is continuous there, and the sign of `f'` (`f''`) changes
  there as the claim says (first-derivative test); no other point of the
  domain has such a change; the values are checked as values.
- **Asymptotes:** vertical lines only at finite boundary points of the
  domain (`f` is continuous on its domain), with a one-sided limit `±∞`;
  at `±∞`, `y = L` for a finite limit, else `y = mx + b` with
  `m = \lim f/x` and `b = \lim (f - mx)` finite; nothing else.
- **Range, maximum, minimum (one variable):** the domain (with the
  interval) is cut at the critical points into open pieces where `f` is
  continuous and strictly monotonic; the image of a piece is the open
  interval between the limits at its ends. The range is the union of these
  images with the values at the critical points and at the ends that
  belong to the domain. A maximum is a largest value of the range that is
  attained, at exactly the points listed.
- **Several variables:** critical points by the same-solutions certificate
  of systems (ADR-0017 §6) on `∇f = 0`; the second-derivative test from the
  verifier's own Hessian at each point (definite by Sylvester's criterion,
  a saddle when nonsingular and indefinite, no claim when singular).
  Lagrange candidates by the system certificate on `∇f = λ∇g`, `g = c`
  (and the points of `g = c` where `∇g = 0`).
- **Global claims in several variables** only when proven: a quadratic
  with a definite Hessian; no maximum (minimum) when `f` is unbounded
  along a line, by a limit; a constraint set that is closed and bounded
  (a quadratic `g` with a definite top-degree part), by the extreme value
  theorem; a linear constraint, by the one-variable image of `f` along
  the line. Otherwise `maximize` (`minimize`) gives the local maxima
  (minima) that the second-derivative test proves (the bordered Hessian
  under constraints), with a note that they are local
  (`optimize-local-only`); when the test proves none, the problem is
  refused (`optimize-unclassified`).
- **Area, volume, arc length:** the set-up `A = \int …` is checked against
  the region itself: the verifier integrates `1` (area), `2πρ` with `ρ` the
  distance to the axis (volume, the region on one side of the axis), or
  `\sqrt{1 + f'^2}` (arc length) numerically with mpmath, with the
  intersections it finds itself. The integral is then evaluated by the
  definite-integral solver, whose steps are verified as before.
- **Identities:** each step is an identity on the common domain. Trig
  steps get an exact certificate: with `t = \tan\frac{w}{2}` for a common
  angle `w` (`x = mw`), `\sin(kw)` and `\cos(kw)` are rational in `t`, so
  both sides are rational functions of `t`, compared by exact rational
  arithmetic. A claim `L \equiv R` holds when the chain leads from one
  side to the other (or both to one form, or `L - R` to 0) through such
  steps. `L \not\equiv R` needs a witness `x_0` in both domains where the
  sides differ.

How P4.9b meets these (domain, intercepts, parity, period):

- **Facts by step** (`incal.verify.analysis.FACTS`, by rule id): a part's
  own conditions (`fn.domain-part`: a denominator `≠ 0`, a radicand
  `\ge 0`, `\cos u \ne 0` for `\tan u`, `-1 \le u \le 1` for
  `\arcsin u`, `u > 0` for `u^v`); all of them together
  (`fn.domain-conditions`); a root `\ne 0` read as its radicand `\ne 0`
  where the root is defined (`fn.domain-nonzero`); `c \ne 0` with `c`
  trigonometric read as `x \ne a + bk` for the solutions of `c = 0`, by
  the verified steps that solve it (`fn.domain-leave-out`); the equation
  `f(x) = 0` (`fn.x-intercept-equation`); the interval kept
  (`fn.in-interval`); a symmetric domain (`fn.symmetric-domain`); and the
  period of one part (`fn.period-part`, checked as a claim on that part).
- **A domain answer** with families of points left out is certified by
  its chain: the steps lead from the `fn.domain-conditions` fact to the
  answer, each verified (the same-solutions certificate does not decide
  `\cos(2x) \ne 0` ⇔ `x \ne \frac{\pi}{4} + \frac{\pi k}{2}` directly).
  Test points then check that `f` is defined exactly where the answer
  says.
- **The x-intercepts** use the equation pipeline's outcome as a fact when
  the same-solutions certificate is `unknown` (`\frac{x^2-4}{x-1} = 0`,
  `e^x - 2 = 0`): the solutions of `f(x) = 0` verified there, by their
  steps and its own checks, are the listed abscissas.
- **Witness values** are computed and compared at 50 digits, with the
  margin `10^{-30}` relative to their size; `neither` is `failed` when the
  verifier proves `f` even or odd. `f(0)` is computed by exact special
  values (`\sin 0 = 0`).
- **Powers** `u^{p/q}` (`q` odd) are principal powers, defined for
  `u \ge 0`; the solution says so (assumption `assume-principal-power`).
- **Members of a family** in a bounded interval: `x \in I` and
  `x \ne a + bk` becomes `x \ne m_1, …` for the members inside `I`
  (`fn.domain-members`); certified when each listed point equals a member
  and each member is listed (`incal.verify.chart.members_check`). A
  member at an end that belongs to `I` keeps the family form.
- **Conditions such as `\ln x \ne 0`**, which the inequality solver does
  not read, leave out the solutions of `\ln x = 0` as a family would
  (`fn.domain-leave-out`), certified where the other conditions make the
  logarithm defined.

How P4.9c-1 meets these (critical points, monotonicity, local extrema):

- **The derivative** `V` is the verifier's own (`intervals.derivative`,
  unsimplified). The solver's `f'(x)` (the derivative solver, then one
  fraction, `fn.one-fraction`) is a fact checked equal to `V` where `f`
  and both derivatives are defined. Facts are keyed by their statement:
  the domain, `f'(x)`, `f'(x) = 0`, and each **cut equation**: `u = 0`
  for a condition `u \ne 0` of `V` or of `f'(x)` that the domain of `f`
  does not state, and `u = 0` for `u > 0` where the domain has `u \ge 0`.
  Other new conditions must be implied by the domain (checked).
- **Cut points:** the interior points of the domain (its intervals split
  at points left out) that solve `f'(x) = 0` or a cut equation, families
  enumerated in a bounded interval, ordered exactly (a 50-digit value
  only when exact signs fail). Between neighbours `f'` is defined,
  continuous and not 0, so one test point decides its sign
  (`incal.verify.chart.sign_chart`); the solver shows the same cells with
  the same simplest test points (`fn.sign-chart`, `fn.sign-test`).
- **A critical point** is a cut point where `f'` is 0, or not defined
  (`V` undefined there, or the one-sided limits of `f'` differ, are
  infinite or are 0). A family of zeros on ℝ, with `f` and `f'` defined
  everywhere, is the critical-point answer itself; monotonicity and
  extrema then need an interval (`analysis-periodic`).
- **Ends of the domain** are never critical points or local extrema
  (§8); when the domain has an end that belongs to it, the solution says
  so (assumption `assume-critical-interior`).
- **Equations without the SymPy check** (the verifier's own path): the
  equation pipeline's answer check leaves completeness open, so the fact
  takes the status of the verified chain of steps from the equation to
  its solutions, which keeps the solutions at each step.
- New equation steps: a fraction is 0 where its numerator is and its
  denominator is not (`eq.zero_fraction`, or `eq.fraction_never_zero` for
  a number on top); a product of factors in `x` is 0 where one is, under
  the domain stated first (`eq.state_domain`, `eq.zero_product`); a power
  `u^q` with `q > 0` is 0 where `u` is. Candidates are checked against the
  stated conditions, a condition with an undefined side failing.

How P4.9c-2 meets these (concavity, inflection points):

- **The second derivative** is the derivative solver on `f'` as written
  (`fn.derivative`, "We differentiate f'(x) once more"), one fraction if
  needed; the fact `f''(x)` is checked equal to the verifier's own second
  derivative. The cut equations of `f''` include those of the verifier's
  `f'`: `f''` is not defined where `f'` is not. The chart of `f''` is
  built as for `f'`; the points that cut it (`fn.inflection-candidates`:
  where `f''` is 0 or not defined, inside the domain) are checked to be
  exactly its cut points.
- **Joining across a point** is where concavity differs from
  monotonicity. Two cells where `f'' > 0` that meet at `c` (with `f`
  continuous at `c`) form one interval of convexity exactly when the
  one-sided limits of the slope satisfy `f'(c^-) \le f'(c^+)` (`\ge` for
  `f'' < 0`): so they join where `f'(c)` exists (`x^4`, `x^{4/3}`) and at
  a corner whose slope jumps the right way (`x^2 + |x|` is concave up on
  ℝ), and stay apart at a corner the other way (`x^2 - |x|`) or a cusp
  (`\sqrt[3]{x^2}` is concave down on `(-\infty, 0)` and `(0, \infty)`, not
  on ℝ). The verifier reads `f'(c)` from its own `f'`, else numerical
  one-sided limits (`incal.verify.chart.slope_joins`); the solution says
  when it keeps two intervals apart (`fn-concavity-apart`).
- **An inflection point** is a cut point where `f''` changes sign: `f`
  is continuous there (an interior point of its domain) and the concavity
  changes (Stewart's definition, §8: corners count, `|x^2 - 4|` at `±2`);
  the claimed value is checked as `f(c)`.
- Not yet: infinitely many points where `f''` is 0 or not defined, on ℝ
  (`\sin x` without an interval: `inflection-periodic`); a function whose
  second derivative is 0 on an interval (`analysis-linear`).
- Values for the eye: powers of `a + b\sqrt{m}` multiplied out, a minus
  taken into a sum of numbers, like roots collected
  (`f(2 - \sqrt{2}) = (6 - 4\sqrt{2})e^{\sqrt{2} - 2}`), each a verified
  step.

How P4.9c-3 meets these (asymptotes):

- **Where to look.** `f` is continuous on its domain (every function the
  parser builds is), so a vertical asymptote can only be at a finite end
  of the domain where `f` is not defined (`fn.vertical-candidates`): the
  open ends of its intervals, less those only the given interval leaves
  out (`\frac{1}{x}` on `0 < x < 1` is looked at in `0`, not `1`). The
  verifier finds the same points from the verified domain fact
  (`incal.verify.asymptotes.shape`).
- **Vertical.** At each such point, the one-sided limits from inside the
  domain, worked out by the limit solver (`fn.limit`, a limit
  `\lim_{x\to c^\pm} f(x) = \pm\infty` for each side the domain
  reaches). An infinite one gives the asymptote `x = c`; finite ones give
  a hole, which the solution names (`fn-vertical-asymptotes-holes`).
- **Horizontal and slant.** The limits at the ends `\pm\infty` the domain
  reaches: a finite `L` gives `y = L` (one line when both ends agree);
  where `f \to \pm\infty`, `m = \lim \frac{f(x)}{x}` (one fraction when
  `f` is one) and, for `m` finite and not 0, `b = \lim (f(x) - mx)`,
  with the term `mx` of `f` cancelled first in a verified step
  (`fn.slant-cancel`); a finite `b` gives `y = mx + b`. A bounded domain
  has neither (`fn-horizontal-bounded`).
- **Periodic functions** (§2). Where the domain leaves out a family, the
  solver looks for a shift `P` (a multiple of every family's spacing,
  the smallest of the first four) with `f(x + P) = f(x)` checked as an
  identity (`fn.periodic-shift`); the families' points in one period are
  then the representatives whose one-sided limits are found, and the
  claim is the family (`x = \frac{\pi}{2} + \pi k` for `\tan x`, found at
  `\frac{\pi}{2}` only; `\sec x` at `\frac{\pi}{2}` and
  `\frac{3\pi}{2}`). A periodic `f` that is not constant (two values
  differ) has no limit at `\pm\infty` (`fn.periodic-no-limit`), so no
  horizontal or slant asymptote. No such shift: `asymptotes-periodic`
  (give an interval).
- **The certificate** (`incal.verify.asymptotes`) recomputes every limit
  numerically at 50 digits, and where a limit does not exist takes the
  verified limit of the steps (the witnesses of `lim.oscillates`); the
  claimed lines must be exactly the expected ones, a hole or an extra or
  missing line fails. A limit that the limit solver leaves to SymPy is a
  gap step, and the solution is `partial_steps`.
- The verifier's domain test requires every part of `f` to be real at a
  point (`\frac{x}{\sqrt{x^2-4}}` is not defined at 0, although
  `\frac{0}{2i} = 0`).

How P4.9c-4 meets these (range):

- **Values and images.** After the study of P4.9c-1 (the domain, `f'`,
  its zeros and the points where it is not defined, the sign chart): the
  values at the points of the domain that cut the chart or end it
  (`fn.range-values`, each `f(c)` worked out and tidied); the limits at
  the ends of the cells that are not in the domain, finite or `\pm\infty`
  (`fn.limit`, by the limit solver); the image of each cell, the open
  interval between its limits at the two ends, the smaller first
  (`fn.range-images`). The range is the union of the images and the
  values, merged into sorted intervals (`fn.range`).
- **The certificate** (`incal.verify.image`) builds the same union from
  its own sign chart and cut points (`incal.verify.chart`), its own
  values (every part of `f` real at `c`) and its own limits (50 digits,
  or a verified fact); the claimed set, merged, must have the same ends,
  each closed or open alike. Ends are compared exactly for rational
  numbers and quadratic surds, else to 50 digits (`numeric`).
  `fn.range-values` also checks that each point is in the interval `f`
  is given on; `fn.range-images` checks each cell and its image against
  the verifier's.
- **Periodic functions** (§2). Where the study finds infinitely many
  critical points on ℝ, the period is found (`fn.period`), `f(x + P) =
  f(x)` is checked as an identity (`fn.range-period`), and the range is
  found on `[0, P]`: it is the range on the whole domain. A function that
  does not repeat (`x + \sin x`) needs an interval
  (`analysis-periodic`).
- **A constant function** (`f(x) = 5`) takes its one value on its
  domain, which must not be empty (`fn.range-constant`).
- Values for the eye: a square root is cleared from a denominator
  (`-\frac{2(2 - \sqrt{2})}{\sqrt{2}} = 2 - 2\sqrt{2}`, `val.rationalize`),
  a verified step; the values of `extrema` gain it too.
- Not yet: critical points the equation solver does not find with steps
  (`\sqrt{x-1} + \sqrt{3-x}`, `\sec x`: `analysis-unverified`; some sums
  of absolute values, `|x-1| + |x+1|`: `critical-unsolved`), numerical
  critical points; a limit the range needs and cannot find:
  `range-limit-unsolved`.

How P4.9d-1 meets these (maximum and minimum in one variable, §5):

- **The closed-interval method.** After the domain, `f'` and the
  critical points (the study of P4.9c-1, without the sign chart): the
  values of `f` at the critical points and at the ends of the domain that
  belong to it (`opt.candidates`, each `f(c)` worked out and tidied), the
  limits at the ends that do not (`\pm\infty`, or a point the domain leaves
  out: `fn.limit`), and the largest (smallest) of them (`opt.maximum`,
  `opt.minimum`). When a limit is larger than every value, or infinite,
  there is no maximum (`\text{no maximum}`, with the limit that shows it).
  The answer lists every point where `f` takes the maximum
  (`x^3 - 3x` on `[-2, 2]`: `f(-1) = 2,\ f(2) = 2`).
- **The certificate** (`incal.verify.optimize`) uses the verifier's own
  images (`incal.verify.image`): on each cell of its sign chart of `f'`,
  `f` is continuous and strictly monotonic, so its values there are an
  open interval and it takes no largest value inside a cell. The largest
  of the values at the points that cut the chart or end the domain and
  of the limits at the open ends (each its own: 50 digits, or a verified
  fact) is the maximum if a value reaches it; the claim must list exactly
  the points with that value, or say there is none when only a limit
  reaches it. A wrong value, a point left out or added, or a maximum
  claimed where there is none fails.
- **Periodic functions.** Where the study finds infinitely many critical
  points on ℝ, as for the range: the period (`fn.period`),
  `f(x + P) = f(x)` checked (`opt.period`), the method on `[0, P]`, then
  the points as families `c + Pk` (`opt.periodic`; `P` is the family of
  `0`): `\sin x`: `\text{maximum: } f(\frac{\pi}{2} + 2\pi k) = 1`. The
  certificate checks the families on ℝ with a verified period fact
  (the period certificate checks `f(x + P) = f(x)` and that the shift
  keeps the domain): `f` takes on ℝ exactly its values on `[0, P]`, so
  each family must have the step `P` and stand for a point of `[0, P)`
  where `f` takes the maximum, each such point once. The range's
  periodic answer is now checked on ℝ the same way.
- Values for the eye: a product of square roots of rational numbers is
  written as one `c\sqrt{m}` (`\frac{\sqrt{2}\sqrt{\frac{1}{2}}}{2} =
  \frac{1}{2}`, `val.surd_product`), a verified step.
- Not yet (several variables: P4.9d-2, and constraints: P4.9d-3, below):
  a constant function (`analysis-constant`);
  a function with infinitely many critical points that does not repeat
  (`x + \sin x`: give an interval, `analysis-periodic`); critical points
  without steps (`e^x\sin x` on `[0, \pi]`: `analysis-unverified`); a limit
  the method needs and cannot find (`optimize-limit-unsolved`).

How P4.9d-2 meets these (several variables, §4 and §5):

- **Where.** A function of several variables is studied on all of ℝⁿ:
  `f` and the verifier's own first and second partial derivatives must be
  defined at every point, each condition a part needs holding for every
  real value by the sign its form shows (`x^2 + y^2 + 1 \ne 0`,
  `e^u > 0`; `incal.verify.several.defined_everywhere`). Otherwise the
  problem is refused (`analysis-domain-several`: `\ln x + y`, `|x| + y^2`,
  `x^{2/3} + y^2`). Then `f` is differentiable everywhere and its
  critical points are the solutions of `∇f = 0`. An interval is not
  taken for several variables.
- **Critical points.** `f` defined everywhere (`fn.domain-everywhere`),
  each partial derivative by the derivative solver with the other
  variables held constant (`fn.partial`, ∂-notation inside, written
  `f_{x}(x, y)`), the system `f_x = 0, f_y = 0` (`fn.gradient-zero`:
  the partials written out, `fn.gradient-written`, then the system
  solver's steps, ADR-0017 §6). A factor that is never 0 is divided out
  first (`-2xe^{-(x^2+y^2)} = 0` to `x = 0`, `fn.gradient-nonzero`,
  certified by the sign of its form). The answer is the system's
  solved form, with the points as the alternate form
  (`(x, y) \in \{(0, 0), (1, 1)\}`). The certificate reads the fact the
  verified chain files under `f_x = 0 and f_y = 0` (the written partials
  checked equal to the verifier's own); the points must be finitely many
  (`critical-infinite-several` otherwise: `x^2 + 2xy + y^2`).
- **The second-derivative test** (two variables): the second partial
  derivatives (`f_{xx}`, `f_{xy}`, `f_{yy}`), at each critical point their
  values and `D = f_{xx} f_{yy} - f_{xy}^2` (`opt.hessian`), the values of
  `f` at the maxima and minima (`opt.values`), and the claims
  (`opt.second-derivative-test`). The certificate takes the verifier's
  own Hessian at each critical point and signs its leading principal
  minors (Sylvester's criterion, any number of variables): every one
  positive, a local minimum; alternating from negative, a local maximum;
  the last one not 0 and neither, a saddle point. Each claim must list
  exactly the points with its verdict, with the values of `f`. When a
  minor is 0 the test does not decide and `extrema` is refused
  (`extrema-undecided-several`: `x^4 + y^4` at the origin). Three
  variables have critical points but not yet the test in steps
  (`analysis-not-yet`).
- **Maximum and minimum on ℝⁿ**, each only when proven:
  - *A line*: `f(t u) \to +\infty` (`-\infty`) as `t \to \infty` for a
    direction `u` of a fixed list (`(1, 0), (0, 1), (1, 1), (1, -1), …`;
    ten in three variables): `\text{no maximum}` (`opt.line`, the limit
    by the limit pipeline, `opt.maximum`). The certificate takes its own
    numerical limit along the same lines. This needs no critical point,
    so it comes first.
  - *A quadratic with a definite Hessian*: the verifier's own second
    partials are numbers and the Hessian is negative (positive) definite,
    so `f` is strictly concave (convex) and its one critical point gives
    the largest (smallest) value (`opt-maximum-quadratic`).
  - *A polynomial that grows in every direction*: the terms of the
    highest degree `2k` are `c_1 x_1^{2k} + … + c_n x_n^{2k}` with every
    `c_i` of one sign, so they are at least `c|p|^{2k}` and outgrow the
    rest, and `f \to \pm\infty` as `|p| \to \infty`. A continuous `f` then
    takes a smallest (largest) value, at a critical point: the best value
    at the critical points, at every point that takes it
    (`x^4 - 2x^2 + y^4`: `\text{minimum: } f(-1, 0) = -1,\ f(1, 0) = -1`;
    `opt-minimum-growth`). The verifier's reading of `f` as a polynomial
    is checked equal to `f`.
  - Otherwise the local maxima (minima) by the test, with the note
    `optimize-local-only` (`e^{-(x^2+y^2)}`: `\text{local maximum: }
    f(0, 0) = 1`), or `optimize-unclassified` when the test proves none
    (`\frac{1}{x^2+y^2+1}` has no minimum: it only approaches 0).
  A claim of no maximum where a proof shows one, a maximum where a line
  shows none, a wrong point, value or a point left out fails; a maximum
  no proof shows is `unknown`.
- Not yet: critical points whose system the system solver cannot solve
  with steps (`analysis-unverified`; `x^4 + y^4 - 4xy`, whose equation
  `x^9 - x = 0` leaves `x^6 + x^4 + x^2 + 1 = 0`, which the equation
  solver shows has no real root only with Sturm's theorem, in its
  numerical mode); infinitely many critical points (`\sin x + \cos y`);
  bounded functions whose extreme value is only approached.

How P4.9d-3 meets these (constraints, §4 and §5; `incal.verify.lagrange`):

- **Input.** Each equation after the function is a constraint
  (`xy,\ x+y=10`), written `g(x, y) = c` (`opt.constraint`): `g` is the
  side with the variables when the other side is free of them
  (`x^2 + y^2 = 1`), else the difference of the sides with `c = 0`
  (`y = x^2`: `g = y - x^2`). The functions are named `g`, `h`, … and the
  multipliers `\lambda`, `\mu`, skipping letters the problem uses. At
  most two constraints, fewer than the variables
  (`optimize-constraints-count`); two with one not linear are refused
  (`optimize-constraints-form`), and so are linear ones with dependent
  gradients (`optimize-constraints-dependent`). `f`, each `g` and their
  partial derivatives must be defined everywhere
  (`analysis-domain-several`). Under any other task, constraints are
  `route-analysis-extra`.
- **The candidates** (the theorem of Lagrange: where `f` takes a largest
  or smallest value on the constraint set `S`, even a local one, the
  gradients `∇g_j` are dependent or `∇f = λ_1 ∇g_1 + … + λ_m ∇g_m`):
  the partial derivatives of `f` and of each `g` (`fn.partial`); where the
  gradients are dependent, for linear constraints none, by their constant
  gradients and their exact rank (`opt.regular-constant`), and for one
  constraint the solutions of `∇g = 0, g = c` by the system solver
  (`opt.regular`, the fact under its key); the Lagrange system written out
  (`opt.written-out`) and solved by the system solver (`opt.lagrange`);
  then the candidates, the points of its solutions and the points where
  `∇g = 0` (`opt.lagrange-candidates`). The certificate builds its own
  list from the verified facts and its own partial derivatives.
- **Global claims, each only when proven** (`existence`); the answer is
  then the best value at the candidates, at every candidate that takes it:
  - *a closed and bounded constraint set*: the terms of the highest degree
    of `g - c` grow in every direction, or `g` is a quadratic with a
    definite Hessian, and a continuous `f` takes both extreme values on it
    (`opt-maximum-bounded`; `x^2 - y^2` on `x^2 + y^2 = 1`);
  - *`f` itself* falls (grows) without bound far out, a quadratic with a
    definite Hessian or a polynomial that grows in every direction, so it
    takes a largest (smallest) value on the closed set `S`
    (`opt-minimum-constraint-quadratic`; `x^2 + y^2` on `xy = 1`);
  - *the constraints solved*: linear ones, solved exactly by the verifier
    for `m` of the variables (`linear_restriction`), or one constraint
    `a u + B = 0` with a number `a \ne 0` and `B` a polynomial in the
    others, a graph with every point regular (`graph_restrictions`); `F`,
    `f` there as a function of the other variables, has a proof of its own
    (`opt.restrict`, multiplied out by `alg.expand`,
    `opt-maximum-restricted`; `xy` on `x + y = 10`: `f(x, 10 - x) = 10x -
    x^2`).
- **No maximum (minimum):** `f` along a line of linear constraints
  (`opt.line`; `xy` on `x + y = 10` has no minimum); along points of one
  constraint `A u + B = 0`, with polynomials `A` (not 0) and `B` in the
  other variables, solved as `u = -\frac{B}{A}` where `A \ne 0` and
  followed along a line of the others where `A` is not 0 (`opt.curve`,
  whose certificate checks that the points satisfy every constraint and
  the value of `f` there; `x + y` on `xy = 1`: `f(t, \frac{1}{t}) = t +
  \frac{1}{t} \to \infty`); the limit by the limit pipeline, checked by the
  verifier's own limit. Or no candidate at all, every point being regular
  (`opt-maximum-no-candidates`; `y` on `x^2 - y^2 = 1`).
- **Local claims** (two variables, one constraint, every point regular)
  when no proof above applies: the second partial derivatives of `f` and
  `g`, and at each solution `(x, y, λ)` the bordered Hessian `\det \bar H
  = 2 g_x g_y L_{xy} - g_x^2 L_{yy} - g_y^2 L_{xx}`, with `L = f - λ g`
  (`opt.bordered`): positive, a local maximum on `S`; negative, a local
  minimum. The answer has the note `optimize-local-only-constraint`
  (`x` on `x^2 - y^2 = 1`: `\text{local maximum: } f(-1, 0) = -1`). A
  determinant 0, or no point with the verdict asked for, is
  `optimize-unclassified`. The certificate takes its own determinant.
- **The solvers underneath** (P4.9d-3b): the cases method of the system
  solver also takes an unknown out by dividing by another that cannot be
  0 there (`\lambda y = 1` gives `y = \frac{1}{\lambda}`, as `y = 0` would
  read `0 = 1`) and splits on a single term with two or more unknowns
  (`0 = -2\lambda y`); a negative quotient is written `-\frac{1}{2\lambda}`;
  the rational-equation method takes a product of fractions as one
  fraction (`\frac{1}{x} \cdot \frac{1}{x}` has the denominator `x^2`).
- Not yet: two constraints with one not linear (the points where the
  gradients are dependent need the minors of the Jacobian); three or more
  constraints; inequality constraints (§4); local claims in three or more
  variables; a constraint set that is not bounded and not a graph or
  line along which `f` is shown unbounded (`x^2 + y^2` on `x^2 - y^2 = 1`
  has no maximum: `optimize-unclassified`).

How P4.9e meets these (applications, §6; `incal.verify.applications`):

- **The region.** The curves `y = f(x)` and `y = g(x)` (`g = 0`, the axis,
  for one curve) or `x = f(y)`, `x = g(y)`; the variable `t` is `x` or `y`.
  Where the curves meet is solved by the equation pipeline, with its steps
  (`app.intersections`, the fact filed under `f = g`). The ends are the
  bounds in order, else the first and last meeting point
  (`app-region-open` with fewer than two, `app-region-many` with
  infinitely many). With one line `t = c` (`y=\sqrt{x},\ y=0,\ x=4`; one
  curve and one line, `y=x^2,\ x=1`, with the axis) they are the line and
  the meeting point nearest to it, when the curves meet on one side of the
  line only, apart from the line itself (`app.ends`;
  `app-region-ambiguous` when they meet on both sides, as `y=x^2,\ y=4,\
  x=0`). The curves must be defined on all of `[a, b]`
  (`app-not-continuous`; interval arithmetic on their domain conditions,
  halving where a bound does not decide). Meeting points outside the
  bounds are set aside in a step (`app.inside`). With bounds, an equation
  that no rule solves (`e^x = x` on `[0, 1]`, or a curve and the axis of
  revolution) is not needed when interval arithmetic shows that the
  difference of its sides keeps one sign on `[a, b]` (`app.no-meeting`);
  curves that cross where no rule solves the equation (`\cos x = x`) are
  still `app-meet-unsolved`. Between consecutive cut
  points, a test point (the simplest rational in the cell) gives the sign
  of `f - g` (`app.upper`, its value worked out; `\approx` when it is not
  rational); a sign the verifier's own sign test cannot decide is
  `app-sign-undecided`.
- **Area** (`app.area`): `A = \sum \int_p^q (\text{upper} -
  \text{lower})\,dt`, one integral for each run of cells with the same upper
  curve; for one curve, the curve where it lies above the axis and minus
  the curve where it lies below.
- **Volume, disks and washers** (axis `y = c` for curves `y = f(x)`, or
  `x = c` for `x = g(y)`): the meeting points of each curve with the axis
  are solved too (`app.axis-meeting`) and cut the cells. On each cell the
  side of the axis comes from the sign of `\text{lower} - c` and `\text{upper}
  - c` at the test point (`app.side`, showing the radii): above, `R =
  \text{upper} - c` and `r = \text{lower} - c`; below, `R = c -
  \text{lower}`, `r = c - \text{upper}`; a near edge on the axis gives a
  disk (`r` left out). A cell with the axis strictly between the curves
  is `app-axis-crosses`. `V = \sum \pi \int_p^q (R^2 - r^2)\,dt`
  (`app.washers`; `app-disks` when every cross-section is a disk).
- **Volume, shells** (axis `x = c` for curves `y = f(x)`, or `y = c` for
  `x = g(y)`): the axis must not lie strictly between the ends
  (`app-axis-crosses`); `\rho = t - c` (axis on the left) or `c - t`, and
  `V = \sum 2\pi \int_p^q \rho\,h\,dt` with `h` the upper minus the lower curve
  (`app.shells`). The method is the teacher's pick of §6, not a choice.
- **Arc length** (one curve, bounds required by the router): `dy/dx` by the
  derivative solver, its steps verified (`app.slope`). The curve must be
  defined on all of `[a, b]`, its slope on the open interval: the slope may
  be infinite at an end (`\sqrt{x}` at 0, a semicircle at `\pm 1`), and the
  integral is then improper (worked out by the definite-integral pipeline,
  with its limits). Each condition `d \ne 0` (`d > 0`) of the slope's
  domain holds on `[a, b]`, or else on its middle part and, near each end
  where `d` is 0 exactly, `d'` has one sign on a short piece (rising from
  the left end, falling to the right one, for `d > 0`): by the mean value
  theorem `d` is 0 on that piece only at the end. Roots and powers are
  taken off first (`2\sqrt{x} \ne 0` when `x \ne 0`). Otherwise
  `app-not-smooth` (`\sqrt[3]{x}` on `[-1, 1]`, `|x|`).
  `L = \int_a^b \sqrt{1 + (dy/dx)^2}\,dt` (`app.length`). Under the root: when the slope is a sum `a + b` with `ab =
  -\frac{1}{4}` (as in the textbook curves `\frac{x^2}{2} - \frac{\ln x}{4}` and
  `\frac{x^3}{6} + \frac{1}{2x}`), `1 + (a + b)^2 = (a - b)^2` (`app.square`);
  otherwise the expression is simplified (`app.radicand`; `1 + \tan^2 x =
  \sec^2 x`), over one denominator when it has fractions in `t`
  (`1 + \frac{x^2}{1 - x^2} = \frac{1}{1 - x^2}`), and the root of a fraction
  split, `\sqrt{\frac{p}{q}} = \frac{\sqrt{p}}{\sqrt{q}}` (`app.root-fraction`;
  the semicircle then has the steps of `\int \frac{dx}{\sqrt{1 - x^2}}`);
  then `\sqrt{u^2} = u` (or `-u`) when interval arithmetic shows
  `u > 0` (`u < 0`) on all of `[a, b]` (`app.root-square`).
- **The integrals** are worked out by the definite-integral pipeline
  (`app.integral`, its steps under the step; the oracle's gap closer when
  rules are missing), then the sum tidied. An integral an engine answers
  without steps is a `gap` step naming it (`app-integral-engine`) and makes
  the solution `partial_steps`. An integral that nothing works out (`\sin
  x` on `[0, \pi]`; without the oracle, any the rules do not do) is worked
  out numerically with the rest of the expression, in one step
  (`app.numeric`), and the answer is the decimal, `L \approx 3.8202`.
- **Certificates.** The meeting and axis facts by their filed solutions.
  The set-up (`app.area`, `app.washers`, `app.shells`, `app.length`) is
  read against the verifier's own reading of the region: its own ends,
  cut points and cells from the verified facts, its own sign of `f - g`
  (and of `f - c`, `g - c`) on each cell, and its own integrand there
  (`\text{upper} - \text{lower}`; `\pi(R^2 - r^2)` with its own radii; `2\pi
  \rho h`; `\sqrt{1 + f'^2}` with its own `f'`). The pieces must follow one
  another from `a` to `b` over whole cells, and each piece's integrand must
  equal the verifier's on its cells (sampled inside the cell); then the
  set-up's value is compared with mpmath quadrature over the cells. The
  slope is compared with the verifier's own derivative on `[a, b]`; a
  rewriting under the integral (`app.square`, `app.radicand`,
  `app.root-square`, `app.root-fraction`) must keep the integrals and their
  bounds and give an integrand equal to the old one on the interval (so
  `\sqrt{(x - 1)^2} = x - 1` fails on `[0, 3]`). The ends of a region closed
  by one line are the verifier's own (`app.ends`), from the filed meeting
  points; a claim that an equation has no solution on `[a, b]`
  (`app.no-meeting`, `d > 0` or `d < 0`) is checked by the verifier's own
  interval arithmetic on the difference of the sides, which also lets its
  own cells do without that equation's solutions. The answer `A = v` needs
  a chain of verified steps from the set-up to `v`, and `v` must equal the
  quadrature (30 digits; when an integrand is infinite at an end, to twice
  mpmath's error estimates, each below `10^{-10}`). A decimal, `app.numeric`
  and the answer `A \approx d`, is checked by the verifier's own quadrature,
  with its error estimate (below `10^{-10}`): every value within the error
  must round to `d`.
  A wrong upper curve, a missing split, a wrong end, a radius measured from
  the wrong axis or a length without the `1` fails.
- **The solvers underneath:** `definite_outcome` in `incal.pipeline` runs a
  definite integral through the same pipeline as the `integrate` task
  (native rules, the oracle's gap closer, the retry with the oracle).
- Not yet: three or more curves; curves that cross where no rule solves the
  equation (`\cos x = x` on `[0, 1]`: the region would be cut at a
  numerical point); an axis through the region (the solid of a region on
  both sides); a slope infinite inside the interval (`\sqrt[3]{x}` on
  `[-1, 1]`); surfaces of revolution.

How P4.9f meets these (identity proofs, §7; `incal.verify.trig`,
`incal.verify.identities`, `incal.solvers.identity`):

- **The certificate.** With `w` the largest angle of which every angle is a
  whole multiple (`x = mw`), shifted by a multiple of `\frac{\pi}{2}` in a
  sine or cosine (of `\frac{\pi}{4}` in a tangent: the values of the shift
  are rational), `\sin kw` and `\cos kw` are rational functions of
  `t = \tan\frac{w}{2}`, from `(1 + it)^{2k} / (1 + t^2)^k`. Each side is
  read into one reduced rational function (degree at most 400). Each side
  agrees with its function wherever it is defined, the domain is open, and
  the isolated points where `t` is undefined follow by continuity: equal
  functions prove `L \equiv R` on the common domain, and different ones
  differ at all but finitely many `t`, so the equation is not an identity.
- **The steps.** A rewrite `a = b` gets the same certificate where both are
  in the class, the usual check elsewhere (exact rational points, 50-digit
  points, the oracle); a step between numbers compares exact values in
  `\mathbb{Q}(\sqrt{2}, \sqrt{3})`. A group (one side rewritten, `L - R`
  brought to 0) holds by its verified children, which must lead from its
  left side to its right side.
- **The answer.** `L \equiv R` must name the problem's two sides. It holds
  by the certificate of `L` and `R` themselves; outside the class, by the
  proof: one chain from one side to the other, two chains that end at the
  same form, or `L - R` brought to 0, every step verified.
  `L \not\equiv R;\ \text{counterexample: } x = x_0,\ a \neq b` needs
  both sides defined at `x_0` with the values `a` and `b`, and `a \neq b`:
  exact at the multiples of `\frac{\pi}{12}`, else by interval arithmetic
  (`numeric`). An identity claimed for sides the certificate tells apart
  fails, and so does a counterexample to an identity; a wrong step, a
  chain that stops short of the other side, a wrong value or a side
  undefined at the point fails too.
- **The search.** Each side is rewritten by stages in a fixed order: exact
  values (`id.values`); the reduction formulas for shifts by quarter turns
  and sign changes (`id.reduction`); the sum formulas with exact values of
  the shift (`id.shift`); the Pythagorean identities `\sin^2 + \cos^2 = 1`,
  `1 + \tan^2 = \sec^2`, `1 + \cot^2 = \csc^2` in each of their forms
  (`id.pythagorean`); sines and cosines (`id.sin-cos`); multiple angles
  down to the smallest one (`id.double-angle`, in the form of
  `\cos 2u` that suits the side; `id.sum-angle` for odd multiples); a
  fraction cleared of the fractions inside it (`id.clear`); one fraction
  (`id.one-fraction`); then rounds of multiplying out (the numerator, or
  both parts: `id.expand`), factoring (a common factor or a difference of
  squares, only where a factor then cancels or a Pythagorean sum appears:
  `id.factor`) and cancelling (`id.cancel`). The last branches multiply by
  a conjugate (`id.conjugate`) or keep one function (`id.substitute`,
  `\sin^2 = 1 - \cos^2`). The two sides meet at a form both reach (the
  same once tidied, or once a fraction over a number is split:
  `\frac{\sqrt{2}\sin x + \sqrt{2}\cos x}{2}` and
  `\frac{\sqrt{2}\sin x}{2} + \frac{\sqrt{2}\cos x}{2}`, joined by a step). The meeting with the fewest steps wins; a regrouping
  step counts as two, and two chains cost two more than one. The chain
  starts from the side that needs more moves and reads the other side's
  moves backwards (each rule has a message for both directions). When the
  other side needs more than two moves, both sides are shown rewritten to
  the common form. A double-angle formula proved by citing itself is
  redone through the sum formulas.
- **The last resort** (`id.difference`): `L - R` in sines and cosines of
  the smallest angle, as one fraction; its numerator multiplied out exactly
  as a polynomial in `s = \sin w` and `c = \cos w`, and every `s^2`
  replaced by `1 - c^2`. What is left, `p(c) + s\,q(c)`, is 0 for every `w`
  only when `p = q = 0`: for an identity in the class the numerator
  expands to 0, and for anything else it fails. It reads rational
  coefficients, powers up to 12 and at most 200 terms; past these limits,
  or when the stages before it leave another form, it gives up
  (`id-not-proved`), never with a wrong answer.
- **Counterexamples** (`id.counterexample`): the angles `0`,
  `\frac{\pi}{2}`, `\frac{\pi}{4}`, `\frac{\pi}{6}`, `\frac{\pi}{3}`,
  `\pi`, `\frac{3\pi}{4}`, … in order (the first where both values are
  rational wins, else the first where they are exact), then
  `x = 1, 2, -1, 3`, with the values left exact (`\sin 1`) and told apart
  by interval arithmetic. The steps show each side's value at the point.
- The conclusion (`id.proved`) says that the identity holds wherever both
  sides are defined, and which method was used: one chain, both sides to
  one form, or the difference of the sides.
- Not yet: hyperbolic, exponential and logarithmic identities
  (`\cosh^2 x - \sinh^2 x = 1`, `\ln x^2 = 2\ln x`: `id-not-proved`, and
  never a counterexample that is not one); sum-to-product formulas as named
  steps (such identities are proved by the difference of the sides);
  shifts by `\frac{\pi}{6}` or `\frac{\pi}{3}` inside sines and cosines
  (proved with steps checked numerically: their values are not rational);
  identities in two variables (`route-prove-variables`).

How P4.9g meets these (corpora, gates and the claim checker,
`incal.corpus_claims`):

- Four corpora, written in-house, whose references come from SymPy alone
  (`tools/analysis_corpus_check.py`, §8): the analysis corpus (142
  problems on the eleven tasks of §1, critical points and local extrema
  also in two variables), the optimization corpus (36: one variable on an
  interval or its domain, several variables, constraints), the
  applications corpus (37: areas, volumes, arc lengths; each also with its
  value to 40 digits by mpmath's quadrature) and the identities corpus (38:
  30 identities and 8 false ones). Each corpus has a description in
  `engine/tests/corpora/` (provenance, contents, how the references were
  obtained, limits). Every problem has a `full_steps` gate. 117 of the 253
  inputs also appear in the unit tests, written while the methods were
  built: the corpora are regression gates whose references incal did not
  choose, not problems incal has never seen.
- The tool computes every reference by the conventions of this ADR, not by
  incal's: SymPy's `continuous_domain`, `function_range`, `periodicity`,
  `solveset`, `limit`, `integrate` and `hessian`, the sign of `f'` and
  `f''` read at points inside each cell at 50 digits. It confirms each one
  with numbers and stores no reference it cannot confirm. Making the
  corpora found three places where SymPy's answer is not ADR-0018's:
  `periodicity` answers `2\pi` for `\sin^2 x` (the tool divides by primes
  while the result is still a period), `continuous_domain` answers ℝ for
  `x^{2/3}` (the tool checks that `f` is real inside the domain and stores
  no reference) and a closed-form arc length needs a positive variable to
  take the root of a square.
- `--check-answers` for the families `analysis`, `optimization`,
  `application` and `identity` reads the answer and the reference with one
  reader, by the phrases of `incal.ir.claims.PHRASES`, and compares them
  claim by claim and by mathematics (`incal.corpus_claims`): intervals by
  their ends (shown equal by the verifier) and brackets, points and values
  coordinate by coordinate, families of points by their solutions with
  `k ∈ ℤ`, a domain or a range as a set, critical points as solutions, an
  exact application value by the verifier or within `10^{-30}` of
  `oracle_value`, a decimal within half a unit of its last digit, an
  identity by its relation and its sides, and a counterexample recomputed
  at 50 digits. A reference changed on purpose (an end moved or closed,
  parts swapped, a point, a value or a family's step changed, a
  counterexample that is not one) fails the check; 74 such changes, every
  third reference of the four corpora, were all caught.
- The CI job `analysis` runs the four corpora with `--check-answers
  --no-unknown-steps`, p95 under 2 s (4 s for the applications, which
  integrate), under two hash seeds, and the reference tool's `--check`.
  No answer of these corpora uses an answer engine (the fingerprints are
  the same with `INCAL_ORACLE_ENGINES=none`), so the job installs none and
  runs with the portfolio turned off: an answer that came to depend on one
  would fail the gate.
- Results (2026-12-23): 253 of 253 problems with full steps, 0 failed or
  unchecked steps, every answer equal to its reference; p95 459 ms
  (analysis), 780 ms (optimization), 1486 ms (applications), 659 ms
  (identities) with 3 jobs. Not in the corpora, and why: `|\sin x|`'s
  period (`analysis-unverified`: no smaller period shown), the arc length
  of `\ln x` on `[1, 2]` (partial steps), rational powers of `x` (no
  SymPy reference).

Statuses: `passed` when every fact is exact; `numeric` when a fact rests on
interval arithmetic, a numerical limit or quadrature. A numerical
critical point (ADR-0017 §7) gives values `f(c) \approx v` certified by
interval arithmetic on the root's interval; a range with such an end is
not given in P4.9.

### 5. Optimization (one and several variables; confirmed 2026-12-22)
- **One variable:** on an interval or on the domain, by the closed-interval
  method: the critical points, the ends (values, or limits at open and
  infinite ends), then the largest and smallest. When the values approach a
  bound that is not attained, the answer says `\text{no maximum}`.
- **Several variables:** the gradient set to 0 (solved by the system
  solver, ADR-0017 §6), the Hessian test at each critical point.
- **Constraints:** Lagrange multipliers, `∇f = λ∇g` with `g = c` (one
  multiplier per constraint), solved by the system solver; the candidates'
  values compared under the global certificates of §4.
- **Global or local:** the answer is a global maximum (minimum) only when
  §4 proves it; otherwise it gives the local ones and says so.

### 6. Applications (axis written `\text{about } …`; confirmed 2026-12-22)
- **Area:** the intersections (the equation solver), which curve is on top
  on each piece (a sign chart of the difference), one integral per piece.
- **Volume:** about any line `y = c` or `x = c`, the region on one side of
  it (`app-axis-crosses` otherwise). The method is the teacher's pick:
  disks or washers when the axis is parallel to the variable of the
  region's description (`y = f(x)` about a horizontal line), shells
  otherwise.
- **Arc length:** `L = \int_a^b \sqrt{1 + f'(x)^2}\,dx`, simplified before
  integrating.
- **No closed form** (amended 2026-12-22, by the request to fix the P4.9e
  follow-ups): an integral of an area, a volume or an arc length that no
  rule and no engine works out is worked out numerically, and the answer
  is a decimal, `L \approx 3.8202` (4 decimal places, or more for 4
  significant digits, as for the numerical roots of ADR-0017 §7). This
  replaces "an integral without a closed form is not answered in P4.9".

### 7. Identity proofs (one side, with fallbacks; confirmed 2026-12-22)
The proof starts from the more complicated side and rewrites it into the
other with named identities (Pythagorean, reciprocal and quotient, double
and half angle, sum and difference, factoring, common denominators), found
by a search toward the other side. If no chain is found within the budget,
both sides are rewritten to a common form; as a last resort, `L - R` is
written in sines and cosines over a common denominator and reduced to 0
with `\sin^2 + \cos^2 = 1`, a method that always succeeds for these
identities (within limits on powers and terms; amended 2026-12-23, see
"How P4.9f meets these" in §4). The solution says which method it used. A false identity is
answered `L \not\equiv R` with a counterexample.

### 8. Defaults (technical, following Stewart's *Calculus*)
- Monotonicity and concavity are stated on open intervals; local extrema
  only at interior points of the domain (a domain end can be a maximum or
  minimum in `maximize`/`minimize`); critical points include the points of
  the domain where `f'` is undefined; an inflection point is a point of
  the domain where `f` is continuous and the concavity changes.
- Local extrema use the first-derivative test (a sign chart, which also
  gives monotonicity and works when `f''(c) = 0`).
- SymPy (`calculus.util`: `continuous_domain`, `function_range`,
  `periodicity`, `stationary_points`, `maximum`, `minimum`; `integrate`)
  gives the corpus references and test expectations. At run time an answer
  without steps is given only where the claim certificate verifies it from
  facts the verifier computes itself.

## Consequences
- One new IR node (`Claim`) and a `parts` hint, with the phrase table in
  `incal.ir.claims` (shared by the printers and the corpus checks); the
  lexer reads `\text{…}` as one token, and the parser `\text{about }` and
  `\equiv`. No schema change.
- The verifier grows a fact store and claim certificates
  (`incal.verify.analysis`), and a trigonometric certificate
  (`incal.verify.trig`), both without SymPy. A claim is never accepted on
  the solver's word: the solution states every fact it uses, and the
  verifier checks each fact and each inference.
- Rule families `fn.*`, `opt.*`, `app.*`, `id.*`; messages in
  `analysis.ftl`, `optimization.ftl`, `applications.ftl`, `identities.ftl`.
- Limits of P4.9 (the "not yet" list): parameters; regions with three or
  more curves; inequality constraints in several variables; an
  all-properties overview; parametric and polar curves; a range with a
  numerical end; identities that are not trigonometric, or in two
  variables. (An area, volume or arc length without a closed form is
  answered numerically since the §6 amendment.)
- Work packages: P4.9a contracts; P4.9b domain, intercepts, parity, period;
  P4.9c the derivative-based properties, asymptotes and range; P4.9d
  optimization; P4.9e applications; P4.9f identity proofs; P4.9g corpora,
  gates and docs.
