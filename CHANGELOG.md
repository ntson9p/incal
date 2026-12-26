# Changelog

All changes to the public contract (docs/09 §1.3: the `/v1/` API in
`service/contract/openapi.json` and the solution document
`incal.solution/1` in `service/contract/solution.schema.json`) are listed
here, with the engine's notable changes. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/); versions follow
[Semantic Versioning](https://semver.org/) for the contract (a new major
version is a new `/vN/` and `incal.solution/N`).

## [Unreleased] — Phase 5, on the branch `phase-5`

Sums and series ([ADR-0019](docs/adr/0019-sums-and-series.md)), differential
equations ([ADR-0020](docs/adr/0020-differential-equations.md)), and integral
transforms and Fourier series ([ADR-0021](docs/adr/0021-integral-transforms.md),
[ADR-0022](docs/adr/0022-fourier-z-and-mellin.md)). These are
additions to `incal.solution/1`: tasks, rule ids, message keys and error
keys are open sets. The schema gets one optional field, `answer.values`.

### Added

- Contracts for differential equations (P5.9). The parser reads
  `y''+4y=\sin x,\ y(0)=1`, `\frac{d^2y}{dx^2}`, `dy/dx`, `\ddot{x}`, `y^{(4)}`,
  differentials (`x\,dy = y\,dx`), derivatives of an expression
  (`\frac{d}{dx}(xy) = x`), starting values, conditions and systems of two
  equations. New assumptions: `differential-form`, `derivative-order` and
  `value-product`, each with its other reading. What will not be supported has a
  message of its own (`route-ode-…`).
- Differential equations of the first order with full steps (P5.10): direct
  integration, separable, linear, exact (also with an integrating factor), Bernoulli,
  homogeneous, `u = ax+by+c`, Riccati, Clairaut, and equations of degree 2 in `y'`. The
  answer is `y = …` when that is simple, else a relation, and lists the solutions that a
  division loses: `y' = y^2` gives `y = -\frac{1}{x+C}` or `y = 0`. With a starting value it
  has the largest interval on which it holds as a condition; when more than one solution
  has the value, a note says so. New error keys: `ode-no-formula`,
  `ode-values-not-used`, `ode-values-apart`, `ode-start-singular`. New note keys:
  `ode-one-constant`, `ode-any-constant`, `ode-several-solutions`, `ode-start-at-edge`.
- Differential equations of the second and higher order with full steps (P5.11):
  `y^{(n)} = f(x)`, constant coefficients (characteristic equation, unknown
  coefficients, variation of parameters), Cauchy–Euler, equations that are a derivative
  as they stand, equations without `y` or without `x`, and linear equations with one
  solution that is easy to see. Starting values, and values at two places, which can
  leave a constant open or contradict each other (`y \in \varnothing`). Letters with
  their conditions: `my'' + ky = 0` is answered for `\frac{k}{m} > 0`, and
  `y'' + 2\gamma y' + \omega^2y = 0,\ \omega > \gamma,\ \gamma > 0` needs none. New rule ids
  `ode.*`; `ode-order-not-yet` is gone.
- Systems of two linear differential equations for two functions with full steps (P5.12):
  `x' = x + y,\ y' = 4x + y`, also of a higher order (`x'' = -2x + y,\ y'' = x - 2y`), with more
  than one derivative in an equation (`x' + y' = 2x,\ x' - y' = 2y`), with letters, and with
  starting values or values at two places. The answer is
  `x = C_1\cos t + C_2\sin t \text{ and } y = C_2\cos t - C_1\sin t`, or
  `(x, y) \in \varnothing`. New rule ids `ode.system-*` and `ode.start-bars`; new error keys
  `ode-system-nonlinear`, `ode-system-dependent` and `ode-system-free`;
  `ode-system-not-yet` is gone.
- Differential equations whose solution has an integral without a closed form (P5.13):
  `y' + y\cos x = \sqrt{x},\ y(0) = 1` gives
  `y = e^{-\sin x}\left(1 + \int_0^x \sqrt{t}\,e^{\sin t}\,dt\right)`. This is the last resort,
  when there is no simpler formula; a note says it (`ode-open-integral`,
  `ode-open-integrals`). Next to such an answer the new optional field `answer.values` lists
  decimal values of the solution with the given starting values (`y(1) \approx 0.9388`),
  each one confirmed by a second computation. New rule ids `ode.open` and `ode.values`.
- Power series solutions of differential equations with full steps (P5.13), when there is no
  formula. `y'' = xy` gives
  `y = C_1\sum_{k=0}^{\infty} \frac{x^{3k}}{3^k k!\prod_{j=1}^{k}(3j-1)} + C_2\sum_{k=0}^{\infty}
  \frac{x^{3k+1}}{3^k k!\prod_{j=1}^{k}(3j+1)}`; without a simple general term the answer has the
  first terms, with `O(x^6)`. About a place where the factor of `y''` is 0 the method of
  Frobenius is used, also with a logarithm. Equations that are not linear
  (`y' = \sin(xy)`), and systems of two equations with starting values
  (`x' = x - xy,\ y' = xy - y,\ x(0) = 2,\ y(0) = 1`), get first terms. With starting values,
  `answer.values` has decimal values. New rule ids `ode.series-*`, `ode.frobenius-*`,
  `ode.general-about`, `ode.sum-about` and `ode.terms-*`; new note keys `ode-first-terms`,
  `ode-constants-mean` and `ode-named-*`. The named functions (Airy, Bessel, Legendre,
  Hermite, Kummer) are said in a note only.
- Systems of two equations in which a function stays at its starting value have a formula
  (P5.13): `x' = x - xy,\ y' = xy - y,\ x(0) = 2,\ y(0) = 0` gives `x = 2e^t` and `y = 0`. New
  rule ids `ode.system-rest`, `ode.system-rest-one` and `ode.system-solve-values`.
- Linear equations whose characteristic equation has no simple roots (P5.13): `y''' + y' + y = 0`
  gives `y \approx C_1e^{-0.6823x} + e^{0.3412x}(C_2\cos 1.1615x + C_3\sin 1.1615x)`, with more
  digits in `alt_forms`. New rule ids `ode.roots-about` and `ode.start-constants-about`, note key
  `ode-decimal-roots`.
- New tasks `euler`, `improved_euler` and `runge_kutta` (P5.13): Euler's method, the improved Euler
  method (Heun) and the classical Runge–Kutta method for `y'=x+y,\ y(0)=1,\ h=0.1,\ y(0.5)`, with
  the first steps written out, a table of all steps, and a note with the value of the
  solution itself. New rule ids `num.ode_*`; new error keys `ode-table-*` and
  `route-ode-table-*`.
- More differential equations with a formula (P5.13): by a new variable
  (`4xy'' + 2y' + y = 0` gives `C_1\cos\sqrt{x} + C_2\sin\sqrt{x}`), by a new function
  (`y'' - 4xy' + (4x^2-1)y = 0`), with two solutions that contain a polynomial
  (`xy'' - 2y' + xy = 0`, `x^2y'' + x^2y' - 2y = 0`), by `v = \frac{y'}{y}`
  (`xyy'' - x(y')^2 = yy'`), a hanging chain (`yy'' = 1 + (y')^2` gives a `\cosh`), and
  `y'' = (1+(y')^2)^{3/2}`. Letters in repeated roots, `y''' + 3ay'' + 3a^2y' + a^3y = e^x`. New rule
  ids `ode.new-variable`, `ode.new-function`, `ode.known-pair` and `ode.both-signs`.
- `\frac{x}{\sqrt{C-x^2}}` instead of `\sqrt{-\frac{x^2}{x^2-C}}` in the answers of
  differential equations: a square in front of a root comes out of it when both signs are
  solutions (P5.13).
- Integrals (P5.13): `\int \frac{px+q}{(ax^2+bx+c)^n}\,dx` with steps for every `a`,
  `b`, `c` for which the denominator has no zero, and `u = \sqrt{x}` also for powers such as
  `x^{3/2}`. Conditions such as
  `a \ne 0` are said for letters only, not for numbers such as `\sqrt{2}`.
- The checks of the steps of differential equations are stricter (P5.13). A step could name the
  value of `y'(0)` as the one of `y(0)`, and a formula could have the wrong sign after the
  starting values were put in.
- A constant is a solution only when every root and logarithm of the equation is real there
  (P5.13). `y' = y\sqrt{y-c^2}` had `y = 0` in its answer, although `\sqrt{-c^2}` is not real, and
  for the same reason `y' = y\sqrt{y-1}` had no formula. Now it has
  `y = \tan^2\left(\frac{x}{2} + C\right) + 1` or `y = 1`.
- Conditions of an answer are shortened when a constant is put in (P5.13):
  `\tan\left(\frac{x}{2}\right) \ge 0`, not `\tan\left(\frac{x}{2} + 0\right) \ge 0`.
- Numbers with one square root in series (P5.13): `\frac{4 + 7\sqrt{2}}{8}`, not
  `\frac{7 + 2\sqrt{2}}{4\sqrt{2}}`.
- Five corpora with 480 problems on differential equations, written by an agent that had not
  seen incal, and a CI job `odes` that runs them with references by numbers (P5.14). At first
  461 had full steps, and four of these answers were wrong or not complete; now all 480 are
  solved, and no answer disagrees with its reference
  ([ode_v1.md](engine/tests/corpora/ode_v1.md)).
- Names with an index in letters (P5.14): `\frac{dT}{dt} = -k(T-T_a)`, `V_{max}`, `T_{\text{env}}`.
  `E_0` is a letter unless brackets follow, `i` is the function in `L\frac{di}{dt} + Ri = 12`,
  `EIy^{(4)} = w` is an equation for `y`, and starting values can follow a system in `cases`.
- Equations in which `y'` is not alone (P5.14): `(y')^3 - x^2y' = 0`, `(y'-3)(y'+e^x) = 0` (each
  factor gives an equation of its own, message key `ode-slopes-factors`), `y = xy' - \sqrt{y'}`, and
  with the slope as a parameter, for which the answer has a new form:
  `\left(x = 2p + \frac{C}{p^2} \text{ and } y = p^2 + \frac{2C}{p}\right) \text{ or } y = 0` for
  `y = 2xy' - 3(y')^2`. New rule ids `ode.parameter`, `ode.parameter-turned`,
  `ode.parameter-back`, `ode.parameter-lines` and `ode.values-for`, note key `ode-with-parameter`.
- More equations of the first order with a formula (P5.14): the integrating factors `x^ay^b` and
  `\frac{1}{x^2+y^2}`, and a combination of `x` and `y` as the new unknown, such as `u = e^y`,
  `u = xy` and `u = x^2+y^2`. New rule id `ode.own-root`.
- More equations of a higher order with a formula (P5.14): `(y'')^2 = 1 + (y')^2`,
  `y''' = (y'')^2`, `yy'' - (y')^2 = y^2\ln y` by `u = \ln y`, `yy'' - (y')^2 = ky^m` with all the
  forms of its solutions (message keys `ode-both-signs-two`, `ode-both-signs-none` and
  `ode-together-flat`), `y'' + \lambda e^y = 0` with a letter (for `\lambda > 0`), and values with
  letters at two places
  (`\frac{d}{dr}\left(r\frac{dT}{dr}\right) = 0,\ T(a) = T_1,\ T(b) = T_2`). New rule id `ode.turn`.
- New rules for integrals: `int.one_root` (`\int\sqrt{\frac{1-x}{1+x}}\,dx`), `int.fourth_powers`, and
  powers of `\lvert x\rvert` (P5.14).
- `x_1' = x_2` is a derivative in `t`, like `x'`; `x'(t) = y(t),\ y'(t) = -x(t)` is printed with
  primes for both functions (P5.12).
- A root of a root in the answers of differential equations and recurrences is written in its
  short form (P5.12): `\frac{\sqrt{5} - 1}{2}` for `y^{(4)} + 3y'' + y = 0`, `\sqrt{2 + \sqrt{2}}` for
  `y^{(4)} - 4y'' + 2y = 0`.
- Linear equations of the first order on an interval where the factor of `y'` is not 0
  (P5.11): `(1-x^2)y' - xy = 1` for `-1 < x < 1`. A value of the slope, `y'(0) = 2`, is used.
- Integrals with a fraction or an exponential inside a denominator have full steps in
  more cases (P5.11): `int.clear_fractions`, `int.clear_exponential`,
  `int.divide_exponential`.
- Equations with a letter below a root: `\sqrt{a}x = b,\ x` had no answer (P5.11).
- Letters in equations and differential equations: a condition such as `a \ne -1` also
  covers its powers when they are multiplied out (`a^2 + 2a + 1`), and
  `y' = \frac{x}{\sqrt{c - x^2}}` is checked for numbers `c` for which it has values. Both had
  no answer (P5.11).
- Integrals of functions that have values only far from 0, `\int \frac{1}{u\sqrt{2u-9}}\,du`,
  are verified; the check had found too few places (P5.11).
- A constant that has the given values is recognised as the solution, also when the
  equation has no formula: `y'' + \sin y = 0,\ y(0) = \pi,\ y'(0) = 0` gives `y = \pi` (P5.11).
- Greek letters with a number as index are letters, `\omega_0`; they were
  `parse-unsupported-subscript` (P5.11).
- A check for answers of differential equations: that they solve the equation, have
  the given values, and leave no solution out (`y = 0` for `y' = y^2`). It asks no
  engine.
- Two answers that differ in one sign print as one, `y = \pm \sqrt{x}` (so far
  only for differential equations).
- Contracts for sums, products and series (P5.0). The parser reads
  `\sum_{k=1}^{n} k^2`, `\sum_{n \ge 1} \frac{1}{n^2}`, `\prod`, `n!` and
  `\binom{n}{k}`. An input that could be read in two ways is refused with
  a hint: `\sum_{k=1}^{n} k^2 + k` (`parse-sum-scope`), `2^n!`
  (`parse-factorial-scope`).
- The tasks `convergence`, `taylor` and `series`. What has no solver yet
  (now only an infinite product with a letter besides the index) answers
  `unsolved` with `series-not-yet`.
- Limits, derivatives, integrals and equations take factorials and
  binomials of numbers, and limits also of the variable
  (`\lim_{n\to\infty} \frac{n!}{n^n} = 0`, `answer_only`). The variable is
  then a whole number, so only `n \to \infty` is accepted
  (`route-sequence-limit`).
- Finite sums with full steps (P5.1): sums of powers, geometric sums, a
  polynomial times `q^k`, and telescoping sums (partial fractions,
  logarithms, roots, factorials, binomial coefficients, `\sin(kx)`), with
  the condition on the bounds. Each step is proven for every whole number
  in the bounds, or compared with 50 digits where roots, logarithms or `e`
  occur. A sum of numbers without a formula is answered as a decimal. New
  error keys: `sum-no-formula`, `sum-too-long`, and `sum-undefined-term` for
  a sum with a term that has no value (`\sum_{k=0}^{n} \frac{1}{k}`).
- Finite products with full steps (P5.1): constants, powers, factorials,
  products of odd or even numbers, telescoping products
  (`\prod_{k=2}^{n} (1 - \frac{1}{k^2}) = \frac{n+1}{2n}`), and products
  that double an angle or an exponent (`\prod_{k=0}^{n} \cos(2^k x)`). New
  error keys: `product-no-formula`, `product-too-long`,
  `product-undefined-factor`.
- Sums with `\binom{n}{k}` (P5.1): the binomial theorem, also with terms
  missing at an end, a polynomial or `\frac{1}{k+1}` in front, and
  Vandermonde's identity. Since P5.7 most of them are proven (see below); the
  others are compared at 30 values of `n` (`verification.status` is `numeric`).
- More sums with full steps (P5.1): sines and cosines, also with a sign, a
  power or a polynomial in front (`\sum_{k=1}^{n} k\cos(kx)`), products of
  tangents, `\arctan\frac{1}{k^2+k+1}`, roots of squares, fractions in
  `2^k`, absolute values, sums from `-n` to `n`, half a row or every other
  term of a row of `\binom{n}{k}`, and `\prod_{k=1}^{n-1}
  \sin\frac{k\pi}{n}`.
- Convergence of series of numbers with full steps (P5.2), for `auto` and
  `convergence`: `\text{converges absolutely}`, `\text{converges
  conditionally}` or `\text{diverges}`. Tests: geometric and `p`-series,
  sums of these, telescoping, term test, comparison, limit comparison,
  ratio, root, integral, alternating series, and Dirichlet's test
  (`\sum \frac{\sin n}{n}`). Every hypothesis is a step of its own and is
  checked, and the verifier decides each series a second time without the
  test. New error keys: `series-undefined-term` (with the index) and
  `series-convergence-unknown`. A term `0^0` counts as 1, with a note
  (`series-zero-power`).
- Values of infinite sums and products of numbers with full steps (P5.3),
  for `auto`: geometric series, a polynomial times `q^n`, telescoping
  series, and known series such as `\sum \frac{1}{n^2} = \frac{\pi^2}{6}`,
  `\sum \frac{(-1)^{n+1}}{n} = \ln 2`, `\sum \frac{1}{n^2+1}` and
  `\sum \frac{1}{\binom{2n}{n}}`; `\prod_{n \ge 2} (1 - \frac{1}{n^2}) =
  \frac{1}{2}`, Wallis's product and Euler's products. **`auto` answers the
  value now where it is known**; the task `convergence` keeps the verdict.
  The verifier confirms each value exactly or with proven intervals.
- An infinite sum or product without a known value is answered with its
  verdict and, in `alt_forms`, its value to 15 digits, proven by such an
  interval (`\sum \frac{1}{n^3} \approx 1.20205690315959`). An expression
  with such a sum in it gets a decimal (`series.decimal`). The task
  `convergence` also takes an infinite product. New error keys:
  `series-part-diverges`, `series-value-unknown`,
  `series-product-undefined-factor`, `product-convergence-unknown`.
- Series with a letter besides the index, with full steps (P5.4). The task
  `convergence` answers for which numbers they converge: `\sum
  \frac{x^n}{n}` gives `\text{converges for } -1 \le x < 1;\ \text{radius of
  convergence: } 1`. `auto` answers the sum as a function where one is known
  (`-\ln(1-x)`, with `-1 \le x < 1` in `conditions`), otherwise the same as
  `convergence`. `answer.note` gives the value where the formula has none
  (`answer-single-value`) or the formula for the other sign of `x`
  (`answer-other-case`). New error keys: `series-which-letter`,
  `series-letters-unknown`. `x^0` counts as 1 at `x = 0`, with a note
  (`series-center-power`).
- Series with a letter in an exponent (P5.4): `\sum \frac{1}{n^p}` gives
  `\text{converges for } p > 1`, `\sum \frac{1}{n(\ln n)^p}` the same and
  `\sum \frac{(-1)^n}{n^p}` `p > 0`, with steps: comparison with powers of
  `n` and `\ln n`, the exponent that decides, and the border on its own. New
  rule ids `exp.*`.
- Convergence of series with `(-1)^n` below the fraction bar next to
  logarithms, `\sum \frac{1}{(-1)^n \ln n}`, which had no answer (P5.4).
- The binomial series for numbers (P5.4): `\sum \binom{1/2}{n} \frac{1}{3^n} =
  \frac{2\sqrt{3}}{3}`. The task `convergence` also takes terms with finite
  sums and products in them.
- Taylor series and Taylor polynomials with full steps (P5.5), for the task
  `taylor`: `\ln x,\ x=1` is answered with the general term, the first terms
  and `\text{for } 0 < x \le 2`; `\cos x,\ n=4` with `T_{4}(x) = \ldots`. A
  function without a simple general term gets the polynomial of degree 5 with
  a note (`taylor-no-general-term`, `taylor-absolute`, `taylor-too-long`,
  `taylor-only-polynomial`). New
  error keys: `taylor-undefined`, `taylor-not-smooth` and `taylor-unknown`; new
  rule ids `taylor.*`. The verifier finds the coefficients on its own, without
  a derivative, and encloses the sum of the series at numbers all over the
  interval.
- Laurent, Puiseux and asymptotic expansions with full steps (P5.6), for the
  task `series`: at a number, on one side of it (`x=0^+`, `x=0^-`), and at
  `\infty` and `-\infty`. With a simple general term the answer is the whole
  series and the numbers for which it is the function (`\frac{e^{x}}{x^{3}}`,
  `x^{3}e^{1/x}`, `\ln(1+x)` at `\infty`, `x^x` at 0); otherwise, and with a
  degree, the first terms with `O(\ldots)`: `\frac{1}{\sin x} = \frac{1}{x} +
  \frac{x}{6} + \frac{7x^{3}}{360} + O(x^{5})`. Where the two sides of the point
  differ, the answer is for `x > a` and `answer.note` has the other one. Also
  Stirling's series for `n!` and `\Gamma(x)`, and `\operatorname{erf}`,
  `\operatorname{Ei}` and `\operatorname{li}` for large arguments. New rule ids
  `series.*`; note keys `expansion-first-terms`, `expansion-degree`,
  `expansion-one-side`, `expansion-other-side`, `expansion-other-side-unknown`;
  error keys `expansion-undefined`, `expansion-zero`, `expansion-oscillates`,
  `expansion-unknown`, `route-taylor-side` and `route-series-whole`. 484
  expansions are compared with coefficients that mpmath finds from values of
  the function. Not solved yet, among others: `\Gamma(x)` at 0
  ([ADR-0019](docs/adr/0019-sums-and-series.md), Consequences).
- Recurrences with full steps (P5.7), for `auto` and `solve`: `a_{n+1} = 2a_n +
  1,\ a_0 = 0` is answered `a_{n} = 2^{n} - 1`. Without first values the answer
  has constants (`a_{n} = C_{1} \cdot 2^{n} + C_{2} \cdot 3^{n}`). Linear ones with
  constant coefficients by the characteristic equation; first order with any
  coefficients; those that a new sequence makes linear (`\frac{a_n}{1+a_n}`,
  `a_n^2`, `\sqrt{a_n^2+1}`, `a_n^2 - 2`); several sequences; `T(n) =
  2T(\frac{n}{2}) + n` for the powers of 2; and sequences that repeat. The parser
  reads `a_n`, `a_{n+1}`, `F_{n-2}`, and `T(n-1)` in a recurrence (assumption
  `sequence-call`). `a_n` was `parse-unsupported-subscript`. Formulas are proven
  for every `n`. New rule ids `rec.*`, note keys `recurrence-one-constant`,
  `recurrence-constants` and `recurrence-powers-only`, and error keys
  `recurrence-…` and `route-recurrence-…` (docs/04 §4.7).
- Task `generating_function` with full steps (P5.7): `F_{n+2} = F_{n+1} + F_n,\ F_0 = 0,\
  F_1 = 1` is answered `G(x) = \frac{x}{1-x-x^2}` with the formula of `F_n` and the
  interval where the series converges. Also for formulas (`a_n = n^2`, `a_n =
  \binom{2n}{n}`, `a_n = \sin(n\theta)`) and partial sums. New rule ids `gen.*`, and note
  and error keys `generating-…`.
- Finite sums of binomial coefficients and factorials whose terms change with the
  upper bound, with full steps and a proof (P5.7, Zeilberger's algorithm):
  `\sum_{k=0}^{n} \binom{2k}{k}\binom{2n-2k}{n-k} = 4^n`, `\sum_{k=0}^{n}
  \binom{n}{k}\binom{m}{k} = \binom{m+n}{m}`. A sum without a formula
  (`\sum_{k=0}^{n} \binom{n}{k}^3`) is answered with its recurrence, `(n + 2)^{2}S_{n +
  2} = (7n^{2} + 21n + 16)S_{n + 1} + 8(n + 1)^{2}S_{n},\ S_{0} = 1,\ S_{1} = 2`. These
  sums were `sum-no-formula`. New rule ids `zeil.*` and `sum.recurrence`, and note keys
  `answer-only-a-recurrence`, `answer-only-a-recurrence-letters`,
  `answer-even-and-odd` and `answer-simpler-sum`.
- Products of numbers that are not multiples of 2 or 3
  (`\prod_{k=0}^{n-1} (3k+1)(3k+2) = \frac{(3n)!}{3^n n!}`, P5.7).
- Power series with a binomial coefficient below a polynomial (`\sum
  \frac{1}{n+1}\binom{2n}{n}x^n`) and with a power of a letter (`\sum s^n x^{n+1}`) now
  have their sums (P5.7).
- Four corpora with 560 problems on sums, series, expansions and recurrences, written
  by an agent that had not seen incal, and a CI job that checks every answer against
  references by SymPy and mpmath (P5.8). At first 537 had full steps and no answer was
  wrong; with the methods below it is 555
  ([series_v1.md](engine/tests/corpora/series_v1.md)).
- More series with full steps (P5.8): exponents that grow faster than `n`
  (`\sum \frac{x^{n^2}}{2^n}`, `\sum x^{n!}`), a root with several limits
  (`\sum (3+(-1)^n)^n x^n`), one bound for every `x` (`\sum \frac{\cos(nx)}{n^2}`
  `\text{converges for all } x`), and signs in a logarithm or an angle
  (`\sum \ln(1+\frac{(-1)^n}{\sqrt{n}})`, `\sum \sin(\pi\sqrt{n^2+1})`). New rule ids
  `conv.half_turns`, `conv.log_of_signs`, `conv.turned_wave` and `pow.bound`.
- More finite sums with full steps (P5.8): `\sum_{k=0}^{n} (-1)^{n-k}\binom{n}{k}k^n =
  n!`, two sums in the other order (`\sum_{i=1}^{n}\sum_{j=i}^{n} \frac{i}{j} =
  \frac{n(n+3)}{4}`), and absolute values that change their sign at an index with a letter
  (`\sum_{k=1}^{2n-1} |k-n|`). A short sum of short sums is written out. New rule ids
  `sum.known_signs`, `sum.cut`, `sum.exchange`, `sum.row_difference` and
  `sum.binomial_polynomial`.
- Second-order recurrences whose coefficients have `n` in them (P5.8), when a new
  sequence makes them simpler: `a_{n+2} = (n+1)(a_{n+1}+a_n)` (derangements) and `a_{n+2} =
  \frac{a_n}{(n+1)(n+2)}`. New rule id `rec.lower`.
- `generating_function` works out a sum in the formula first and also states the formula
  it finds, and takes an absolute value (`a_n = |n-3|`) (P5.8). New rule ids
  `gen.worked-out` and `gen.first-terms`.
- `f^{(4)}(x)` is read as the fourth derivative of `f` (also for `g`, `h`, `F`
  and `G`), and derivatives of an order above 3 are printed so (P5.5).
- `lim.continuous`: the limit goes inside a continuous function when what
  is inside needs steps of its own, as in `\lim_{x \to \infty}
  \cos\frac{\pi x}{3x+1} = \frac{1}{2}` and `\lim_{x \to 0}
  \ln\frac{\sin 3x}{x} = \ln 3`. These limits had an answer without steps.
- Limits of sequences (P5.2): `n`, `m` and `k` running to infinity are whole
  numbers, with the assumption `sequence` (other reading: `real`) when that
  can make a difference. `\lim_{n\to\infty} (-1)^n` and
  `\lim_{n\to\infty} \sin n` are answered "does not exist".
- More limits with full steps (P5.2): irrational exponents
  (`\lim_{x\to\infty} \frac{x^{\pi}}{e^x}`), `\log_b x`, several
  exponentials in a product, and `\ln(\ln x)` in the integrals and sign
  charts that need its zero.
- A value with very many digits keeps its factorials and powers
  (`2^{500} \cdot 500!`), with the decimal as its other form.
- `5!`, `\binom{10}{3}` and `\frac{(n+1)!}{n!}` are problems of their own;
  `factorial-simple` when there is nothing to simplify.
- Factorials and binomials of numbers are worked out like other numbers
  (`3!x^2` is `6x^2`), and quotients of factorials cancel.

- Conditions after a comma for integrals, limits and derivatives:
  `\int \frac{dx}{x^2+c},\ c<0`, `\lim_{n\to\infty} r^n,\ |r|<1`,
  `\int_0^\infty e^{-ax}\,dx,\ a>0` (docs/04 §4.2). The steps and the answer use them, and
  what follows from them is not repeated in `conditions`. New error keys:
  `route-conditions-form`, `route-conditions-value`, `route-conditions-never`,
  `route-conditions-variable` and `route-conditions-task`. New rule ids
  `val.abs_given_positive` and `val.abs_given_negative`.
- A name in front of a problem: `I = \int x\,dx` is answered `I = \frac{x^2}{2} + C`.
- `\int \frac{dx}{ax^2+bx+c}` and other quadratics with letters have full steps
  (`int.complete_square`), also with several letters in the constant (`x^2+a^2+b^2`).
- Laplace transforms and inverse Laplace transforms with full steps (P5.15):
  `\mathcal{L}\{te^{2t}\}`, `\mathcal{L}^{-1}\{\frac{s+3}{s^2+2s+5}\}`, new tasks `laplace` and
  `inverse_laplace` for the function alone. The condition says for which `s` the transform
  exists. When there is none, the answer is why (`laplace-none-…`). Also products with
  `e^{at}` and `t^n`, quotients by `t`, derivatives, integrals and convolutions
  (`\mathcal{L}\{t*e^t\}`), periodic functions, `\mathcal{L}\{y''-3y'+2y\},\ y(0)=1,\ y'(0)=2`, and
  letters with their conditions.
- The unit step function `u(t-a)`, the unit impulse `\delta(t-a)` and functions in pieces
  (`cases`) in Laplace transforms and in differential equations. An answer such as
  `(t-2)u(t-2)` has the same function in pieces as a note (`laplace-in-pieces`). New
  assumptions `unit-step` and `unit-impulse`, with the other reading `product`. In other
  problems these functions are refused by name (`route-pieces-later`).
- Differential equations by the Laplace transform: under `auto` when the right side has a
  step function, an impulse or pieces (`y''+4y=u(t-2),\ y(0)=0,\ y'(0)=1`), and for every linear
  equation with constant coefficients under the task `laplace`; systems of two equations;
  equations with the unknown function under an integral
  (`y(t)=t+\int_0^t y(\tau)\sin(t-\tau)\,d\tau`). New rule ids `laplace.*`; new
  error keys `laplace-…`, `route-transform-…`.
- Fourier series with full steps (P5.16): new tasks `fourier_series`, `fourier_sine_series`,
  `fourier_cosine_series` and `complex_fourier_series`. The answer has only the terms that are
  not 0, `|x| = \frac{\pi}{2} - \frac{4}{\pi}\sum_{k=0}^\infty \frac{\cos((2k+1)x)}{(2k+1)^2}`, the first
  terms as a note, and says where the series is equal to the function.
- Fourier transforms and their inverses with full steps (P5.16), `\mathcal{F}\{e^{-|t|}\}` and
  integrals with `e^{-i\omega t}`: new tasks `fourier`, `inverse_fourier`, and
  `fourier_unitary` and `fourier_frequency` with their inverses for two other definitions. Every
  solution states its definition. Impulses `\delta(\omega)` for `\cos t`, `1` and `u(t)`, with a
  note. New functions `\operatorname{rect}`, `\operatorname{tri}`, `\operatorname{sinc}` and
  `\operatorname{sgn}`.
- Z transforms and their inverses with full steps (P5.16), `\mathcal{Z}\{n2^n\}` and
  `\mathcal{Z}^{-1}\{\frac{z}{(z-1)(z-2)}\},\ 1<|z|<2`: new tasks `z_transform` and
  `inverse_z_transform`. Sequences in square brackets are read, and recurrences with a step, an
  impulse or an input, `y[n] - \frac12y[n-1] = u[n],\ y[-1] = 0`, are solved with this transform.
- Mellin transforms and their inverses with full steps (P5.16), `\mathcal{M}\{\frac{1}{1+x}\}` and
  `\mathcal{M}^{-1}\{\Gamma(s)\},\ -1<s<0`: new tasks `mellin` and `inverse_mellin`. The strip is a
  part of the answer. New function `\zeta(s)`.
- `J_n(\ldots)` is read as the Bessel function of the first kind, with an assumption (P5.16): its
  derivative, and Laplace and Mellin transforms with it and their inverses.
- Conditions on letters after recurrences, `y[n]-ay[n-1]=b^nu[n],\ y[-1]=0,\ a\ne b`, and regions of
  Z transforms with letters, `a<|z|<\frac1a`.
- Corpora of 370 problems on transforms and Fourier series by an author that had not seen incal
  ([transforms_v1.md](engine/tests/corpora/transforms_v1.md)), with a CI job.
- New rule ids `fourier.*`, `z.*` and `mellin.*`; new assumptions `fourier-…`, `z-one-sided`,
  `z-two-sided` and `mellin`; new error keys `route-fourier-…`, `fourier-…`, `z-…` and
  `mellin-…` (docs/04 §4.10).
- Words between the items of a list are read as commas:
  `\int e^{-ax}\,dx \text{ for } a>0`, `y'=y \text{ with } y(0)=1`.

### Changed

- `\Gamma(s)^2` prints with the exponent behind the brackets, also for `\psi` and `\zeta`; it was
  `\Gamma^2 s`.
- `F(s) = \mathcal{L}\{…\}` with any name on the left side asks for the transform.
- `x^2 = a^2` with letters gives `x = a` or `x = -a`, and `x^2-6ax+9a^2 = b^2` gives
  `x = 3a + b` or `x = 3a - b`. Both had `\sqrt{a^2}` in them.
- `\int \frac{dx}{-x^2+x-2}` and others with a quadratic that is always negative have full
  steps (`int.minus_in_front`).
- `domain` knows `\operatorname{Ei}`, `\operatorname{li}`, `\operatorname{Ci}` and
  `\operatorname{Chi}`.
- A derivative of `y` prints as it was written: `y' = xy` was printed as
  `\frac{dy}{dx} = xy`.
- `\dot{x}` is no longer `parse-unsupported`.
- The limit of a constant has a rule and an explanation of its own
  (`lim.constant`).
- `\lim_{n\to\infty} \sin(n\pi)` is 0; `n` was read as a real variable, for
  which there is no limit.
- `x!`, `\sum` and `\prod` are no longer `parse-unsupported`.
- `n!` and `5!` under `auto` are no longer `route-whole-number` or
  `route-unsupported`.
- An equation that is already solved has its value worked out: `x = 2+3`
  is answered `x = 5` (it was repeated unchanged).
- A definite integral without `i` whose integrand is not real between the
  bounds is refused (`undefined-between`). `\int_{-2}^{-1} \ln x\,dx` was
  answered with `\ln(-1)` in it or as a complex number, depending on which
  engine was first. So is a limit or a definite integral with letters whose
  value is not real: `\lim_{x\to 0} \sqrt{x^2-a^2}` was `i|a|`
  (`undefined-complex-answer`).

### Fixed

- `J_0(3t)` was read as a letter times `3t`: `\frac{d}{dt}J_0(3t)` was answered with `3J_0`, also in
  integrals and limits.
- `\frac{h(L-x)}{L-a}` beside `hx` was read as a value of a function `h`. A letter that is a factor
  somewhere is a number now, with an assumption.
- A step function in the definition of a function after a transform was read as a product:
  `\mathcal{L}\{f(t)\},\ f(t) = tu(t-2)`.
- `\mathcal{L}\{te^{2t}f(t)\}` and `\mathcal{L}^{-1}\{F'(s-2)\}` have answers.
- An integral with a condition after a comma was answered with a list,
  `\left(\frac{\arctan(\ldots)}{\ldots},\ a > 0\right) + C`. Lists of problems and equations with an
  integral in them have an error of their own now.
- Answers of differential equations that are too long to read:
  `y' = y + \frac{1}{1+y^2},\ y(1) = 1` had more than 30,000 characters and took about a minute. Such
  an equation has an open integral, or first terms and decimal values, in a few seconds.
- `\frac{d}{dx}x^2,\ x=3` is the derivative at 3, so 6. The task `differentiate` answered 2, and
  `auto` refused it.
- A series about another place keeps its brackets: `y = 1 - (x-1) + \ldots`, not `y = 1 - x + 1 + \ldots`.
- Roots of letters that are given as positive are written as one root: `\sqrt{\frac{gm}{k}}` and
  `\sqrt{\frac{\pi}{a}}`, not `\frac{\sqrt{g}\sqrt{m}}{\sqrt{k}}`.
- Conditions of integrals with letters are short: `a \ne 0` and `a > 0`, not `9a^2 > 0` and `4a > 0`.

- Differential equations with a wrong or an incomplete answer (P5.14).
  `\frac{dh}{dt} = -k\sqrt{h},\ h(0) = h_0` had a second solution that does not start at `h_0`;
  `y'' = e^y`, `yy'' - (y')^2 = y^2\ln y` and `yy'' - (y')^2 = y^3` had no solutions that turn
  round, and `yy'' = 2(y')^2 + y^3` had no `y = 0`;
  `y'' = -\frac{2}{y^3}` had no `y^2 = \pm 2\sqrt{2}\,x + C`; and a formula with an open integral did
  not say on which side of a singular place it holds. `y' = \sqrt{\frac{y}{x+1}}` was answered for
  `x > 0`, not for `x > -1`.
- Linear differential equations whose solutions differ very much in size had no answer in
  some cases, because a check took them for dependent: `y'' + 200y' + y = 0` (P5.12).
- The verifier could accept a wrong sign for negative numbers (P5.12). `|x| = x` holds at
  positive numbers, and in about one of 20 checks all random places were positive. Now each
  check looks at both signs of the `u` in `|u|` and `\sqrt{u^2}`, and of each letter. The
  problem collections have the same answers as before.
- `taylor` said `\text{for all } x` for functions that have no value
  everywhere: `(\sqrt{x})^2` at 1 is now `1 + (x-1)` for `x \ge 0`, and
  `\frac{x\sin x}{\sin x}` is `x` for `\sin x \ne 0`. The set in an answer is
  now shown to be right on the whole of it.
- The check of convergence, of limits of sequences and of expansions could
  use a leading coefficient that is 0 in a form that hides it
  (`\frac{1}{1+\pi} + \frac{\pi}{1+\pi} - 1`). No wrong answer is known from it.
  Such constants are now shown to be 0 exactly, or there is no verdict.
- `\frac{d}{dx} \sec(\pi x)`, `\csc(\pi x)` and `\frac{1}{\sin(\pi x)}` had no
  answer: at a pole the check computed `10^{107}` where there is no value.
- `\lim_{x\to\infty} \sin(\pi x)` and similar limits: the numerical check
  looked only at powers of 10, where these waves are 0. It now looks at
  other places too.
- `0^{\sqrt{2}}` is worked out to 0 (it was left as it stood).
- Problems with a part that has no real value are refused, with the part and
  the reason: `\int \frac{1}{0}\,dx` was answered `\frac{1}{0}x + C`, and
  `\frac{d}{dx} \ln(-1)` was 0. New error keys `undefined-…` (docs/04 §5.2).
- `\lim_{x\to 0^-} \sqrt{x}`, `\lim_{n\to\infty} \ln(-n)` and other limits
  with no real values next to the point are refused.
- A derivative at a point, or a tangent line, where the formula of the
  derivative has no value is refused (`undefined-derivative-at-point`):
  `|x|` at 0 was answered 0.
- `\int \frac{x}{x-x}\,dx`, and the tasks `extrema`, `range`,
  `monotonicity`, `concavity` and `inflection_points` for a function that is
  real on no interval, ended with an internal error (now also
  `analysis-no-interval`).
- `\arcsin` near the ends of its domain made the interval check fail.
- `\lim_{x\to\infty} \infty` ended with an internal error.
- `\sum_{k=-n}^{n} \frac{1}{k^2}`, `\sum_{k=-n}^{n} \frac{1}{k+2}` and other
  sums whose lower bound falls past a term without a value are answered
  `sum-undefined-term`.
- `\int_0^{x} x\,dx` at `x = 2`: a bound that is just the letter of the
  integral's own variable was not replaced.
- The verifier reads `(-\frac{1}{4})^n` as an alternating sign times a power,
  and takes a negative base for a sign only when the exponent is a whole
  number for every `n` (not in `(-1)^{n/3}`).
- A root with a very large index, such as `2^{1/2^{60}}`, could run without
  an end.
- A service worker could not start under its memory limit on machines with
  many processors; CI's `service` job had failed since 2026-12-22.
- The exact evaluator no longer runs for seconds or minutes on numbers with
  millions of digits, such as `((9^{64})^{64})^{64}`; it leaves them to the
  numerical check.
- CI ran out of its 30 minutes for the engine's tests; they now run in four
  parallel parts.

## Phase 4 — on the branch `phase-4`, merged into `main`

Equations ([ADR-0017](docs/adr/0017-equations-and-solution-sets.md)).
These are additions to `incal.solution/1`: the task, rule ids, message
keys and error keys are open sets in the v1 contract, and the schema
changes only by new optional fields (`AnswerDoc.complete`, `searched`,
`note`, `note_key`, P4.8a).

### Added

- The `solve` task, and `auto` for an equation in one unknown (`2x+3=7`);
  `y = f(x)` keeps its v1 reading under `auto` ("find `dy/dx`").
- Answers to equations are statements: `x = 2`, `x = 2 or x = 3` (with
  `x ∈ {2, 3}` as an alternative form), `x ∈ ℝ`, `x ∈ ∅`, or a family
  `x = 2πk` with the condition `k ∈ ℤ`. Solutions are real.
- Linear equations with steps (`eq.*` rules), including those that reduce
  to a true statement (every real number) or a false one (no solution).
- Polynomial equations with steps: pure powers and their roots (`x^2 = 8`
  gives `x = 2\sqrt{2}` or `x = -2\sqrt{2}`); factoring by a common power,
  two numbers with the right product and sum, the AC method, rational
  roots one at a time, and quadratics in `x^2`; the zero product; the
  quadratic formula, also for a quadratic in `x^2`. Other equations get
  SymPy's real solutions as `answer_only` until their methods come.
- Every step on an equation is checked to keep the same real solutions, by
  a certificate (`incal.verify.relations`); the answer is checked on its
  own: each value by substitution, and none missing by Sturm's theorem for
  rational polynomials, else by agreement with SymPy.
- Error keys `route-solve-form`, `route-solve-no-unknown`,
  `route-solve-unknown`, `route-solve-unknown-absent`,
  `route-solve-calculus`.
- The equation corpus v1 (331 equations; each stores its real solutions,
  from SymPy, confirmed by Giac or by incal's certificates) and the CI job
  `equations`.
- `incal corpus run --no-unknown-steps` fails when a step could not be
  checked; `--check-answers` also checks equation answers against the
  corpus's solution sets.
- Rational equations with steps: the zeros of the denominators are
  excluded (`x ≠ a`), both sides are multiplied by the least common
  denominator, and the candidates are checked against the exclusions.
- Equations with a root of the unknown: the root is isolated and both sides
  raised to its index, keeping `B ≥ 0` for an even root (a negative number
  gives no solution); `\sqrt{A} = \sqrt{C}` keeps `A ≥ 0`.
- Equations with an absolute value: isolated and split into two cases,
  keeping `B ≥ 0`; `|u| = |w|` gives `u = w` or `u = -w`.
- A step `eq.check_candidates` keeps the candidates that satisfy the
  conditions and names those it rejects.
- Exponential equations with steps: equal powers of one base (or of a
  common base, `4^x = 2^{x+3}`) have equal exponents; a power equal to a
  number is written as a power of the base when it is one (`2^x = 32`,
  `2^x = \sqrt{2}`), otherwise solved by a logarithm (`x = \log_2 3`), and
  has no solution for a number that is not positive; a polynomial in one
  power (`9^x - 4\cdot 3^x + 3 = 0`, `2^{x+1} + 2^x = 12`) is solved for
  that power.
- Logarithmic equations with steps: `\log_a u = k` gives `u = a^k` by the
  definition; `\log_a u = \log_a w` gives `u = w`, keeping `u > 0`; sums of
  logarithms to one base with whole coefficients state where each one is
  defined (`eq.state_domain`), are combined into one logarithm on each side
  (`eq.log_combine`, also writing a number as a logarithm), and their
  candidates are checked; a polynomial in one logarithm
  (`\ln^2 x - 3\ln x + 2 = 0`) is solved for it, then for `x`.
- Verifier certificates for exponentials and logarithms, for two sides
  defined wherever the stated conditions hold, and for two statements that
  depend on `x` only through one expression `t(x)` (a logarithm, a power
  or an absolute value) and have the same solutions as statements in `t`.
- Trigonometric equations with steps: `\sin u = c`, `\cos u = c`,
  `\tan u = c` give their general solutions (`x = \frac{\pi}{6} + 2\pi k`
  or `x = \frac{5\pi}{6} + 2\pi k`, with `k ∈ ℤ`), from the special
  angles or by `\arcsin`, `\arccos`, `\arctan`, or no solution out of
  range; `\sec`, `\csc`, `\cot` become `\cos`, `\sin`, `\tan`; a linear
  argument is solved for `x`; polynomials in one function, common factors,
  homogeneous equations (divided by a power of `\cos u`), the Pythagorean
  identity and double angles bring other equations to that form; families
  that repeat sooner are combined, and the others are written with their
  first angle in one period, in order. New rule ids `eq.trig_*` and
  message keys `eq-trig-*`.
- Verifier certificates for the general solution of `f(u) = c`, the
  reciprocal functions, division by a power of the cosine, and families
  compared by their residues modulo a common period. A statement with `k`
  is solved by `x` when it holds for some integer `k` (ADR-0017 §3,
  clarified).
- The trigonometric equation corpus v1 (92 equations; each stores its real
  solutions as families `[a, p]`, `x = a + p k`, from SymPy, confirmed by
  Giac and for 30 of them by incal's certificates), run by the CI job
  `equations`. `--check-answers` compares families by their residues.

- Inequalities (`2x+3<7`, `x^2\ge 4`, `-3<2x+1\le 7`, `x\ne 3`) under
  `solve` and `auto`: the answer is a set in interval notation
  (`x ∈ (−∞, 1] ∪ [5, ∞)`, `x ∈ {0} ∪ [1, ∞)`), with the inequality form
  (`x ≤ 1 or x ≥ 5`) as an alternate form. Steps for linear inequalities
  and chains, sign charts of polynomials and fractions, absolute values,
  roots, powers and logarithms; `and`/`or` part by part. New rule ids
  `ineq.*` and message keys `ineq-*`. Other inequalities get SymPy's set
  as `answer_only`, without the numbers where they are undefined.
- Verifier certificates for inequalities: the sign certificate (signs of
  rational functions, decided exactly), the removal of a monotone function
  (power, logarithm, root, absolute value), and scaled inequalities.
- The inequality corpus v1 (175 inequalities; each stores its set in
  inequality form, `oracle_set`, from SymPy, confirmed by incal's
  certificate or Giac), run by the CI job `equations`;
  `--check-answers` compares inequality answers with these sets.

- Systems of equations under `solve` and `auto`, written as
  `\begin{cases} x+y=5 \\ x-y=1 \end{cases}` (also `dcases`, `rcases`,
  `array` with `\left\{ … \right.`, `aligned`, `align`, `gathered`,
  `gather`, `eqnarray`) or as equations separated by commas; the unknowns
  are the letters in alphabetical order, at most 6. The answer is
  `x = 3 and y = 2`, an "or" of such solutions, `x = 2 - y and y ∈ ℝ`
  (free unknowns, the later ones), or `(x, y) ∈ ∅`, with the points
  (`(x, y) ∈ {(3, 4), (4, 3)}`) as the alternate form.
- Steps for systems (`sys.*` rule ids, `sys-*` message keys): two linear
  equations by substitution when an unknown has the coefficient 1 or −1,
  otherwise by elimination with the smallest whole-number multipliers;
  three or more linear equations by rows (`R_2 → R_2 − 2R_1`), then back
  substitution; two nonlinear equations by substitution with one case for
  each value, or by eliminating proportional squares; several equations in
  one unknown by their common solutions. Each step highlights the
  equations it changes. Other systems get SymPy's solutions as
  `answer_only`.
- Verifier certificates for systems (`incal.verify.systems`): one unknown,
  item by item, linear systems by exact row spaces, substitution,
  combination of equations, and cases. An answer is checked by them, else
  by substitution into every equation and agreement with SymPy.
- More systems with steps (P4.7e): real-number coefficients
  (`x+y=\pi, x-y=1`); three or more equations that are not all linear, by
  substitution in turn (`sys-substitute-in`, `sys-substitute-others`,
  `sys-check`, `sys-back-substitute-all`); solving `xy = 4` for `x` by
  dividing by `y`, which cannot be 0 (`sys-solve-for-divide`); a
  homogeneous quadratic factored into cases (`sys.move_all`, `sys.factor`,
  `sys.zero_product`); unknowns in denominators
  (`\frac{1}{x}+\frac{1}{y}=5`), eliminated as in a linear system, with
  the fractions that become numbers worked out after a substitution.
  New system certificates: division by `c w^k` when the equation is false
  at `w = 0`, the zero product in several unknowns, a combination of
  equations on an unchanged domain, and an equation dropped once it holds.
  Every system of the corpus now has full steps.
- Linear equations whose numbers are real (`\pi x = 2`,
  `\sqrt{3}x - 3 = 0`), with the denominator rationalized at the end
  (`eq.rationalize`, `eq-rationalize`).
- Error keys `parse-system-form`, `parse-system-row`, `parse-system-cell`,
  `route-system-inequality`, `route-system-size`.
- The system corpus v1 (174 systems; each stores its solutions,
  `oracle_solutions`, from SymPy, confirmed by Giac and for the linear ones
  by incal's certificate), run by the CI job `equations`;
  `--check-answers` compares system answers with these solutions.
- Numerical roots (P4.8a, ADR-0017 §7), the last method for an equation
  that the exact methods and SymPy do not solve: `x \approx 1.1673` (text
  `x ~= 1.1673`), with 4 decimal places or 4 significant digits, exact
  values among them where a root is a small fraction (`2^x = x^2`: `x = 2`,
  `x = 4`, `x \approx -0.7667`), and the same answer to 15 significant
  digits as an alternate form. Polynomials are isolated by Sturm's theorem
  and halved exactly (`eq.bracket_roots`, `eq.refine_roots`;
  `eq.no_real_roots` when there is no real root); other equations are
  searched by interval arithmetic in `-20 \le x \le 20` (`eq.move_all`
  first). A numerical root inside other steps comes out of a factor
  (`(x-1)(x^3-3x+1) = 0`). The answer check is a certificate of its own:
  Sturm's count, or interval arithmetic that brackets each value and
  rules out every other root, with the tails beyond the window. SymPy is
  no longer asked to solve a polynomial with an irreducible factor of
  degree 4 or more (`x^4 - 4x + 1 = 0` took its whole time limit). A
  "no solution" answer to an equation that is not a polynomial is now
  checked by interval arithmetic too.
- `AnswerDoc` gets four optional fields: `complete` (`false` when the
  answer may miss solutions), `searched` (where they were searched, as
  `-20 \le x \le 20`), and `note` / `note_key` (`answer-incomplete`). The
  window is also among the solution's `conditions`. `\tan x = x` is such
  an answer.
- `\approx` parses (an answer item, so that answers parse back); a problem
  with `\approx` is refused as `route-solve-form`.
- Parameters (P4.8b, ADR-0017 §8). The unknown is the letter after a
  comma (`A=\pi r^2,\ r`; for a system one per unknown,
  `x+y=a,\ x-y=b,\ x,\ y`), else `x`, `y`, `z`, `w`, `t` in that order;
  the other letters are real parameters. Equations linear in the unknown
  or in a power of it, and quadratics, are solved with steps in the main
  case: each step states the condition it needs (`a \ne 0` to divide by
  `a`, `A \ge 0` for `\sqrt{\frac{A}{\pi}}`, `a > 0` to divide an
  inequality), the answer lists every condition in `conditions`, and a
  note (`note_key` `answer-main-case`) names the case left out ("The case
  a = 0 is not solved here"). Where the problem is defined only for some
  values (`\frac{x}{b} = c`), a first step says so
  (`eq.parameter_domain`). Linear inequalities with parameters, and
  systems with parameters on the right-hand sides or in the coefficients
  (`x+y=a, x-y=b`; `ax+y=1, x-y=0`), are solved the same way.
- Verifier certificates with parameters (`incal.verify.parametric`): exact
  identities in the unknown and the parameters, with signs and nonzero
  factors read from the conditions; for systems, rows whose right-hand
  sides combine the same way, and a point that solves a square system
  whose determinant is nonzero.
- Named numerical methods (P4.8c, ADR-0017 §9): the tasks `newton`,
  `secant`, `fixed_point` and `bisection`, with starting values after a
  comma (`x^3-2x-5=0,\ x_0=2`; `x_0, x_1` for the secant method; an
  interval `2 \le x \le 3` for bisection) and `n=4` for the number of
  iterations. Without a start, the method starts where the equation
  changes sign between whole numbers near 0. Each iteration is a step
  that the verifier recomputes (exact rational arithmetic, or interval
  arithmetic for a value rounded to 8 places); a table lists the values
  (a new IR node `Table`, printed as `\begin{array}`). Without `n`, the
  method stops once two values agree to 6 decimal places, and the answer
  `x \approx 2.094551` (note `answer-method-root`, `complete: false`) is
  certified on its own: one solution within half a unit of the last digit.
  With `n`, the answer is the last value (`answer-method-iterate`). New
  error keys: `route-method-task`, `route-method-form`,
  `route-method-start`, `route-method-iterations`, `route-method-unknown`,
  `route-method-fixed-point`, and `iteration-*` for a method that cannot
  go on (a zero derivative, values that diverge or do not settle, no sign
  change, no root confirmed).
- A letter with a number index is one letter: `x_0`, `x_{12}` (so systems
  in `x_1, x_2, …` work too). A longer index without braces (`x_12`) is
  refused with `parse-script-needs-braces`.
- The numerical corpus v1 (P4.8d; 72 problems: 28 equations with
  numerical roots and 44 named-method problems), run by the CI job
  `equations` with the same gates. Each problem stores its real roots to
  40 digits (`oracle_roots`; SymPy's `real_roots` for a polynomial, else an
  mpmath sign scan of `[-20, 20]` confirmed by SymPy's `nsolve`) and, with
  `n`, the method's last value (`oracle_iterate`, recomputed by SymPy);
  `tools/numeric_corpus_check.py --check` recomputes them.
  `--check-answers` for the family `numeric` compares the numbers: each
  `x \approx d` within half a unit of its last digit of one root, every
  root once for `solve`, the `n`-th value equal.

- Contracts for function analysis, optimization, applications of
  integrals and identity proofs (P4.9a,
  [ADR-0018](docs/adr/0018-function-analysis-optimization-applications.md)):
  the tasks `domain`, `range`, `intercepts`, `parity`, `period`,
  `asymptotes`, `critical_points`, `monotonicity`, `extrema`, `concavity`,
  `inflection_points`, `maximize`, `minimize`, `area`, `volume`,
  `arc_length` and `prove` are accepted and routed (inputs in docs/04
  §4.6); until each gets its solver it is answered `unsolved` with
  `analysis-not-yet`. Claims in answers have fixed words
  (`\text{local maximum: } f(-1) = 2`, parts joined by `;\ `). The
  parser reads `\text{about } y=-1` (the axis of a volume) and `\equiv`
  (an identity, `prove` under `auto`); any other `\text{…}` is
  `parse-unsupported-text`, and a claim under another task is
  `route-claim-input`. Derivatives of the problem's function print with
  primes (`f'(x)`, `f''(-1)`).
- Domain, intercepts, parity and period with steps (P4.9b). `domain`
  lists what each part needs (a denominator not 0, a radicand not
  negative, a positive logarithm argument, `\cos u \ne 0` for `\tan u`,
  `-1 \le u \le 1` for `\arcsin u`, …), solves the inequalities together
  and leaves out families of points (`x \ne \frac{\pi}{2} + \pi k`);
  `intercepts` solves `f(x) = 0` with the equation solver and computes
  `f(0)`; `parity` checks the domain's symmetry, computes `f(-x)` and
  compares, or gives a witness point; `period` finds the period of each
  trigonometric part, their least common multiple, and a smaller period
  when one repeats the function (`\sin x\cos x`: `\pi`). Every answer is
  checked by its claim certificate (`incal.verify.analysis`); a smallest
  period by witness points for each prime that could divide it. Powers
  `u^{p/q}` (`q` odd) are read as principal powers, noted as
  `assume-principal-power`. Refused: parts whose domain is not modelled
  (`domain-unsupported`), conditions that cannot be solved
  (`domain-unsolved`), periods of non-trigonometric functions
  (`period-unknown`) and constants (`period-constant`).
- Critical points, monotonicity and local extrema with steps (P4.9c-1).
  The steps a teacher writes: the domain, `f'(x)` (written as one
  fraction when it is a sum with denominators), `f'(x) = 0` solved, the
  equations where `f'` is not defined, the critical points inside the
  domain, a sign chart with one test point per interval, then the
  increasing and decreasing intervals (joined across a point where `f`
  is continuous) or the local extrema by the first-derivative test with
  their values (`3\sqrt{3}`, not `3^{3/2}`). The verifier checks each
  claim from facts it computes itself: its own derivative, the cut
  points and an exact sign chart (`incal.verify.chart`). Ends of the
  domain are not critical points (`assume-critical-interior`). A family
  of critical points on ℝ is answered as a family; monotonicity and
  extrema then need an interval (`analysis-periodic`). Refused: a
  constant function (`analysis-constant`), a derivative or an equation
  that cannot be solved (`analysis-derivative-unsolved`,
  `critical-unsolved`, `critical-undefined-unsolved`).
- Equations: a fraction is 0 where its numerator is and its denominator
  is not (`eq.zero_fraction`; `eq.fraction_never_zero` for a number on
  top); a product of factors in `x` is 0 where one is, its domain stated
  first (`eq.state_domain`); a power `u^q` (`q > 0`) is 0 where `u` is.
  `\frac{1 - \ln x}{x^2} = 0`, `x\sqrt{4-x^2} = 0` and
  `\frac{5x-10}{3x^{1/3}} = 0` now have steps.
- Domains: in a bounded interval the points of a family left out are
  listed (`\tan x` on `(-\frac{\pi}{2}, \frac{\pi}{2})` is defined on the
  whole interval; `\frac{1}{\sin x}` on `(0, 2\pi)` leaves out `\pi`);
  `\ln x \ne 0` leaves out `x = 1` (`\frac{x}{\ln x}`).
- Concavity and inflection points with steps (P4.9c-2): the domain,
  `f'(x)`, `f''(x)` (differentiating `f'(x)` once more), `f''(x) = 0`, the
  equations where `f''` is not defined, the points inside the domain
  where the concavity can change, a sign chart of `f''`, then the
  intervals concave up and down or the inflection points `(c, f(c))`.
  Two intervals of one sign are joined across a point only where the
  slope does not jump against the concavity: `x^2 + |x|` is concave up on
  ℝ, `\sqrt[3]{x^2}` is concave down on `(-\infty, 0)` and `(0, \infty)`
  (a cusp, which the solution explains). An inflection point is where
  `f''` changes sign and `f` is continuous (corners count). The verifier
  checks the claims from its own second derivative and sign chart.
  Refused: infinitely many such points on ℝ (`inflection-periodic`: give
  an interval), a straight line (`analysis-linear`), a second derivative
  or an equation that cannot be solved
  (`analysis-second-derivative-unsolved`, `inflection-unsolved`,
  `inflection-undefined-unsolved`).
- Values in analysis answers are tidied in verified steps: powers of
  `a + b\sqrt{m}` multiplied out, a minus taken into a sum, like roots
  collected (`f(2 - \sqrt{2}) = (6 - 4\sqrt{2})e^{\sqrt{2} - 2}`,
  `3\sqrt{3} - 9\sqrt{3} = -6\sqrt{3}`).
- Asymptotes with steps (P4.9c-3): the domain; where a vertical
  asymptote can be (an end of the domain where `f` is not defined); the
  one-sided limits there from inside the domain, each worked out by the
  limit solver; the limits at `\pm\infty` for horizontal asymptotes; and
  for a slant asymptote `y = mx + b`, `m = \lim \frac{f(x)}{x}` and
  `b = \lim (f(x) - mx)` (the term `mx` of `f` cancelled first:
  `x - \ln x - x = -\ln x`). A finite one-sided limit is a hole, not an
  asymptote, and the solution says so. A periodic function gets its
  vertical asymptotes as a family (`\tan x`: `x = \frac{\pi}{2} + \pi k`):
  `f(x + P) = f(x)` is checked, the one-sided limits are found at the
  points of one period, and a periodic function that is not constant has
  no limit at `\pm\infty`. The verifier checks every claim from its own
  numerical limits (and the verified limits of the steps where a limit
  does not exist). A limit with no steps yet is SymPy's, in a gap step
  (`x\arctan x`: `partial_steps`). Refused: a domain that leaves out
  infinitely many points of a function that does not repeat
  (`asymptotes-periodic`: give an interval), a domain whose ends cannot
  be found (`asymptotes-unsolved`), a limit that cannot be found
  (`asymptotes-limit-unsolved`).
- The range with steps (P4.9c-4): after the domain, `f'` and its sign
  chart, the values of `f` at the points of the domain that cut the chart
  or end it, the limits at the other ends of the intervals of the chart,
  the image of each interval (the open interval between its limits, as
  `f` is continuous and strictly monotonic there), and their union
  (`\frac{x^2}{x^2-4}`: `f(x) \in (-\infty, 0] \cup (1, \infty)`). A
  periodic function's range is found on one period, after
  `f(x + P) = f(x)` is checked (`\sin x + \cos x`:
  `[-\sqrt{2}, \sqrt{2}]`); a constant function takes its one value. The
  verifier builds the union from its own sign chart, values and
  numerical limits; a wrong end, an end closed that is open, or a piece
  or value left out fails. Refused: a function with infinitely many
  critical points that does not repeat (`x + \sin x`:
  `analysis-periodic`), a limit that cannot be found
  (`range-limit-unsolved`).
- Maximum and minimum in one variable with steps (P4.9d-1), the tasks
  `maximize` and `minimize`, by the closed-interval method: the domain,
  `f'` and the critical points, the values at the critical points and at
  the ends in the domain, the limits at the other ends, and the largest
  (smallest), at every point where `f` takes it
  (`x^3 - 3x,\ -2 \le x \le 2`: `\text{maximum: } f(-1) = 2,\ f(2) = 2`);
  `\text{no maximum}` when only a limit reaches it
  (`\frac{x}{\sqrt{x^2+1}}`). A periodic function is studied on one
  period, and its points are families (`\sin x`:
  `f(\frac{\pi}{2} + 2\pi k) = 1`). The verifier compares its own values
  and limits on its own sign chart; a wrong value, a point left out or
  added, or a maximum claimed where there is none fails. Constraints
  answer `analysis-not-yet` until P4.9d-3.
- Functions of several variables (P4.9d-2): `critical_points`, `extrema`,
  `maximize` and `minimize` on all of ℝⁿ for a function defined there
  with its partial derivatives (`analysis-domain-several` otherwise).
  Each partial derivative in steps, `∇f = 0` by the system solver (a
  factor that is never 0, such as `e^{-(x^2+y^2)}`, divided out first),
  the critical points with their points as the alternate form; the
  second-derivative test in two variables (`D = f_{xx} f_{yy} - f_{xy}^2`
  at each point: local maximum, local minimum or saddle point); a
  maximum or minimum only when proven: `\text{no maximum}` along a line
  `f(t u) \to \infty`, a quadratic with a definite Hessian, or a
  polynomial whose highest-degree terms `c_1 x^{2k} + c_2 y^{2k}` make
  it grow in every direction; otherwise the local ones with the note
  `optimize-local-only`. The verifier checks the claims with its own
  Hessian (Sylvester's criterion), its own limits and its own reading of
  the polynomial. Partial derivatives of a function of several variables
  print with subscripts (`f_{x}(x, y)`, `f_{xy}(x, y)`). New refusals:
  `critical-unsolved-several`, `critical-infinite-several`,
  `extrema-undecided-several`, `optimize-unclassified`.
- Systems by cases (P4.9d-3): an equation with a common factor splits a
  system into a case for each factor, each solved as a system of its own
  under a step for the case (`2x = 2\lambda x` to `2x(1 - \lambda) = 0`, so
  `x = 0` or `\lambda = 1`), after an unknown or a power is put into the
  other equations where that is needed (`\lambda = yz`; `x^2 = 2y^2`). Of 13
  textbook systems of Lagrange multipliers and their checks tried, 10
  now have verified steps (5 before). The zero-product certificate accepts a
  different power for each factor (`x^2(y - 1) = 0`). The system corpus
  has 8 such systems more (category `cases`, 182 problems, all with
  full steps; the 174 others unchanged).
- Maximum and minimum under equality constraints (P4.9d-3): `maximize` and
  `minimize` with one or two equations after the function (`xy,\ x+y=10`),
  by Lagrange multipliers. The steps write each constraint as `g(x, y) = c`,
  find the points where the gradients of the constraints are dependent, and
  solve the Lagrange system with steps, which gives the candidates. A
  maximum or minimum is given only when proven: a closed and bounded
  constraint set; `f` growing far out; or the constraints solved exactly
  (linear ones, or a graph `u = P(\ldots)`) with a proof for `f` there.
  `\text{no maximum}` is given along a line or a curve of the constraint
  where `f` grows without bound (`x + y` on `xy = 1`, along `(t,
  \frac{1}{t})`), or when there is no candidate. Otherwise the answer is
  the local maxima (minima) by the bordered Hessian (two variables, one
  constraint), with the note `optimize-local-only-constraint`. New error
  keys: `optimize-constraints-count` (a one-variable function with a
  constraint, `analysis-not-yet` before), `optimize-constraints-form`,
  `optimize-constraints-dependent`, `lagrange-unsolved`, `lagrange-infinite`.
  The system solver's cases method now also divides by an unknown that
  cannot be 0 there (`\lambda y = 1`), and it splits on a single term with
  two or more unknowns (`0 = -2\lambda y`). The rational-equation method
  now reads a product of fractions as one fraction (`\frac{1}{x} \cdot
  \frac{1}{x+1} = \frac{1}{6}`).
- Applications of integrals (P4.9e, ADR-0018 §6): `area`, `volume` and
  `arc_length` with steps. The steps solve where the curves meet (and, for
  washers, where each curve meets the axis), set aside the meeting points
  outside the bounds, find the upper curve on each piece from a test point
  (and, for washers, the side of the axis and the radii), set up the
  integrals (`A = \int_0^1 (x - x^2)\,dx`; `V = \pi\int_0^1 ((x + 1)^2 -
  (x^2 + 1)^2)\,dx` about `y = -1`; `V = 2\pi\int_0^1 (x + 1)(x - x^2)\,dx`
  about `x = -1`; `L = \int_1^2 \sqrt{1 + (x - \frac{1}{4x})^2}\,dx`) and work
  each one out by the definite-integral pipeline. Arc lengths take
  `dy/dx` by the derivative solver and simplify under the root, with the
  perfect square `1 + (a + b)^2 = (a - b)^2` when `ab = -\frac{1}{4}`, and
  `\sqrt{u^2} = u` where `u > 0` on the interval. Curves `x = g(y)` are
  described with right and left. The verifier reads the region itself
  (its own ends, cells, upper curves, radii and `f'`), checks each piece
  of the set-up against it and the value by mpmath quadrature; a rewriting
  under the integral must keep the integrand's values on the interval.
  New error keys: `app-meet-unsolved`, `app-bounds-order`,
  `app-region-open`, `app-region-many`, `app-not-continuous`,
  `app-sign-undecided`, `app-integral-unsolved`, `app-axis-crosses`,
  `app-slope-unsolved`, `app-not-smooth` (`volume` and `arc_length`
  answered `analysis-not-yet` before).
- `incal.pipeline.definite_outcome` runs one definite integral through the
  `integrate` pipeline (rules, the oracle's gap closer and retry), for
  pipelines that need an integral's value with its steps.
- The P4.9e follow-ups (ADR-0018 §6, amended):
  - A region closed by one line (`y=\sqrt{x},\ y=0,\ x=4`; `y=x^2,\ x=1`
    with the axis): the other end is the meeting point nearest to the line,
    shown in a step (`app.ends`) and checked by the verifier's own ends;
    `app-region-ambiguous` when the curves meet on both sides of the line.
    The router reads one line (`Region.line`) instead of refusing it with
    `route-region-bounds`.
  - With bounds, an equation no rule solves is not needed when interval
    arithmetic shows its difference keeps one sign on the interval
    (`app.no-meeting`: `e^x` and `x` on `[0, 1]`; also a curve and the axis
    of revolution); the verifier's cells use its own interval arithmetic.
  - Arc lengths whose slope is infinite at an end (`\sqrt{x}` on `[0, 1]`,
    a semicircle, `x^{2/3}` on `[0, 8]`) are improper integrals: the slope
    must be defined on the open interval, shown by interval arithmetic and,
    at an end where a condition is 0, the mean value theorem. Under the
    root, fractions are put over one denominator and the root of a fraction
    is split (`app.root-fraction`): the semicircle's length `\pi` now has
    full steps.
  - An integral that nothing works out is worked out numerically
    (`app.numeric`) and the answer is a decimal, `L \approx 3.8202` for
    `\sin x` on `[0, \pi]`, checked by the verifier's own quadrature with its
    error estimate (it was `app-integral-unsolved`).
  - Values: `|c| = c` and `|c| = -c` for numbers of known sign (`val.abs_positive`,
    `val.abs_negative`: `\ln|e| = 1`, `|1 - \sqrt{2}| = \sqrt{2} - 1`), and the
    value of a definite integral has its roots tidied (`\frac{80\sqrt{10}}{27} -
    \frac{8}{27}`, not `\frac{40^{3/2}}{27} - \frac{8}{27}`). Answers of the
    `integrate` task with bounds change accordingly (`\int_1^e \frac{dx}{x} = 1`).
- Trigonometric identity proofs (P4.9f, ADR-0018 §7): the task `prove`
  (also `auto` for `L \equiv R`) answers `\sin^2 x + \cos^2 x \equiv 1`
  with steps, or `\sin 2x \not\equiv 2\sin x;\ \text{counterexample: }
  x = \frac{\pi}{2},\ 0 \neq 2` (it was `analysis-not-yet`). The proof
  rewrites the side that needs more moves into the other with named
  identities (`id.*` rules: exact values, reduction formulas, the
  Pythagorean identities, sines and cosines, double and sum angles,
  clearing inner fractions, one fraction, multiplying out, factoring,
  cancelling, conjugates, one function); when the other side needs more
  than two moves, both sides are rewritten to one form; as a last resort,
  `L - R` in sines and cosines over one denominator is brought to 0 with
  `\sin^2 = 1 - \cos^2` (`id.difference`). The conclusion `id.proved`
  says which method was used. A counterexample shows each side's value
  at the point (`id.value`), an angle such as `\frac{\pi}{6}` where the
  values are exact, else `x = 1, 2, -1, 3` with exact values such as
  `\sin 1`. The verifier certifies trigonometric steps and answers
  exactly (`incal.verify.trig`: rational functions of `\tan\frac{w}{2}`
  and values in `\mathbb{Q}(\sqrt{2}, \sqrt{3})`), and other steps as
  before; a claim must name the problem's sides, and a false identity or a
  counterexample to a true one fails. New error key `id-not-proved` (an
  identity that is not trigonometric, such as `\cosh^2 x - \sinh^2 x =
  1`; never a counterexample that is not one).
- A product of square roots of rational numbers is written as one root
  (`\frac{\sqrt{2}\sqrt{\frac{1}{2}}}{2} = \frac{1}{2}`, `val.surd_product`).
- Equations: a number factor that is not rational (`\ln 2`, `\pi`,
  `\sqrt{2}`) is divided out like a rational one (`2^x\ln 2 = 0`), so
  the critical points, monotonicity and range of `2^x` have steps.
- Values are tidied with a square root cleared from a denominator
  (`-\frac{2(2 - \sqrt{2})}{\sqrt{2}} = 2 - 2\sqrt{2}`), in the
  extrema of `\frac{x^2+1}{x-1}` too.
- Four corpora for P4.9 (P4.9g), run by the new CI job `analysis` with
  `--check-answers --no-unknown-steps`, under two hash seeds: function
  analysis (142 problems on the eleven tasks), optimization (36),
  applications of integrals (37, with values to 40 digits) and
  trigonometric identities (38, 8 of them false). Their references come
  from SymPy alone and are confirmed by numbers at 50 digits;
  `tools/analysis_corpus_check.py --check` recomputes them. All 253 have
  full steps.
- `--check-answers` for the families `analysis`, `optimization`,
  `application` and `identity` (`incal.corpus_claims`): the answer and the
  reference are read into claims by the phrases of `incal.ir.claims`, and
  compared by mathematics: intervals by their ends and brackets, points
  and values coordinate by coordinate, families of points by their
  solutions, a domain or a range as a set, a value by the verifier or
  within `10^{-30}` of `oracle_value`, an identity by its relation and its
  sides, a counterexample recomputed. The corpus loader reads
  `oracle_value`.

### Changed

- The `route-unsupported` message names equations among the problems
  the engine solves.
- `route-solve-parameters` is replaced by `route-solve-unknown` (which
  letter to solve for cannot be told: write it after a comma) and
  `route-solve-unknown-absent` (a letter after the comma that is not in
  the problem). `A=lw` under `solve` is now solved for `w`, and
  `ax+b=0` under `auto` for `x`.
- `\ln \frac{1}{e}` and `\ln \frac{1}{e^u}` are worked out (`-1`, `-u`).
- The sign-test steps of a sign chart say `f'(x) > 0` (or `f''(x) < 0`) on
  the interval, and their titles name the derivative.
- `x \le 1` and other relations other than `=` now parse (they were
  `parse-unsupported`); a chain `a < b \le c` is one statement.
- Statements side by side (`x^3-2x-5=0,\ 2 \le x \le 3`) print without
  brackets around a chain.
- `\begin{cases}` and the other system environments now parse as a system
  (they were refused as coming in Phase 4), and so does a list of
  equations separated by commas.

### Fixed

- Service: a worker could fail to start under a low memory cap
  (`INCAL_MEMORY_LIMIT_MB`), and had less usable memory than the cap says:
  glibc reserved 64 MB of address space for each of its threads, and the
  cap counts reserved space. The threads now share two heaps, so a warm
  worker takes about 220 MB instead of 460 to 650 MB. An engine whose
  version thread cannot start is left out of `/v1/version`, as documented,
  instead of stopping the worker.
- The verifier counted `\frac{x}{\sqrt{x^2-4}}` as defined at `0`
  (`\frac{0}{\sqrt{-4}}` came out as `0`): a function is defined at a
  point only where every part of it is real. The domains of
  `\frac{x}{\sqrt{x^2-4}}` and `\frac{x}{\sqrt{x-4}}` now verify.
- A condition such as `\cos x \ne 0` at `\frac{\pi}{2}`, too close to 0
  to decide at 50 digits, is now decided by the identity check.
- The verifier's own derivative wrote `(u^1)'` as `1 \cdot u^0 \cdot u'`,
  which is undefined where `u = 0`; it is `u'`. (Second derivatives of
  polynomials could not be evaluated at 0.)
- A step that solves one part of an `or` into a solution another part
  already has (`x = 0 \text{ or } \sqrt[3]{x} = 0` to `x = 0 \text{ or } x = 0`)
  had no certificate; an item with the same solutions as one kept may now
  be dropped.
- `\frac{x}{x}=1` was answered "every real number" (and `\sqrt{x}\sqrt{x}`
  read as `x`): the polynomial methods now take only sides written as
  polynomials, and the "every real number" check fails for an equation
  that is undefined somewhere.
- A value of SymPy's where the equation is undefined (a zero denominator,
  the logarithm of a negative number) is dropped from its solutions, and an
  answer with such a value fails the answer check.
- `1x + 0 = 27` counted as already simplified, so the linear method ended
  there without writing `x = 27`; a written coefficient 1 or a term 0 now
  gets the "simplify each side" step.
- The answer check of an equation with a logarithm to a base `b` other than
  `e` had no SymPy solutions to compare with (SymPy leaves
  `\log_2 x+\log_2(x-2)=3` unsolved); the equation times `\ln b` is now
  tried as well.
- A rational equation with a power of a fraction
  (`x^2 + \left(\frac{4}{x}\right)^2 = 8`) now has steps: it is cleared
  with that power of the denominator (`x^2`).
- An equation with no unknown left between different real numbers
  (`\pi = 3`) is now shown to have no solution, so its step is checked.
- The numerical identity check found no sample point under conditions
  such as `x > 4` (its points lie in `[-4, 4]`) and left such steps
  unchecked; it now also draws from wider ranges when the usual points
  are not enough.

## [1.0.0] — candidate, not yet released

The first public version: calculus with verified, step-by-step solutions,
and no LLM at runtime. It is tagged once the developer's review of 50 random
solutions passes (docs/10, Phase 3 exit criteria).

### Contract

- HTTP API v1: `POST /v1/parse`, `POST /v1/solve` (`200` within the
  synchronous budget, else `202` and `GET /v1/jobs/{job_id}`),
  `GET /v1/tasks`, `POST /v1/feedback`, `GET /v1/health`, `GET /v1/version`
  (engine, rule base and answer engines with their versions),
  `GET /v1/source` (AGPL-3.0 §13).
- Solution document `incal.solution/1`: problem, assumptions, answer with
  alternative forms, conditions on parameters, verification, a tree of
  steps (rule id, kind, level, localized title and explanation with their
  message keys, before and after in LaTeX and text, bindings, conditions,
  verification), and for failures `error` with a stable `error_key`.
  `timings_ms` and `work_units` come with every document when asked for
  (`options.timings`), failures included.
- The contract is committed and checked by tests; the stability rules for
  v1 are in docs/09 §1.3.

### Mathematics

- Derivatives: explicit, higher order, partial, at a point; logarithmic
  differentiation. Derivative corpus: 500 of 500 problems with full steps.
- Integrals: indefinite (native rules: substitution, parts, partial
  fractions, trigonometric and hyperbolic forms), definite and improper.
  Answer engines (SymPy, Giac, Maxima, FriCAS) give verified answers where
  the rules stop; answers may use special functions (erf, Si, Ci, Ei, li,
  polylog and others). Integral corpus: 1000 of 1009 problems with full
  steps, 9 with a verified answer only.
- Limits: algebraic methods, standard limits, L'Hôpital's rule, Maclaurin
  series, indeterminate powers, `0·∞` and `∞ − ∞`, one-sided limits, "does
  not exist", parameters with their conditions. Limit corpus: 510 of 531
  problems with full steps, 21 with a verified answer only, every answer
  shown equal to the corpus reference; p95 0.71 s.
- Every step is checked (exactly, or numerically at 50 digits); no step in
  the three corpora fails its check.

### Hardening before 1.0 (docs/10, v1.0 hardening)

- H1: the limit corpus is a CI gate.
- H2: the public input path is fuzzed; inputs are bounded (100 digits per
  number, 64 levels of nesting, derivatives up to order 10, polynomial
  degrees up to 1000), and resource exhaustion gives `unsolved` with an
  `error_key` instead of an exception.
- H3: the service runs end to end with the real engine and answer engines;
  a worker is killed together with the processes it started; `work_units`
  no longer leak into cached answers; `/v1/version` lists every answer
  engine; FriCAS 1.3.12 (GCL 2.7, Ubuntu 26.04) runs under a resident-memory
  budget instead of an address-space limit it cannot start under.
- H4: limit steps state the conditions on parameters they need.
- H5: the numeric limit check evaluates each stage at two precisions until
  they agree, so cancellation can no longer hide a limit's value or fake
  the value 0.
- H6: the v1 contract is frozen (this file, `service/contract/`,
  docs/09 §1.3).

### Known limitations

- Three input shapes within the limits are slow (docs/04 §5.1): very deep
  nesting, very long sums, astronomically long intervals; the service's
  time limit bounds them.
- English only; no graphical front end (ADR-0009).
- Reserved request options (`detail`, `alternatives`, `overrides`,
  `settings`) have no effect yet.
