# ADR-0020: Differential equations

**Status:** Accepted (2026-12-24). The product owner chose the form of the
answer, what happens to solutions that a method loses, what is answered when no
formula exists, and which systems belong to Phase 5 (§4), each the recommended
option. §2, §3 and §5 (without the systems) are built (P5.9); the methods of §6
are the work packages P5.10 to P5.13.

## Context
A differential equation asks for functions, not for numbers. Three things are
new compared with the equations of [ADR-0017](0017-equations-and-solution-sets.md).

- **The answer is a family.** `y' = 2xy` has the solutions
  `y = Ce^{x^2}`, one for each number `C`. The same family can be written in many
  ways, so two right answers cannot be compared by subtracting them.
- **Methods lose solutions.** Dividing `y' = y^2` by `y^2` gives
  `y = -\frac{1}{x+C}` and loses `y = 0`. Textbooks mention it; most engines do not.
- **Often there is no formula.** `y' = \sin(xy)` has a solution through every
  point, but none that can be written down.

The engines were measured on 75 textbook equations in 15 classes on 2026-12-24
(12 seconds each). This is what SymPy's `dsolve` answers, checked with the
certificate of §5:

| SymPy 1.14 | Equations |
|---|---|
| every solution | 40 |
| a solution is missing: `y = 0` for `y' = y^2`, the envelope of `y = xy' + (y')^2` | 10 |
| the answer covers only a part of the plane: `y = -x\sinh(C - \ln x)` | 5 |
| `\ln x` where `\ln\lvert x\rvert` is needed: `xy'' + y' = 0` | 6 |
| solves the equation only on one side: `y = \frac{(x+C)^2}{4}` for `y' = \sqrt{y}` | 1 |
| no answer (3 time limits, 2 not implemented) | 5 |
| not checked: complex forms (3), `\operatorname{erf}` (2), Airy, Bessel and a series (3) | 8 |

Maxima gives good relations (`y^3 + y = \frac{x^3}{3} + x + C`), Giac finds some
of the missing constant solutions and adds complex ones
(`y^3 = 3\sin x + C` with three cube roots). No engine always lists every
solution. So an engine's answer cannot be the measure of a right answer, and
"this function solves the equation" is only half of the check.

## Decision

### 1. Scope of Phase 5
- One equation of the first order, linear equations of any order with constant
  coefficients, Cauchy–Euler equations, and equations of the second order that a
  substitution turns into two of the first order.
- Two linear equations with constant coefficients for two functions, solved as
  one equation of the second order. Larger systems come with matrices and
  eigenvalues in Phase 6 (confirmed 2026-12-24).
- Starting values, also at different places (boundary values).
- Partial differential equations stay in Phase 9 (docs/10).

### 2. Tasks

| Task | Input | Answer |
|---|---|---|
| `auto`, `solve` | one differential equation, or two, with or without values | the functions that solve it |
| `euler`, `runge_kutta` (P5.13) | an equation of the first order with a starting value, a place and a step | the table of the steps and the approximate value |

An equation with derivatives of an unknown function is a differential equation
under `auto` and `solve`. Everything else that reads derivatives keeps its
meaning: `\frac{d}{dx}(x^2) = 2x` has no unknown function, and
`\frac{dy}{dx},\ x^2+y^2=1` is implicit differentiation.

### 3. Inputs (docs/04 §4.8)
- **Derivatives:** `y'`, `y''`, `y'(x)`, `\frac{dy}{dx}`, `\frac{d^2y}{dx^2}`,
  `dy/dx`, `\dot{x}`, `\ddot{x}`, `y^{(4)}`, and derivatives of an expression with
  the function in it, `\frac{d}{dx}\left(x\frac{dy}{dx}\right)`. The equation is
  printed with the derivatives as they were written.
- **Differentials:** `x\,dy = y\,dx`, `(2xy+3)dx + (x^2-1)dy = 0`,
  `\frac{dy}{y} = x\,dx`. They are read when every term of an equation has exactly
  one differential above the line. The solution says so (the assumption
  `differential-form`; its other reading is `product`).
- **The variable** is the one in `\frac{dy}{dx}` or `y'(x)`; `t` for dots; for
  `y'` it is `x`, or `t` when `x` is itself an unknown function
  (`x' = y,\ y' = -x`). In differentials it is `x` when `x` and `y` occur, else the
  first of `t`, `x`, `\theta`.
- **`y^{(4)}`** is a derivative next to another derivative of `y` (`y^{(4)} + y'' = 0`).
  Without one, `y^{(n)}` is a derivative in an equation for `n \ge 3`
  (`y^{(4)} - y = 0`), and the solution says so (the assumption `derivative-order`;
  its other reading is `power`).
- **Values:** `y(0) = 1`, `y'(0) = 2`, `y(0) = y'(0) = 1`,
  `\left.y\right|_{x=0} = 1`, at numbers or letters (`y(x_0) = y_0`), in any order
  with the equation, with commas or in `cases`.
- **Conditions:** `x > 0`, `y > 0`, `k > 0` limit where the answer is looked for.
- **Systems:** `x' = y,\ y' = -x`, with commas or in `cases`.
- **Letters** that are no function are numbers: `L\frac{dI}{dt} + RI = E`.

What is refused has its own message: integrals, limits or sums in the equation
(`route-ode-calculus`), complex numbers, partial derivatives, two different
variables, an unknown function written `P(x)`, a function at another point
(`y'(x) = y(x-1)`), a letter that is a function and a number, more or fewer equations than
functions, more than two functions, orders above 10, and values that are given
twice or for a derivative higher than the highest one in the equation.

### 4. Answers (confirmed 2026-12-24)

| Problem | Printed (examples) |
|---|---|
| first order | `y = Ce^{x^2}` |
| **a formula for `y` when it is simple** | `y' = \frac{x}{y}`: `y = \pm\sqrt{x^2+C}`; `y' = \frac{x^2+1}{3y^2+1}`: `y^3 + y = \frac{x^3}{3} + x + C` |
| **every solution** | `y' = y^2`: `y = -\frac{1}{x+C} \text{ or } y = 0` |
| order `n` | `y = C_1\cos 2x + C_2\sin 2x` |
| starting values | `y' = y^2,\ y(0) = 1`: `y = \frac{1}{1-x}` with the condition `x < 1` |
| two functions | `x = C_1\cos t + C_2\sin t \text{ and } y = C_2\cos t - C_1\sin t` |
| **no formula** | the first terms of the power series, `y = 1 + \frac{x^2}{2} + \frac{x^4}{12} + O(x^6)`, and with starting values some decimal values, `y(1) \approx 1.5341` |

- **When a formula for `y` is simple:** `y` occurs once in the relation, and
  taking away what is around it leaves at most one root, logarithm, exponential
  or inverse function around the rest. Otherwise the relation is the answer:
  `x^2 + xy + y^2 = C`, not `y = -\frac{x}{2} \pm \frac{\sqrt{C-3x^2}}{2}`. The steps show the
  relation in both cases.
- **Constants** are `C`, or `C_1, C_2, …` for order 2 and higher. When the input
  uses `C`, the constant is `K`. Numbers are drawn into the constant
  (`\pm e^{C}` becomes `C`) in a step of its own that says why this is allowed, also
  that `C = 0` brings back a solution that was divided away.
- **`\pm`** joins two answers that differ in one sign only. In the IR it stays an `Or`
  of two equations, with the print hint `pm`, so that each is checked on its own.
- **Whole numbers:** infinitely many constant solutions are a family,
  `y = k\pi`, with the condition `k \in \mathbb{Z}` (ADR-0017 §5).
- **Real functions only.** Complex roots of a characteristic equation become
  `\sin` and `\cos`; `\ln\lvert x\rvert`, not `\ln x`, where `x` can be negative.
- **Where an answer holds:** with starting values, the largest interval around the
  starting place on which the answer is a solution, as a condition. Without them,
  the conditions on the constant when it has any (`x > -C` for
  `y = \frac{(x+C)^2}{4}`).
- **Letters** in the equation give the main case with its conditions (ADR-0017 §8):
  `y'' + ky = 0` is answered for `k > 0`.
- **Values that do not fix the solution:** `y' = \sqrt{y},\ y(0) = 0` has the solution
  `y = 0` and others. The answer lists what was found, and its note says that there
  are more. Values that no solution has are answered "no solution".

### 5. Verification
The verifier works on the equation in letters: `y, y', y'', …` become independent
letters, a derivative of an expression is worked out with the chain rule. It
never asks an engine. An answer passes three checks.

**It solves the equation** (`incal.verify.odes.solves`). The answer and its
derivatives, computed by the verifier, are put into the equation. For a relation,
`y' = -\frac{G_x}{G_y}` and the derivatives of it. The two sides must be equal at random
points at which the answer has real values: with exact fractions when both sides are
rational functions, else to 20 digits. Before an answer is refused, the values are
compared with 160 digits, and a gap that rounding can explain says nothing.
Conditions of the problem (`y > 0`) and of the answer (`x > -C`) limit the points; a
condition with a constant concerns only the parts of the answer that have it.

**It has the given values** (`fits`).

**No solution is missing** (`incal.verify.ode_solutions.complete`).

- *Linear, order `n`:* the solutions are a family with `n` constants. The answer is
  linear in `n` constants, their parts are independent (Wronskian), and it has real
  values wherever the equation has. This is a proof up to the numerical values, so
  it passes.
- *First order, not linear:* where `y' = g(x, y)` with a smooth `g`, exactly one
  solution passes through each point. So (1) through 16 random points, for every slope
  that the equation allows there, a listed solution must pass; the constant that
  belongs to a point is found by solving the answer for `C`. And (2) no unlisted
  solution may run along the curves on which this reasoning fails: constants
  `y = c`, curves on which the constant of the answer has no value, on which the
  equation has the root of 0, and on which two slopes meet (envelopes). `y' = y^2`
  with `y = -\frac{1}{x+C}` fails on `y = 0`, `y = xy' + (y')^2` with `y = Cx + C^2` on
  `y = -\frac{x^2}{4}`. The status is `numeric`.
- *Higher order, not linear:* the answer has a solution for random starting values. An
  answer with fewer solutions is refused; more is not claimed, and the answer is
  called the general solution, not every solution.
- *Starting values at one place:* when the equation is smooth there and has one value
  for `y^{(n)}`, exactly one solution has them (Picard's theorem). Otherwise the check
  says that there can be more, and so does the answer. For boundary values only the
  first two checks are made.

*Measured (P5.9).* The certificate made the table above. For 956 random equations
`y' = h(x)k(y)` it accepted the relation together with the constant solutions,
refused it when one of them was missing, and refused a wrong relation. (44 more were
drawn but not checked: SymPy did not find the integral of `\frac{1}{k(y)}`, always with a
root `\sqrt{2}`, in 10 seconds.) Earlier versions failed this test: next to a missing
solution such as `y = \frac{11}{10}` the constant is a huge number that seems to fit, two
constant solutions next to each other were taken for none, and antiderivatives with
coefficients of 40 digits were refused although they are right.

*Limits.* Constant solutions are looked for between about -1,000,000 and
1,000,000, in steps of a quarter from -10 to 10 and wider ones outside; when more
than two lie between two of these places, some can be missed. An equation must be a
polynomial of degree 4 at most in its highest derivative.

**Systems** (P5.12): each equation as above; for two linear equations the two parts of the
constants are independent at a point.

**Steps** are checked like those of ADR-0017 and ADR-0019: a separated equation
follows from the one before it (multiplied by a factor that is not 0, with the lost
solutions written down), an integrated one by differentiating both sides, a
substitution by putting it back.

### 6. Methods, in the order they are tried
1. `y^{(n)} = f(x)`: integrate `n` times.
2. Separable: `\frac{dy}{k(y)} = h(x)\,dx`, after the constant solutions `k(y) = 0`.
3. Linear, first order: the integrating factor `e^{\int p\,dx}`.
4. Exact; with an integrating factor in `x` or in `y`.
5. Bernoulli: `u = y^{1-n}`.
6. Homogeneous: `y = ux`; `y' = g(ax+by+c)`: `u = ax+by+c`.
7. Riccati, when one solution is easy to find; Clairaut, and equations of a higher
   degree in `y'`, with their envelopes.
8. Linear, constant coefficients: characteristic equation, undetermined coefficients,
   else variation of parameters.
9. Cauchy–Euler: `y = x^r`.
10. `y''` without `y` (`v = y'`) or without `x` (`v(y) = y'`).
11. The answer engines (ADR-0012): their answer is shown only after the checks of
    §5, completed with the solutions that the check finds missing.
12. A power series and decimal values.

Separable comes before linear because its steps are the shorter ones when both
apply. The order inside a class follows Boyce and DiPrima, *Elementary Differential
Equations*.

## Alternatives considered
- **`classify_ode` picks the method** (docs/06 until now): SymPy's hints name the method, but
  its order is not the one of a textbook, and rules may not depend on SymPy
  (ADR-0004). The solver recognises the forms itself.
- **SymPy's `checkodesol` as the check:** it says whether an answer solves the
  equation, not whether it is complete, and it relies on `simplify`.
- **Always `y = …`:** `y^3 + y = \frac{x^3}{3} + x + C` would become Cardano's formula.
- **Lost solutions only in a note:** then the answer itself would be incomplete.
- **"No formula" as the whole answer:** starting values fix a solution, whose values
  can be worked out to any number of digits.

## Consequences
- New modules: `incal.parse.differentials`, `incal.router.odes`, `incal.pipeline_ode`,
  `incal.verify.odes`, `ode_solutions` and `ode_search`; messages in `odes.ftl`. No
  schema change: new assumptions, error keys and message keys are open sets.
- Until their solvers are built, differential equations are answered `unsolved` with
  `ode-not-yet` or `ode-system-not-yet`. Before, `y' = 2xy` was refused by the
  router with a message about equations.
- `y' = xy` is now printed as it was written, not as `\frac{dy}{dx} = xy`.
- The check needs derivatives of the functions in an answer. `\operatorname{erf}`,
  Bessel and Airy functions have none in the verifier yet; `\operatorname{erf}` comes with
  P5.10.
- A generating function that solves a differential equation (`gen028` in
  series_v1.md) can use the first-order solver after P5.10.
