# ADR-0020: Differential equations

**Status:** Accepted (2026-12-24). The product owner chose the form of the
answer, what happens to solutions that a method loses, what is answered when no
formula exists, and which systems belong to Phase 5 (§4), each the recommended
option. What an answer without a simple formula looks like was chosen on 2026-12-25 (§4),
again the recommended options. Built: §2, §3 and §5 (P5.9), the equations of the first
order (P5.10), of a higher order (P5.11), systems of two linear equations (P5.12), and
equations without a simple formula together with the methods that give a table (P5.13).
Measured on 480 problems that were written without knowing incal, and extended with what
these showed (P5.14).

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
  eigenvalues in Phase 6 (confirmed 2026-12-24). Built in P5.12, and also two linear
  equations of a higher order (`x'' = -2x + y,\ y'' = x - 2y`), and with other coefficients
  when the equation for one function has a formula (`tx' = x + y,\ ty' = x + y`).
- Starting values, also at different places (boundary values).
- Partial differential equations stay in Phase 9 (docs/10).

### 2. Tasks

| Task | Input | Answer |
|---|---|---|
| `auto`, `solve` | one differential equation, or two, with or without values | the functions that solve it |
| `euler`, `improved_euler`, `runge_kutta` | an equation of the first order with a starting value, a place and a step | the table of the steps and the approximate value |

An equation with derivatives of an unknown function is a differential equation
under `auto` and `solve`. Everything else that reads derivatives keeps its
meaning: `\frac{d}{dx}(x^2) = 2x` has no unknown function, and
`\frac{dy}{dx},\ x^2+y^2=1` is implicit differentiation.

**The methods with a table** (built in P5.13, `incal.solvers.iteration.odes`) follow the
solution of `y' = f(x, y)` in steps of the length `h`: `y'=x+y,\ y(0)=1,\ h=0.1,\ y(0.5)`.
`improved_euler` (Heun's method) is not in the first plan; it stands between the other two in
every textbook. A value is exact when it is a decimal with at most 8 places, else rounded to 8
places with `\approx`, and the method goes on with the value as it is shown, so that a reader
gets the same numbers by hand (the rule of ADR-0017 §9). The first steps are written out, all of
them are in the table. A note compares the result with the value of the solution itself.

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
  `y'` it is `x`, or `t` when `x` or `x_1` is itself an unknown function
  (`x' = y,\ y' = -x`; `x_1' = x_2,\ x_2' = -x_1`). In differentials it is `x` when `x` and `y` occur, else the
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
| **the slope as a parameter** | `y = 2xy' - 3(y')^2`: `\left(x = 2p + \frac{C}{p^2} \text{ and } y = p^2 + \frac{2C}{p}\right) \text{ or } y = 0`, and a note that `p` is the slope |
| **no formula** | the first terms of the power series, `y = 1 + \frac{x^2}{2} + \frac{x^4}{12} + O(x^6)`, and with starting values some decimal values, `y(1) \approx 1.5341` |
| **a formula with an integral that has no closed form** | `y' + y\cos x = \sqrt{x},\ y(0) = 1`: `y = e^{-\sin x}\left(1 + \int_0^x \sqrt{t}\,e^{\sin t}\,dt\right)`, `y(1) \approx 0.9388` |
| **a linear equation whose solutions are series** | `y'' = xy`: `y = C_1\sum_{k=0}^{\infty} \ldots + C_2\sum_{k=0}^{\infty} \ldots`, and a note with their names, `\operatorname{Ai}(x)` and `\operatorname{Bi}(x)` |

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
- **Two functions** share their constants. The function that the steps find first has the
  simple form, `x = C_1e^{-t} + C_2e^{3t}`; the other one is written with the same constants,
  `y = -2C_1e^{-t} + 2C_2e^{3t}`. A system without a solution has the answer
  `(x, y) \in \varnothing`. The letters are the ones of the input, `x_1` and `x_2`, or
  `f(x) = \sin x \text{ and } g(x) = \cos x`.
- **Whole numbers:** infinitely many constant solutions are a family,
  `y = k\pi`, with the condition `k \in \mathbb{Z}` (ADR-0017 §5).
- **Real functions only.** Complex roots of a characteristic equation become
  `\sin` and `\cos`; `\ln\lvert x\rvert`, not `\ln x`, where `x` can be negative.
- **Where an answer holds:** with starting values, the largest interval around the
  starting place on which the answer is a solution, as a condition. Without them,
  the conditions on the constant when it has any (`x > -C` for
  `y = \frac{(x+C)^2}{4}`). An end that cannot be written down is given by what
  fails there: `u = -\sqrt{t^2+\tan t+25}` with `-\frac{\pi}{2} < t < \frac{\pi}{2}` and
  `t^2+\tan t+25 > 0`. With letters in the equation no interval is claimed.
- **One side of the starting place:** `y' = \sqrt{y},\ y(0) = 0` has
  `y = \frac{x^2}{4}` for `x \ge 0`. When the equation itself has no value at the
  starting place (`y' = \frac{1}{2\sqrt{x}},\ y(0) = 1`), the solution next to it
  that goes to the given value is the answer, with `x > 0`, and a note says so.
- **Bars:** where the interval fixes the sign, the formula has none:
  `y' = \frac{1}{x},\ y(-1) = 0` gives `y = \ln(-x)` for `x < 0`.
- **An interval without starting values:** when the factor of the highest derivative
  is 0 somewhere, and the integrals have a formula only between such places, the
  answer is for one interval: `(1-x^2)y' - xy = 1` gives
  `y = \frac{\arcsin x + C}{\sqrt{1-x^2}}` for `-1 < x < 1`. The first step says so. It is
  the interval of the starting value, or else the one where the factor is positive
  as it is written.
- **Values at two places** (boundary values) can leave a constant open, or
  contradict each other: `y'' + y = 0,\ y(0) = 0` gives `y = C_2\sin x` with `y(\pi) = 0`,
  and `y \in \varnothing` with `y(\pi) = 1`.
- **Letters** in the equation give the main case with its conditions (ADR-0017 §8):
  `y'' + ky = 0` is answered for `k > 0`, and `my'' + cy' + ky = 0` for
  `c^2 - 4km > 0`.
- **A second value** gives a letter of the equation (`y' = ky,\ y(0) = 1,\ y(1) = 2`
  gives `k = \ln 2`), or is checked: it belongs to the same solution only when that
  solution holds between the two places. `y' = y^2` with `y(0) = 1` ends at
  `x = 1`, so a value at 2 says nothing about it, and the answer says this.
- **No numbers without a real value.** `y' = \sqrt{y},\ y(0) = -1` is refused with the
  part that has no value, `\sqrt{-1}`. The formula `2\sqrt{y} = x + 2\sqrt{-1}` would
  pass every check that works with complex numbers.
- **When there is no simple formula** (confirmed 2026-12-25), in this order:
  1. A formula with a definite integral, as a last resort: only when no closed form is
     found, and a note says so. The integral starts at the starting place.
  2. A power series. All its terms when they follow a simple rule, else the first ones with
     `O(\ldots)`, about the starting place, or about 0. Solutions that have names (Airy and
     Bessel functions) get them in a note: the steps can be followed by hand, and the
     name can be looked up.
  3. Decimal values at some places next to it, when the starting values fix the solution.
     They are in the field `values` of the answer, which is new and optional
     ([docs/09](../09-api-cli-and-report.md) §1.3).
- **A characteristic equation without simple roots** (`y''' + y' + y = 0`, with
  `r^3 + r + 1 = 0`) gives a formula with rounded numbers and `\approx`:
  `y \approx C_1e^{-0.6823x} + e^{0.3412x}\left(C_2\cos 1.1615x + C_3\sin 1.1615x\right)`. It is
  shorter than Cardano's formula and says more than a series. Roots with a simple form stay
  exact.
- **Systems that are not linear** (`x' = x - xy,\ y' = xy - y`) get first terms and decimal
  values when starting values are given (confirmed 2026-12-25), and no answer without them.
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
- *Higher order, not linear:* the answer has a solution for starting values of every
  kind: `y` and `y'` with both signs, of the usual size, and each of them small. The
  constants are found from a formula, by the secant method for one of them, or by
  Newton's method. An answer with fewer solutions is refused; more is not claimed, and
  the answer is called the general solution, not every solution. The kinds came from
  random testing: with starting values that happened to lie on one side, the check had
  accepted `y = 2C_1\tanh(C_1x + C_2)` for `y'' + yy' = 0`, without the solutions with `\tan`.
- *Solutions that a family only comes near to* (P5.14). `y'' = -\frac{2}{y^3}` has
  `y = \pm\sqrt{\frac{(C_1x + C_2)^2 - 2}{C_1}}`, and for `C_1 \to 0` also
  `y = \pm\sqrt{C_1 \pm 2\sqrt{2}\,x}`, which no constant gives. Random starting values never meet
  such a solution, because it needs one exact slope. So for some `y` the check looks for the
  slopes at which a constant of the answer goes to 0 or has no bound, and at which the usual
  reasons for a lost solution hold (`y^{(n)} = 0`, a factor that is 0). For these starting values
  the answer must have a solution, not one that is close. A constant that is only huge, or that
  has a value on one side of such a slope and another one on the other side, is no solution.
  A constant solution is tried also when the equation says nothing about `y''` there: `y = 0` for
  `yy'' = 2(y')^2 + y^3`. `y = \frac{1}{C_1\cos x + C_2\sin x}` does not have it, however large the
  constants are, but `y = \frac{C_1}{\cosh(C_1x + C_2)}` has it for `C_1 = 0`.
  The same holds for a relation: `y - \ln|e^y + C_1| = C_1(x + C_2)` only comes near to
  `y = -\ln(C_1 - x)`, a solution of `y'' = y'e^y`.
- *Speed* (P5.14). The constants are looked for in derivatives that are worked out first: for five
  of the slowest equations the check then evaluates 1.6 to 150 times fewer terms. What is found is
  put into the derivatives as the rules give them, so working them out cannot make a wrong constant
  pass.
- *Solutions that turn round* (P5.14, order 2). `yy'' - (y')^2 = y^3` has
  `y = \frac{C_1^2}{2\sinh^2\left(\frac{C_1x}{2} + C_2\right)}`, and each piece of it could be listed as a
  formula of its own that holds on one side of the turn only. So the check follows a solution by numbers
  through a place with `y' = 0`, and one formula with the same constants must have the values
  before and after it.
- *Letters* get random numbers for which the conditions hold and the equation has
  values: `y' = \frac{x}{\sqrt{c - x^2}}` is looked at for a `c > 0`.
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

**Clairaut's equation** `y = xy' + f(y')`: when `C` has no formula, the check uses that the
derivative of the equation is `(x + f'(y'))y'' = 0`. The answer needs the lines
`y = Cx + f(C)`, and at random `x` a curve for each number `p` with `x + f'(p) = 0`.

**The slope as a parameter** (P5.14, `incal.verify.ode_parametric`). `x = X(p)` and `y = Y(p)`
solve `F(x, y, y') = 0` when `F(X, Y, p) = 0` and `Y'(p) = p\,X'(p)`, so that `p` is the slope of
the curve. Nothing is missing when through each `(x_0, p_0)` of the equation one of these curves
goes, and when every solution with a slope that does not change is there, which is a line:
`p = \varphi(p)` for `y = x\varphi(y') + \psi(y')`.

**The interval** (`incal.verify.ode_intervals`). The claim has three parts: the
starting place is inside, everything that the formula, its derivative and the
equation need is met on the whole interval, and at each end one of these needs
fails. An end at which nothing fails is refused, because the interval would be too
small.

**Systems** (P5.12, `incal.verify.ode_systems`). Both formulas are put into both equations.
Then the check counts the constants that the solutions must have:

- When the equations can be solved for the highest derivatives `x^{(p)}` and `y^{(q)}`,
  there are `p + q`, because the values of `x, \ldots, y^{(q-1)}` at one place can be chosen
  freely and fix the solution.
- Otherwise the system has constant coefficients, and with `D` for the derivative it is a matrix
  of polynomials in `D`. The degree of its determinant is the number (Chrystal's theorem):
  `x' + y' = x,\ x' + y' = y` has one constant, not two. For other coefficients nothing
  is claimed, and there is no answer.

The answer must have this many constants, be linear in them, and their parts must be
independent. Given values are linear equations for the constants of the whole family; their
rank says how many constants stay, and a contradiction means that there is no solution.
The interval must be the largest one for both formulas together.

A system that is not linear has no such family. When a function stays at its starting value
(§6, P5.13), the two formulas solve both equations and have the given values, and they are the
only solution because the right sides of the equations have a power series at that place.
`x' = \sqrt{y},\ y' = x` with `x(0) = y(0) = 0` has none: `x = y = 0` is a solution and
`x = \frac{t^3}{36},\ y = \frac{t^4}{144}` is another one, so nothing is claimed.

**Random places on both sides of 0** (`incal.verify.both_sides`, P5.12). `\lvert t\rvert = t` holds
wherever `t > 0`. A check at 6 random places sees only such places about once in 20 times,
and then it accepted a wrong sign for `t < 0`: of 500 repeated checks of false statements
such as `\ln t^2 = 2\ln t` 18 to 26 had passed. Now every check with random places looks on
until the `u` of each `\lvert u\rvert` and `\sqrt{u^2}`, and each letter, had both signs. None of the
500 passes any more. This check is used in all chapters, not only for differential equations.

**Series** (P5.13, `incal.verify.ode_series`). In powers of `u = x - a`, a linear equation with
polynomials as factors turns `u^e` into `\sum_s Q_s(e)\,u^{e+s}` with polynomials `Q_s`. For a
series `\sum_k t(k)\,u^{mk+p}`, the coefficient of a power is a sum of `Q_s\cdot t`, and divided
by one of the `t` it is a rational function of `k`. When this function is 0, the terms cancel for
every `k`, and the few powers before that are added up exactly. So a series with all its terms
is *proved* to solve the equation, with `\ln x` in front of it too, and where it converges
follows from the same quotient. First terms with `O(x^6)` are put into the equation: at an
ordinary place there is exactly one solution for each choice of the starting values, and its
coefficients are fixed one after the other, so they are right when both sides agree as far as
they are known. No solution is missing when the constants reach all starting values, or when
the `n` parts of a linear equation have independent first terms. The names in a note are put
into the equation at some places before they are shown.

**Decimal values** (`incal.verify.ode_numbers`). The solution is followed from its starting
place by extrapolation (Gragg, Bulirsch and Stoer), twice, in different ways, and every shown
decimal has to agree with both. No value is given behind a place where the solution ends: what
must not be 0 or negative is looked at on the whole way.

**Rounded formulas** (`incal.verify.ode_decimals`). `-0.6823` stands for *one* accurate number,
at most half a unit of its last place away. The verifier finds this number again: as a root of
the characteristic equation, which it reads from the equation itself, or from the starting
values. The formula with the accurate numbers must then pass the checks of every other answer.

**Tables** (`incal.verify.ode_tables`). The whole method is done again from the equation as it
was written, with one general scheme for the three methods (their Butcher tableaus), and every
number in the steps and in the table must be the same.

**Steps** (`incal.verify.ode_steps`). A step says something about the solutions, and
that is checked, not the way it was found:

- another form of the equation must give the same slope `y'` at every point;
- an equation of integrals, `\int \frac{dy}{y} = \int 2x\,dx`, is differentiated and must
  give this slope again;
- an integrating factor must make the left side a derivative, or the equation
  exact; the function of an exact equation is checked by its two derivatives;
- a substitution must turn solutions into solutions of the equation for the new
  function, whose steps are checked in the same way;
- a relation or a formula must solve the equation, as the answer does;
- a starting value must be put in correctly, the constant must solve what comes
  out, and the interval must be the largest one;
- for a system (`incal.verify.ode_system_steps`): a combination of two equations is `p` times
  the one minus `r` times the other; a function that is put into an equation is the one that
  was found; and an equation for one function has all these checks inside.

*Measured (P5.10).* A test changes every step in the solutions of 26 equations on purpose
(one more in a result, twice the result, another starting value, a shifted
condition), chosen so that every rule occurs; none of the changed steps is accepted.
Before that test, three kinds were: a formula after a starting value was put in was
not checked again, a separated `h(y)` could have `x` in it, and the conditions of a step
were not looked at. With the methods of P5.14 it showed three more: a changed condition in the
step about the characteristic roots, a root that was split where its parts have no real value
(`\sqrt{\frac{y}{x+1}}` for `x > -3`), and `y = x`, which solves
`y' = \sqrt{\frac{1-y^2}{1-x^2}}`, as a constant solution.

### 6. Methods, in the order they are tried
First order (`incal.solvers.odes`, built in P5.10):

1. `y' = f(x)`: integrate. (`y^{(n)} = f(x)`, `n` times: P5.11.)
2. Separable: `\frac{dy}{k(y)} = h(x)\,dx`, after the constant solutions `k(y) = 0`.
3. Linear: the integrating factor `e^{\int p\,dx}`, or none when the left side is
   already a derivative, as in `xy' + y = \sin x`.
4. Exact.
5. Bernoulli: `u = y^{1-n}`.
6. Exact with an integrating factor in `x` or in `y`; this also solves
   `y' = \frac{1}{x+y}`, with the answer `x = Ce^y - y - 1`. Or with a factor `x^ay^b`, when both
   parts are sums of powers (P5.14): comparing coefficients gives two linear equations for `a`
   and `b`, as in `y(1+2xy)\,dx + x(1-xy)\,dy = 0`.
7. Homogeneous: `y = ux`; `y' = g(ax+by+c)`: `u = ax+by+c`; a quotient of two lines:
   measured from the point where they meet.
8. Riccati, when a simple function is one solution.
9. A combination of `x` and `y` as the new unknown (P5.14, `incal.solvers.odes.combination`),
   when only `x` and `u` are left: `u = e^y` for `y' + 1 = 4e^{-y}\sin x`, `u = xy` or `u = x^my^n` when
   `\frac{xy'}{y}` depends on it alone, `u = \frac{y}{x}` for `xy' = y + x^2\cos^2\frac{y}{x}`, and
   `u = x^2 + y^2` for `x + yy' = x(x^2+y^2)^2`.
10. The factor `\frac{1}{x^2+y^2}` (P5.14): `x\,dy - y\,dx = (x^2+y^2)\,dy` has
    `\arctan\frac{y}{x} - y = C`.

An equation written with differentials that is exact as it stands is solved as such
before 3.

An equation in which `y'` is not alone:

1. Clairaut's equation `y = xy' + f(y')`, also with two signs of a root
   (`(y - xy')^2 = 4 + (y')^2`) and with an envelope for one side of 0 only
   (`y = xy' - \sqrt{y'}` for `x > 0`).
2. Solved for `y'`, when that is simple: each value is an equation of its own, and their
   answers are put together, with their envelope. `(y')^3 - x^2y' = 0` has
   `y = \frac{x^2}{2} + C`, `y = C - \frac{x^2}{2}` and `y = C`.
3. The slope as a parameter (P5.14, `incal.solvers.odes.parametric`), when the equation is
   easily solved for `y` or for `x`: `y = g(x, y')` is differentiated, and turned over it is an
   equation for `x` as a function of `p = y'`. It is linear for Lagrange's equation
   `y = x\varphi(y') + \psi(y')`, and an integral for `y = g(y')` and `x = g(y')`. Slopes that the
   division loses give lines.

**Splitting a root** `\sqrt{\frac{y}{x+1}}` into one with `x` and one with `y` is right only
where both have a value. The step says where: `x > -1`, `\lvert x\rvert < 2`, or nothing when
the part with `x` is always positive (P5.14; before that it said `x > 0`).

Higher order (built in P5.11):

1. `y^{(n)} = f(x)`: integrate `n` times.
2. Linear with constant coefficients, also after a division (`xy'' + xy = 0`): the
   characteristic equation. For a right side other than 0, one solution of the whole
   equation: with unknown coefficients when the right side is a sum of polynomials
   times `e^{ax}`, `\cos bx` and `\sin bx`, else by variation of parameters.
3. Cauchy–Euler, also in `x - a`: `y = \lvert x\rvert^r`, and `\ln\lvert x\rvert` in the place of `x`.
4. The equation is a derivative as it stands: `(1+x^2)y'' + 4xy' + 2y = 0` is
   `\left((1+x^2)y' + 2xy\right)' = 0`, and `yy'' + (y')^2 = x` is `(yy')' = x`. An equation of a
   lower order with one more constant is left.
5. Without `y`: `v = y'`. When the equation says the same of `cy` as of `y`, as
   `xyy'' - x(y')^2 = yy'` does: `v = \frac{y'}{y}` (P5.13). Without `x`: `y' = v(y)`. The
   equations of the first order go through the methods above. Where a formula divides by a
   constant, `C = 0` is a case of its own: `y'' = 2yy'` has `y = C_1\tan(C_1x + C_2)`,
   `y = -\frac{1}{x + C_1}`, one more family and `y = C_1`.
   Also `(y'')^2 = 1 + (y')^2` and `y''' = (y'')^2`, where the first equation is not solved for
   `v'` or has `v` in it alone (P5.14). A new unknown `u = g(y)` takes the square of `y'` out of
   `y'' = A(y)(y')^2 + B(x)y' + D(x, y)` when the rest becomes linear (P5.14,
   `incal.solvers.odes.new_unknown`): `yy'' - (y')^2 = y^2\ln y` is `u'' = u` for `u = \ln y`.
6. Linear of order 2, a new variable (P5.13): with `t = \int\sqrt{q}\,dx` some equations get
   constant coefficients. `4xy'' + 2y' + y = 0` has `y = C_1\cos\sqrt{x} + C_2\sin\sqrt{x}`.
7. Linear of order 2, a new function (P5.13): `y = v\,e^{-\frac{1}{2}\int p\,dx}` takes `y'` out of
   the equation. `y'' - 4xy' + (4x^2 - 1)y = 0` becomes `v'' + v = 0`.
8. Linear of order 2 with one solution that is easy to see (a polynomial up to
   degree 6, `e^{kx}`, `\frac{1}{x}`, `\frac{\sin x}{x}` and some more): `y = uy_1` leaves an equation of
   the first order for `u'`. `(1-x^2)y'' - 2xy' + 2y = 0` has `y_1 = x`.
9. Linear of order 2 with solutions `h(x)P(x)`, `P` a polynomial (P5.13,
   `incal.solvers.odes.known_shapes`): the places where the factor of `y''` is 0, and large `x`,
   leave only a few candidates for `h`. `x^2y'' + x^2y' - 2y = 0` has `\frac{x - 2}{x}` and
   `\frac{(x + 2)e^{-x}}{x}`, and `xy'' - 2y' + xy = 0` has `\sin x - x\cos x`. This finds many of the
   solutions that Kovacic's algorithm finds, with an ansatz that a reader can check.

`y' = \pm\sqrt{a^2y^2 - b^2}`, which comes out of `yy'' = 1 + (y')^2` (a hanging chain), is solved
with both signs at once, `y = \frac{b}{a}\cosh(ax + C)`: one sign alone holds on one side only
(P5.13). The same is done for every `y' = \pm\sqrt{\ldots}` that comes out of `y'' = f(y)`, because
such a solution turns round where `y' = 0` (P5.14). `y'' = e^y` has
`y = \ln\left(\frac{C_1^2}{2\sinh^2\left(\frac{C_1x}{2} + C_2\right)}\right)` and two more
families. Before, its answer was a relation for each of the two directions. And
`y' = \pm y\sqrt{ay^n + b}`, which comes out of `yy'' - (y')^2 = ky^m`, has the solutions
`y^n = \frac{b}{a\sinh^2 u}`, `-\frac{b}{a\cosh^2 u}`, `-\frac{b}{a\cos^2 u}` and `\frac{4}{an^2(x + C)^2}`, with
`u = \frac{n\sqrt{|b|}}{2}x + C`. A form without a real `y` is left out, and for odd `n` the forms
that differ in the sign of `y` are given one by one. A constant solution on which the factor of
`y''` is 0 is put back in a step of its own. With a letter whose sign is not known, the main case is
answered, with its condition: `y'' + \lambda e^y = 0` has
`y = \ln\left(\frac{C_1^2}{2\lambda\cosh^2\left(\frac{C_1x}{2} + C_2\right)}\right)` for `\lambda > 0`.

Values at one place are put into a nonlinear equation as early as possible: `y'' = 6y^2`
with `y(0) = 1,\ y'(0) = 2` gives `(y')^2 = 4y^3` after the first integral, and `y = \frac{1}{(1-x)^2}`,
although the equation has no simple formula for other values.
Before that, the solver looks whether the given value of `y` is one at which `y` stays:
`y'' + \sin y = 0,\ y(0) = \pi,\ y'(0) = 0` gives `y = \pi`.

Two linear equations for two functions (built in P5.12, `incal.solvers.odes.systems`):

1. An equation with one function only, `x' = 2x`, is solved on its own. Its solution goes into
   the other equation, which then is one for the second function.
2. An equation with a function that has no derivative there, `x' = x + 2y`, is solved for it:
   `y = \frac{x' - x}{2}`. This goes into the other equation, which becomes one of the second
   order for `x` alone. Its solution gives `y` without new constants.
3. Otherwise the equations, or their derivatives, are combined so that the highest
   derivative of a function cancels: `x' + y' = 2x,\ x' - y' = 2y`. Each time an order gets
   smaller, so 1 or 2 comes up. A combination can also leave no function at all:
   `x' + y' = 1,\ 2x' + 2y' = 3` has no solution, and `x' + y' = 3x,\ 2x' + 2y' = 6x`
   leaves one function free, which is said.

The equation for one function goes through the methods above, and its steps stand inside
the step. When there is a choice, the function is eliminated that leaves the simpler
equation. The classic way with eigenvalues and eigenvectors comes in Phase 6 with
matrices, for systems of any size.

When none of these gives a formula (built in P5.13), in this order:

1. The methods above once more, and an integral without a closed form is left as it is
   (§4): `y'' + y = e^{x^2}`.
2. Constant coefficients with rounded roots of the characteristic equation.
3. A power series, for linear equations with polynomials as factors. `y = \sum a_kx^k` leads to
   a recurrence, `(k+1)(k+2)a_{k+2} = a_{k-1}` for `y'' = xy`. With two terms it has a formula
   for all coefficients, written with factorials when that is possible; else the first terms
   are the answer. Next to a place where the factor of `y''` is 0, this is the method of
   Frobenius, `y = x^r\sum a_kx^k`, with a logarithm when one is needed.
4. First terms for every other equation: `y = 1 + a_2x^2 + a_3x^3 + \ldots` is put into both
   sides, and the powers give one coefficient after the other. Systems with starting values
   are done in the same way.

Before that, a system with starting values is looked at for functions that do not change
(`incal.solvers.odes.resting`). `x' = x - xy,\ y' = xy - y` with `x(0) = y(0) = 1` has the
solution `x = 1` and `y = 1`. With `x(0) = 2,\ y(0) = 0` the second equation holds for `y = 0`,
whatever `x` is, and `x' = x` is left: `x = 2e^t \text{ and } y = 0`.

The answer engines (ADR-0012) are asked for integrals only, not for differential equations.
This was measured on 2026-12-25, not built. 163 textbook equations had no formula with the
methods of that time. Maxima, Giac or FriCAS gave an answer without an open integral or a
Bessel function for 43 of them. Several of these have complex numbers inside
(`\operatorname{Ei}((1+i)x)`) or are an inverse Laplace transform that was not worked out.
Most of the others became methods with steps: a new variable, a new function, solutions with a polynomial,
`v = \frac{y'}{y}`, both signs of a root at once. Now 24 of the 163 have a formula, 44 one with
an integral, 20 one with rounded roots, 72 a series or first terms, and 3 no answer.

Separable comes before linear because its steps are the shorter ones when both
apply. The order inside a class follows Boyce and DiPrima, *Elementary Differential
Equations*.

**How an answer is chosen** (`incal.pipeline_ode`). The methods propose answers, and
the first one that passes every check of §5 is shown. A method that needs an engine
for an integral is kept back while another method can do without it; its answer
has the status `partial_steps`. An answer that is refused is tried once more for
`x > 0` only, or for `x < 0` when the starting place is there. When the factor of the
highest derivative is 0 somewhere, the methods are also tried between such places
(`incal.solvers.odes.places`), first without engines.

**Integrals** come from the solver for integrals (docs/06), with their steps
inside the step. An integral that was looked for in vain is not looked
for again in the same solution. Where an engine closes one, two right forms of the
answer can appear in different runs: in the normal mode the first engine that
answers is taken ([ADR-0012](0012-oracle-portfolio.md)). With `complete=True`, as in
the tests and corpora, the answer is always the same.

**Letters:** what the integrals and the formula need (`a \ne 0`, `ab > 0`) becomes a condition
(`incal.solvers.odes.letters`). A constant solution that needs the opposite is left
out: `y' = a + by^2` is answered for `\frac{a}{b} > 0`, where `y^2 = -\frac{a}{b}` has no
solution.

*Measured (P5.10).* 317 textbook equations have full steps, and in their answers is every
solution that was followed by numbers without the engine (Runge–Kutta, 11 digits).
For 57 of them, with a starting value and without letters, the numbers also find where
the solution ends, and the answers hold up to these ends (`tests/data/first_order_odes.toml`,
`tools/ode_references.py --check`). Of 430 random equations 381 were answered and 49
were not; no answer was wrong.

*Measured (P5.11).* 267 textbook equations of a higher order have full steps
(`tests/data/higher_order_odes.toml`, `tools/higher_ode_references.py --check`), 51 of them
with the places where the solution ends, and the first list has 337 equations now. A test
changes every step in the solutions of 54 equations on purpose, and another one prints
every message of this chapter. Of 300 random equations of a higher order, on the final
code but for one fix, 267 were answered, 26 were not, and 7 took longer than 40 seconds; of
250 of the first order 215 were answered. No answer was wrong; the few for which no
solution could be followed by numbers were put into their equations instead. Random testing found
three mistakes that the lists had not shown: an incomplete answer that was accepted (§5),
a renamed constant that was missed inside a logarithm (such answers were refused), and
values at two places that took 20 seconds. All 267 solutions are the same with another hash
seed.

*Measured (P5.12).* 129 textbook systems have the solutions that were followed by numbers,
with all their constants (`tests/data/ode_systems.toml`, `tools/ode_system_references.py
--check`), 17 of them with the places where the solution ends; 4 have no solution, and 8
have letters. A test changes every step in the solutions of 21 systems on purpose.
Of 360 random systems 260 were answered, and no answer was wrong. Of the others 84 have no
formula with these methods, mostly a characteristic equation of degree 3 or 4 without a
simple root, or an integral such as `\int e^{2t}\tan t\,dt`; 7 are not linear, for 7 the values
could not be used, and 2 took longer than 40 seconds. Random testing
found that right answers were refused when two exponents are far apart, also for one
equation: `y'' + 200y' + y = 0` had no answer in P5.11. The answers are the same with another
hash seed.

*Measured (P5.13).* 94 textbook equations have a series or first terms that agree with
the solutions followed by numbers with 45 digits (`tests/data/ode_series.toml`,
`tools/ode_series_references.py --check`), and for 37 of them every shown decimal of the
values is right. The lists with formulas have 357 equations of the first order, 366 of
a higher order and 139 systems now. Tests change every step in the solutions of
74 equations with a formula, 25 with a series and 26 systems on purpose. 500 random
equations and systems all got an answer, and no answer was wrong: each one was compared with
numbers or coefficients that were computed without the engine.
Four mistakes came out of the checks: a step could name the value of `y'(0)` as the one of
`y(0)`; a formula could have the wrong sign after the starting values were put in, in a step,
not in an answer; a solution that stays at its starting value was written as `y = 1 + O(t^8)`;
and `y = 0` was accepted for `y' = y\sqrt{y-c^2}`, where the root has no real value.

*Measured (P5.14).* 480 problems by an author that had not seen incal
([ode_v1.md](../../engine/tests/corpora/ode_v1.md)). The engine of P5.13 answered 461 with full
steps. Four of these answers were wrong or not complete: one had a solution that does not have
the starting value (`\frac{dh}{dt} = -k\sqrt{h},\ h(0) = h_0`), two had no solutions that turn
round (`y'' = e^y`), and one with an open integral did not say where it holds. No list of our own
had shown this. With what is described above all 480 are answered, 371 with a formula, and
every answer has the solutions that were followed by numbers; the CI job `odes` checks it.
The lists with formulas have 397 equations of the first order, 13 with the slope as a
parameter and 394 of a higher order now, and the test with changed steps has 104 equations.
720 random equations of these kinds were compared with solutions followed by numbers. No formula
or number was wrong, but `yy'' - (y')^2 = y^3` had an answer without the solutions that turn round,
and the check of the completeness had not seen it. Both now know these solutions. Two simple
equations had no answer at first: `(y')^2 = 4 - x^2`, because the same check looked at `x = 2`,
the end of the domain, and `(y'-3)(y'+e^x) = 0`, which is now split by its factors.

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
- An equation without an answer says why: `ode-no-formula`,
  `ode-values-not-used` (with the solutions, when only the given values cannot be put
  in), `ode-values-apart`, `ode-start-singular`; a system also `ode-system-nonlinear`,
  `ode-system-dependent` and `ode-system-free`.
- **What the first-order solver does not do (P5.10):**
  - Two values for two letters (`y' = ay + b,\ y(0) = 1,\ y(1) = 2`), two values in an
    answer that stays a relation, and a value at a place where only the limit of the
    formula exists (`xy' + y = e^x,\ y(0) = 1`).
  - Equations that are not simple for `y`, `x` or `y'` (P5.14): `(xy')^2 = y^2 - x^2`,
    `yy' = x + (y')^2`, `e^{y'} = xy`, `y = xy' + \sin y'`, `y = 4xy' - 2e^{y'}`.
- **What the solver for higher orders does not do (P5.11):**
  - Eigenvalue problems: `y'' + \lambda y = 0,\ y(0) = 0,\ y(\pi) = 0` asks for which
    `\lambda` there is a solution other than 0. The answer is `y = 0` with the condition on
    `\lambda` under which it is the only one.
  - Nonlinear equations whose second integral has no formula for `y` stay a relation, on
    the stretches on which `y` rises or falls. `y'' = e^y` has a formula since P5.14, but not with
    the values `y(0) = 2,\ y'(0) = 0`: these have first terms and decimal values.
  - `y''' = 1 + (y'')^2` and `x^2y'' = x^2 + (y')^2` have first terms only, and `(y'')^2 = x` has no
    answer. Values at two places for `y'' = 1 + (y')^2`, `y(0) = 0,\ y(1) = 0`.
  - `yy'' - (y')^2 = y^3 + y^2` and `y'' = y + 2y^3` have first terms only. The one for
    `yy'' - 3(y')^2 = xyy'`, whose formula has an integral inside of a root, takes over a minute.
  - `y'' = (y')^2\cos x`: the second integral needs three cases of the constant. The answer has
    the first terms only.
  - Letters: one case is answered, with its condition (`c^2 - 4km > 0` for
    `my'' + cy' + ky = 0`). The other cases need the condition in the question
    (`c^2 < 4km`).
- **What the solver for systems does not do (P5.12):**
  - Equations without a derivative next to a differential equation (`x' = y,\ x + y = t`).
  - Without starting values: nonlinear systems (`x' = x - xy,\ y' = xy - y`), and systems whose
    equation for one function has a characteristic equation of degree 3 or higher without a
    rational root (`x'' = x + 3y' + y,\ y' = 3x' - x - 2y`). With starting values both have
    first terms and decimal values since P5.13. When one function stays at its value and the
    other one has no formula, the first one is written as `y = O(t^6)`, not as `y = 0`.
  - Values at a place where the factor of a derivative is 0 (`tx' = x + y,\ ty' = x + y` with
    `x(0) = 0`).
- **What is not done without a formula (P5.13):**
  - A series has its general term only when the recurrence has two terms; else the answer has
    the first terms, up to `O(x^6)`.
  - No numbers at a singular starting place (`xy'' + y' + xy = 0,\ y(0) = 1` has a series, but
    no decimal values next to it), and no decimal values alone where the equation is not smooth
    at the start.
  - Bessel equations with a letter `\nu`, and rounded roots with values at several places or
    for systems.
  - `4 - C^2 > 0` is shown as it is, not as `-2 < C < 2`.
  - Slow: `yy'' = (y')^2 + yy'\cos x` takes 40 seconds, `y'' - 2y' + 10y = \sec x` 28,
    `y^3y'' + 4 = 0` 16 and `y'' = e^y` 13.
- **Formulas that can be read (2026-12-26).** An antiderivative of an engine is used only when a
  person can read it. `y' = y + \frac{1}{1+y^2},\ y(1) = 1` had a formula with more than 30,000
  characters, because the root of `y^3 + y + 1` needs square roots inside of cube roots. Now no
  engine is asked for an integral whose denominator has such a factor
  (`rational.is_beyond_roots`), and a formula with more than 300 nodes is not taken
  (`MAX_FORMULA`; in the 580 equations measured, the readable ones have at most 134, the others
  7,000 and more). Such an equation is answered like one without a formula: an open integral, or
  the first terms and decimal values. It also takes seconds, not a minute.
- **Conditions on letters reach the integrals (2026-12-26).** `y' = y^2 + c,\ c < 0` has a formula
  with full steps, and `y' = \sqrt{a^2-y^2},\ a > 0` is answered with `a`, not with `|a|`
  (`incal.solvers.given.under`; the conditions are read as in docs/04 §4.2).
- New modules of P5.13: in `incal.solvers.odes` `series_linear`, `series_general`,
  `series_frobenius`, `series_names`, `series_letters`, `series_terms`, `decimal_roots`, `change`,
  `known_shapes`, `both_signs` and `resting`; `incal.solvers.iteration.odes`; `incal.router.ode_tables`;
  `incal.pipeline_ode_series`, `pipeline_ode_decimals` and `pipeline_ode_tables`; in
  `incal.verify` `ode_series`, `series_strands`, `ode_series_steps`, `ode_frobenius_steps`,
  `ode_terms_steps`, `ode_numbers`, `ode_decimals`, `ode_decimal_steps` and `ode_tables`.
  Messages in `odes_series.ftl`, `odes_decimals.ftl` and `odes_tables.ftl`. The schema got one
  optional field, `answer.values`.
- New modules of P5.14: `combination`, `new_unknown` and `parametric` in `incal.solvers.odes`,
  `incal.verify.ode_parametric`, `incal.parse.indices` for names such as `T_a`, and
  `incal.corpus_odes`, which compares answers with the references of the corpora.
- `y' = xy` is now printed as it was written, not as `\frac{dy}{dx} = xy`.
- The check needs derivatives of the functions in an answer. `\operatorname{erf}`,
  `\operatorname{Ei}`, `\operatorname{li}` and the like have them, and `\operatorname{Li}_n` since
  P5.13; Bessel and Airy functions do not, and occur in notes only.
- Two changes outside of this chapter: `x^2 = a^2` gives `x = a` or `x = -a` (before
  `\pm\sqrt{a^2}`), also inside the quadratic formula with letters; and
  `\int \frac{dx}{-x^2+x-2}` has full steps (the rule `int.minus_in_front`).
- A generating function that solves a differential equation (`gen028` in
  series_v1.md) can use the first-order solver after P5.10.
