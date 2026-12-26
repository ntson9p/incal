# 04 · LaTeX input: parsing and interpretation

LaTeX describes how math **looks**, not what it **means**. `f(x)` may be a
function call or a product; `dx` may be a differential or `d·x`; `e` may be
Euler's number or a variable. A solver that guesses silently will solve the
wrong problem. This document specifies a parser that resolves these cases with
explicit, reportable rules.

Decision: **write our own parser** ([ADR-0005](adr/0005-own-latex-parser.md)).
The spike showed that SymPy's ANTLR backend silently drops input and that both
SymPy backends read `e^{i\pi}` as a product of free symbols and evaluate
eagerly (`\log_2 8 → 3`) ([spike](../research/spikes/README.md)).
Estimated effort: 6–8 engineer-weeks for a robust first version.

## 1. Pipeline

```mermaid
flowchart LR
    L[LaTeX string] --> N[1 Normalize<br/>macros, spacing, Unicode]
    N --> T[2 Tokenize]
    T --> P[3 Pratt parse<br/>raw presentation AST]
    P --> I[4 Interpret<br/>disambiguation rules + context]
    I --> V[5 Validate<br/>arity, limits, sizes]
    V --> O[IR + assumptions + alternatives]
```

1. **Normalize.** Expand or drop presentation-only macros:
   `\dfrac/\tfrac → \frac`, `\left`/`\right`/`\big…` → plain brackets,
   spacing (`\,`, `\;`, `\!`, `\quad`), `\displaystyle`, `\limits`, colour and
   font macros (`\color`, `\mathbf`, `\boldsymbol`); `\mathrm{d}`,
   `\operatorname{d}` and MathLive's `\differentialD` → differential marker;
   `\exponentialE`, `\imaginaryI` → constants; Unicode (`×`, `÷`, `π`, `√`,
   `−`, `≤`, `∞`) → LaTeX equivalents. Keep a source map so error positions
   refer to the original string.
2. **Tokenize** into numbers (respecting the locale's decimal separator),
   letters, commands, operators, brackets, `^`, `_`, `&`, `\\`, `'`.
3. **Pratt parse** into a *raw* tree that keeps juxtaposition explicit
   (`Juxt(a, b)`) instead of deciding "product" or "function call". Big
   operators (`\int`, `\sum`, `\prod`, `\lim`) and `\frac`, `\sqrt`, environments
   (`pmatrix`, `bmatrix`, `vmatrix`, `cases`, `aligned`) are parsed here.
4. **Interpret.** A rule-based pass turns the raw tree into IR, deciding each
   ambiguity with the table in §2 and recording an `Assumption` for every
   non-obvious choice.
5. **Validate.** Arity and type checks (a limit needs a variable and a point),
   resource limits (depth, node count, exponent sizes), and friendly errors.

## 2. Ambiguity rules

| Situation | Default reading | Recorded as assumption? / alternative offered |
|---|---|---|
| `e` | Euler's number, unless it is bound (`\int … de`, `\sum_{e=…}`) or declared a variable | yes / "use `e` as a variable" |
| `i` | imaginary unit, unless it is a summation/product index, declared, or a function with a derivative in the input (`\frac{di}{dt}+6i=12`: a current) | yes / "use `i` as a variable" |
| `\pi` | the constant π | no |
| `xy`, `abc` | product of single letters, unless the run is a known name (`sin`, `ln`, `max`) or a declared multi-letter variable | only for runs of ≥ 3 letters |
| `x(x+1)` | product | no |
| `f(x+1)`, `g(t)` | function call when the letter is `f`, `g`, `h`, `F`, `G` or was defined (`f(x)=…`), product otherwise | yes / swap reading |
| `a(b+c)` | product | yes when `a` was used as a function elsewhere |
| `\sin 2x`, `\sin 2x^2` | argument = the following product of factors: `\sin(2x)`, `\sin(2x^2)` | no |
| `\sin x\cos x` | a new function name ends the argument: `\sin(x)\cos(x)` | no |
| `\sin x + 1` | `+`/`-`/relation ends the argument: `\sin(x)+1` | no |
| `\sin x y` | `\sin(xy)` (Symbolab/Wolfram convention) | yes / `y\sin x` |
| `\cos x y'`, `\cos x\frac{dy}{dx}`, `\cos x\,dx` | a derivative or a differential ends the argument: `\cos(x)\cdot y'` | no |
| `\sin^2 x`, `\sin^{n} x` | `(\sin x)^2` | no |
| `\sin^{-1} x` | `\arcsin x` | yes / `\frac{1}{\sin x}` |
| `f^2(x)`, `f^{-1}(x)` | `(f(x))^2`; `f^{-1}` = inverse function | yes |
| `\lim_{n\to\infty}` with `n`, `m` or `k` | the limit of a sequence: whole numbers | yes, when it can make a difference (`\sin(n\pi)`, `(-1)^n`) / "a real variable" |
| `0^0` in a term of an infinite series | 1, the convention of power series | yes (`series-zero-power`, `series-center-power`) / no other reading: it never changes convergence |
| `\log x` | base 10 (school convention; Symbolab does the same) — configurable per locale/setting | yes / natural log |
| `\ln x`, `\log_b x`, `\lg x` | natural, base *b*, base 10 | no |
| `\int … dx`, `\int \frac{dx}{x}`, `\int f\,\mathrm{d}x` | the **last** differential matching an open integral closes it; `d` followed by a letter at the end of an integrand is a differential | only if `d` is also used as a variable |
| `\int\int f\,dy\,dx`, `\iint_D` | iterated integral, innermost differential first; region integrals need region info → error with hint | — |
| `\frac{d}{dx}`, `\frac{d^n}{dx^n}`, `\frac{dy}{dx}`, `\frac{\partial}{\partial x}` | derivative operators (applied to the following factor, or to `y` for `\frac{dy}{dx}`) | no |
| `f'(x)`, `y''`, `(x^3+2x)'` | derivative (with respect to the main variable) | `y'` makes `y` a function of `x` (ODE context) |
| `f^{(4)}(x)` | the fourth derivative, for the function names `f`, `g`, `h`, `F`, `G`; the order is a whole number from 1 to 999. `y^{(4)}` is a derivative in a differential equation (§4.8) | `y^{(4)}` alone and `x^{(4)}` are powers; in an equation: yes (`derivative-order`) / "power" |
| `\lim_{x\to a^+}`, `x\rightarrow a`, `x\to\infty`, `(x,y)\to(0,0)` | limit with side and point | no |
| `\|a\|b\|c\|` | bars matched by context: a bar where an operand is expected opens, where an operator is expected closes | yes when two readings parse |
| `2\frac{1}{2}` | product `2·\frac12` in calculus mode; mixed number `5/2` in arithmetic/K-12 mode | yes / swap |
| `1,5` | decimal 1.5 in comma-decimal locales, a list otherwise | yes |
| `\begin{vmatrix}…\end{vmatrix}` | determinant | no |
| `\begin{cases}…\end{cases}` with relations | system of equations | no |
| `x^2y` | `x^2·y` | no |
| `\psi(x)`, `\psi^{(n)}(x)` | the digamma function ψ(x) and the polygamma function ψ⁽ⁿ⁾(x), unless `\psi` is a dependent variable | yes (as for `f(x+1)`) / `\psi\cdot(x)` |
| `\operatorname{F}(\varphi \mid m)`, `F(\varphi \mid m)`, `\operatorname{E}(\varphi \mid m)`, `\operatorname{E}(m)`, `\operatorname{K}(m)`, `\Pi(n; \varphi \mid m)`, `\Pi(n \mid m)` | elliptic integrals in the parameter m = k² (as in mpmath, SymPy and Mathematica); the bar is required, because a comma is also used for the modulus k; `K(m)` and `E(m)` in italics are products | no |
| `{}_2F_1(a, b; c; z)` | the Gauss hypergeometric function | no |
| `\Gamma(a, x)`, `E_n(x)` | the upper incomplete gamma function and the generalized exponential integral; `\Gamma(x)` is the gamma function | no |
| `;` and `\mid` | separate the arguments of the special functions above only; anywhere else an error | — |

Every rule above has unit tests; the table is the specification.

## 3. Assumptions in the output

```json
{
  "assumptions": [
    {
      "id": "fn-call-f",
      "span": [0, 6],
      "message_key": "assume-function-call",
      "chosen": "f(x+1)",
      "alternatives": [
        { "id": "product", "latex": "f\\cdot(x+1)", "override": {"fn-call-f": "product"} }
      ]
    }
  ]
}
```

A client can show "Interpreting `f(x+1)` as the function *f* applied to
`x+1`. *Use multiplication instead*" and re-submit with the `override`
(the Wolfram|Alpha "Assuming … / Use … instead" pattern). The CLI prints the
assumptions and accepts `--override fn-call-f=product`.

## 4. Task inference (router)

The parser yields an IR; the router decides **what to do** with it.

| IR shape | Default task | Other actions offered |
|---|---|---|
| `Integral(…)` | integrate | numeric value (definite) |
| `Derivative(…)` / prime notation | differentiate | evaluate at a point |
| `Limit(…)` | limit | — |
| `Sum` / `Product` | evaluate / convergence test (infinite) | partial sums |
| Equation with one unknown | solve | numeric roots |
| Equation containing `y'`, `\frac{dy}{dx}`, `\dot{x}` or differentials (`x\,dy = y\,dx`) | solve the differential equation (§4.8) | — |
| `Transform(…)` (`\mathcal{L}\{…\}`) | the transform or its inverse (§4.9) | — |
| Inequality | solve | — |
| Set of equations (`cases`) | solve system | — |
| Plain expression without relations | simplify | factor, expand, derivative, integral, decimal value, (for polynomials) roots |
| Matrix expression | evaluate | det, inverse, RREF, eigenvalues |

An explicit `task` in the API request overrides the default; that is how the
callers ask for a specific operation ("Factor", "Partial fractions", "Taylor series").
The **main variable** is chosen as: the bound variable (`dx`, `x\to`), else
`x`, else the only free symbol, else the alphabetically first one — recorded
as an assumption when there was a choice.

### 4.1 Derivative problems: input conventions (Phase 1)

Input is LaTeX plus an optional `task` ([ADR-0009](adr/0009-backend-only-scope.md)).
Points and parameters are written in the LaTeX itself, after a top-level
comma (`x^2,\ x=1`), which the parser reads as a `Tuple` with the `bare`
hint.

| Problem | LaTeX (examples) | `task` | IR |
|---|---|---|---|
| derivative | `\frac{d}{dx}\left(x^2\sin x\right)`, `\frac{d}{dx}[\ln x]`, `\frac{\mathrm{d}}{\mathrm{d}x}x^3` | `auto` | `Derivative(f, x)` |
| derivative of an expression | `x^2\sin x` | `differentiate` | router wraps in `Derivative` (main variable) |
| `y = f(x)` | `y=x^2\sin x` | `differentiate` | derivative of the right side, shown as `\frac{dy}{dx}` |
| Leibniz with an operand | `\frac{d(x^2+1)}{dx}`, `\frac{d^2}{dx^2}\sin x` | `auto` | `Derivative` |
| prime notation | `(x^3+2x)'`, `\left(\sin x\right)''` | `auto` | `Derivative` w.r.t. the main variable (assumption when there was a choice) |
| higher order | `\frac{d^3}{dx^3}x^5` | `auto` | `Derivative(f, x, 3)` |
| partial | `\frac{\partial}{\partial x}\left(x^2y\right)`, `\frac{\partial^2}{\partial x\partial y}(x^2y^3)`, `\frac{\partial f}{\partial x}` with `f` written out | `auto` | nested `Derivative` with the `partial` hint; ∂²/∂x∂y = ∂/∂x(∂/∂y ·) |
| at a point | `\left.\frac{d}{dx}(x^2)\right\|_{x=3}`, `\frac{d}{dx}(x^2)\Big\|_{x=3}`, `\frac{d}{dx}x^2,\ x=3`; `x^2,\ x=3` with `differentiate` | `auto` / `differentiate` | `At(Derivative(f, x), x, 3)` |
| tangent / normal line | `x^2,\ x=1`; `y=x^2,\ x=1`; `x^2,\ (1, 1)` | `tangent_line`, `normal_line` | `Tuple(f, Eq(x, a))` or `Tuple(f, Tuple(a, b))` |
| implicit | `x^2+y^2=25`; `\frac{dy}{dx},\ x^2+y^2=25` | `implicit_differentiate` (or `differentiate` on an equation with `y` on both sides) | `Eq` with `y` read as `y(x)` |

- `\frac{dy}{dx}`, `y'`, `y''`: `y` becomes a **dependent variable**
  `Apply("y", (x,))` with the `dependent` hint; it prints as `y`, and its
  derivative prints as it was written: `y'` or `\frac{dy}{dx}`.
- The main variable for prime notation and for `differentiate`: `x`, else
  `t`, else the only free symbol, else an error asking for `\frac{d}{d…}`.
- `\left. … \right|_{x=a}`, `\Big|_{x=a}`, `\bigg|_{x=a}`, `|_{x=a}` after a
  derivative: evaluation at a point (`At`).

### 4.2 Integral problems: input conventions (Phase 2)

| Problem | LaTeX (examples) | `task` | IR |
|---|---|---|---|
| indefinite integral | `\int x^2\,dx`, `\int x e^{x}\,dx`, `\int \frac{dx}{x}`, `\int \frac{x\,dx}{x^2+1}`, `\int \sin^2 x\cos x\,\mathrm{d}x` | `auto` / `integrate` | `Integral(f, x)` |
| integral of an expression | `x e^{x}` | `integrate` | router wraps in `Integral` (main variable) |
| definite integral | `\int_0^1 x^2\,dx`, `\int_{1}^{e}\frac{\ln x}{x}\,dx`, `\int_{-\pi/2}^{\pi/2}\cos x\,dx` | `auto` / `integrate` | `Integral(f, x, a, b)` |
| improper integral | `\int_{0}^{\infty} e^{-x}\,dx`, `\int_{-\infty}^{\infty}\frac{dx}{1+x^2}`, `\int_0^1 \frac{dx}{\sqrt{x}}` | `auto` / `integrate` | bounds may be `\infty`, `-\infty`; singular endpoints are detected by the solver |
| integral with parameters | `\int \frac{dx}{x^2+a^2}`, `\int e^{kx}\,dx` | `auto` | other letters are constants (real); conditions such as `a ≠ 0` are stated by the steps |
| integral with conditions | `\int \frac{dx}{x^2+c},\ c<0`, `\int_0^\infty e^{-ax}\,dx,\ a>0`, `\int |x|\,dx,\ x<0` | `auto` / `integrate` | the integral; the conditions go into `Problem.given` |
| a name in front | `I = \int x\,dx`, `F(x) = \int \cos x\,dx`, `L = \lim_{x\to 0} \frac{\sin x}{x}` | `auto` | the problem on the right; the answer repeats the name: `I = \frac{x^2}{2} + C` |

- The differential is required (`\,dx`, `dx`, `\mathrm{d}x`, `d x`); the
  **last** differential that matches an open integral closes it (§2).
- The answer of an indefinite integral ends with `+ C`, written once
  (docs/05 §7). `C` is the constant's name unless the problem uses `C`;
  then `K`.
- The integration variable is the differential's variable; every other
  letter is a real constant.
- Multiple integrals (`\int\int … \,dy\,dx`) parse but are solved from
  Phase 6.
- **Conditions after a comma** hold for integrals, limits (§4.3) and
  derivatives (`\frac{d}{dx}|x|,\ x<0`), with the tasks `auto`, `integrate`,
  `limit` and `differentiate`:
  - A condition is `<`, `>`, `\le`, `\ge` or `\ne`, or a chain
    (`0<a<1`, `x>a>0`), between expressions in letters (`b^2<4c`). `a,b>0`
    is `a>0,\ b>0`, and `|r|<1` is `-1<r<1`.
  - The steps and the answer use them: `\int \frac{dx}{x^2+c}` is an
    arctangent for `c>0` and a logarithm for `c<0`, and `\sqrt{a^2}` is `a`
    for `a>0`. A condition that follows from them is not repeated in
    `conditions`; the problem shows what was given.
  - With `\le` and `\ge` the answer may not hold at the edge. Then the edge
    is left out in `conditions`: `\int x^n\,dx,\ n \ge -1` says `n \ne -1`.
  - The variable can have conditions in an indefinite integral and in a
    derivative. In a limit and between bounds it has no value of its own
    (`route-conditions-variable`).
  - Other errors: `route-conditions-value` (`n = -1`: write the value into the
    problem), `route-conditions-never` (`a>0,\ a<0`),
    `route-conditions-form` (a list that is no problem with conditions, such
    as two integrals) and `route-conditions-task` (a kind of problem that
    reads none). `\int x\,dx = 5` is an equation (`route-solve-calculus`).

### 4.3 Limit problems: input conventions (Phase 3)

| Problem | LaTeX (examples) | `task` | IR |
|---|---|---|---|
| limit at a point | `\lim_{x\to 2}(x^2+1)`, `\lim_{x\rightarrow 0}\frac{\sin x}{x}`, `\lim\limits_{x\to 0}\sin x/x` | `auto` / `limit` | `Limit(f, x, a)` |
| one-sided limit | `\lim_{x\to 0^+}\ln x`, `\lim_{x\to 0^{-}}\frac{1}{x}` | `auto` / `limit` | `Limit(f, x, a, "+")`, `Limit(f, x, a, "-")` |
| limit at infinity | `\lim_{x\to\infty}\frac{1}{x}`, `\lim_{x\to +\infty} e^{-x}`, `\lim_{x\to -\infty} e^{x}` | `auto` / `limit` | point `∞` or `-∞` (approached from inside) |
| limit of a sequence | `\lim_{n\to\infty}\frac{n}{n+1}`, `\lim_{n\to\infty} (-1)^n` | `auto` / `limit` | `Limit(f, n, ∞)`; `n`, `m` and `k` are whole numbers there (assumption `sequence`, §4.7) |
| limit with parameters | `\lim_{x\to a} x^2`, `\lim_{x\to 0}\frac{\sin kx}{x}` | `auto` | other letters are real constants |
| limit with conditions | `\lim_{x\to\infty} e^{-ax},\ a>0`, `\lim_{x\to\infty} a^x,\ 0<a<1`, `\lim_{n\to\infty} r^n,\ |r|<1` | `auto` / `limit` | the limit; the conditions go into `Problem.given` (§4.2) |

- The limit operator applies to the product of factors that follows it,
  with the divisions in it: `\lim_{x\to 0}\sin x/x` is the limit of
  `\frac{\sin x}{x}`; a `+` or `−` at the top level ends it.
- A two-sided limit exists when both one-sided limits exist and are equal;
  `\infty` is a value (`\lim_{x\to 0}\frac{1}{x^2} = \infty`), "does not
  exist" is an answer with both one-sided limits shown (Phase 3 work
  package P3.6).
- Not yet: an expression made of several limits (`2\lim_{x\to 0} …`),
  limits in several variables (`(x,y)\to(0,0)`, Phase 6) and
  `\lfloor x\rfloor`. A factorial of the variable makes it a whole number
  (`\lim_{n\to\infty} \frac{n!}{n^n}`, §4.7).

### 4.4 Equations: input conventions (Phase 4)

| Problem | LaTeX (examples) | `task` | IR |
|---|---|---|---|
| equation in one unknown | `2x+3=7`, `3x-5=x+7`, `\frac{x}{2}+1=4`, `x^2-5x+6=0`, `\sin x=0`, `4t-1=2t` | `auto` / `solve` | `Eq(lhs, rhs)`, solved for its only letter |
| `y = f(x)` | `y=x^2` | `auto` | kept from v1: read as "find `\frac{dy}{dx}`" (an assumption); `y=3` has one letter and is solved |

- The answer is a statement in the unknown (ADR-0017 §4): `x = 2`,
  `x = 2 \text{ or } x = 3` (with the set `x \in \{2, 3\}` as an
  alternative form), `x \in \mathbb{R}` (every real number),
  `x \in \varnothing` (no solution), or a family `x = \pi k` with the
  condition `k \in \mathbb{Z}`.
- Solutions are real by default ([ADR-0017](adr/0017-equations-and-solution-sets.md) §5).
- Errors (`unsolved` with an `error_key`): `route-solve-form` (`solve` on
  something that is not an equation), `route-solve-no-unknown` (`2=2`),
  `route-solve-unknown` (several letters and none of them `x`, `y`, `z`,
  `w`, `t`: name the unknown after a comma), `route-solve-unknown-absent`
  (a letter after the comma that the problem does not have),
  `route-solve-calculus` (an integral or limit in the equation, or a derivative
  without an unknown function; differential equations: §4.8).
- **Unknowns and parameters** (ADR-0017 §8). The unknown is the letter
  after a comma (`A=\pi r^2,\ r`; a system names one letter per unknown,
  `x+y=a,\ x-y=b,\ x,\ y`); else `x`, then `y`, `z`, `w`, `t`; else the
  only letter. Every other letter is a parameter, and the answer holds
  under the conditions the steps state (`x = -\frac{b}{a}` for
  `a \ne 0`). `auto` solves an equation with several letters when its
  unknown is named, or when exactly one of its letters is `x`, `y`, `z`,
  `w` or `t` (`ax+b=0`; `x^2+y^2=25` is not read); `y = mx + b` keeps its
  v1 reading. An inequality is always solved. A system without named unknowns is solved for all its
  letters when they are no more than its equations, else for its letters
  among `x`, `y`, `z`, `w`, `t` when those are at least as many as the
  equations.

### 4.5 Numerical methods: input conventions (Phase 4, P4.8c)

| Problem | LaTeX (examples) | `task` |
|---|---|---|
| Newton's method | `x^3-2x-5=0,\ x_0=2`, `x=\cos x` (no start), `x^3-2x-5=0,\ x_0=2,\ n=3` | `newton` |
| secant method | `x^3-2x-5=0,\ x_0=2,\ x_1=3` | `secant` |
| fixed-point iteration | `x=\cos x,\ x_0=1`, `x=\sqrt{x+2}` | `fixed_point` |
| bisection | `x^3-2x-5=0,\ 2 \le x \le 3`, `x^3+x-1=0` (no interval) | `bisection` |

- A letter with a number index is one letter: `x_0`, `\omega_0`, `x_{12}` (a longer
  index needs braces: `x_12` is refused with `parse-script-needs-braces`).
  Indexed letters also work as unknowns: `x_1+x_2=3,\ x_1-x_2=1`.
- **An index with letters** (`T_a`, `V_{max}`, `T_{\text{env}}`, `\omega_n`; P5.14) makes a name
  as well in a problem with a derivative or an integral: `\frac{dT}{dt}=-k(T-T_a)`. Without one
  it is a name only when the index is not a letter that usually counts (`T_a=5`, but not `a_n`)
  and does not occur on its own; otherwise it is an element of a sequence (§4.7). It is always
  an element when the index belongs to a sum, a product or a limit.
- The equation has one letter; the starting values are written after
  commas, `n=4` sets the number of iterations (1 to 60). Without a start,
  the method starts where the equation changes sign between whole numbers
  near 0. Without `n`, it iterates until two values agree to 6 decimal
  places, and the answer is one root, `x \approx 2.094551`
  ([ADR-0017](adr/0017-equations-and-solution-sets.md) §9).
- Errors: `route-method-task` (a start under `solve` or `auto`),
  `route-method-form`, `route-method-start`, `route-method-iterations`,
  `route-method-unknown`, `route-method-fixed-point`, and the method's own
  (`iteration-derivative-zero`, `iteration-diverges`,
  `iteration-no-convergence`, `iteration-no-start`,
  `iteration-bracket-sign`, `iteration-bracket-domain`,
  `iteration-undefined`, `iteration-no-root`).

### 4.6 Function analysis, optimization, applications, identities: input conventions (Phase 4, P4.9)

| Problem | LaTeX (examples) | `task` |
|---|---|---|
| a property of a function | `f(x)=x^3-3x`, `y=\frac{1}{x-1}`, `x^2e^{-x}`, `g(t)=\sin t`; on an interval: `x^3-3x,\ -2 \le x \le 3` | `domain`, `range`, `intercepts`, `parity`, `period`, `asymptotes`, `critical_points`, `monotonicity`, `extrema`, `concavity`, `inflection_points` |
| several variables | `f(x,y)=x^2+xy+y^2`, `x^3-3xy+y^3` | `critical_points`, `extrema` |
| optimization | `x^3-3x,\ -2 \le x \le 3`; `xy,\ x+y=10`; `x^2+y^2+z^2,\ x+y+z=1` | `maximize`, `minimize` |
| area | `y=x^2,\ y=x`; `y=x^2,\ x=0,\ x=1`; `y=\sin x,\ 0 \le x \le \pi`; `x=y^2,\ x=4`; one line: `y=\sqrt{x},\ y=0,\ x=4` | `area` |
| volume of revolution | `y=x^2,\ y=x,\ \text{about } y=-1`; `y=\sqrt{x},\ 0 \le x \le 4` (about the x-axis) | `volume` |
| arc length | `y=x^{3/2},\ 0 \le x \le 1` | `arc_length` |
| identity | `\sin^2 x+\cos^2 x=1` (`prove`); `\tan x \equiv \frac{\sin x}{\cos x}` (`prove` or `auto`) | `prove` |

- The function is `f(x)=E` (any letter applied to letters keeps its name),
  `y=E` or `E` (named `f`, or `g` when `f` is a letter of `E`). One
  variable, except for `critical_points`, `extrema`, `maximize` and
  `minimize` (at most 4: the arguments of `f(x,y)=…`, else the letters in
  the order `x, y, z, w`, then alphabetical). Parameters are refused
  (`route-analysis-parameters`).
- After the function: one interval of its variable (an inequality or a
  chain), except for `parity` and `period`; for `maximize` and `minimize`
  in several variables, equality constraints instead.
- Regions: curves all `y=f(x)` with the lines `x=a`, `x=b` or
  `a \le x \le b`, or all `x=g(y)` with `y` bounds. One curve with bounds
  is the region between it and the axis (assumption `assume-region-axis`);
  two curves without bounds enclose the region between their first and
  last intersections. `\text{about } y=c` or `x=c` is the axis of a volume
  (without it, the x-axis: `assume-axis-x`). `\text{…}` reads only these
  words (`parse-unsupported-text` otherwise, `parse-misplaced-text`
  inside an expression).
- A power `u^{p/q}` with `q` odd is the principal power, real for
  `u \ge 0` (assumption `assume-principal-power`): the domain of
  `x^{2/3}(6-x)^{1/3}` is `[0, 6]`. Write `\sqrt[3]{u}` for the real cube
  root.
- Answers are claims with fixed words (`\text{increasing on } (1, \infty)`,
  `\text{local maximum: } f(-1) = 2`), statements (`x \in …`) or values
  (`V = \frac{8\pi}{15}`), several parts joined by `;\ `
  ([ADR-0018](adr/0018-function-analysis-optimization-applications.md) §3).
- Errors: `route-function-form`, `route-function-calculus`,
  `route-function-unknown`, `route-analysis-parameters`,
  `route-analysis-variables`, `route-analysis-interval-variable`,
  `route-analysis-extra`, `route-analysis-whole`, `route-region-letters`,
  `route-region-form`, `route-region-mixed`, `route-region-curves`,
  `route-region-bounds`, `route-axis-task`, `route-axis-form`,
  `route-prove-form`, `route-prove-variables`, `route-claim-input` (a
  claim under another task).
- Solved so far (P4.9b, P4.9c-1 to P4.9c-4, P4.9d-1 to P4.9d-3, P4.9e, P4.9f): `domain`,
  `intercepts`, `parity`, `period`; `critical_points`, `monotonicity`,
  `extrema`, `concavity`, `inflection_points`, `asymptotes`, `range`,
  `maximize` and `minimize` in one variable. A function with
  infinitely many critical points on ℝ (`x-2\sin x`) gets them as
  families under `critical_points`; `monotonicity` and `extrema` then
  need an interval (`x-2\sin x,\ 0 \le x \le 2\pi`), else
  `analysis-periodic`, and so do `concavity` and `inflection_points` with
  infinitely many points where `f''` is 0 or not defined (`\sin x`:
  `inflection-periodic`). A periodic function gets its vertical
  asymptotes as a family (`\tan x`: `x = \frac{\pi}{2} + \pi k`); a
  domain that leaves out infinitely many points of a function that does
  not repeat (`\tan x + x`) needs an interval (`asymptotes-periodic`).
  The range of a periodic function is found on one period (`\sin x`:
  `[-1, 1]`); one that does not repeat (`x + \sin x`) needs an interval
  (`analysis-periodic`). So are the maximum and minimum of a periodic
  function, whose points are families (`\sin x`:
  `\text{maximum: } f\left(\frac{\pi}{2} + 2\pi k\right) = 1`); when only a
  limit reaches the largest value, the answer is `\text{no maximum}`.
  In several variables (`f(x,y)=x^3-3xy+y^3`), `critical_points`,
  `extrema` (two variables), `maximize` and `minimize` on the whole plane
  (or space) for a function defined there with its partial derivatives;
  a maximum or minimum that is not proven to be the largest or smallest
  of all comes as the local ones, with the note `optimize-local-only`.
  Under equality constraints (`xy,\ x+y=10`; one or two, fewer than the
  variables), `maximize` and `minimize` by Lagrange multipliers; local
  ones (two variables, one constraint, by the bordered Hessian) come with
  the note `optimize-local-only-constraint`. `area`, `volume` (disks or
  washers about a line parallel to the variable of the curves, shells
  about one across it) and `arc_length` (`L = \int_a^b \sqrt{1 +
  (dy/dx)^2}\,dx`), with the region's intersections, the upper curve on each
  piece and the radii in steps; the answer is `A = \frac{1}{6}`, `V =
  \frac{7\pi}{15}`, `L = \frac{17}{12}`. One line closes a region on one
  side (`y=\sqrt{x},\ y=0,\ x=4`; `y=x^2,\ x=1` with the axis): the other
  end is the nearest meeting point. With bounds, curves that do not meet
  on the interval need not have a solved meeting equation (`e^x` and `x` on
  `[0, 1]`, by interval arithmetic). An arc whose slope is infinite at an
  end (`\sqrt{x}` on `[0, 1]`, a semicircle) is an improper integral. An
  integral without a closed form gives a decimal answer, `L \approx
  3.8202`. Refused: a region that is not closed (`app-region-open`), has
  infinitely many pieces (`app-region-many`) or a piece on each side of
  its one line (`app-region-ambiguous`), curves not defined on the
  interval (`app-not-continuous`), curves that cross where the equation is
  not solved (`app-meet-unsolved`), an axis through the region
  (`app-axis-crosses`), an arc whose slope is not defined inside the
  interval (`app-not-smooth`). `prove` for trigonometric identities in
  one variable (`\tan x + \cot x = \sec x\csc x`), with any of
  `\sin`, `\cos`, `\tan`, `\cot`, `\sec`, `\csc` of whole multiples of
  one angle, shifted by multiples of `\frac{\pi}{12}`: the answer is
  `L \equiv R` with a proof, or `L \not\equiv R` with a counterexample
  (also for other equations that are not identities, `\sin x = x`). An
  identity that is not trigonometric (`\cosh^2 x - \sinh^2 x = 1`) is
  `id-not-proved`. The other tasks in several variables are answered
  `analysis-not-yet`.

### 4.7 Sums, products and series: input conventions (Phase 5, [ADR-0019](adr/0019-sums-and-series.md))

| Problem | LaTeX (examples) | `task` |
|---|---|---|
| finite sum or product | `\sum_{k=1}^{n} k^2`, `\sum_{k=1}^{100} k`, `\prod_{k=1}^{n} \frac{k+1}{k}` | `auto` |
| infinite sum or product | `\sum_{n=1}^{\infty} \frac{1}{n^2}`, `\sum_{n \ge 1} \frac{1}{n^2}` | `auto` |
| does it converge? | `\sum_{n=1}^{\infty} \frac{(-1)^n}{\sqrt{n}}`; a power series: `\sum_{n=1}^{\infty} \frac{x^n}{n}` | `convergence` |
| Taylor series, Taylor polynomial | `e^x`; `\ln x,\ x=1`; `\cos x,\ x=0,\ n=4` | `taylor` |
| expansion at a point | `\frac{1}{x(1-x)}`; `\sqrt{x^2+x},\ x=\infty`; `\frac{1}{\sin x},\ n=3`; `\sqrt{x+x^2},\ x=0^+` | `series` |

- **The index** is one letter, and both bounds are needed; `n \ge 1` alone
  goes to `\infty`. The index and every letter in a bound are whole
  numbers. `i` and `e` are letters when they are an index.
- **What the sum covers:** the product after it, with `\cdot`, `\times`
  and `/` in it (`\sum_{n=1}^{\infty} n \cdot 2^{-n}`), up to a `+`, `-`,
  relation or comma. When the index occurs after that
  (`\sum_{k=1}^{n} k^2 + k`), the input is refused and asks for brackets
  (`parse-sum-scope`).
- **Factorials** bind before powers: `n!^2` is `(n!)^2`, `2n!` is
  `2(n!)`. `2^n!` and `\sin(n)!` are refused (`parse-factorial-scope`). `\binom{n}{k}`
  (also `\dbinom`, `\tbinom`) is the binomial coefficient.
- **`taylor` and `series`**: the function, then `x=a` (the centre, 0
  without it), then `n=4` (the degree, 0 to 20). The function can have a
  name: `g(t) = e^{2t},\ t=1`. Only `series` takes `x=\infty`,
  `x=-\infty` and one side of a number, `x=0^+` or `x=0^-` (with `taylor`:
  `route-taylor-side`). At infinity `n=4` means the terms down to
  `\frac{1}{x^4}`. A factorial with a letter (`n!`) is expanded for `n \to
  \infty`, also when no point is given; another point is refused
  (`route-series-whole`).
- **What `taylor` answers** (P5.5). Without a degree the whole series, with
  its general term, its first terms and the numbers for which it is the
  function: `\ln(x + 1) = \sum_{n=1}^{\infty} \frac{(-1)^{n+1}x^{n}}{n} = x -
  \frac{x^{2}}{2} + \cdots;\ \text{for } -1 < x \le 1`. With `n=3` the
  polynomial `T_{3}(x) = \ldots`. A function without a simple general term
  (`\tan x`) gets the polynomial of degree 5, with a `note`: `note_key` is
  `taylor-no-general-term`, `taylor-absolute` (an absolute value in the
  function), `taylor-too-long` (a polynomial with more than 24 terms) or
  `taylor-only-polynomial` (none of these).
  `\frac{\sin x}{x}` has only a hole at 0: the series is given for `x \ne 0`, and
  a polynomial has the note `taylor-hole`.
- **What `series` answers** (P5.6). The whole series where it has a simple
  general term, with the numbers for which it is the function:
  `\frac{e^{x}}{x^{3}} = \sum_{n=0}^{\infty} \frac{x^{n-3}}{n!} = \frac{1}{x^{3}} +
  \frac{1}{x^{2}} + \frac{1}{2x} + \frac{1}{6} + \cdots;\ \text{for } x \ne 0`. It
  need not have powers of `x`: `\ln(1+x)` at `\infty` is `\ln x` plus a series in
  `\frac{1}{x}`, and `x^x` at 0 a series in `x\ln x`. Otherwise, and whenever a
  degree is given, the first terms with the size of the next one:
  `\frac{1}{\sin x} = \frac{1}{x} + \frac{x}{6} + \frac{7x^{3}}{360} + O(x^{5})`. An
  expansion that ends has no `O`: `\frac{x+1}{x^2} = \frac{1}{x^2} + \frac{1}{x}`.
- **Two sides.** When the expansions on both sides of the point differ, the
  answer is the one for `x > a` and says so (`\text{for } x > 0`); its `note`
  has the other one. `x=0^-` asks for the left side.
- The `note_key` of `series` is the first of its notes: `expansion-degree`
  (every term is larger than the power that was asked for),
  `expansion-first-terms`, `expansion-one-side` (no real values on the other
  side), `expansion-other-side` or `expansion-other-side-unknown`.
- **Whole-number letters** (the letters of a bound, a factorial or a
  binomial coefficient) are whole numbers everywhere in the problem. The
  tasks for real variables refuse them (`\frac{d}{dn} n!`,
  `route-whole-number`); a limit takes them for `n \to \infty` only
  (`\lim_{n\to\infty} \frac{n!}{n^n}`; elsewhere `route-sequence-limit`).
- **Limits of sequences:** `n`, `m` and `k` running to infinity are whole
  numbers, so `\lim_{n\to\infty} \sin(n\pi) = 0`, while
  `\lim_{x\to\infty} \sin(x\pi)` does not exist. The assumption `sequence`
  is listed when the two can differ, and `--override sequence=real` takes
  the other reading. "Does not exist" is answered with two sequences of
  whole numbers whose limits differ (`(-1)^n`), or with values that come
  close to every number between two others (`\sin n`).
- **What an infinite sum answers:** its value where one is known
  (`\sum \frac{1}{n^2} = \frac{\pi^2}{6}`, P5.3); otherwise whether it
  converges, absolutely or conditionally, or diverges (P5.2), with the value
  as a decimal in `alt_forms`. The task `convergence` always answers whether
  it converges. An infinite product answers its value, else
  `\text{converges}` or `\text{diverges}`. In a larger expression
  (`1 + \sum \frac{1}{n^3}`) a sum without a known value gives a decimal.
- **A series with a letter besides the index** (`\sum_{n=1}^{\infty}
  \frac{x^n}{n}`, P5.4) answers its sum as a function where one is known
  (`-\ln(1-x)`, with `-1 \le x < 1` in `conditions`), otherwise for which
  numbers it converges, with the radius of convergence. The task
  `convergence` always answers the second. The variable is the letter in the
  base of the `n`-th power; among several it is `x`, `y`, `z`, `w` or `t`
  (`\sum \frac{(x-a)^n}{b^n}`). When that does not tell, the answer is
  `series-which-letter`; when no method applies, `series-letters-unknown`.
  `x^0` counts as 1 at `x = 0` too, with a note (`series-center-power`).
  The letter can also stand in an exponent, when it is the only one:
  `\sum_{n=1}^{\infty} \frac{1}{n^p}` converges for `p > 1`.
- **What a finite sum of binomial coefficients answers** (P5.7): a formula
  (`\sum_{k=0}^{n} \binom{2k}{k}\binom{2n-2k}{n-k} = 4^n`); without one, its
  recurrence with the first values, `S_n` being the sum
  (`\sum_{k=0}^{n} \binom{n}{k}^3`). `answer.note_key` tells what the answer is:
  `answer-only-a-recurrence`, `answer-only-a-recurrence-letters` (the next value
  does not follow for some values of another letter), `answer-even-and-odd` (one
  formula each) or `answer-simpler-sum` (another sum, whose terms do not depend on
  the upper bound). The sequence has the name `S`, or `T`, … when that is taken.
- **Not read:** `n!!`, a list with dots (`1+\frac{1}{2}+\cdots`),
  `\choose` (write `\binom{n}{k}`), and a sum together with an equation, a
  derivative, an integral or a limit.
- Errors of the parser: `parse-sum-subscript`, `parse-sum-bounds`,
  `parse-sum-missing-operand`, `parse-sum-scope`, `parse-factorial-scope`.
  Errors of the router: `route-sum-task`, `route-sum-form`,
  `route-sum-calculus`, `route-sum-bounds`, `route-sum-order` (the upper
  bound is below the lower one), `route-convergence-form`,
  `route-taylor-form`, `route-taylor-variables`, `route-taylor-centre`,
  `route-taylor-degree`, `route-taylor-side`, `route-series-whole`,
  `route-whole-number`, `route-sequence-limit`. A kind without a solver yet
  (an infinite product with a letter besides the index) answers `unsolved`
  with `series-not-yet`.
- **Recurrences** (P5.7), tasks `auto` and `solve`: `a_{n+1} = 2a_n + 1,\ a_0 = 0`.
  A letter with an index that has a letter in it (`a_n`, `x_{k+1}`, `F_{n-2}`) is
  an element of a sequence; `x_1` is one only together with such an element.
  Several sequences stand in a list or in `\begin{cases}`. Also accepted after the
  recurrence: a first index `n \ge 2`, `a_n > 0`, and conditions on the letters that stand
  for numbers (`a \ne b`, `r > c > 0`, `|r| < 1`; not for generating functions).
  `F_1 = F_2 = 1` gives two first values.
- **`T(n) = 2T(n-1) + 1`** is a sequence when the letter stands before brackets
  with `n` alone and with another index in one equation: `n-1`, `n+1`,
  `\frac{n}{2}`. The assumption `sequence-call` says so; its other reading is
  the product (`product`). `T(n) = 2n` alone stays a product. The
  indices `n` and `\frac{n}{b}` go together in one recurrence for one sequence.
- **Generating functions** (P5.7), task `generating_function`: the same recurrences
  for one sequence, and also a formula (`a_n = n^2`, `a_n = \frac{1}{n!}`, `a_n =
  \binom{m}{n}`) or partial sums (`a_n = \sum_{k=1}^{n} \frac{1}{k}`), which are
  `route-recurrence-explicit` or an equation in the other tasks. The answer's
  function has the name `G` and the letter `x`, or others when these are taken.
  Without an answer: `generating-no-recurrence`, `generating-no-function`,
  `generating-diverges`, `generating-start` (an index below 0) and
  `generating-does-not-fit`; notes: `generating-near`.
- Errors of the router for recurrences: `route-recurrence-form`,
  `route-recurrence-explicit` (every element has the same index),
  `route-recurrence-index` (two letters in the indices),
  `route-recurrence-shift`, `route-recurrence-order` (indices more than 12
  apart), `route-recurrence-place`, `route-recurrence-twice`,
  `route-recurrence-range`, `route-recurrence-power`, `route-recurrence-count`
  (not one recurrence for each sequence), `route-recurrence-letter`,
  `route-recurrence-real`, `route-recurrence-task` and
  `route-recurrence-calculus`. Without an answer: `recurrence-no-formula`,
  `recurrence-no-formula-elements`, `recurrence-contradiction`,
  `recurrence-does-not-fit`, `recurrence-stops`, `recurrence-sign` and
  `recurrence-power-start`.
- A function without a Taylor series at the centre answers `unsolved`:
  `taylor-undefined` (`\ln x` at 0) or `taylor-not-smooth` (`|x|` and
  `\sqrt{x}` at 0). `taylor-unknown` means that none was found, or that it
  could not be confirmed.
- A function without an expansion at the point (task `series`) answers
  `unsolved`: `expansion-undefined` (no real values: `\ln(-x^2)`),
  `expansion-zero` (a division by 0 all over the side: `\frac{1}{|x|-x}` for
  `x=0^+`), `expansion-oscillates` (`\sin x` at `\infty`), or
  `expansion-unknown` when none was found or confirmed.
- A finite sum or product that is read but not solved answers `unsolved`:
  `sum-no-formula` and `product-no-formula` (no method applies; the message
  does not claim that there is no formula), `sum-too-long` and
  `product-too-long`, `sum-undefined-term` and `product-undefined-factor`
  (with the index where there is no value, as in
  `\sum_{k=0}^{n} \frac{1}{k}`). For an infinite series:
  `series-undefined-term`, and `series-convergence-unknown` when no test
  decides it; for an infinite product `series-product-undefined-factor` and
  `product-convergence-unknown`; for an expression with several of them
  `series-part-diverges` (with the part, as in `1 + \sum \frac{1}{n}`) and
  `series-value-unknown`.

### 4.8 Differential equations: input conventions (Phase 5, [ADR-0020](adr/0020-differential-equations.md))

Read and checked since P5.9; equations of the first order are solved since P5.10, of a
higher order since P5.11, systems of two linear equations since P5.12, and equations
without a simple formula, by series and decimal values, since P5.13. Problems that were
written without knowing incal (P5.14,
[ode_v1.md](../engine/tests/corpora/ode_v1.md)) added names such as `T_a`, currents `i`, and
values behind a `cases` system.

| Problem | LaTeX (examples) | `task` |
|---|---|---|
| one equation | `y'=2xy`, `\frac{dy}{dx}=2xy`, `dy/dx=2xy`, `y'(x)=2x\,y(x)`, `f'(x)=2f(x)` | `auto`, `solve` |
| higher order | `y''+4y=\sin x`, `\frac{d^2y}{dx^2}=-y`, `y^{(4)}-y=0`, `\ddot{x}+\omega^2x=0` | `auto`, `solve` |
| with differentials | `x\,dy=y\,dx`, `(2xy+3)dx+(x^2-1)dy=0`, `\frac{dy}{y}=x\,dx` | `auto`, `solve` |
| a derivative of an expression | `\frac{d}{dx}\left(x\frac{dy}{dx}\right)=0`, `(xy)'=x` | `auto`, `solve` |
| with values | `y''+y=0,\ y(0)=1,\ y'(0)=2`, `y'=y,\ \left.y\right\|_{x=0}=1`, `y''=-y,\ y(0)=y'(0)=1` | `auto`, `solve` |
| with conditions | `xy'=y\ln x,\ x>0`, `y'=ky,\ k>0`, `y'=ky(M-y),\ k,M>0` | `auto`, `solve` |
| two equations | `x'=y,\ y'=-x`, `\begin{cases}\frac{dx}{dt}=x+y\\\frac{dy}{dt}=x-y\end{cases}` | `auto`, `solve` |
| Euler's method | `y'=x+y,\ y(0)=1,\ h=0.1,\ y(0.5)` | `euler` |
| improved Euler method (Heun) | `y'=x+y,\ y(0)=1,\ n=5,\ y(0.5)` | `improved_euler` |
| Runge–Kutta method (order 4) | `\frac{dy}{dx}=\sin(xy),\ y(0)=1,\ 0\le x\le 1,\ h=0.1` | `runge_kutta` |

- **The variable** is the one in `\frac{dy}{dx}` or `y'(x)`; `t` for dots
  (`\dot{x}`, up to `\dddot{x}`). For `y'` it is `x`, or `t` when `x` is itself an
  unknown function (`x'=y,\ y'=-x`).
- **Differentials** are read when every term of the equation has exactly one of
  them above the line, and none stands below it (except in a derivative). The
  solution lists this as the assumption `differential-form`; its other reading
  is `product`. With `x` and `y`, `x` is the variable; else the first of `t`, `x`,
  `\theta`.
- **`y^{(4)}`** is the fourth derivative next to another derivative of `y`. Without
  one, `y^{(n)}` in an equation is a derivative for `n \ge 3` (assumption
  `derivative-order`, other reading `power`); `x^{(4)}` stays a power.
- **`y(0)`**, a line of its own (`y(0)=1`), is a value of the function. In the equation
  itself `y(1-y)` and `y(x+1)` are products; for the second the assumption
  `value-product` says so (other reading `call`). When the function is written `y(x)`
  somewhere, `y(x-1)` is its value at another point.
- **`h(L-x)`** beside `hx` is a product: a letter that is a factor somewhere, and is
  never written `h(x)` or `h'`, stands for a number (assumption `value-product`, other
  reading `call`).
- **`\frac{d}{dx}(xy)=x`**: `y` is taken as a function although no derivative of its
  own is written; the solution says so (`assume-ode-function`).
- **Values** are given at numbers or at letters that stand for numbers
  (`y(x_0)=y_0`), once each, for derivatives up to the highest one of the equation.
- **Letters** that are no function are numbers: `L\frac{dI}{dt}+RI=E`. `E_0` is a letter too,
  unless brackets follow (`E_0(x)` is an exponential integral), and in `EIy^{(4)}=w` the `y`
  is the function and `E` and `I` are numbers.
- **`i`** is the function in an equation with its derivative (`L\frac{di}{dt}+Ri=12`), with `t`
  as the variable of `i'`. Elsewhere it stays the imaginary unit, which is refused
  (`route-ode-real`).
- **Values after a system** in `cases` follow after a comma or a space:
  `\begin{cases}x'=y\\y'=-x\end{cases},\ x(0)=1,\ y(0)=2`. They can also be lines of it.
- **Products after a function name:** `\cos x\,y'` is `\cos(x)\cdot y'`, but `y' = \cos xy` is
  `y' = \cos(xy)`, and `y' + \sin x(y^2-4) = 0` has `\sin(x(y^2-4))`. Write
  `(y^2-4)\sin x` for the product.
- **Methods with a table** (`euler`, `improved_euler`, `runge_kutta`; P5.13) take one
  equation of the first order with numbers only, its starting value (`y(0)=1`, or
  `x_0=0,\ y_0=1`), the step size `h=0.1` or the number of steps `n=5`, and the place, in any
  order. The place is written `y(0.5)`, `x=0.5`, `0\le x\le 0.5`, or follows from `h` and
  `n`. What is missing is chosen and the steps say so: 10 steps, or `h=0.1` when there is no
  place either. A place to the left of the start is reached with a negative `h`. `h` must
  lead to the place exactly, with 1 to 1000 steps. Under `auto` and `solve`, `h=…` or `n=…`
  next to a differential equation gets the hint `route-ode-table-task`.
- Errors of these tasks: `route-ode-table-form`, `route-ode-table-order` (systems, higher
  orders), `route-ode-table-letters`, `route-ode-table-start`, `route-ode-table-steps`,
  `route-ode-table-twice`, and the method's own (`ode-table-slope` when `y'` is not one
  function of `x` and `y`, `ode-table-undefined`, `ode-table-large`,
  `ode-table-unverified`).
- Answers without a formula or a value: `ode-no-formula`, `ode-values-not-used`,
  `ode-values-apart`, `ode-start-singular` (ADR-0020, Consequences).
- Errors: `route-ode-form`, `route-ode-calculus` (integrals, limits or sums in the
  equation), `route-ode-real` (complex numbers), `route-ode-partial`,
  `route-ode-variable` (functions of two different variables), `route-ode-unknown`
  (`P(x)` without its formula), `route-ode-delay` (`y'(x)=y(x-1)`), `route-ode-letter` (a
  letter that is a function and a number), `route-ode-count` (not one equation for
  each function), `route-ode-system` (more than two functions), `route-ode-order`
  (above 10), `route-ode-place`, `route-ode-value-order`, `route-ode-twice`.

### 4.9 Integral transforms: input conventions (Phase 5, [ADR-0021](adr/0021-integral-transforms.md))

Laplace transforms, their inverses, and the equations that they solve, since P5.15. The other
transforms are in §4.10.

| Problem | LaTeX (examples) | `task` |
|---|---|---|
| a transform | `\mathcal{L}\{te^{2t}\}`, `\mathcal{L}[\sin 3t](s)`, `F(s)=\mathcal{L}\{t^2\}` | `auto`, `laplace` |
| the function alone | `t^2e^{-t}`, `f(t)=\cos 2t` | `laplace` |
| an inverse transform | `\mathcal{L}^{-1}\{\frac{1}{s^2+4}\}`, `\mathcal{L}\{y\}=\frac{1}{s^2+1}` | `auto`, `inverse_laplace` |
| the transform alone | `\frac{e^{-2s}}{s^2}`, `Y(s)=\frac{1}{s-1}` | `inverse_laplace` |
| step functions and impulses | `\mathcal{L}\{(t-1)u(t-1)\}`, `\mathcal{L}\{H(t-2)\}`, `\mathcal{L}\{\delta(t-\pi)\sin t\}` | `auto`, `laplace` |
| a function in pieces | `\mathcal{L}\{f(t)\},\ f(t)=\begin{cases}t & 0\le t<1\\1 & t\ge 1\end{cases}` | `auto` |
| a periodic function | `\mathcal{L}\{f(t)\},\ f(t)=t,\ 0\le t<2,\ f(t+2)=f(t)` | `auto` |
| a function without a formula | `\mathcal{L}\{y''-3y'+2y\},\ y(0)=1,\ y'(0)=2`, `\mathcal{L}\{e^{2t}f(t)\}`, `\mathcal{L}\{(f*g)(t)\}` | `auto` |
| a differential equation | `y''+4y=u(t-2),\ y(0)=0,\ y'(0)=1`, `y''+y=\delta(t-\pi)` | `auto`, `solve`, `laplace` |
| … that has another method too | `y''+3y'+2y=e^{-t},\ y(0)=1,\ y'(0)=0` | `laplace` |
| an integral equation | `y(t)=t+\int_0^t y(\tau)\sin(t-\tau)\,d\tau` | `auto`, `solve`, `laplace` |

- **Letters.** The function has the letter `t` and its transform `s` when nothing else is
  written. `\mathcal{L}\{x^2\}` is a function of `x`. `\mathcal{L}_t\{…\}` and `(s)` or `(p)`
  after the brackets name them. All other letters are numbers. When `s` is one of these numbers
  (`\mathcal{L}\{st\}`), or `t` in an inverse transform, the result has another letter, and the
  solution lists the assumption `assume-transform-letter`.
- **Step functions.** `u`, `U`, `H` and `\theta` are step functions, and `\delta` is the unit
  impulse, in a transform and in a differential equation for another letter, when brackets
  with the variable follow each time. The solution lists the assumption `unit-step` or
  `unit-impulse` (other reading: `product`). `\mathcal{U}(t-2)`,
  `\operatorname{Heaviside}(t-2)`, `\operatorname{UnitStep}(t-2)`,
  `\operatorname{DiracDelta}(t-2)` and `u_{2}(t)` need no assumption. The answer uses the name
  in the question.
- **Pieces** stand in `cases`, or one after the other: `f(t)=t,\ 0\le t<1,\ f(t)=1,\ t\ge 1`.
  The last condition can be `\text{otherwise}`. Without a period there must be a rule for
  every `t \ge 0` (`laplace-gap`).
- **After the transform** may follow, in any order: definitions, a period, values at 0 of
  functions without a formula, conditions on letters, and `t > 0`. After an inverse
  transform `s > 2` says nothing new.
- **Words between the items** of a list are read as commas, in every kind of problem:
  `\text{for}`, `\text{for all}`, `\text{if}`, `\text{when}`, `\text{where}`, `\text{with}`,
  `\text{given}`, `\text{such that}`, `\text{provided}`. `\text{and}` and `\text{or}` between
  statements are not (`parse-unsupported-text`).
- **A star** in `\mathcal{L}\{…\}` is a convolution. It binds like a product, and
  `(f*g)(t)` is `f*g`. Everywhere else `*` is refused with the hint to write `\cdot`.
- **Derivatives.** `\mathcal{L}\{y''\}` is `s^2Y(s)-sy(0)-y'(0)`; `Y` is the name for the
  transform of `y`.
- **`y(\tau)` under an integral** from 0 to the variable makes `y` an unknown function, without
  a derivative of its own.
- Errors in the input: `route-transform-form`, `route-transform-period`,
  `route-transform-task`, `route-transform-twice` (the task `laplace` for an input that is a
  transform of the other kind), `route-transform-inside` (a transform in a transform),
  `route-transform-letter` (`t` in an inverse transform), `route-transform-real` (complex
  numbers), `route-pieces-later` (step functions, impulses and pieces in other problems).
- No transform, or no function: `laplace-none-zero`, `laplace-none-pole`,
  `laplace-none-growth`, `laplace-none-advance`, `laplace-none-limit`, each with a proof.
  No formula found: `laplace-unknown`, `laplace-unknown-inverse`.
- An equation that the Laplace transform does not solve (task `laplace`): `laplace-ode-linear`,
  `laplace-ode-constant`, `laplace-ode-kernel`, `laplace-ode-no-formula`,
  `laplace-ode-values-count`, `laplace-ode-values-not-one`.

### 4.10 Fourier series, Fourier, Z and Mellin transforms: input conventions (Phase 5, [ADR-0022](adr/0022-fourier-z-and-mellin.md))

Since P5.16. What §4.9 says about letters, step functions, impulses, pieces, definitions after
a transform and words between the items holds here too.

| Problem | LaTeX (examples) | `task` |
|---|---|---|
| a Fourier series | `f(x)=x,\ -\pi<x<\pi,\ f(x+2\pi)=f(x)` | `auto`, `fourier_series` |
| … of a function on an interval | `x^2,\ -1<x<1`, `\lvert x\rvert,\ x\in[-\pi,\pi]`, `x,\ 0<x<2\pi` | `fourier_series`, `complex_fourier_series` |
| … of a function in pieces | `f(x)=\begin{cases}-1&-\pi<x<0\\1&0<x<\pi\end{cases}` | `fourier_series` |
| a sine or cosine series | `x(L-x),\ 0<x<L` | `fourier_sine_series`, `fourier_cosine_series` |
| a Fourier transform | `\mathcal{F}\{e^{-\lvert t\rvert}\}`, `\mathcal{F}\{\operatorname{rect}(t)\}(\omega)`, `\int_{-\infty}^\infty f(t)e^{-i\omega t}\,dt` | `auto`, `fourier` |
| its inverse | `\mathcal{F}^{-1}\{\frac{1}{2+i\omega}\}` | `auto`, `inverse_fourier` |
| … with another definition | `e^{-x^2}` | `fourier_unitary`, `fourier_frequency` and `inverse_…` |
| a Z transform | `\mathcal{Z}\{n2^n\}`, `\mathcal{Z}\{(\frac12)^nu[n-1]\}` | `auto`, `z_transform` |
| its inverse | `\mathcal{Z}^{-1}\{\frac{z}{(z-1)(z-2)}\},\ 1<\lvert z\rvert<2` | `auto`, `inverse_z_transform` |
| a recurrence with an input | `y[n]-\frac12y[n-1]=u[n],\ y[-1]=0` | `auto`, `z_transform` |
| … that has another method too | `y[n+2]-3y[n+1]+2y[n]=0,\ y[0]=1,\ y[1]=0` | `z_transform` |
| a Mellin transform | `\mathcal{M}\{\frac{1}{1+x}\}` | `auto`, `mellin` |
| … as an integral | `\int_0^\infty x^{s-1}e^{-x}\,dx` | `mellin` |
| its inverse | `\mathcal{M}^{-1}\{\Gamma(s)\},\ -1<s<0` | `auto`, `inverse_mellin` |

- **Letters.** Without other names the pairs are `t` and `\omega` (`x` and `\omega`; `\xi` for
  `fourier_frequency`), `n` and `z`, `x` and `s`.
- **Fourier series.** The interval is one period. It can be written with inequalities, as
  `[-\pi,\pi]` or `x\in[-\pi,\pi]`, or follows from the pieces; the period as `f(x+2\pi)=f(x)`,
  `T=2\pi` or `\text{period } 2\pi`. Without both the interval is `[-\pi,\pi]`, and the
  solution says so. `L` or `a` as an end gives the condition that it is positive.
- **Fourier transforms.** `i` and `j` are the imaginary unit. `\operatorname{rect}`,
  `\operatorname{tri}`, `\operatorname{sinc}` and `\operatorname{sgn}` can also be written with
  `\text{…}`; `\Pi(t)` and `\Lambda(t)` are `rect` and `tri` in Fourier transforms only.
  `\operatorname{sinc}(t)` is `\frac{\sin\pi t}{\pi t}`, and the solution says so. A Fourier
  integral with another factor or sign is read as the definition that it is.
- **Sequences.** Square brackets (`x[n-1]`, `u[n]`, `\delta[n]`) are read in Z transforms, and in
  an equation in which the same letter stands before two different brackets. `x_n` and
  `x(n)` are the same. A list such as `\{1,2,3\}` is not read. An equation for `y[n]` whose
  right side has no step, impulse or input is a recurrence of §4.7.
- **One-sided or two-sided.** The Z transform is one-sided, except when the sequence begins before
  0 (`a^{\lvert n\rvert}`, `u[-n-1]`, `u[n+2]`). The solution says which one it is.
- **Regions and strips** follow after a comma: `\lvert z\rvert>2`, `1<\lvert z\rvert<2`; `s>0`,
  `0<s<1`, `s<-1`, also with `\operatorname{Re}(s)`, `\Re(s)` or `\text{Re}(s)`. Without one the
  answer is the sequence for `n\ge 0`, or the function of the strip in the table, and a note
  says so.
- **`\zeta(s)`** with brackets is Riemann's function; `\zeta` alone is a letter.
- **`J_0(3t)`, `J_n(x)`** is the Bessel function of the first kind in every kind of problem
  (assumption `bessel`, other reading `product`). `J_1` is a letter when some `J_k` stands
  without brackets, or when it is a function or a sequence of the problem.
- **Names.** `F(s)=\mathcal{M}\{e^{-x}\}` and `Y(z)=\mathcal{Z}\{2^n\}` ask for the right side.
- Errors in the input: the keys of §4.9, `route-transform-form-fourier`,
  `route-transform-form-z-transform`, `route-transform-form-mellin`,
  `route-transform-laplace-only` (values at 0 or a period with another transform),
  `route-fourier-form`, `route-fourier-interval`, `route-fourier-half`, `route-fourier-period`,
  `route-fourier-order`, `route-fourier-pieces`, `route-fourier-overlap`,
  `route-fourier-infinite`, `route-fourier-gap`, `route-fourier-impulse`, `route-fourier-real`, `z-region-form`,
  `mellin-strip-form`.
- No transform, each with a proof: `fourier-none-growth`, `z-none-growth`, `z-none-ring`,
  `z-none-grows` (no sequence for this function), `z-region-pole`, `mellin-none-power`,
  `mellin-none-strip`, `mellin-none-pole`, `mellin-strip-pole`. No formula found:
  `fourier-unknown`, `z-unknown`, `z-unknown-inverse`, `mellin-unknown`,
  `mellin-unknown-inverse`.

## 5. Errors

Errors are part of the user experience: point at the position, say what was
expected, and suggest a fix.

| Input | Message |
|---|---|
| `x -` | "The expression ends after `−`; something is missing after it." |
| `\frac{1}{` | "`\frac` needs two groups `{…}{…}`; the second one is not closed." |
| `\int x^2` | "This integral has no differential. Did you mean `\int x^2\,dx`?" |
| `\lim \frac{1}{x}` | "Which variable and point? For example `\lim_{x\to 0}`." |
| `\iint_D xy\,dA` | "Region integrals need the region. Write the iterated integral, for example `\int_0^1\int_0^x xy\,dy\,dx`." |

### 5.1 Size limits (v1.0 hardening H2)

Every failure document carries a stable `error_key` next to its message.
The limits keep each problem's work bounded; the fuzzer
(`tools/fuzz_input.py`) checks them with random and mutated input.

| Limit | Value | Status, `error_key` |
|---|---|---|
| input length | 4096 characters | `invalid_input`, `parse-too-long` |
| nesting (brackets, arguments, exponents, unary minus) | 64 levels | `invalid_input`, `parse-too-deep` |
| digits in one number as written | 100 | `invalid_input`, `parse-number-too-long` |
| order of a derivative | 10 | `unsolved`, `route-order-too-high` |
| the solver runs out of recursion depth or memory | — | `unsolved`, `solve-too-deep` / `solve-out-of-memory` |

Inside the solvers, exact arithmetic stays bounded: a power of a number is
worked out only up to about 1233 digits, a polynomial is read into a list of
coefficients only up to degree 1000, square factors are taken out of a root
by trial division up to `10^5` (and when the rest is a square), and the
numeric checks do not evaluate a function at a number beyond `2^{4096}` or a
power whose result would have a binary exponent beyond `2^{1024}`. A
problem past these bounds is not wrong: its steps stop earlier, or it is
reported as not verified.

Time is bounded by the service, not by these limits: each request runs in a
worker with a time limit (10 s by default) and answers `timeout` past it.
Three shapes within the limits are slow (measured on one core, 2026-12-21;
the second fuzz run found nothing else over 30 s):

- deep nests, because canonical keys and symbol sets are recomputed for
  every sub-expression: the derivative of 30 nested sines takes about 5 s, an
  integral of 30 nested square roots about a minute before it is given up as
  `unsolved`;
- long sums, because each of the n steps is checked numerically on the
  whole n-term expression: `\int (x + x^2 + … + x^{99})\,dx` takes about 4 s;
- definite integrals over astronomically long intervals, whose numeric
  checks run quadrature that cannot converge:
  `\int_{-10^{100}}^{2} x^5\cos x\,dx` takes tens of seconds.

Caching per node and cheaper checks for these shapes are a performance work
package, not part of H2.

### 5.2 Parts without a real value

A problem written without `i` is about real numbers. One with a part that
has no real value has no answer, and is `unsolved` before a solver sees it.
The message names the part and says why. How this is shown:
[07 §1.4](07-verification-and-quality.md#14-known-pitfalls-the-verifier-must-handle).

| Where | Example | `error_key` |
|---|---|---|
| a number, in every problem | `\int \frac{1}{0}\,dx`, `\frac{d}{dx}\ln(-1)`, `x = 0^0`, `\arcsin 2` | `undefined-division`, `-log`, `-zero-power`, `-arcsine`, `-root`, `-power`, `-real-power`, `-log-base`, `-function`, `-factorial` |
| a division by 0 for every value of the letters, in every problem | `\int \frac{x}{x-x}\,dx` | `undefined-division-everywhere` |
| a function that is real on no interval, in a derivative, an integral or a limit | `\frac{d}{dx}\ln(-1-x^2)`, `\int(\sqrt{x-2}+\sqrt{1-x})\,dx` | `undefined-…-everywhere`, `undefined-together` |
| a limit with no real values next to the point | `\lim_{x\to 0^-}\sqrt{x}`, `\lim_{n\to\infty}\ln(-n)` | `undefined-near…`, `undefined-far-above`, `undefined-far-below` |
| a definite integral that leaves the real domain | `\int_{-2}^{-1}\ln x\,dx` | `undefined-between` |
| a limit or a definite integral with letters whose value is not real | `\lim_{x\to 0}\sqrt{x^2-a^2}` | `undefined-answer`, `undefined-complex-answer` |
| a derivative at a point where the function, or the formula of its derivative, has no value | `\left.\frac{d}{dx}\lvert x\rvert\right\rvert_{x=0}` | `undefined-at-point`, `undefined-derivative-at-point` |

- **No refusal where "none" is the answer**: `\ln(-1-x^2) = 0` has the
  solution set `∅`, and `\ln(-1-x^2)` the domain `∅`.
- A two-sided limit needs values on one side only: `\lim_{x\to 0}\sqrt{x}`
  is 0.
- With `i` in the input only what has no complex value either is refused
  (`\frac{i}{0}`).
- `x^{1/3}` is the principal power (§4), so it has no real value at `x = -8`.
  The message then suggests `\sqrt[3]{x}` (`undefined-power-negative`).

## 6. Testing

- **Specification tests**: every row of §2 and §4.
- **Round trip**: random IR → our LaTeX printer → parser → same IR.
- **Differential testing**: compare our reading with SymPy's Lark parser and
  CortexJS Compute Engine on a corpus; every disagreement is reviewed once and
  then frozen as a test.
- **Real-world corpus**: LaTeX as people actually write it (hand-typed,
  copied from papers and Q&A sites) and as common editors emit it (MathLive,
  MathQuill), so a future client with a visual editor works unchanged.
- **Fuzzing**: grammar-based and byte-level fuzzing must never crash, hang, or
  exceed limits.
