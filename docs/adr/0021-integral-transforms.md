# ADR-0021: Integral transforms

**Status:** Accepted (2026-12-26). The product owner chose how answers with step
functions look, when a differential equation is solved with the Laplace transform, and
where functions in pieces work in this phase (§3, §6), each the recommended option.
Built in P5.15: Laplace transforms and their inverses, differential equations and integral
equations with them. Fourier series, Fourier,
Z and Mellin transforms are in [ADR-0022](0022-fourier-z-and-mellin.md).

## Context
The Laplace transform turns `f(t)` into `F(s) = \int_0^\infty e^{-st}f(t)\,dt`. Students meet
it as a table with rules, and as a method for linear differential equations with a right
side that jumps. Four things are new for incal.

- **The answer has a region.** `\frac{1}{s-2}` is the transform of `e^{2t}` for `s > 2` only.
  And some functions have no transform at all (`e^{t^2}`, `\frac{1}{t}`, `\tan t`).
- **Functions that jump, and impulses.** `u(t-2)`, `\delta(t-2)` and `cases` had no
  meaning in incal, and `u(t-2)` is a product in most problems of algebra.
- **The solution changes level.** A step goes from an equation for `y(t)` to an equation for
  `Y(s)`. The two sides are not equal, so the usual check of a step does not apply.
- **The engines are weak here.** They were measured on textbook problems on 2026-12-26:

| Engine | What it does |
|---|---|
| SymPy 1.14 | drops impulses in inverse transforms, writes `t\sin 2t` with complex powers, has no answer for `\frac{1-\cos t}{t}` and for the inverses of `\ln\frac{s+1}{s-1}` and `\arctan\frac{1}{s}` |
| Giac | gives a formula for `\mathcal{L}\{e^{t^2}\}`, which does not exist; `undef` for `\frac{1-\cos t}{t}`; a wrong inverse of `\frac{1}{\sqrt s}` |
| Maxima | gives a formula for `\mathcal{L}\{e^{t^2}\}` too; inverts quotients of polynomials only |
| FriCAS | good for the transforms of its table; no reasons when there is none |

So no engine is asked at runtime, and no engine is the measure of a right answer.

## Decision

### 1. Scope and tasks
- `auto` answers an input that is a transform, `\mathcal{L}\{…\}` or `\mathcal{L}^{-1}\{…\}`.
  The tasks `laplace` and `inverse_laplace` take the function alone. `laplace` with a
  differential equation solves it by the Laplace transform (§6).
- Functions of a real variable `t \ge 0` and real `s`. Transforms with complex numbers are
  refused (`route-transform-real`).
- `\mathcal{F}`, `\mathcal{Z}` and `\mathcal{M}` follow in
  [ADR-0022](0022-fourier-z-and-mellin.md).

### 2. Inputs (docs/04 §4.9)
- The letters need not be written: `\mathcal{L}\{t^2\}` is a function of `t` and its
  transform one of `s`. For a function of `x` it is `x`. The printers leave a letter out only
  when the parser puts the same one back.
- After the transform, separated by commas or by words such as `\text{where}`, may follow:
  the definition of its functions, a period `f(t+2) = f(t)`, conditions on letters, and
  values at 0 of a function without a formula (`\mathcal{L}\{y''-3y'+2y\},\ y(0)=1,\ y'(0)=2`).
- `\mathcal{L}\{y\} = F(s)` asks for `y`.
- A star inside `\mathcal{L}\{…\}` is a convolution: `e^t * \sin t` and `(f*g)(t)` are
  `\int_0^t f(\tau)g(t-\tau)\,d\tau`. Everywhere else `*` is refused as before, with the hint to
  write `\cdot`.

### 3. Step functions, impulses and pieces
**Reading.** A letter `u`, `U`, `H` or `\theta` before brackets is the unit step function, and
`\delta` the unit impulse, only in a transform and in a differential equation for another
letter, and only when each time brackets with the variable follow. In `5u(t-2) = 1` and
`u'' + u = 0` nothing changes. The solution lists the reading as an assumption
(`unit-step`, `unit-impulse`) whose other reading is `product`. The names `\mathcal{U}`,
`\operatorname{Heaviside}`, `\operatorname{UnitStep}` and `\operatorname{DiracDelta}` have
no other meaning. `u_{2}(t)` is `u(t-2)`.

**Meaning.** `u(0)` is not used: the value at one point changes no transform. The integral
begins just before 0, so `\mathcal{L}\{\delta(t)\} = 1`. Starting values are the values just
before 0, and an impulse at 0 comes after them; the answer says so
(`laplace-ode-impulse-first`).

**Answers (chosen by the product owner, 2026-12-26).** The answer is written with step functions,
`(t-2)u(t-2)`, and a note gives the same function as `cases`. The names of the question are
kept: `H(t-2)`, `\theta(t-2)` and `u_2(t)` in the question give the same in the answer and in
the rules that the steps cite. The other two options were `cases` only (long for periodic
or delayed waves, and not what the books print) and a choice by the length of the answer
(the same question with another number would change its form).

**Pieces.** `f(t) = \begin{cases}…\end{cases}` is read with conditions for `t`; the last one may be
`\text{otherwise}`. The pieces can also follow one after the other
(`f(t)=t,\ 0\le t<1,\ f(t)=1,\ t\ge 1`). A function that has no value for some `t \ge 0` is
refused with a hint, except when it has a period.

**Where they work (chosen by the product owner, 2026-12-26):** in Laplace transforms and on the
right side of differential equations. Integrals, limits, derivatives and continuity of
functions in pieces are a work package of their own; until then they get
`route-pieces-later`.

### 4. The certificate
The checks are in `incal.verify` and use no engine and nothing of the solvers.

**Exact transforms (`transform_terms`).** Most functions are sums of terms
`c\,t^p e^{\lambda t}\cos(\omega t)` from some place `t = a` on. Their integrals are known
exactly, with letters too. The verifier reads the function as such a sum by its own rules
and computes the transform again. For `p \le -1` only a whole sum has a transform
(`\frac{\sin t}{t}`); it uses the finite parts of the Gamma function, and the rest cancels
when the integral exists.

**Other functions** (`\operatorname{erf}\sqrt t`, `\ln t`, `e^{-t^2}`): the integral is computed
by quadrature at several `s`, and a bound for the growth of the function shows that it
exists. A convolution with such a function is checked factor by factor, because the
transform of a convolution is the product; an integral of an integral would take minutes.

**The region.** For sums of known terms `s > a` is the largest region. Of several numbers
only the largest is shown; with letters all that can be the largest are (`s > 0`, `s > a`),
under the conditions of the question (`s > a` alone for `a > 0`). `s > |a|` stands for
`s > a` and `s > -a`.

**Inverse transforms.** `f` is right when its transform is `F`: two functions with the same
transform are equal except at single points (Lerch). So one direction proves the other.

**Steps.** A step holds when both sides have the same value after every transform in it is
replaced by its own value. A function without a formula is replaced by test functions,
and `Y(s)` by the transform of the same function. When values at 0 are given, the step that
puts them in and the answer are checked with test functions that have these values;
all other steps are checked without them, so that `y(0) = 0` hides nothing.

**"Does not exist"** needs a proof too (`transform_none`): the function is as large as `1/t`
near 0, it has a pole at a place `t > 0`, or one term grows faster than every `e^{ct}` and
faster than all others. The answer gives the reason (`laplace-none-zero`,
`laplace-none-pole`, `laplace-none-growth`). In the same way an expression that grows like
`e^{s}` or does not go to 0 for large `s` is no transform (`laplace-none-advance`,
`laplace-none-limit`). `\frac{s}{s+1}` is one, with an impulse: `\delta(t) - e^{-t}`.

### 5. Transforms and inverses with steps
**Transforms**, in this order: a row of the table; linearity; impulses; step functions
(`e^{-as}\mathcal{L}\{g(t+a)\}`); the shift for `e^{at}g(t)`; division by `t`; multiplication by
`t^n`; derivatives, integrals and convolutions; periodic functions; anything else is
written as a sum first (powers and products of waves, brackets, pieces). A table row comes
with its general rule and the values of its letters.

**Inverses**, in this order: a row of the table; linearity; the delay `e^{-as}`; division,
partial fractions, the completed square and the shift; `F'(s)` for logarithms and
arctangents; the rules for functions without a formula; the longer tables (`\operatorname{erf}`,
`\operatorname{Si}`, `e^{-a\sqrt s}`).

**Form of the answers.**
- Conditions stand next to the answer: `\mathcal{L}\{t^n\} = \frac{\Gamma(n+1)}{s^{n+1}}` with
  `s > 0` and `n > -1`, and a note that `\Gamma(n+1) = n!` for whole numbers. `u(t-a)` and
  `\delta(t-a)` need `a \ge 0`. A letter in a denominator of the steps gives `R \ne 0`.
- When the transform exists for every `s`, a note says so. A formula with a gap, such as
  `\frac{1-e^{-s}}{s}`, gets `s \ne 0`.
- Real forms only: `\sin`, `\cos`, `\sinh` and `\cosh`, never complex exponents.
- Coefficients with `\pi`, letters and one square root are quotients of polynomials in
  lowest terms (`lowest_terms`). Without this step some answers were thousands of
  characters long.

### 6. Differential equations
**When (chosen by the product owner, 2026-12-26).** Under `auto` the Laplace transform is used when the
right side has a step function, an impulse or pieces. For every other equation the methods
of [ADR-0020](0020-differential-equations.md) stay, and the task `laplace` asks for this
one. The other options were the transform for every equation with values at 0 (all of today's
answers would change, and students of a first course do not know it) and the task only (then
an equation with an impulse would have no answer under `auto`).

**The way.** Both sides are transformed; the values at 0 are put in; the linear equation is
solved for `Y(s)`; the answer is the inverse transform. Linear equations with constant
coefficients of any order and systems of two of them are solved. A value that is not given
is a constant `C_1`. Values at another place either move the time (`\tau = t - 2`, when all of
them are at one place) or give equations for the constants. An input without a formula,
`y'' + 4y = g(t)`, gives a convolution integral.

**Checks (`ode_laplace`, `ode_pieces`).** The steps: each side is compared with its own
transform; every equation for `Y(s)` must hold for the `Y(s)` that is found, and must fail
for a changed one. The answer is checked without any transform: between two places its
formula solves the equation; at each place `y^{(n-1)}` jumps by the weight of the impulse
and lower derivatives do not jump; the starting values hold. Exactly one function does all
this.

**For which `t`.** When something changes at 0 or before it, the answer says that it holds for
`t \ge 0` (`laplace-after-zero`).

### 7. Equations with the function under an integral
`y(t) = t + \int_0^t y(\tau)\sin(t-\tau)\,d\tau` is read as an equation for `y` when an integral from
0 to a letter has `y(\tau)` or `y(t-\tau)` in it. It is solved with the Laplace transform under
`auto` too, because incal has no other method for it. Also `y' + 9\int_0^t y(\tau)\,d\tau = 1`, circuits
such as `Ri(t) + \frac{1}{C}\int_0^t i(\tau)\,d\tau = E`, and Abel's equation
`\int_0^t\frac{y(\tau)}{\sqrt{t-\tau}}\,d\tau = t`.

The answer is put into the equation, and the integrals are computed by quadrature (25
digits) at random places (`ode_areas`). A linear equation of this kind has exactly one
solution (Volterra; Titchmarsh for equations of the first kind), so this is enough. A
kernel that does not depend on `t - \tau` is refused with this reason.

### 8. References and tests
- `tests/data/laplace.toml` has 401 textbook problems. Their numbers come from
  `tools/laplace_references.py`: quadrature of the defining integral, two numerical
  inversions along different paths that have to agree, and solutions followed in time by
  collocation. The tool uses the parser of the engine and nothing else of it.
- Changed steps: about 1,900 steps with one number, sign or function changed were given to
  the verifier; none was accepted. The tests repeat this for a part of them.
- Random problems: about 600 compared with quadrature, with the way back, or with the
  methods of ADR-0020; none was wrong. The tests repeat a part with fixed seeds.
- A collection written by an agent that has not seen incal has a CI gate, together with
  the other transforms
  ([transforms_v1.md](../../engine/tests/corpora/transforms_v1.md)).

## Alternatives considered
- **Ask an engine and check its answer.** The checks of §4 would allow it. The measurement shows
  little gain: what the engines solve is in the tables, and what is missing in incal they
  do not solve or solve wrongly. The check stays ready for it.
- **Complex partial fractions** (Heaviside's cover-up with `s = \pm i\omega`). Shorter to
  build, but the books of the audience use real quadratic factors, and the answers would
  need a way back to real forms.
- **Step functions as `cases` inside the IR.** One node less, but `(t-2)u(t-2)` could not be told
  from its cases, and the notation of the question would be lost.
- **`\operatorname{Re} s > a` for the region.** Right for complex `s`; incal has only real `s`,
  and `s > a` is what first courses write.

## Consequences
- Transforms, step functions and impulses are IR nodes with printers for LaTeX and text.
  Other parts of incal refuse them with a clear message until their work package comes.
- Every answer has a proof that asks no engine. "No formula found" and "there is none" are
  different answers.
- Not solved yet, each with a clear message:
  - transforms that need functions which incal does not have: powers `t^{p}` cut at a place
    (incomplete Gamma function), `\mathcal{L}\{\sin(t^2)\}` (Fresnel integrals), `\mathcal{L}\{t^n * e^t\}`
    with a letter `n`;
  - inverse transforms with denominators whose roots are no simple numbers
    (`\frac{1}{s^3+s+1}`, `\frac{1}{s^3-2}`), and some with roots (`\frac{1}{\sqrt s+1}`);
  - inverse transforms that repeat without end (`\frac{1}{s(1-e^{-s})}`);
  - differential equations with coefficients that depend on `t`;
  - integral equations with other kernels.
- `\int_0^\infty e^{-st}\cos t\,dt`, written as an integral, is still a problem of ADR-0015
  and not answered with the table.
