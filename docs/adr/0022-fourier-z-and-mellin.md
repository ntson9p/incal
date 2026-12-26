# ADR-0022: Fourier series, Fourier transforms, Z transforms and Mellin transforms

**Status:** Accepted (2026-12-26). The product owner chose the definition of the Fourier
transform, how answers with impulses look, and the form of a Fourier series (§4, §5), each
the recommended option. Built in P5.16. It continues
[ADR-0021](0021-integral-transforms.md), whose rules for step functions, impulses, names and
functions without a formula hold here too.

## Context
These four topics share the ideas of the Laplace transform, and each has a difficulty of its
own.

- **Fourier series.** The answer is a series, and a formula for `b_n` can be right for all
  but one `n`: `\int_0^\pi \sin x\cos nx\,dx = \frac{1+(-1)^n}{1-n^2}` says nothing about
  `n = 1`. The books print only the terms that are not 0, and the series is not equal to the
  function where the function jumps.
- **Fourier transforms.** There are three definitions in use, and their results differ by
  factors. `\cos t`, `u(t)` and `1` have no integral, but every table gives their transforms,
  with impulses `\delta(\omega)`.
- **Z transforms.** Sequences are written `x[n]` with square brackets, `a^n u[n]` or `a_n`.
  The same `X(z)` belongs to different sequences on different regions, and the transform is the
  usual method for recurrences with a step or an impulse as input.
- **Mellin transforms.** The strip is a part of the answer: `\Gamma(s)` is the transform of
  `e^{-x}` for `s > 0`, and of `e^{-x} - 1` for `-1 < s < 0`.

The engines were measured on 2026-12-26 on problems of textbooks:

| Engine | What it does |
|---|---|
| SymPy 1.14 | no Fourier transform with impulses (`\cos t`, `u(t)`); no Z transform; the Mellin transform of `\cos x - 1` stays partly an integral and has a wrong strip, there is none for `\frac{1}{e^x-1}`; an inverse on another strip (`\Gamma(s)`, `-1<s<0`) is not implemented, and that of `\frac{1}{s^2+1}` has complex powers |
| Giac | Fourier transforms and Z transforms of the usual tables are right, without a region; the inverse Z transforms of `e^{1/z}` and `\ln\frac{z}{z-1}` are wrong, and that of `\frac{z}{z^2+1}` has complex exponents; no Mellin transform |
| Maxima | `fourie` gives the coefficients of a Fourier series and says nothing about the `n` for which a denominator is 0 (`\lvert\sin x\rvert`, `x\cos x`) |

So these answers have no engine at runtime either.

## Decision

### 1. Scope and tasks
- Fourier series: `fourier_series`, `fourier_sine_series`, `fourier_cosine_series` and
  `complex_fourier_series`. Under `auto`, a function with an interval and
  `f(x+T) = f(x)` asks for its Fourier series.
- `\mathcal{F}`, `\mathcal{Z}`, `\mathcal{M}` and their inverses are answered under `auto`. The
  tasks `fourier`, `z_transform`, `mellin` and `inverse_…` take the function alone.
- Two more definitions of the Fourier transform are tasks: `fourier_unitary` and
  `fourier_frequency`, with their inverses (§5).
- A transform written as its integral is read as a transform: the Fourier integral always
  (without the imaginary unit it has no other meaning in incal), the integrals of the Laplace
  and the Mellin transform only under their tasks, because `\int_0^\infty x^{s-1}e^{-x}\,dx` is
  also an integral with a letter.

### 2. Inputs (docs/04 §4.10)
**A function on an interval.** `f(x) = x,\ -\pi < x < \pi`; the interval can be written
`[-\pi, \pi]`, `x \in [-\pi, \pi]`, or as the ends of the pieces, and the period as
`f(x+2\pi) = f(x)`, `T = 2\pi` or `\text{period } 2\pi`. Without an interval it is
`[-\pi, \pi]`, and the solution says so.

**Sequences.** `x[n-1]`, `u[n]` and `\delta[n-2]` are read with square brackets in Z
transforms, and in an equation where the same letter stands before two different brackets.
`x_n`, `x(n)` and `2^n` alone are read too.

**Regions and strips.** After an inverse transform may follow a region, `|z| > 2` or
`1 < |z| < 2`, or a strip, `0 < s < 1`. A strip with `\operatorname{Re}(s)` is the same strip.

**Names of pulses.** `\operatorname{rect}`, `\operatorname{tri}`, `\operatorname{sinc}` and
`\operatorname{sgn}` have the definitions of signal theory, and the solution states the ones it
used. `\Pi(t)` and `\Lambda(t)` are such pulses in a Fourier transform only. `j` is the
imaginary unit when it stands in a function of `\omega`.

### 3. The certificate
Nothing here comes from the solvers or from an engine.

**Fourier series (`verify.fourier_series`).** The coefficients are computed again: on each part
the function is a sum of terms `c\,x^p e^{\lambda x}\cos\omega x`, whose integrals are known.
Every statement about `a_n` or `b_n` is compared for all `n` up to a limit that is larger than
the number of values two such formulas can share without being equal. The answer is read as a
series, and the coefficient of every wave is taken from it. Where it says that the series is
equal to the function, the limits from both sides have to be the value (Dirichlet and Jordan).

**Fourier transforms (`verify.fourier_transforms`, `verify.spectra`).** Both sides of a step are
generalized functions. They are equal when they have the same values at random places in every
part of the line and the same impulses. The transforms are computed by a small set of closed
integrals (`\int x^n e^{\mu x}`, residues, bell curves, powers of `|x|`), not by the table of the
solver, and by quadrature for functions that fall fast.

**Z transforms (`verify.z_transforms`).** The sum of the definition is added up at random complex
`z` outside the circle; an element of an inverse is the mean of `X(z)z^n` over a circle.

**Recurrences (`verify.z_recurrences`).** The formula is put into the recurrence at 40 places and
more, beyond every step and impulse. Without inputs there is a proof for every `n` as in
[ADR-0019](0019-sums-and-series.md).

**Mellin transforms (`verify.mellin`, `verify.mellin_values`).** The integral is computed at
several `s` in the strip. The strip is measured too: from the size of the function next to 0
and for large `x`. An inverse transform is right when the transform of the answer is `F(s)` in
the strip.

**Letters and functions without a formula** get random numbers that satisfy the conditions,
and random functions (`(a+bx)e^{-cx}`, bell curves, sequences).

### 4. Fourier series
**Form (chosen by the product owner, 2026-12-26): only the terms that are there.**
`\frac{4}{\pi}\sum_{k=0}^\infty \frac{\sin((2k+1)x)}{2k+1}`, not
`\sum_{n=1}^\infty \frac{2(1-(-1)^n)}{\pi n}\sin nx`. The coefficients `a_n` and `b_n` for all `n` are in
the steps. The other options were the form with `(-1)^n` (shorter steps, but not what the
books print) and both.

**The way.** Half of the period `L`; symmetry; `a_0`, `a_n`, `b_n` by the usual rules of
integration; a number `n` with denominator 0 by itself; the terms that are not 0; the series,
and where it is equal to the function. `\sin^3 x` is its own series after a trigonometric
formula.

### 5. Fourier transforms
**Definition (chosen by the product owner, 2026-12-26): no factor.**
`F(\omega) = \int_{-\infty}^\infty f(t)e^{-i\omega t}\,dt` and `\frac{1}{2\pi}` in the inverse. Most
books of engineering use it. Every solution states its definition, and the
caller can choose `\frac{1}{\sqrt{2\pi}}` on both sides (`fourier_unitary`, the choice of
Wolfram|Alpha with the other sign in the exponent) or the frequency `\xi` with
`e^{-2\pi i\xi t}` (`fourier_frequency`). An integral with another factor or sign is read as the
definition that it is.

**Impulses (chosen by the product owner, 2026-12-26):** the answer is written with
`\delta(\omega)`, and a note says that the integral has no value and that this is the transform
in the sense of generalized functions. The other options were a refusal and the values
for `\omega \ne 0` alone.

**The way**, in this order: the definition, when the integral is simple; linearity; the
table; rules for functions without a formula; impulses; `e^{iat}`, `\cos at` and `\sin at` move
the transform; a shift in time; `t^n`; partial fractions; functions in parts. An inverse
transform uses the same rules and duality.

**Answers are real where they can be**: `\frac{2\sin\omega}{\omega}`, not a difference of
`e^{i\omega}`. A formula with a gap says what the transform is there.

### 6. Z transforms
**One-sided** transforms, `\sum_{n=0}^\infty x[n]z^{-n}`, are the default. A sequence that begins
before 0 (`u[-n-1]`, `a^{|n|}`) gets the two-sided one, and the solution says which it used. The
region `|z| > R` stands next to the answer, and a ring for a two-sided transform.

**Inverses.** The sequence for `n \ge 0` when no region is given. Partial fractions of
`\frac{X(z)}{z}`, delays `z^{-k}`, the table (`\cos`, `\sin`, `\frac{1}{n!}`, logarithms), and for a
region the parts on the left side of it. The ends of a region can be letters:
`a < |z| < \frac1a` with `0 < a < 1`.

**Recurrences.** `y[n] - \frac12 y[n-1] = u[n]` is solved by the transform under `auto` when it has
a step, an impulse or an input `x[n]`; every other one keeps the methods of ADR-0019, and the task
`z_transform` asks for this one. Without first values such a system is at rest before it
starts, and a note says so. Conditions on letters follow after a comma
(`a \ne b`, `r > c > 0`), also for the methods of ADR-0019.

**No transform:** `n^n` and `n!` grow too fast, and two parts can need regions that do not meet;
both are proven. A function that grows for large `z` is no one-sided transform.

### 7. Mellin transforms
**The strip is a part of every answer.** It stands next to the answer as a condition for the real
number `s`. For a sum it is the strip of the whole function, which can be wider than the
common strip of the parts (`e^{-x} - 1`) or a new one; a note or a step explains it.

**Inverses.** The strip after the transform decides. When none is given, the usual one of
the table is taken, the solution says which, and how to ask for another. From one strip
to the next the function changes by the residues in between, and the step shows them. Quotients
of polynomials are split into simple fractions; each part ends or begins at `x = 1`.

**The way**: table; powers of `x`, `x^p` and `bx` inside, `\ln x`, derivatives and integrals; powers
that fall out; partial fractions; hyperbolic functions written with `\frac{1}{e^x+1}` and `\frac{1}{e^x-1}`; convolution. Products of
Gamma functions and sines have one normal form (`solvers.mellin.forms`), so that
`\Gamma(s)\Gamma(1-s)` and `\frac{\pi}{\sin\pi s}` find the same row.

### 8. References and tests
| List | Problems | Reference |
|---|---|---|
| `fourier_series.toml` | 122 | coefficients by two rules of quadrature that have to agree |
| `fourier_transforms.toml` | 288 | the integral of the transform times a bell curve, which needs only the function and also sees impulses |
| `z_transforms.toml` | 257 | the sum added up, the integral over a circle |
| `mellin_transforms.toml` | 238 | quadrature, and the strip measured on the function |

The tools (`engine/tools/*_references.py`) use the parser of the engine and nothing else of
it. For every list there is a test that changes the steps and the answers on purpose
(numbers, signs, factors, strips) and requires that every change is refused.

**Corpora.** 370 problems by an agent that had not seen incal, for these transforms and those of
ADR-0021 ([transforms_v1.md](../../engine/tests/corpora/transforms_v1.md)). At first 355 were
right with full steps, 13 were unsolved, and 2 were misread: `J_0(3t)` as a letter times `3t`. The
CI job `transforms` compares every answer with numbers that were found without the engine.

### 9. Bessel functions
`J_n(\ldots)` is the Bessel function of the first kind, with a stated assumption. It is a letter
when some `J_k` of the problem stands without brackets (moments of inertia, `J_1\omega + J_2`), or
when it is a function or a sequence of the problem. What is there:

- the derivative, `J_0' = -J_1` and `J_n' = \frac{J_{n-1} - J_{n+1}}{2}`;
- Laplace transforms of `J_n(at)`, also with `t`, `e^{-at}` and `J_n(2\sqrt{at})`, and their
  inverses, such as `\frac{1}{\sqrt{s^2+9}}` and `\frac1s e^{-1/s}`;
- Mellin transforms of `J_n(ax)` and their inverses.

Values come from mpmath in the verifier. Integrals, limits, expansions and equations with these
functions stay in Phase 7 (docs/01), and so do `Y_n`, `I_n` and `K_n`.

## Alternatives considered
- **`\frac{1}{\sqrt{2\pi}}` as the default definition.** Symmetric, and the default of
  Wolfram|Alpha, but most courses that use tables of Fourier transforms use the other one.
- **One node for all transforms with the definition as a number.** Every place that prints or
  checks a transform would have to look at it. Kinds with names are longer to list and hard to
  confuse.
- **Complex `s` and `z` in the answers.** `\operatorname{Re} s > 0` is more general; incal has real
  numbers only, and the strip of the real `s` is the same strip.
- **Ask an engine and check its answer.** As in ADR-0021 the engines solve little that is not
  in the tables.

## Consequences
- Complex numbers appear in Fourier transforms only, as `i` in products and exponents. They are
  not a type of incal yet (Phase 6).
- Not solved yet, each with a clear message:
  - Fourier series of `\sin^{10}x`, `x^7`, `\sqrt{x}`, `\ln x`, and of functions with a pole;
  - Fourier series of functions with complex values and of `\ln(2\cos\frac x2)`;
  - Fourier transforms of `\tanh t`, `\frac{1}{1+t^6}`, `\ln|t|`, `\arctan t`, Bessel functions, and
    of trains of impulses;
  - `y[n]` with coefficients that depend on `n`, systems, and sums such as
    `u[n]u[N-n]` with a letter `N`;
  - Mellin transforms that need Dirichlet's beta function (`\frac{1}{\cosh x}`) or parabolic
    cylinder functions (`e^{-ax-bx^2}`).
