# Corpora of transforms and Fourier series v1 (`laplace_v1`, `fourier_series_v1`, `fourier_transforms_v1`, `z_transforms_v1`, `mellin_v1`)

These five corpora have 370 problems on Laplace, Fourier, Z and Mellin transforms, their
inverses, the equations that are solved with them, and Fourier series
([ADR-0021](../../../docs/adr/0021-integral-transforms.md),
[ADR-0022](../../../docs/adr/0022-fourier-z-and-mellin.md)). They are the last part of work
package P5.16 of [docs/10](../../../docs/10-roadmap.md).

Like [the corpora for sums and series](series_v1.md) and [for differential equations](ode_v1.md),
these problems were written by an author **that had not seen incal**. So the first measurement
below says how incal does on problems that nobody chose for it. After that measurement the
corpora are a regression gate like the others.

Every reference is a list of numbers that were found without the engine. No answer of incal is
in it.

## Provenance

- **Author of the problems:** a separate AI agent (Claude, in Claude Code), as
  the "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md).
  It was told not to read the repository, its tests or its documentation, and
  not to run the solver. It got only the prompt below.
- **Date:** 2026-12-26.
- **Seed:** none; the problems were written, not sampled. The agent wrote every
  problem itself in the style of textbook exercises and copied no exercise
  list, as the prompt asks.
- **Nothing dropped or changed:** all 370 problems are here, in the order in which they
  were written, with the text of the agent. No two are the same
  (`tests/unit/test_transform_corpora.py`).
- **Overlap:** 47 of the 370 inputs also appear in incal's unit tests or tools of that time
  (Laplace 10, Fourier series 9, Fourier transforms 8, Z 9, Mellin 11): classical problems such as
  `\mathcal{Z}\{n^2\}` and `x^3,\ -\pi<x<\pi` that every collection has.
- **References:** by [`tools/transform_corpus_check.py`](../../tools/transform_corpus_check.py)
  with mpmath 1.3.0. SymPy 1.14.0 only turns the problems into functions that can be evaluated.

### The prompt

> Write test problems for a step-by-step math solver that takes LaTeX. The topic is integral transforms and Fourier series. The problems will measure how well the solver does on problems that its developers have never seen, so your independence matters more than anything else:
>
> - Do not read, list or search anything in /home/user/incal (the solver, its tests and its documentation) or in /tmp, except the five files that you write yourself. Do not run the solver. Everything that you need is in this message.
> - Write problems only, never answers, hints or remarks about difficulty. An independent program works out the answers.
> - Do not go easy on the solver, and do not choose problems because they look solvable. Choose what students and engineers type into Symbolab or Wolfram|Alpha, and what the exercises of courses on differential equations, engineering mathematics, signals and systems, partial differential equations and complex analysis ask for (such courses use books like Boyce-DiPrima, Zill, Kreyszig, Oppenheim-Willsky, Haberman, Churchill). Write every problem yourself in the style of such exercises; do not copy an exercise list.
> - Mix the levels in every category: about a third routine, a third typical exam questions, a third hard. Vary the numbers, the letters, the form (factored, expanded, with fractions or with negative powers) and the way things are written in LaTeX. Every problem has to make sense: the transform, the inverse or the solution exists.
> - No two problems may be the same or differ only by a constant or by a letter's name.
>
> Write five plain text files, one problem per line, with three fields separated by a TAB character: category, task, LaTeX. No header, no numbering, no empty lines, no dollar signs. Directory: /tmp/claude-0/s/933203307685/scratchpad/p18/problems/
>
> 1. laplace.tsv: Laplace transforms, 110 lines.
>    Categories and counts: transform (44, task `auto`: \mathcal{L}\{...\}, also step functions, impulses, functions in pieces, periodic functions, convolutions, letters for constants), inverse (40, task `auto`: \mathcal{L}^{-1}\{...\}), equation (26: differential equations with values at 0 and integral equations; task `auto` when the right side has a step function, an impulse or pieces, or when the unknown function stands under an integral, and task `laplace` for others).
> 2. fourier_series.tsv: Fourier series, 60 lines.
>    Categories and counts: full (30, task `fourier_series`: a function on one period, also in pieces, also with a letter for half of the period), sine (10, task `fourier_sine_series`: a function on 0<x<L), cosine (10, task `fourier_cosine_series`), complex (10, task `complex_fourier_series`).
> 3. fourier.tsv: Fourier transforms, 70 lines.
>    Categories and counts: transform (38, task `auto`: \mathcal{F}\{...\}, also pulses, functions in pieces, functions such as \cos 3t whose transform has impulses, letters for constants), inverse (24, task `auto`: \mathcal{F}^{-1}\{...\}), other (8: the function or the transform alone, without \mathcal{F}; four with the task `fourier_unitary`, whose definition has the factor 1/sqrt(2 pi), and four with the task `fourier_frequency`, whose exponent is -2 pi i xi x).
> 4. z.tsv: Z transforms, 80 lines.
>    Categories and counts: transform (32, task `auto`: \mathcal{Z}\{...\}, one-sided from n=0, some two-sided), inverse (28, task `auto`: \mathcal{Z}^{-1}\{...\}, a few with a region such as |z|>2 or 1<|z|<2), recurrence (20: linear recurrences with constant coefficients, solved with the Z transform; task `auto` when the right side has u[n], \delta[n] or an input x[n], and task `z_transform` for others).
> 5. mellin.tsv: Mellin transforms, 50 lines.
>    Categories and counts: transform (28, task `auto`: \mathcal{M}\{...\}), inverse (22, task `auto`: \mathcal{M}^{-1}\{...\}, half of them with the strip, such as 0<s<1, after the transform).
>
> How problems are written, with examples of the notation:
> - A transform, then definitions of its functions, then conditions on letters, separated by commas: \mathcal{L}\{t^2e^{3t}\}; \mathcal{L}\{\sin(at)\},\ a>0; \mathcal{L}\{f(t)\},\ f(t)=\begin{cases}t & 0\le t<1\\1 & t\ge 1\end{cases}; \mathcal{L}\{f(t)\},\ f(t)=t,\ 0\le t<2,\ f(t+2)=f(t); \mathcal{L}\{\int_0^t e^{-\tau}\cos\tau\,d\tau\}; \mathcal{L}\{e^t * \sin t\}. The solver finds the transform; never write "find" or other text.
> - Letters: Laplace transforms go from t to s, Fourier transforms from t (or x) to \omega, Z transforms from n to z, Mellin transforms from x to s. Other letters are constants. Give a condition where a case matters: a>0.
> - Step functions and impulses: u(t-2), H(t-2), \delta(t-1). Signals: \operatorname{rect}(t), \operatorname{tri}(t), \operatorname{sinc}(t), \operatorname{sgn}(t).
> - Differential equations: y''+4y=u(t-\pi),\ y(0)=0,\ y'(0)=1; integral equations: y(t)=t+\int_0^t y(\tau)\sin(t-\tau)\,d\tau. One equation for one function, or two linear equations for x and y in a cases environment.
> - Fourier series: x,\ -\pi<x<\pi; f(x)=x^2,\ -1<x<1; f(x)=\begin{cases}0 & -\pi<x<0\\x & 0<x<\pi\end{cases}; |\sin x|,\ -\pi<x<\pi; x(L-x),\ 0<x<L. A function whose period is not symmetric is written on one period: x,\ 0<x<2\pi.
> - The imaginary unit is i (or j in electrical engineering): \mathcal{F}^{-1}\{\frac{1}{2+i\omega}\}.
> - Sequences have square brackets or an index: \mathcal{Z}\{n2^n\}; \mathcal{Z}\{(\frac12)^n u[n-2]\}; \mathcal{Z}\{a^{|n|}\}; \mathcal{Z}^{-1}\{\frac{z}{(z-1)(z-2)}\}; \mathcal{Z}^{-1}\{\frac{1}{1-\frac12z^{-1}}\},\ |z|>\frac12.
> - Recurrences: y[n]-\frac12y[n-1]=u[n],\ y[-1]=0; y[n+2]-3y[n+1]+2y[n]=0,\ y[0]=1,\ y[1]=0.
> - Mellin transforms: \mathcal{M}\{\frac{1}{1+x^2}\}; \mathcal{M}^{-1}\{\Gamma(s)\},\ s>0.
> - Functions: \sin, \cos, \tan, \sinh, \cosh, \arctan, \ln, e^{x}, \sqrt{x}, |x|, \Gamma(s), \operatorname{erf}, \operatorname{erfc}, J_0(t). Write \sin(2t) with brackets when the argument has more than one factor. No matrices, no partial derivatives, no plots, no text.
>
> When you are done, check with a small command that each file has the right number of lines, exactly three fields per line, no duplicate lines and the right count per category, and correct what is wrong. Report only those counts.

## The first measurement

The engine as it was before these problems were known (2026-12-26), with the same checks as the
gate:

| corpus | problems | right, full steps | wrong | unsolved |
|---|---:|---:|---:|---:|
| `laplace_v1` | 110 | 104 | 1 | 5 |
| `fourier_series_v1` | 60 | 57 | 0 | 3 |
| `fourier_transforms_v1` | 70 | 70 | 0 | 0 |
| `z_transforms_v1` | 80 | 77 | 0 | 3 |
| `mellin_v1` | 50 | 47 | 1 | 2 |
| **total** | **370** | **355** | **2** | **13** |

**The two wrong answers have one reason:** `J_0(3t)` was read as a letter `J_0` times `3t`, so the
answers of `lap041` and `mel014` were right for a question that nobody asked. The same reading
was made in derivatives, integrals and limits. `J_n(\ldots)` is now a function
([ADR-0022 §9](../../../docs/adr/0022-fourier-z-and-mellin.md)).

What was unsolved showed the following gaps, and P5.16 closed 11 of these 15:

- **Bessel functions:** `lap041`, `ilap031`, `ilap039`, `mel014`, `imel018`.
- **A region or a condition with letters:** inverse Z transforms with `|z|>a` and
  `a<|z|<\frac1a` (`izt016`, `izt022`), a recurrence with `a\ne b` (`zrec009`),
  `\frac{x^a}{1+x^b}` with `0<a<b` (`mel028`), a period `2a` (`lap030`).
- **A reading:** `\frac{h(L-x)}{L-a}` beside `hx` is a product, not a function `h`
  (`fss010`).
- **Still unsolved:** see [Known limits](#known-limits).

These are methods and not answers to these problems: each has tests with other inputs too
(`tests/unit/test_bessel_functions.py`, `test_recurrences.py`, `test_parse_v1.py`,
and the lists `tests/data/laplace.toml`, `z_transforms.toml`, `mellin_transforms.toml` and
`fourier_series.toml`). The state now is under [The gate](#the-gate).

## Contents

| corpus | category | prefix | problems | content |
|---|---|---|---:|---|
| `laplace_v1` | transform | `lap` | 44 | powers, exponentials, waves, step functions, impulses, pieces, periodic functions, convolutions |
| | inverse | `ilap` | 40 | fractions, `e^{-as}`, roots, logarithms, `\arctan` |
| | equation | `leq` | 26 | differential equations with values at 0, two of them, integral equations |
| `fourier_series_v1` | full | `fs` | 30 | on one period, also in pieces, also with a letter for half of the period |
| | sine | `fss` | 10 | task `fourier_sine_series` |
| | cosine | `fsc` | 10 | task `fourier_cosine_series` |
| | complex | `fsx` | 10 | task `complex_fourier_series` |
| `fourier_transforms_v1` | transform | `fou` | 38 | pulses, pieces, fractions, functions with impulses in the transform |
| | inverse | `ifou` | 24 | |
| | other | `foud` | 8 | tasks `fourier_unitary` and `fourier_frequency` (four each) |
| `z_transforms_v1` | transform | `zt` | 32 | from `n=0`, some two-sided |
| | inverse | `izt` | 28 | some with a region |
| | recurrence | `zrec` | 20 | with constant coefficients |
| `mellin_v1` | transform | `mel` | 28 | |
| | inverse | `imel` | 22 | half of them with the strip |

### Keys besides `id`, `latex` and `task`

The loader ignores unknown keys. `incal.corpus_transforms` explains the numbers (`oracle_…`)
in its docstring.

- `category`, `oracle_by`: informational.
- `expect_status`: the gate of `incal corpus run`: `"full_steps"`, or `"unsolved"` for the four
  known gaps. An answer to one of these is no failure of the gate: then the key is changed.
- Written by hand, for the reference tool only: `letters`, numbers for letters; `strip`
  of an inverse Mellin transform and `circle` of an inverse Z transform; `sides`,
  `same_as`, `omega`, `wave` and `no_pole`. The tool explains them.

## How the references were obtained

`tools/transform_corpus_check.py` and the tools of the textbook lists describe it in their
docstrings. The problem is read by incal's parser; after that nothing of incal is used. Because
the parser is shared, a wrong reading would be in the reference too. So each input was also
compared by eye with how incal prints what it has read; that is how the reading of `J_0(3t)` was
found.

- **Laplace and Mellin transforms:** the integral of the definition, and for which `s` it exists.
- **Inverse Laplace transforms:** two numerical inversions along different paths that agree;
  impulses from the behaviour for large `s`.
- **Inverse Mellin transforms:** the integral over a line in the strip, along two paths that agree.
- **Fourier transforms:** the integral over `F(\omega)` times a bell curve, which needs only the
  function and also sees impulses.
- **Z transforms:** the sum added up; an inverse is an integral over a circle in the region.
- **Fourier series:** the coefficients by two rules of quadrature that agree, the places where the
  function jumps.
- **Equations:** solutions followed in time by collocation; recurrences element by element.

`--check` computes every reference again and compares it with the stored one; the CI job
`transforms` runs it.

**How an answer is compared** (`incal corpus run --check-answers`): never as text. The printed
LaTeX is read again and evaluated at the places of the reference, and its conditions have to end
where the transform does. The series of an answer are taken apart into their first eight waves.
`tests/unit/test_transform_corpora.py` changes answers in one sign, one number, one place and one
condition and checks that the gate notices.

### Triage

366 problems have a reference. The tools find none for the four that incal does not solve:
`ilap034`, a square wave, whose inversions do not agree at its jumps; `leq013`, where the
coefficient of `y''` is 0 at the starting place; `fs030`, which has no value at the ends of the
period; and `fsx010`, with complex values. They have no answer to compare; a person can look
at them when they get one.

## The gate

```bash
export INCAL_ORACLE_ENGINES=none
for corpus in laplace fourier_series fourier_transforms z_transforms mellin; do
  PYTHONHASHSEED=0 incal corpus run "tests/corpora/${corpus}_v1.toml" \
    --jobs 4 --check-answers --no-unknown-steps --p95-ms 4000  # fourier_series: 8000, mellin: 6000
  python tools/transform_corpus_check.py "tests/corpora/${corpus}_v1.toml" --check --jobs 4
done
```

With every rule of the gate (each answer agrees with its reference, no step without a check, the
same results with another hash seed):

| corpus | problems | full steps | unsolved | wrong answers | 95 % are faster than |
|---|---:|---:|---:|---:|---:|
| `laplace_v1` | 110 | 108 | 2 | 0 | to be measured |
| `fourier_series_v1` | 60 | 58 | 2 | 0 | to be measured |
| `fourier_transforms_v1` | 70 | 70 | 0 | 0 | to be measured |
| `z_transforms_v1` | 80 | 80 | 0 | 0 | to be measured |
| `mellin_v1` | 50 | 50 | 0 | 0 | to be measured |
| **total** | **370** | **366** | **4** | **0** | |

(The times are from the development container, 3 processes on 4 CPUs. In Fourier series and
Mellin transforms most of the time goes into the integrals that check the steps.)

These numbers are not a measurement on unseen problems any more: what P5.16 added after the first
one was chosen by looking at it.

## Known limits

- `ilap034`, `\mathcal{L}^{-1}\left\{\frac{1}{s(1+e^{-s})}\right\}`: an inverse transform that
  repeats without end.
- `leq013`, `ty''+2y'+ty=0` with the task `laplace`: a coefficient that depends on `t` gives a
  differential equation for `Y(s)`. With the task `auto` the equation is solved by a method of
  ADR-0020.
- `fs030`, `\ln\left(2\cos\frac{x}{2}\right)`: the coefficients are integrals of a logarithm of a
  cosine.
- `fsx010`, `e^{i\alpha x}`: a function with complex values.

Each of them has a message that says what is missing.
