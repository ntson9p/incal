# Differential equations corpora v1 (`ode_first_v1`, `ode_higher_v1`, `ode_systems_v1`, `ode_series_v1`, `ode_tables_v1`)

These five corpora have 480 problems on differential equations
([ADR-0020](../../../docs/adr/0020-differential-equations.md)): of the first order, of a
higher order, systems of two equations, equations that are treated with series or numbers,
and the numerical methods with a table. They are work package P5.14 of
[docs/10](../../../docs/10-roadmap.md).

Like [the corpora for sums and series](series_v1.md), these problems were written by an
author **that had not seen incal**. So the first measurement below says how incal does on
problems that nobody chose for it. After that measurement the corpora are a regression
gate like the others.

Every reference is a list of numbers: places on solutions that were followed step by step,
without a formula. No answer of incal is in it.

## Provenance

- **Author of the problems:** a separate AI agent (Claude, in Claude Code), as
  the "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md).
  It was told not to read the repository, its tests or its documentation, and
  not to run the solver. It got only the prompt below.
- **Date:** 2026-12-25.
- **Seed:** none; the problems were written, not sampled. The agent wrote every
  problem itself in the style of textbook exercises and copied no exercise
  list, as the prompt asks.
- **Nothing dropped or changed:** all 480 problems are here, in the order in which they
  were written, with the text of the agent. No two are the same
  (`tests/unit/test_ode_corpora.py`).
- **Overlap:** 40 of the 480 inputs also appear in incal's unit tests or tools of that time
  (first order 4, higher order 28, series 8): classical problems such as `y''-2y'+y=xe^x` and
  `y'=x^2+y^2,\ y(0)=1` that every collection has.
- **References:** by
  [`tools/ode_corpus_check.py`](../../tools/ode_corpus_check.py) with mpmath 1.3.0. SymPy
  1.14.0 only turns the equations into functions that can be evaluated.

### The prompt

> Write test problems for a step-by-step math solver that takes LaTeX. The topic is ordinary differential equations. The problems will measure how well the solver does on problems that its developers have never seen, so your independence matters more than anything else:
>
> - Do not read, list or search anything in /home/user/incal (the solver, its tests and its documentation) or in /tmp, except the five files that you write yourself. Do not run the solver. Everything that you need is in this message.
> - Write problems only, never answers, hints or remarks about difficulty. An independent program works out the answers.
> - Do not go easy on the solver, and do not choose problems because they look solvable. Choose what students and engineers type into Symbolab or Wolfram|Alpha, and what the exercises of courses on differential equations ask for (Boyce-DiPrima, Zill, Edwards-Penney, Nagle-Saff-Snider, Tenenbaum-Pollard, and the applied courses in physics, biology and electrical engineering). Write every problem yourself in the style of such exercises; do not copy an exercise list.
> - Mix the levels in every category: about a third routine, a third typical exam questions, a third hard. Vary the numbers, the letters, the form (solved for the derivative or not, factored, expanded, with fractions or multiplied out) and the way things are written in LaTeX. Every problem has to make sense: the equation has solutions, and given values lie where the equation has a value.
> - No two problems may be the same or differ only by a constant or by a letter's name.
>
> Write five plain text files, one problem per line, with three fields separated by a TAB character: category, task, LaTeX. No header, no numbering, no empty lines, no dollar signs. Directory: /tmp/claude-0/s/933203307685/scratchpad/p14/problems/
>
> 1. first.tsv: equations of the first order, 160 lines, task `auto`.
>    Categories and counts: separable (25), linear (25), exact (18: also those that need an integrating factor), substitution (32: Bernoulli, homogeneous, a linear combination of x and y as the new variable, Riccati, and others), implicit (12: not solved for the derivative, such as Clairaut equations and powers of the derivative), values (28: with a starting value, of every kind above), applications (20: models with letters for the constants, such as growth, cooling, mixing, falling with air resistance, circuits, logistic growth, with and without starting values).
> 2. higher.tsv: one equation of order two or higher, 160 lines, task `auto`.
>    Categories and counts: homogeneous (28: linear with constant coefficients, right side 0, orders 2 to 5), forced (34: linear with constant coefficients and a right side, also right sides that are not polynomials, exponentials, sines and cosines), variable (34: linear with coefficients that depend on x, such as Cauchy-Euler equations and others), nonlinear (16: such as those without x or without y), values (32: with values at one place or at two places), applications (16: models with letters or realistic numbers, such as oscillations with damping and forcing, circuits, beams, pendulums).
> 3. systems.tsv: two equations for two functions, 60 lines, task `auto`.
>    Categories and counts: linear (30: constant coefficients, with and without starting values, also second derivatives or derivatives of both functions in one equation), forced (12: with a right side or with coefficients that depend on t), nonlinear (18: such as predator and prey, competing species, epidemics, always with starting values and numbers).
> 4. series.tsv: equations that such courses treat with power series or with numbers because there is no simple formula, 60 lines, task `auto`.
>    Categories and counts: ordinary (24: linear, the coefficients have a power series at x = 0 or at the place of the starting values), singular (16: linear, with a regular singular point at x = 0), other (20: not linear, or integrals without a closed form, mostly with starting values).
> 5. tables.tsv: numerical methods, 40 lines.
>    Categories and counts: euler (14, task `euler`: Euler's method), improved (12, task `improved_euler`: the improved Euler method, also called Heun's method), runge_kutta (14, task `runge_kutta`: the classical method of order 4).
>
> How problems are written, with examples of the notation:
> - An equation, then the given values, then conditions on letters, separated by commas: y'=2xy; \frac{dy}{dx}=2xy; y'+3y=e^{-x},\ y(0)=2; y''+4y=\sin x,\ y(0)=1,\ y'(0)=0; y'=ky,\ y(0)=y_0,\ k>0. The solver finds the unknown function; never write "find y(x)" or other text.
> - Derivatives: y', y'', y''', y^{(4)}, y'(x), \frac{dy}{dx}, \frac{d^2y}{dx^2}, \dot{x}, \ddot{x}, \frac{dT}{dt}, \frac{d}{dx}\left(x\frac{dy}{dx}\right). Without another sign y' is the derivative with respect to x. Use \frac{dv}{dt} or a dot when the variable is t. Any letters may be used for the function and the variable.
> - With differentials: x\,dy=y\,dx; (2xy+3)\,dx+(x^2-1)\,dy=0. Every term has exactly one differential.
> - Other letters are constants: L\frac{dI}{dt}+RI=E. Give a condition where a case matters: k>0.
> - Two equations are separated by a comma or written with cases: x'=x+2y,\ y'=3x+2y,\ x(0)=1,\ y(0)=0; \begin{cases}\frac{dx}{dt}=x+y\\\frac{dy}{dt}=x-y\end{cases}. The functions x and y depend on t. At most two functions.
> - The numerical methods take one equation of the first order without other letters, its starting value, the step size or the number of steps, and the place at which the value is wanted: y'=x+y,\ y(0)=1,\ h=0.1,\ y(0.5) or \frac{dy}{dx}=x-y^2,\ y(0)=1,\ n=5,\ y(1). Whole steps lead from the start to the place, from 2 to about 50 of them.
> - Functions: \sin, \cos, \tan, \cot, \sec, \csc, \arcsin, \arccos, \arctan, \sinh, \cosh, \tanh, \ln, e^{x}, \sqrt{x}, \sqrt[3]{x}, |x|. Write \sin(2x) with brackets when the argument has more than one factor. Only real numbers; no complex numbers, no matrices, no functions such as f(x) or P(x) without a formula, no step functions, impulses or cases for the right side, no integrals or limits inside an equation, no delays such as y(x-1), no partial derivatives.
>
> When you are done, check with a small command that each file has the right number of lines, exactly three fields per line, no duplicate lines and the right count per category, and correct what is wrong. Report only those counts.

## The first measurement

On 2026-12-25 the engine as it was after P5.13 (commit `3e0fd01`), with no
change made for these problems and without answer engines:

| corpus | problems | full steps | unsolved | not read | right and complete |
|---|---:|---:|---:|---:|---:|
| `ode_first_v1` | 160 | 149 | 11 | 0 | 145 |
| `ode_higher_v1` | 160 | 156 | 4 | 0 | 154 |
| `ode_systems_v1` | 60 | 56 | 0 | 4 | 56 |
| `ode_series_v1` | 60 | 60 | 0 | 0 | 59 |
| `ode_tables_v1` | 40 | 40 | 0 | 0 | 40 |
| **total** | **480** | **461 (96.0 %)** | **15** | **4** | **454 (94.6 %)** |

Of the 461 answers 339 had a formula, 10 had an open integral, 42 had rounded numbers (40 of them
are the tables), 6 a series with all terms and 64 the first terms. Seven of the 461 do not agree
with their references:

- `app110`, `\frac{dh}{dt}=-k\sqrt{h},\ h(0)=h_0`: **a wrong solution in the answer**, next to the
  right one. Both signs of `\sqrt{h_0}` were kept, and the check of answers with letters did not
  see that one of them has another starting value where it holds.
- `non213`, `y''=e^y`, and `non214`, `yy''-(y')^2=y^2\ln y`: **solutions are missing**, those
  that turn round. The answer had one relation for the rising and one for the falling part.
- `sinp14`, a hypergeometric equation: a formula with an open integral that starts at `-1`. It
  is right for `x < 0`, but the answer did not say that it holds only there.
- `sep109`, `exa117` and `sub131`: the first terms of a series, with a condition on the constant
  or about another place than the reference. They have a formula, which incal did not find.

The four systems that were not read have their starting values behind a `cases` environment.
Of the 15 unsolved problems, 8 have names such as `T_a`, `V_m` and `E_0`, a current `i` or `EI`,
which were read as something else; 5 are equations of the first order in which `y'` is not
alone; `non215`, `(y'')^2=1+(y')^2`, is the same with `y''`; and `app205` has values at two places
that are letters.

P5.14 then added readings, checks and methods for what this list shows, as methods and
not as answers to these problems: each has tests with other inputs too
(`tests/unit/test_parse_odes.py`, `test_ode_parametric.py`, `test_verify_odes.py`, and
the lists `tests/data/first_order_odes.toml`, `higher_order_odes.toml` and
`parametric_odes.toml`). The state now is under [The gate](#the-gate).

## Contents

### `ode_first_v1.toml` (160, task `auto`)

| category | prefix | problems | content |
|---|---|---:|---|
| separable | `sep` | 25 | products, roots, exponentials, written with `y'` and `\frac{dy}{dx}` |
| linear | `lin` | 25 | constant and variable coefficients, also with a current `i(t)` |
| exact | `exa` | 18 | `M\,dx + N\,dy = 0`, also with integrating factors |
| substitution | `sub` | 32 | Bernoulli, homogeneous, `ax+by+c`, Riccati and others |
| implicit | `imp` | 12 | Clairaut, Lagrange, powers of `y'`, `x=f(y')` |
| values | `val` | 28 | with a starting value |
| applications | `app` | 20 | growth, cooling, mixing, falling, circuits, reactions, with letters |

### `ode_higher_v1.toml` (160, task `auto`)

| category | prefix | problems | content |
|---|---|---:|---|
| homogeneous | `hom` | 28 | constant coefficients, orders 2 to 5 |
| forced | `for` | 34 | constant coefficients with a right side |
| variable | `var` | 34 | Cauchy–Euler and others |
| nonlinear | `non` | 16 | without `x` or without `y`, and others |
| values | `val` | 32 | values at one place or at two |
| applications | `app` | 16 | oscillations, circuits, beams, pendulums |

### `ode_systems_v1.toml` (60, task `auto`)

| category | prefix | problems | content |
|---|---|---:|---|
| linear | `lins` | 30 | constant coefficients, also second derivatives |
| forced | `fors` | 12 | with a right side, or with coefficients that depend on `t` |
| nonlinear | `nons` | 18 | predator and prey, competing species, epidemics, with starting values |

### `ode_series_v1.toml` (60, task `auto`)

| category | prefix | problems | content |
|---|---|---:|---|
| ordinary | `ordp` | 24 | linear, about a place where the coefficients have a power series |
| singular | `sinp` | 16 | linear, with a regular singular point at 0 |
| other | `othp` | 20 | not linear, or with integrals that have no closed form |

### `ode_tables_v1.toml` (40)

| category | prefix | task | problems |
|---|---|---|---:|
| euler | `eult` | `euler` | 14 |
| improved | `heut` | `improved_euler` | 12 |
| runge_kutta | `runt` | `runge_kutta` | 14 |

### Keys besides `id`, `latex` and `task`

The loader ignores unknown keys. `incal.corpus_odes` explains them in its docstring.

- `category`: informational.
- `oracle_names`: the functions and their variable; `oracle_letters`: numbers for the other
  letters.
- `oracle_runs`: places on solutions, `[x0, y0, x1, y1, …]`, more than the answer has constants.
- `oracle_constant`: the solutions `y = c`; `oracle_free`: the number of constants of a
  system; `oracle_solutions = []`: there is no solution.
- `oracle_ends`: the ends of the largest interval of a solution with given values.
- `oracle_near`, `oracle_exponents`: values very close to the place of a series, and the
  exponents of the solutions there; `oracle_values`: values farther away.
- `oracle_table`: the values that a numerical method gives.
- `oracle_by`: informational.
- `expect_status`: the gate of `incal corpus run`, `"full_steps"` for all 480.
- `expect_form`: the form of the answer, from the best to the weakest: `formula`, `integral` (with
  an integral that has no closed form), `decimals` (rounded numbers), `series` (with all
  terms), `terms` (the first ones, with `O(\ldots)`). An answer of a weaker form is refused,
  although it can be right as well.
- Written by hand, for the reference tool only: `about`, the place of a series, and `within`, two
  places between which the equation has a value (two problems).

## How the references were obtained

`tools/ode_corpus_check.py` describes it in its docstring. The equation is read by incal's
parser; after that nothing of incal is used.

- **Solutions:** the classical Runge–Kutta method from up to four starting places, with two step
  sizes that have to agree to ten digits.
- **Constant solutions:** where the right side is 0 for every `x`.
- **Values close to a place, and farther away:** a midpoint method with extrapolation and 45
  digits, at 1/100 to 6/100 from the place of a series, and at up to seven places for decimal
  values.
- **Ends:** followed until a value grows without bound or a root or logarithm has no value.
- **Tables:** the steps of the method with fractions or 20 digits.

`--check` computes every reference again and compares it with the stored one; the
CI job `odes` runs it.

**How an answer is compared** (`incal corpus run --check-answers`): never as text. For each
solution of the reference some constants have to put the answer through all its places, and
one with a sign, a coefficient or a condition changed has none. A part of the answer that has none of
the solutions of the reference is put into the equation. An answer with starting values may
have no constant left. `tests/unit/test_ode_corpora.py` changes answers and references on
purpose and checks that the gate notices.

### Triage

Every problem has a reference, so nothing is left for a person to decide. Two references needed
a hint by hand (`within`): the formula of `ordp05`, with an open integral, holds between two
zeros of a polynomial, and the equation of `sinp14` has a value on both sides of 0 and of 1. One
needed a more careful comparison: the solutions of `app118`,
`\frac{dT}{dt}=-k(T^4-T_s^4)`, come so close to `T_s` that their rounded values are `T_s`, where
`\ln\left|T-T_s\right|` has no value.

## The gate

```bash
export INCAL_ORACLE_ENGINES=none
for corpus in first higher systems series tables; do
  PYTHONHASHSEED=0 incal corpus run "tests/corpora/ode_${corpus}_v1.toml" \
    --jobs 4 --check-answers --no-unknown-steps --p95-ms 4000  # series: 15000
  python tools/ode_corpus_check.py "tests/corpora/ode_${corpus}_v1.toml" --check --jobs 4
done
```

With every rule of the gate (each answer agrees with its reference, no step without
a check, the same results with another hash seed):

| corpus | problems | full steps | formula | with an integral | decimals | series | first terms | wrong answers |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `ode_first_v1` | 160 | 160 | 159 | 1 | 0 | 0 | 0 | 0 |
| `ode_higher_v1` | 160 | 160 | 158 | 0 | 2 | 0 | 0 | 0 |
| `ode_systems_v1` | 60 | 60 | 42 | 0 | 0 | 0 | 18 | 0 |
| `ode_series_v1` | 60 | 60 | 12 | 4 | 0 | 6 | 38 | 0 |
| `ode_tables_v1` | 40 | 40 | 0 | 0 | 40 | 0 | 0 | 0 |
| **total** | **480** | **480** | **371** | **5** | **42** | **6** | **56** | **0** |

These numbers are not a measurement on unseen problems any more: the methods of
P5.14 were chosen by looking at what the first one left.

The limit for the 95th percentile is 4 s, and 15 s for `ode_series_v1`. On the development
container (4 processes on 4 CPUs) it was 2.4 s for the first order, 2.6 s for the higher order,
1.2 s for systems, 7.1 s for `ode_series_v1` and 0.3 s for tables: a series is looked for
only after every method for a formula has been tried. The slowest problem, `non208`
(`y^3y''+4=0`), took 16 s.

## Known limits

All problems have an answer, but some say less than is known, and their `expect_form` says so:

- The 18 nonlinear systems, such as `x'=x(3-x-2y),\ y'=y(2-x-y)`, have first terms and decimal
  values, no formula.
- 38 answers of `ode_series_v1` have first terms only. For the linear equations the recurrence for
  the coefficients has more than two terms, or a coefficient of the equation is not a
  polynomial, or one of the two solutions has a logarithm: then this one has first terms, and the
  other one its general term (`sinp02`, `xy''+y'+9xy=0`). A note says how the solutions are
  written with Bessel functions; incal does not use these in answers.
- `hom224`, `y^{(5)}+32y=0`, and `hom227`, `y'''-3y'+y=0`, have rounded exponents, although the
  roots of their characteristic equations can be written with cosines (`2\cos\frac{\pi}{5}`,
  `2\cos\frac{2\pi}{9}`).
- `ordp05`, `y''-2xy'+8y=0`: one solution is a polynomial, and the other one has an open integral,
  which holds between two zeros of the polynomial only. A power series would hold for
  every `x`.
- `sinp14`: the formula is for `0 < x < 1`, and the answer says so. There are solutions on the other
  sides of 0 and 1 too.
