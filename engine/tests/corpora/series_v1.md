# Sums and series corpora v1 (`sums_v1`, `series_v1`, `expansions_v1`, `recurrences_v1`)

These four corpora have 560 problems on the tasks of Phase 5
([ADR-0019](../../../docs/adr/0019-sums-and-series.md)): finite sums and
products, infinite series and products, power series, Taylor, Laurent and
asymptotic expansions, recurrences and generating functions. They are work
package P5.8 of [docs/10](../../../docs/10-roadmap.md).

The other corpora were written by the agent that also wrote the methods, or
next to them. These problems were not: **their author had not seen incal.**
So the first measurement below says how incal does on problems that nobody
chose for it. After that measurement the corpora are a regression gate like
the others.

Every reference is stored as numbers or as a verdict, computed by SymPy and
mpmath alone. No answer of incal is in it.

## Provenance

- **Author of the problems:** a separate AI agent (Claude, in Claude Code), as
  the "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md).
  It was told not to read the repository, its tests or its documentation, and
  not to run the solver. It got only the prompt below.
- **Date:** 2026-12-24.
- **Seed:** none; the problems were written, not sampled. The agent wrote every
  problem itself in the style of textbook exercises and copied no exercise
  list, as the prompt asks.
- **Nothing dropped:** all 560 problems are here, in the order in which they
  were written. Every input parses and routes with its task, and no two are
  the same (`tests/unit/test_series_corpora.py`).
- **Overlap:** 85 of the 560 inputs also appear in incal's unit tests or tools
  (sums 41, series 19, expansions 17, recurrences 8): classical problems such as
  `\sum_{k=1}^{n} k^2` and `\sum \frac{1}{n^2}` that every collection has.
- **References:** by
  [`tools/series_corpus_check.py`](../../tools/series_corpus_check.py) with
  SymPy 1.14.0 and mpmath 1.3.0.

### The prompt

> Write test problems for a step-by-step math solver that takes LaTeX. The problems will measure how well the solver does on problems that its developers have never seen, so your independence matters more than anything else:
>
> - Do not read, list or search anything in /home/user/incal (the solver, its tests and its documentation) or in /tmp, except the four files that you write yourself. Do not run the solver. Everything that you need is in this message.
> - Write problems only, never answers, hints or remarks about difficulty. An independent program works out the answers.
> - Do not go easy on the solver, and do not choose problems because they look solvable. Choose what students and engineers type into Symbolab or Wolfram|Alpha, and what exercises in calculus (Stewart, Thomas, Spivak), discrete mathematics (Rosen, Graham-Knuth-Patashnik) and algorithms (recurrences) courses ask for. Write every problem yourself in the style of such exercises; do not copy an exercise list.
> - Mix the levels in every category: about a third routine, a third typical exam questions, a third hard. Vary the numbers, the letters, the form (factored, expanded, with negative exponents, with roots or as powers) and the way things are written in LaTeX. Every problem has to make sense: each term has a value for every index, bounds are in order.
> - No two problems may be the same or differ only by a constant or by a letter's name.
>
> Write four plain text files, one problem per line, with three fields separated by a TAB character: category, task, LaTeX. No header, no numbering, no empty lines, no dollar signs. Directory: /tmp/claude-0/s/933203307685/scratchpad/p8/problems/
>
> 1. sums.tsv: finite sums and products, 130 lines, task `auto`.
>    Categories and counts: polynomial (12), geometric (12: also with letters such as x or r, a polynomial in front), telescoping (20: fractions, roots, logarithms, factorials), binomial (28: sums over binomial coefficients, also alternating, with powers, with two or more binomials), trigonometric (8), numbers (15: the bounds are numbers, short and long sums, up to about 1000 terms), products (20), mixed (15: sums of several kinds, nested sums, sums plus something else, bounds such as 2n, n-1, -n, n+1).
> 2. series.tsv: infinite series, 190 lines.
>    Categories and counts: convergence (70, task `convergence`: does the series of numbers converge; every usual test should be needed somewhere, including conditional convergence and divergence), value (60, task `auto`: the exact value of an infinite sum, or of an infinite product (about 10); a few without a known closed form), power (60: 40 with task `convergence`, for which x does it converge, and 20 with task `auto`, the sum as a function of x; also about centres other than 0, with gaps in the exponents, with factorials, and with other letters than x).
> 3. expansions.tsv: 130 lines.
>    Categories and counts: taylor (65, task `taylor`: the Taylor or Maclaurin series of a function, about half with a centre other than 0 or a degree), expansion (65, task `series`: Laurent series at poles, expansions with roots or logarithms, on one side of a point, and for x to infinity or minus infinity; about a third with a degree).
> 4. recurrences.tsv: 110 lines.
>    Categories and counts: recurrence (75, task `auto`: solve the recurrence for a_n; linear of first, second and higher order, with and without right sides, with n in the coefficients, not linear, two sequences at once, divide and conquer such as T(n) = 2T(n/2) + n; about a sixth without first values), generating (35, task `generating_function`: the generating function of a sequence given by a recurrence with first values or by a formula for a_n).
>
> How problems are written, with examples of the notation:
> - A sum or product has one index with both bounds: \sum_{k=1}^{n} k^2, \sum_{n=1}^{\infty} \frac{1}{n^2}, \prod_{k=2}^{n} \left(1-\frac{1}{k}\right). It covers the product that follows, up to a + or -, so put a term with several parts in brackets: \sum_{k=1}^{n} (k^2+k). Do not use lists with dots, double factorials n!! or \choose; write \binom{n}{k} and n!.
> - A function to expand stands alone, then its centre, then its degree, separated by commas: e^x; \ln x,\ x=1; \cos x,\ x=0,\ n=4. Only task `series` also takes x=\infty, x=-\infty and one side of a number, x=0^+ or x=0^-. The degree is between 0 and 20. Functions of one variable, without other letters.
> - A recurrence is an equation for a_n (or another letter), then its first values, separated by commas: a_{n+1} = 2a_n + 1,\ a_0 = 0; two sequences: a_{n+1} = a_n + b_n,\ b_{n+1} = a_n,\ a_0 = 1,\ b_0 = 0; also T(n) = 2T(n-1) + 1,\ T(1) = 1 and T(n) = 2T(\frac{n}{2}) + n,\ T(1) = 1. The indices differ by whole numbers, and every element depends only on a fixed number of elements before it.
> - For `generating_function` also a formula: a_n = n^2, a_n = \binom{n+2}{2}.
> - Functions: \sin, \cos, \tan, \cot, \sec, \csc, \arcsin, \arccos, \arctan, \sinh, \cosh, \tanh, \ln, \log_{10}, e^{x}, \sqrt{x}, \sqrt[3]{x}, |x|. Only real numbers; no complex numbers, no matrices, no functions named f without a definition.
>
> When you are done, check with a small command that each file has the right number of lines, exactly three fields per line, no duplicate lines and the right count per category, and correct what is wrong. Report only those counts.

## The first measurement

On 2026-12-24 the engine as it was after P5.7 (commit `a8b9dc2`), with no
change made for these problems and without answer engines:

| corpus | problems | full steps | unsolved | wrong answers |
|---|---:|---:|---:|---:|
| `sums_v1` | 130 | 125 | 5 | 0 |
| `series_v1` | 190 | 180 | 10 | 0 |
| `expansions_v1` | 130 | 130 | 0 | 0 |
| `recurrences_v1` | 110 | 102 | 8 | 0 |
| **total** | **560** | **537 (95.9 %)** | **23** | **0** |

Every one of the 537 answers agrees with its reference. "Unsolved" means that
incal said that it finds no answer; it never gave a wrong one.

P5.8 then added methods for what was unsolved, as methods and not as answers
to these problems: each has tests with other inputs
(`tests/unit/test_series_methods.py`, `test_sum_orders.py`,
`test_recurrences_second_order.py`, `test_generating.py`). The state now is
under [The gate](#the-gate).

## Contents

### `sums_v1.toml` (130, task `auto`)

| category | prefix | problems | content |
|---|---|---:|---|
| polynomial | `poly` | 12 | powers of the index, products, factored and expanded |
| geometric | `geom` | 12 | ratios that are numbers or letters, a polynomial in front |
| telescoping | `tele` | 20 | fractions, roots, logarithms, factorials |
| binomial | `bino` | 28 | alternating sums, powers, two and more binomials, `\sum(-1)^{n-k}\binom{n}{k}k^n` |
| trigonometric | `trig` | 8 | sines and cosines of `kx`, squares, products |
| numbers | `num` | 15 | bounds that are numbers, up to about 1000 terms, double sums |
| products | `prod` | 20 | telescoping products, powers, factorials, a letter in the factors |
| mixed | `mix` | 15 | nested sums, `|k-n|`, bounds `2n`, `n-1`, `-n`, `n+1` |

### `series_v1.toml` (190)

| category | prefix | task | problems | content |
|---|---|---|---:|---|
| convergence | `conv` | `convergence` | 70 | every usual test, absolute and conditional convergence, divergence |
| value | `val` | `auto` | 60 | values of infinite sums and products, some without a known closed form |
| power | `pow` | `convergence` (40), `auto` (20) | 60 | for which `x` it converges; the sum as a function; other centres, gaps in the exponents |

### `expansions_v1.toml` (130)

| category | prefix | task | problems | content |
|---|---|---|---:|---|
| taylor | `tay` | `taylor` | 65 | Taylor and Maclaurin series, other centres, given degrees |
| expansion | `exp` | `series` | 65 | Laurent series at poles, roots and logarithms, one side of a point, `x \to \pm\infty` |

### `recurrences_v1.toml` (110)

| category | prefix | task | problems | content |
|---|---|---|---:|---|
| recurrence | `rec` | `auto` | 75 | first, second and higher order, right sides, `n` in the coefficients, nonlinear, two sequences, divide and conquer, without first values |
| generating | `gen` | `generating_function` | 35 | from a recurrence with first values and from a formula |

### Keys besides `id`, `latex` and `task`

The loader ignores unknown keys; each file's header lists the ones it uses.

- `category`: informational.
- `letters`, `oracle_points`: numbers for the letters, and the value of the sum,
  product, power series or generating function there.
- `oracle_value`: the value of a sum without letters, to 20 digits or exact.
- `oracle_answer`: whether a series converges (absolutely, conditionally), in the
  answer language of ADR-0019 §5.
- `oracle_ends`, `oracle_converges`, `oracle_diverges`: the ends of the set on which
  a power series converges, and numbers at which it converges or not: the ends,
  close to them on both sides, between them and far away.
- `oracle_near`: values of a function very close to the point of its expansion.
- `oracle_elements`: the first elements of a sequence.
- `oracle_by`: which oracle decided, informational.
- `expect_status`: the gate of `incal corpus run`: `"full_steps"`, or `"unsolved"`
  for a known limit.
- `expect_value`: the answer has to be a value, a function or a full series, where
  saying less is right too (a verdict, a recurrence, the first terms).
- Hints for the oracles only, which incal does not see: `size`, `like`, `bound`,
  `amplitude`, `wave`, `nonzero`, `slope` name the comparison that decides a series on
  which SymPy fails; `polylog` a value that mpmath has as a function; `distrust` and
  `look_at` where SymPy is wrong (below) or where to look for an end; `leaping` terms
  that change faster and faster (below).

## How the references were obtained

`tools/series_corpus_check.py` describes it in its docstring. In short:

- **Finite sums and products** are added up term by term for the first upper
  bounds and some numbers for the other letters. No closed form is used, so a
  wrong formula cannot be hidden by the same formula in the oracle.
- **Values of infinite sums:** SymPy's `doit` and a sum to 20 digits by mpmath
  have to agree when both have a value.
- **Convergence:** SymPy's `is_convergent`, and the size and signs of the terms far
  out by mpmath; when both decide they have to agree. The rest is decided by a
  comparison that the row names and that SymPy confirms by a limit.
- **Power series:** where the growth of the terms changes from falling to rising,
  then convergence at numbers around these ends.
- **Expansions:** the value of the function very close to the point (or very far
  out) to many digits, from SymPy and mpmath, which have to agree. All
  coefficients of an expansion follow from such a number.
- **Recurrences:** the elements, one after the other, from the recurrence itself.
- **Generating functions:** also sums of the power series at a few numbers.

`--check` computes every reference again and compares it with the stored one; the
CI job `series` runs it.

### Where SymPy was wrong

The second oracle was needed. SymPy 1.14.0 answers these wrongly; the reference
is what the other oracle and the comparison named in the row say:

- `is_convergent` says that `\sum\frac{\sin n}{n}` and `\sum\frac{\cos n}{\ln n}`
  diverge; both converge (Dirichlet's test).
- `is_convergent` is wrong or raises an error for
  `\sum\left(1-\cos\frac1n\right)`, `\sum\left(\frac1n-\ln\left(1+\frac1n\right)\right)`,
  `\sum\sin\left(\pi\sqrt{n^2+1}\right)`, `\sum(\arctan(n+1)-\arctan n)`,
  `\sum\left(e^{1/n}-e^{1/(n+1)}\right)` and
  `\sum\frac{\sin\frac{n\pi}{2}}{\sqrt[3]{n}}`.
- The value of `val044` is 1.03972… (mpmath, in two ways); SymPy's `doit` gives
  0.3466.

### Triage

- `pow019`, `\sum x^{n!}`: far out the terms are too large or too small for both
  oracles. The row names the ends (`look_at`) and is marked `leaping`: mpmath finds that
  the logarithm of the size at least doubles from each of the first terms to the next.
  So they are smaller than those of a geometric series, or do not tend to 0.

All 560 problems have a reference, also the five that incal does not solve.

## The gate

```bash
export INCAL_ORACLE_ENGINES=none
for corpus in sums series expansions recurrences; do
  PYTHONHASHSEED=0 incal corpus run "tests/corpora/${corpus}_v1.toml" \
    --jobs 4 --check-answers --no-unknown-steps --p95-ms 4000
  python tools/series_corpus_check.py "tests/corpora/${corpus}_v1.toml" --check --quiet --jobs 4
done
```

With every rule of the gate (each answer agrees with its reference, no step without
a check, the same results with another hash seed):

| corpus | problems | full steps | unsolved | wrong answers |
|---|---:|---:|---:|---:|
| `sums_v1` | 130 | 128 | 2 | 0 |
| `series_v1` | 190 | 189 | 1 | 0 |
| `expansions_v1` | 130 | 130 | 0 | 0 |
| `recurrences_v1` | 110 | 108 | 2 | 0 |
| **total** | **560** | **555 (99.1 %)** | **5** | **0** |

These numbers are not a measurement on unseen problems any more: the methods of
P5.8 were chosen by looking at what the first one left.

The limit for the 95th percentile is 4 s, as for integrals and applications. On the
development container (4 processes on 4 CPUs) it was 1.4 to 1.8 s for expansions and
series, whose answers are checked with proven enclosures at many numbers, and less than
1 s for the others.

`--check-answers` (`incal.corpus_series`) evaluates the answer at the numbers of
the reference and never compares text: a formula for `a_n` at the first `n`, a set of
`x` at the numbers in it and outside it, an expansion by the size of its error
close to the point. `tests/unit/test_series_corpora.py` changes references and
answers on purpose and checks that the gate notices.

## Known limits

These are `"unsolved"` on purpose. If incal learns to solve one, the gate says so.

- `pow034`, `\sum\frac{x^n}{1+x^{2n}}`: not a power series; it converges for all
  `x \ne \pm 1`, by one comparison inside and another outside of `[-1, 1]`.
- `prod016`, `\prod_{k=0}^{n-1}(x+2k)`: no closed form without the gamma function,
  which incal does not use in answers.
- `prod020`, `\prod_{k=2}^{n}\left(1+\frac{(-1)^k}{k}\right)`: two formulas, for even and
  for odd `n`; the factors have to be paired.
- `rec034`, `a_{n+3}=a_{n+2}+a_{n+1}+a_n` (tribonacci numbers): the characteristic
  equation has no rational root. incal gives formulas for roots that are square roots,
  not for Cardano's formula.
- `gen028`, `(n+1)a_{n+1}=3a_n+a_{n-1}`: the generating function solves the
  differential equation `G' = (3+x)G`; this needs P5.10.

Some answers are right but say less than is known. Their rows have no
`expect_value`:

- `val042`, `\sum\frac{1}{2^n}\sum_{k=1}^{n}\frac1k = 2\ln 2`: incal gives the verdict and a
  decimal value; the closed form needs the two sums in the other order.
- `val055`, an infinite product with the value `\frac{\sqrt\pi}{2}`: the same.
