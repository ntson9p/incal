# Function analysis corpus v1 (`analysis_v1.toml`)

This corpus has 142 problems on the eleven analysis tasks of
[ADR-0018](../../../docs/adr/0018-function-analysis-optimization-applications.md)
§1: domain, range, intercepts, parity, period, asymptotes, critical points,
monotonicity, local extrema, concavity and inflection points. It is work
package P4.9g of [docs/10](../../../docs/10-roadmap.md) Phase 4. Critical
points and local extrema include functions of two variables.

Every problem stores its reference (`oracle_answer`) in the answer language
of ADR-0018 §3, computed by SymPy alone; incal is not used. Every problem
has a `full_steps` gate: incal solves each one with every step verified.

## Provenance

- **Author:** an AI agent (Claude, in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md).
- **Date:** 2026-12-23.
- **Problems:** the agent wrote every problem by hand, in the style of the
  exercises of a first calculus course (curve sketching, Stewart's
  *Calculus* §§3.1–3.5 and §14.7). No exercise list was copied, and
  nothing was sampled, so there is no seed. A small scratch script, not
  committed, turned the agent's lists into this TOML file. Every input
  parses and routes with its task, and no two problems are the same;
  `tests/unit/test_analysis_corpora.py` checks both.
- **Overlap:** 74 of the 142 inputs also appear in the unit tests
  (`tests/unit/`), not always with the same task, written while the
  methods were built. The corpus is a regression gate whose references
  incal did not choose, not a set of problems incal has never seen.
- **Answers:** the agent did not work out any answer. The references come
  from SymPy 1.14.0 and mpmath 1.3.0, through the committed tool
  [`tools/analysis_corpus_check.py`](../../tools/analysis_corpus_check.py),
  which documents how.
- **Dropped:** one candidate, `period` of `|\sin x|`: incal answers it
  without verifying it (`analysis-unverified`, see the limits below).
- **Input conventions:** [docs/04](../../../docs/04-latex-input.md) §4.6
  and ADR-0018 §2: the function (`f(x)=E`, `y=E` or `E`; `f(x,y)=E` in two
  variables), and an interval after a comma for a periodic function whose
  answer would otherwise list infinitely many intervals
  (`\sin x,\ 0 \le x \le 2\pi`).

## Contents

| category | prefix | task | problems | content |
|---|---|---|---:|---|
| domain | `dom` | `domain` | 14 | fractions, even roots, logarithms, `\arcsin`, `e^{1/x}`; the points left out as a family (`\tan x`, `\frac{1}{\sin x}`); a point left out of an interval (`\frac{1}{\ln x}`: incal writes `x \in (0, \infty)` and `x \neq 1`) |
| range | `rng` | `range` | 14 | quadratics, `\frac{1}{x}`, `\frac{x}{x^2+1}`, `e^{-x^2}`, `\sqrt{4-x^2}`, `\sin x`, `3-2\cos x`, `x^2` on an interval, `x^3-3x` (ℝ), `\arctan x`, `|x-2|+1` |
| intercepts | `icp` | `intercepts` | 12 | polynomials, rational functions, `\ln x` (no y-intercept), `\frac{1}{x}` (none), families (`\sin x`, `2\cos x-1`) |
| parity | `par` | `parity` | 12 | even, odd and neither, with `|x|`, `\ln|x|`, `\tan x`, `e^x + e^{-x}` |
| period | `per` | `period` | 11 | `\sin 2x`, `\cos\frac{x}{3}`, `\tan 3x`, sums, `\sin^2 x` (period `\pi`), `\cos(\pi x)`, `e^{\sin x}`; `x^2` not periodic |
| asymptotes | `asy` | `asymptotes` | 13 | vertical, horizontal (two different ones for `\frac{x}{\sqrt{x^2+1}}` and `\arctan x`), slant; a hole that is no asymptote (`\frac{x^2-1}{x-1}`); a family (`\tan x`) |
| critical points | `crit` | `critical_points` | 15 | `f' = 0`, `f'` undefined (`|x-1|`), families (`x - 2\sin x`, `\sin x + \cos x`); four in two variables |
| monotonicity | `mono` | `monotonicity` | 13 | intervals each way, joined across a point (`x^3` increasing on ℝ, `x^4-4x^3` decreasing on `(-\infty, 3)`), `e^x`, a domain in two pieces (`\frac{1}{x}`, `\frac{x^2}{x-1}`), an interval |
| local extrema | `ext` | `extrema` | 14 | the first-derivative test, a corner (`|x|`), none (`x^3`); four in two variables with the second-derivative test and saddle points |
| concavity | `conc` | `concavity` | 12 | intervals each way, joined across a point (`x^4`), `\ln x`, `\frac{1}{x}`, an interval |
| inflection points | `infl` | `inflection_points` | 12 | `f''` changing sign, not at `x^4`, not outside the domain (`\frac{1}{x}`), three at once (`x^5-5x^3`) |
| **total** | | | **142** | |

### Keys besides `id`, `latex` and `task`

The loader ignores unknown keys. The header of the TOML file also
describes them.

- `category`: informational.
- `oracle_answer`: the reference, in the answer language of ADR-0018 §3
  (`\text{increasing on } \left(-\infty, -1\right),\ \left(1, \infty\right);\ \text{decreasing on } \left(-1, 1\right)`).
- `expect_status`: `"full_steps"`, the gate that `incal corpus run`
  checks.

## How the references were obtained

`tools/analysis_corpus_check.py` (run from `engine/`) reads each problem
with `incal.parse.parse_latex` and routes it with its task: the function,
its variables and its interval. It converts the function to SymPy with
`incal.oracle.to_sympy` and computes the reference by the conventions of
ADR-0018 §4 and §8:

- **domain:** `continuous_domain` (with the interval). Points left out in
  families become `x \neq a + p k`.
- **range:** `function_range` on the domain. Each finite end is closed
  exactly when `solveset(f = end)` on the domain is not empty.
- **intercepts:** `solveset(f = 0)` on the domain, and `f(0)` when 0 is in
  the domain.
- **parity:** `f(-x) - f(x)` or `f(-x) + f(x)` simplified to 0, else a
  point where `f(-a) \neq \pm f(a)`.
- **period:** `periodicity`, then divided by a prime `p` (2 to 13) while
  `f(x + T/p) - f(x)` still simplifies to 0. `periodicity` answers `2\pi`
  for `\sin^2 x`; the division gives `\pi`.
- **asymptotes:** one-sided `limit` at each finite boundary point of the
  domain (a family: at one member, the family's step a multiple of the
  period); `limit` of `f`, `f/x` and `f - mx` at `±∞`.
- **critical points, monotonicity, local extrema, concavity, inflection
  points:** the points inside the domain where `f'` (`f''`) is 0
  (`solveset`) or not continuous (`continuous_domain`, and the zeros of
  the arguments of `|…|`) cut it into open cells. The sign of `f'` (`f''`)
  in each cell is read at two points inside it, at 50 digits. Cells of one
  sign are joined across a point where `f` is continuous (monotonicity),
  or where the one-sided limits of `f'` do not jump the wrong way
  (concavity, ADR-0018 §4). Local extrema follow the first-derivative test;
  inflection points are where the sign of `f''` changes. Families of
  critical points (when `f'` is periodic) are `solveset`'s.
- **two variables:** `solve` of the gradient; the Hessian test (`hessian`,
  `is_positive_definite`) at each critical point.

Each reference is confirmed by numbers at 50 digits, through SymPy's
`evalf`: `f` is real inside the domain (at 9 evenly spaced and 6 seeded
points of each piece) and not just outside it, for every task; each zero
and each critical point is one; the values of `f` at points of the domain
are in the range; a scan of `[−10, 10]` finds no sign change of `f` away
from a listed zero; `f` grows towards each vertical asymptote and comes
within `10^{−3}` of each other asymptote at `±10^{12}`; `simplify` and the
numbers agree on parity and period. A problem where they disagree gets no
reference, and the tool exits with status 1. None did.

`--check` computes every reference again and compares it with the stored
one: the same text, or the same claims by `incal.corpus_claims`. It exits
with status 1 on any difference or a reference it cannot confirm. The CI
job `analysis` runs it.

`tests/unit/test_analysis_corpora.py` also checks some references on its
own with SymPy at 60 digits: each intercept and inflection point is on the
curve, each local extremum is a critical point with the value stored.

## The gate

```bash
PYTHONHASHSEED=0 incal corpus run tests/corpora/analysis_v1.toml --jobs 4 --check-answers --no-unknown-steps --p95-ms 2000
```

On 2026-12-23 (P4.9g): 142 `full_steps`, all gated. No step failed or was
left unchecked. All 142 answers are their references. p50 is 81 ms and
p95 459 ms with 3 jobs. The fingerprint is the same under `PYTHONHASHSEED`
0 and 12345, and with or without the answer engines (Giac, Maxima,
FriCAS, and SymPy's): these answers use none, and the CI job runs with
`INCAL_ORACLE_ENGINES=none`.

`--check-answers` reads the answer and the reference the same way
(`incal.corpus_claims`): it splits them on `;\ ` into parts, knows each
part by its phrase (`incal.ir.claims.PHRASES`), splits the items on
`,\ `, and parses the math. Intervals are read by the checker itself
(`\left(a, b\right]`, `\cup`, `\varnothing`, `\mathbb{R}`; a closed bracket
at `±\infty` is an error), since the parser reads none. Then, by
mathematics and never as text:

- the answer has the same parts as the reference, each once;
- the intervals of a part are those of the reference, each end shown equal
  by the verifier and open or closed alike;
- points, values `f(a) = v` and asymptotes agree coordinate by coordinate;
  a family `a + p k` is compared by its solutions
  (`incal.verify.relations.same_solutions`, `k` an integer), so
  `\frac{\pi}{2} + \pi k` equals `\frac{\pi}{2} + 2\pi k,\ \frac{3\pi}{2} + 2\pi k`;
- a domain or a range is compared as a set (`x \in S`, `x \neq a`, or
  both); critical points as an equation's or a system's solutions.

Changing a reference on purpose (an end moved or closed, the parts
swapped, a point or a value changed, a family's step changed) makes the
check fail; `tests/unit/test_analysis_corpora.py` and
`tests/unit/test_corpus_claims.py` do it.

## Limits (what is not in v1)

- `period` of `|\sin x|`: incal finds the period `\pi` but cannot show that
  no smaller one exists, and answers `analysis-unverified`.
- Rational powers (`x^{2/3}`, `\sqrt[3]{x}`): the oracle gives no
  reference. SymPy's `continuous_domain` gives ℝ for `x^{2/3}`, whose values
  SymPy does not take real for `x < 0` (incal's domain is `x \ge 0`), and
  cannot read the real cube root of `\sqrt[3]{x}`. The tool refuses both
  rather than store a reference it cannot confirm.
- Parameters, functions of three variables, an overview of all properties
  in one answer (ADR-0018 §1, "not yet").
