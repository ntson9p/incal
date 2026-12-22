# Numerical corpus v1 (`numeric_v1.toml`)

This corpus has 72 equations whose solutions are decimals. It is work
package P4.8 of [docs/10](../../../docs/10-roadmap.md) Phase 4: 28 are
solved with task `solve` and get numerical roots (P4.8a), and 44 name a
numerical method (P4.8c): Newton's method, the secant method, fixed-point
iteration or bisection.

Every problem stores the real roots of its equation (`oracle_roots`), to
40 significant digits. A method with a set number of iterations also
stores its last value (`oracle_iterate`). SymPy and mpmath compute both;
incal is not used. Every problem has a `full_steps` gate: incal solves
each one with every step verified.

## Provenance

- **Author:** an AI agent (Claude Opus 5.5 in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md).
- **Date:** 2026-12-22.
- **Problems:** the agent wrote every problem by hand, in the style of
  numerical-analysis and precalculus exercises. No exercise list was
  copied, and nothing was sampled, so there is no seed. A small scratch
  script, not committed, turned the agent's lists into this TOML file.
  Every input parses and routes with its task, and no two problems are the
  same. `tests/unit/test_numeric_corpus.py` checks both.
- **Answers:** the agent did not work out any answer. The roots come from
  SymPy 1.14.0 and mpmath 1.3.0, through the committed tool
  [`tools/numeric_corpus_check.py`](../../tools/numeric_corpus_check.py),
  which documents how. incal's own root finder (interval arithmetic) and
  its methods are independent of it: the gate compares the two.
- **Dropped:** none. Every candidate was kept.
- **Input conventions:** [docs/04](../../../docs/04-latex-input.md) §4.4
  and §4.5, and ADR-0017 §9.
  - `solve`: one equation in `x`.
  - A method: the equation, then its inputs after commas. `x_0=2` is a
    start (`x_0`, `x_1` for the secant method). `2 \le x \le 3` is the
    interval for bisection. `n=4` sets the number of iterations. Without a
    start, incal picks one from a sign change; without `n`, it iterates
    until 6 decimal places agree.
  - Fixed-point iteration needs the equation written `x = g(x)`.

## Contents

| category | prefix | task | problems | reference roots | roots in [−20, 20] only | with `n` | content |
|---|---|---|---:|---:|---:|---:|---|
| polynomial roots | `poly` | `solve` | 8 | 20 | 0 | — | degree 3 to 6, no rational root left to the exact methods (one rational root `x = −1` beside two others) |
| other roots | `root` | `solve` | 20 | 46 | 20 | — | exponentials, logarithms, sine, cosine, tangent, arctangent, `x^x`; roots that are exact (`x = 0`, `x = 2`, `x = 4`) beside decimals |
| Newton's method | `nwt` | `newton` | 17 | 44 | 8 | 3 | with a start or from a sign change; `x \sin x = 1` and `\tan x = x` with many roots |
| secant method | `sec` | `secant` | 8 | 10 | 3 | 1 | with `x_0`, `x_1` or from a sign change |
| fixed-point iteration | `fix` | `fixed_point` | 9 | 12 | 8 | 1 | `x = \cos x`, `x = e^{-x}`, `x = \sqrt{x+2}`, Heron's iteration, the golden ratio |
| bisection | `bis` | `bisection` | 10 | 15 | 4 | 2 | `a \le x \le b`, `a < x < b`, or from a sign change; an exact root at a midpoint (`x = 2`) |
| **total** | | | **72** | **147** | **43** | **7** | |

### Keys besides `id`, `latex` and `task`

The loader ignores unknown keys. The header of the TOML file also
describes them.

- `category`: informational.
- `oracle_roots`: the real roots, in increasing order, as decimals of 40
  significant digits.
- `oracle_window`: `true` when the equation is not a polynomial. Then the
  roots listed are those in `[−20, 20]`, the interval incal searches
  (ADR-0017 §7, `incal.verify.numeric.WINDOW`).
- `oracle_iterate`: for a method with `n=…`, its value after `n`
  iterations, as a decimal of at most 8 places.
- `expect_status`: `"full_steps"`, the gate that `incal corpus run`
  checks.

## How the references were obtained

`tools/numeric_corpus_check.py` (run from `engine/`):

1. It parses each problem with `incal.parse.parse_latex` and routes it with
   its task. `f` is the difference of the two sides, converted to SymPy by
   `incal.oracle.to_sympy`.
2. It finds the real roots of `f`:
   - For a polynomial with rational coefficients, SymPy's `real_roots`
     gives every real root exactly. Each one is evaluated to 50 digits.
   - Otherwise mpmath, at 50 digits, evaluates `f` at the 40,001 points of
     `[−20, 20]` in steps of 1/1000. It takes each sign change (and each
     exact zero) and refines it with mpmath's `findroot` (Anderson's
     bracketing method). A sign change where `|f|` is not below `10^{−30}`
     at the limit is a pole, not a root; this drops the poles of
     `\tan x` and of `\frac{1}{x}`. SymPy's `nsolve`, started at each root,
     must land within `10^{−30}` of it, with `|f| < 10^{−30}` there.
   - A root of even multiplicity has no sign change and would be missed.
     The corpus has no such root: incal finds the same roots, and the gate
     checks that every reference root is in its answer and every value of
     the answer is a reference root.
3. For a method with `n=…`, it computes the `n` values with SymPy. Newton's
   method uses `f'` from `sympy.diff`. Each value is found at 50 digits
   and rounded to 8 decimal places, unless it is a decimal of at most 8
   places, as ADR-0017 §9 specifies. For bisection it takes the midpoints
   and keeps the half whose ends have opposite signs.
4. It writes `oracle_roots`, `oracle_window` and `oracle_iterate` back into
   the file, in file order.

`--check` computes the references again and compares them with the stored
ones: roots within `10^{−30}`, iterates exactly. It exits with status 1 on
any difference. The CI job `equations` runs it. It takes about 45 seconds.

`tests/unit/test_numeric_corpus.py` also checks every stored root on its
own: SymPy evaluates `f` there at 60 digits, and `|f|` must be below
`10^{−30}`.

## The gate

```bash
PYTHONHASHSEED=0 incal corpus run tests/corpora/numeric_v1.toml --jobs 4 --check-answers --no-unknown-steps --p95-ms 2000
```

On 2026-12-22 (P4.8d): 72 `full_steps`, all gated. No step failed or was
left unchecked. All 72 answers match the references. p50 is 22 ms and p95
332 ms with 2 jobs. The fingerprint is the same under `PYTHONHASHSEED` 0
and 12345.

`--check-answers` reads the answer as it is printed: values joined by
"or", each `x \approx d` or `x = c` (for a method with `n`: `x_n \approx d`
or `m_n = d`). Then:

- each `x \approx d` must lie within half a unit of its last decimal place
  of exactly one reference root, and each exact `x = c` within `10^{−30}`;
- for `solve`, every reference root must be matched once: no root is
  missing and none is counted twice;
- a method answers one value, which must match one reference root;
- with `n=…`, the value must equal `oracle_iterate`.

This is a comparison of numbers, not the verifier: the references do not
depend on incal's interval arithmetic.

## Limits (what is not in v1)

- A named method on a root of even multiplicity
  (`(x^3-2)^2=0,\ x_0=1`): without a sign change, incal's interval
  arithmetic cannot show one root in a small interval, and incal refuses
  the problem with `iteration-no-root`. With task `solve` the exact
  methods answer it (`x = \sqrt[3]{2}`), and `(x^5-x-1)^2 = 0` is reduced
  to `x^5-x-1 = 0` first.
- Equations whose solutions go on forever (`\tan x = x`, `e^{-x} = \sin x`)
  are answered in `[−20, 20]`. The answer says it may be incomplete.
- Complex roots, systems solved numerically, and methods beyond the four
  (Regula falsi, Halley's method, Brent's method) are not in v1.
