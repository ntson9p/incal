# Trigonometric equation corpus v1 (`equations_trig_v1.toml`)

92 textbook-style trigonometric equations in one real unknown, for work
package P4.5 of [docs/10](../../../docs/10-roadmap.md) Phase 4. Their real
solutions are families `x = a + p k`, one for each integer `k` (ADR-0017
§5, "general solutions"). Every problem stores its reference set as such
families (`oracle_families`); 6 problems have no real solution. The set
comes from SymPy, and incal's verifier accepted it with a confirmation from
Giac and, for 30 problems, also from its own certificates. 87 problems have
a `full_steps` gate. The other 5 (category `not_yet`) need methods from
later packages; they are kept to measure those packages.

## Provenance

- **Author:** an AI agent (Claude Opus 5.5 in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md).
- **Date:** 2026-12-21.
- **Problems:** the agent wrote every problem by hand, in the style of
  precalculus exercises, to cover the methods of P4.5 (the categories
  below) and a few equations just beyond them. No exercise list was copied
  from a textbook or website, and nothing was sampled. A scratch script,
  not committed, turned the agent's list into this TOML file. It checked
  that every input parses and routes as an equation in one unknown (task
  `solve`), with the intended meaning (read back with
  `incal.present.text.to_text`), and that no two problems are the same
  equation (also after renaming the unknown to x). That check caught one
  input: `\sin x\left(2\cos x-1\right)=0` reads as
  `\sin(x(2\cos x - 1)) = 0` by docs/04's rule for function arguments, so
  the problem is written `\left(2\cos x-1\right)\sin x=0`.
- **Answers:** the agent did not work out any answer. The sets come from
  SymPy 1.14.0 (`solveset` over the reals, through `incal.oracle`), read as
  families from SymPy's image sets over the integers. Giac 1.9.0 (`solve`
  with `all_trig_solutions:=1`, run as a subprocess through
  `incal.oracle.engines`) confirmed every set, and incal's same-solutions
  certificate confirmed 30 of them. The committed tool
  [`tools/equation_corpus_check.py`](../../tools/equation_corpus_check.py)
  does this work and documents it.
- **Input conventions:** [docs/04](../../../docs/04-latex-input.md) and
  ADR-0017. The unknown is the one letter of the equation (x in 90
  problems; t and y in one each). `\sin 2x` is `\sin(2x)`; `\sin^2 x` is
  `(\sin x)^2`.

## Contents

| category | problems | what it covers |
|---|---:|---|
| basic_sin | 9 | `\sin x = c`: the special values, `c = \pm 1` and 0, values with `\arcsin` |
| basic_cos | 9 | the same for `\cos x` |
| basic_tan | 7 | the same for `\tan x` (one solution per period) |
| reciprocal | 8 | `\sec`, `\csc`, `\cot` equal to a number |
| no_solution | 6 | a value out of range, also `\sin x = \sqrt{2}`, `\sec x = \frac{1}{2}`, `\csc x = 0` |
| linear_argument | 12 | `f(ax + b) = c`, with `a` negative or a fraction |
| polynomial | 11 | a polynomial in one function, also with a double root or a root out of range |
| factoring | 5 | a common factor, a product equal to 0 |
| homogeneous | 7 | `a\sin x + b\cos x = 0` and degree 2 in `\sin x` and `\cos x` |
| pythagorean | 5 | `\sin^2` and `\cos^2` next to the other function |
| double_angle | 8 | `\sin 2x` or `\cos 2x` next to `\sin x` or `\cos x` |
| not_yet | 5 | `\sin x + \cos x = 1`, `\sin 3x = \sin x`, `\sqrt{3}\sin x + \cos x = 2`, `\tan x = \sin x`, `\sin x + \sin 3x = 0` |
| **total** | **92** | 37 easy, 39 medium, 16 hard |

### Keys besides `id` and `latex`

- `category`, `difficulty`: informational.
- `oracle = "sympy"`: the reference set is SymPy's.
- `oracle_values`: isolated real solutions in LaTeX. Always `[]` here: every
  solution is in a family.
- `oracle_families`: pairs `[a, p]`, each the family `x = a + p k` for every
  integer `k`. With no families and no values the equation has no real
  solution. `a` and `p` are SymPy's (`\frac{9\pi}{2}` with period `6\pi` for
  `\sin\left(\frac{x}{3}\right)=-1`), in the stored form below.
- `confirmed_by`: `"certificate"` and/or `"giac"`, as below.
- `expect_status = "full_steps"`: the gate `incal corpus run` checks.

## How the answers were obtained

`tools/equation_corpus_check.py tests/corpora/equations_trig_v1.toml`
(run from `engine/`) does what it does for the v1 corpus
([equations_v1.md](equations_v1.md), "How the answers were obtained"),
with families:

1. SymPy's image sets over the integers become families: the period and
   the start are read from the lambda's linear body. A family whose start
   SymPy cannot show to be real is not stored. SymPy writes `\sec x = 3`
   with `\operatorname{asec}(3)` and cannot tell that it is real, so the
   adapter writes it as `\arccos\left(\frac{1}{3}\right)` (SymPy's own
   definition of `asec`).
2. Giac is asked with `all_trig_solutions:=1`, so that it answers with its
   general solutions (`2 n_0 \pi + \frac{\pi}{6}`). Its integers `n_0`,
   `n_1`, … are read as one integer `k`.
3. The set is accepted when every family satisfies the equation (the
   difference of the two sides at `x = a + p k`, with `k` an integer, is
   zero: 50-digit evaluation at several integers together with SymPy's
   symbolic zero test), and the set is confirmed complete:
   - **certificate**: `same_solutions(equation, set)` proves them
     equivalent. For `f(u) = c` with `f` among sin, cos and tan (after the
     reciprocal functions) the general-solution certificate counts the
     solutions in one period and checks each angle; the other categories
     have no such certificate yet.
   - **Giac**: the same verifier shows Giac's set to be the same, comparing
     the families as residues modulo a common period (Giac's
     `-\frac{1}{4}(-2 n \pi - \pi)` is SymPy's `\frac{\pi}{4} + \frac{\pi}{2} k`).
4. The stored form of each start and period is its LaTeX, parsed back and
   shown equal.

### Confirmations

| category | problems | certificate | giac | none | 1 family | 2 families | 3 families | 4 families | 6 families |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| basic_sin | 9 | 6 | 9 | 0 | 2 | 7 | 0 | 0 | 0 |
| basic_cos | 9 | 6 | 9 | 0 | 2 | 7 | 0 | 0 | 0 |
| basic_tan | 7 | 5 | 7 | 0 | 7 | 0 | 0 | 0 | 0 |
| reciprocal | 8 | 8 | 8 | 0 | 4 | 4 | 0 | 0 | 0 |
| no_solution | 6 | 5 | 6 | 6 | 0 | 0 | 0 | 0 | 0 |
| linear_argument | 12 | 0 | 12 | 0 | 4 | 8 | 0 | 0 | 0 |
| polynomial | 11 | 0 | 11 | 0 | 1 | 5 | 3 | 2 | 0 |
| factoring | 5 | 0 | 5 | 0 | 0 | 1 | 0 | 4 | 0 |
| homogeneous | 7 | 0 | 7 | 0 | 0 | 6 | 0 | 1 | 0 |
| pythagorean | 5 | 0 | 5 | 0 | 1 | 1 | 3 | 0 | 0 |
| double_angle | 8 | 0 | 8 | 0 | 0 | 2 | 4 | 2 | 0 |
| not_yet | 5 | 0 | 5 | 0 | 1 | 2 | 0 | 1 | 1 |
| **total** | **92** | **30** | **92** | **6** | **22** | **43** | **10** | **10** | **1** |

The certificate confirms 30 of the 39 problems in one function (the first
five categories). The other 9 (`2\sin x=\sqrt{2}`, `5\sin x+2=0`,
`3\cos x+5=0`, …) have a coefficient or a constant term: the certificate
takes `f(u) = c` only as written. The solver's steps isolate the function
first, so each of its steps has a certificate.

The verifier accepted 90 sets exactly (`passed`) and 2 at 50 digits
(`numeric`): `4\cos y+1=0` (`\arccos\left(-\frac{1}{4}\right)`) and
`\sin^2 x-3\sin x\cos x+2\cos^2 x=0` (SymPy's
`\frac{\pi}{2} - \frac{1}{2}\arctan\frac{4}{3}`, which is `\arctan 2`).

Nothing was dropped: SymPy and Giac answered every problem.

## Oracle errors found on the way

Two SymPy 1.14.0 results are wrong, and incal's checks caught both:

- For an integer symbol `k`, SymPy evaluates `\tan\left(\frac{3\pi}{4} + \pi k\right)`
  to 1 (it is −1), and `\tan\left(\frac{2\pi}{3} + \pi k\right)` to
  `\frac{\sqrt{3}}{3}` (it is `-\sqrt{3}`). Over the angles
  `\frac{j\pi}{12}`, `j = 0, …, 23`, the tangent is wrong for 12 of them
  with period `\pi` or `2\pi` (`\tan\left(\frac{\pi}{2} + \pi k\right)`
  even becomes 0) and right with period `\frac{\pi}{2}`; `\sin`, `\cos`,
  `\cot`, `\sec` and `\csc` are right for all of them. The 50-digit check, which always
  runs before the symbolic test, saw the mismatch, so these families were
  only `numeric`. The oracle adapter now gives SymPy `\frac{\sin u}{\cos u}`
  for a tangent whose argument has an integer symbol.
- `solveset(sec(x) - 3, x, Interval(-10, 10))` is `{0}` (`\sec 0 = 1`). The
  corpus does not use windows; the unit tests that do (`test_trig_equations.py`)
  give SymPy `\frac{1}{\cos x}` instead.

## What the corpus found (P4.5)

`incal corpus run tests/corpora/equations_trig_v1.toml --check-answers
--no-unknown-steps` gives 87 full steps and 5 answers only (the `not_yet`
problems), 0 failed or unchecked steps, every answer shown to have the
solutions of its reference, p95 under 0.4 s, and the same solutions under
two hash seeds. Reading the steps led to three changes before the gates
were set:

- families of multiples of π get their first angle between 0 and the
  period and are listed in order (`eq.trig_shift`): `\cos\left(\frac{\pi}{2}-x\right)=\frac{1}{2}`
  ended with `-\frac{7\pi}{6} + 2\pi k`, now `\frac{5\pi}{6} + 2\pi k`, and
  `x = \pi + \pi k` is `x = \pi k`;
- after solving a polynomial in `\cos x`, a power printed `(\cos x)^{2}`
  (node equality ignores the printing hint, so the parent kept the old
  child); it is `\cos^{2} x` again, also in `\ln^2 x`;
- the range message for `\sec` and `\csc` says "never strictly between −1
  and 1".
