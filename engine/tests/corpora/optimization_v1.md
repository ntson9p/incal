# Optimization corpus v1 (`optimization_v1.toml`)

This corpus has 36 problems with the tasks `maximize` and `minimize` of
[ADR-0018](../../../docs/adr/0018-function-analysis-optimization-applications.md)
§5: one variable on an interval or on its domain, several variables, and
equality constraints (Lagrange multipliers). It is work package P4.9g of
[docs/10](../../../docs/10-roadmap.md) Phase 4.

Every problem stores its reference (`oracle_answer`) in the answer language
of ADR-0018 §3 (`\text{maximum: } f(-2, -2) = 4,\ f(2, 2) = 4`, or
`\text{no maximum}`), computed by SymPy alone; incal is not used. Every
problem has a `full_steps` gate.

## Provenance

- **Author:** an AI agent (Claude, in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md).
- **Date:** 2026-12-23.
- **Problems:** the agent wrote every problem by hand, in the style of the
  exercises of a first calculus course (the closed-interval method,
  Stewart's *Calculus* §4.1; §§14.7–14.8 in several variables). No
  exercise list was copied, and nothing was sampled. A small scratch
  script, not committed, turned the agent's lists into this TOML file.
  `tests/unit/test_analysis_corpora.py` checks that every input routes and
  that no two problems are the same.
- **Overlap:** 8 of the 36 inputs also appear in the unit tests
  (`tests/unit/`), written while the methods were built. The corpus is a
  regression gate whose references incal did not choose, not a set of
  problems incal has never seen.
- **Answers:** the agent did not work out any answer. The references come
  from SymPy 1.14.0 and mpmath 1.3.0, through the committed tool
  [`tools/analysis_corpus_check.py`](../../tools/analysis_corpus_check.py).
- **Dropped:** none. Every candidate was kept.
- **Input conventions:** [docs/04](../../../docs/04-latex-input.md) §4.6:
  the function (`f(x,y)=E` or `E`), then an interval
  (`-1 \le x \le 4`, `x > 0`, `0 < x < 3`) or constraints (`x+y=10`)
  after commas.

## Contents

| category | prefix | task | problems | content |
|---|---|---|---:|---|
| on an interval | `max`, `min` | both | 14 | cubics and quartics on closed intervals (values tied at two points), `xe^{-x}`, `\sin x + \cos x`, `\sqrt{x} - x`, `\frac{1}{x}`; open intervals: `x + \frac{1}{x}` for `x > 0`, and one with no maximum |
| on the domain | `max`, `min` | both | 7 | `x^2` (no maximum), `\frac{x}{x^2+1}`, `x\ln x`, `e^{-x^2}`; families for `\sin x` and `\cos x` (`f\left(2\pi k + \frac{\pi}{2}\right) = 1`) |
| several variables | `max`, `min` | both | 4 | quadratics with a definite Hessian (the critical point is global), and `\text{no maximum}` |
| with a constraint | `max`, `min` | both | 11 | a linear constraint (`xy` with `x+y=10`, `x^2+y^2` with `2x+3y=13`), a circle (`x+y`, `xy`, `x^2y`, `3x+4y`, `x^2+2y^2`) with two points tied |
| **total** | | | **36** | |

## How the references were obtained

`tools/analysis_corpus_check.py` reads each problem with
`incal.parse.parse_latex`, routes it, converts the function and the
constraints to SymPy with `incal.oracle.to_sympy`, and computes:

- **one variable:** the closed-interval method. The candidates are the
  critical points inside the domain (as for the analysis corpus) with
  their values, and the closed finite ends with theirs; at an open or
  infinite end, `limit`. The largest (smallest) value is the answer, with
  every point where it is taken, unless a limit at an end is larger
  (smaller) or infinite: then `\text{no maximum}`. A periodic function on
  ℝ: the families of critical points (`solveset`) and their values.
- **several variables, no constraint:** quadratics only. A negative
  (positive) definite Hessian makes the one critical point (`solve` of the
  gradient) the global maximum (minimum); otherwise there is none.
- **one linear constraint:** the last variable in it is solved for and put
  into `f`, which leaves one variable on ℝ, done as above.
- **a constraint on a bounded quadric** (its Hessian positive definite, so
  the set is closed and bounded and the extremes exist): the real
  solutions of `∇f = λ∇g`, `g = 0` (`solve`), the largest and smallest
  values among them.

Values are compared at 50 digits: every candidate within `10^{−30}` of the
largest (smallest) value is listed, and a limit at an end beats it only
when it is larger (smaller) by more than `10^{−30}`.
`--check` recomputes every reference and compares it with the stored one;
the CI job `analysis` runs it. `tests/unit/test_analysis_corpora.py` checks
on its own that each value stored is the function's value at its point
(SymPy, 60 digits).

## The gate

```bash
PYTHONHASHSEED=0 incal corpus run tests/corpora/optimization_v1.toml --jobs 4 --check-answers --no-unknown-steps --p95-ms 2000
```

On 2026-12-23 (P4.9g): 36 `full_steps`, all gated. No step failed or was
left unchecked. All 36 answers are their references. p50 is 174 ms and
p95 780 ms with 3 jobs. The fingerprint is the same under `PYTHONHASHSEED`
0 and 12345, and with or without the answer engines.

`--check-answers` compares the claim (`maximum`, `minimum`), and its items
`f(a, b) = v` as points: the same number of them, each point's coordinates
and value shown equal by the verifier; a family `a + p k` by its solutions
(`incal.corpus_claims`).

## Limits (what is not in v1)

- Several variables without constraints beyond quadratics: incal answers
  others where its global certificates of ADR-0018 §4 apply, but the
  oracle has no method to tell a global extremum there.
- Constraints that are neither linear nor a bounded quadric, several
  constraints, and inequality constraints (ADR-0018 §2: not in P4.9).
