# Applications of integrals corpus v1 (`applications_v1.toml`)

This corpus has 37 problems with the tasks `area`, `volume` and
`arc_length` of
[ADR-0018](../../../docs/adr/0018-function-analysis-optimization-applications.md)
§6. It is work package P4.9g of [docs/10](../../../docs/10-roadmap.md)
Phase 4.

Every problem stores its value to 40 significant digits (`oracle_value`)
and, when SymPy finds a closed form, its exact value (`oracle_answer`,
`A = \frac{1}{6}`); one arc length (`y=\sin x`, an elliptic integral) has
the value only. SymPy and mpmath compute both; incal is not used. Every
problem has a `full_steps` gate.

## Provenance

- **Author:** an AI agent (Claude, in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md).
- **Date:** 2026-12-23.
- **Problems:** the agent wrote every problem by hand, in the style of the
  exercises of a first calculus course (Stewart's *Calculus* §§6.1–6.3,
  §8.1). No exercise list was copied, and nothing was sampled. A small
  scratch script, not committed, turned the agent's lists into this TOML
  file. `tests/unit/test_analysis_corpora.py` checks that every input
  routes and that no two problems are the same.
- **Overlap:** 17 of the 37 inputs also appear in the unit tests
  (`tests/unit/`), written while the methods were built. The corpus is a
  regression gate whose references incal did not choose, not a set of
  problems incal has never seen.
- **Answers:** the agent did not work out any answer. The references come
  from SymPy 1.14.0 and mpmath 1.3.0, through the committed tool
  [`tools/analysis_corpus_check.py`](../../tools/analysis_corpus_check.py).
- **Dropped:** one candidate, the arc length of `y=\ln x` on `[1, 2]`:
  incal answers it with partial steps (see the limits below).
- **Input conventions:** [docs/04](../../../docs/04-latex-input.md) §4.6:
  curves `y=f(x)` (or `x=g(y)`), with bounds `a \le x \le b`, a line
  `x=4`, or none (the region between the first and last meeting points of
  two curves); one curve with bounds is the region between it and the
  axis; the axis of a volume as `\text{about } y=-1`, the x-axis when none
  is written.

## Contents

| category | prefix | task | problems | content |
|---|---|---|---:|---|
| area | `area` | `area` | 14 | between two curves (crossing inside: `y=x^3`, `y=x`), under one curve, curves that do not meet on the interval (`e^x` and `x`), horizontal strips (`x=y^2`, `x=y+2`), a region closed by a line |
| volume | `vol` | `volume` | 12 | disks and washers about the x-axis and `y=-1`, `y=1`; shells about `x=0`, `x=2`; `x=y^2` about `x=4` |
| arc length | `arc` | `arc_length` | 11 | `y=x^{3/2}`, perfect squares under the root (`\frac{x^3}{6}+\frac{1}{2x}`, `\frac{x^4}{8}+\frac{1}{4x^2}`), `\ln(\cos x)`, `x^2`, `e^x`, a line, `x=\frac{y^2}{2}`; `\sin x` (a decimal) |
| **total** | | | **37** | |

## How the references were obtained

`tools/analysis_corpus_check.py` reads each problem with
`incal.parse.parse_latex` and routes it: the region's variable, curves,
bounds, line and axis. It converts them to SymPy with
`incal.oracle.to_sympy` and computes:

- **the pieces:** the meeting points of the curves (`solveset`) when no
  bounds are written; the crossing points inside the bounds (`solveset`;
  when it has no closed form, SymPy's `minimum` and `maximum` of the
  difference on the interval show that it keeps one sign).
- **area:** `integrate` of the difference on each piece, the absolute
  values added.
- **volume:** on each piece, washers `π|(f-c)^2 - (g-c)^2|` when the axis
  is a line `y = c` for curves `y = f(x)` (or `x = c` for `x = g(y)`), else
  shells `2π|x - c|(f - g)`; the axis must not cross the region.
- **arc length:** `integrate` of `\sqrt{1 + f'^2}`, after `factor` and
  `simplify`, with a positive variable on a positive interval (so the root
  of a square is taken).

`oracle_value` is computed apart, by mpmath's `quad` at 50 digits: of
`|f - g|` for an area, of the double integral `2π∬ρ\,dA` (ρ the distance to
the axis) for a volume, of the integrand for an arc length. The exact value
and the quadrature must agree to `10^{−30}`, or the tool stops.

`--check` recomputes every reference and compares it with the stored one;
the CI job `analysis` runs it. `tests/unit/test_analysis_corpora.py` checks
on its own that each exact reference is its stored value (SymPy, 60
digits).

## The gate

```bash
PYTHONHASHSEED=0 incal corpus run tests/corpora/applications_v1.toml --jobs 4 --check-answers --no-unknown-steps --p95-ms 4000
```

The budget is 4 s, as for the integral corpus: these problems integrate.
On 2026-12-23 (P4.9g): 37 `full_steps`, all gated. No step failed or was
left unchecked. All 37 answers are their references. p50 is 530 ms and
p95 1486 ms with 3 jobs. The fingerprint is the same under `PYTHONHASHSEED`
0 and 12345, and with or without the answer engines (the integrals here
are all done by incal's own rules).

`--check-answers` reads `A = v`, `V = v` or `L = v` and shows `v` equal to
`oracle_answer` by the verifier; with only `oracle_value`, `v` must be
within `10^{−30}` of it at 50 digits. A decimal `L \approx 3.8202` must lie
within half a unit of its last digit of `oracle_value`.

## Limits (what is not in v1)

- The arc length of `y=\ln x` on `[1, 2]`: incal finds the value, but the
  integral of `\frac{\sqrt{x^2+1}}{x}` leaves an unchecked step (partial
  steps).
- Regions with three or more curves, parametric and polar curves
  (ADR-0018 §2: not in P4.9).
