# Trigonometric identities corpus v1 (`identities_v1.toml`)

This corpus has 38 problems for the task `prove` of
[ADR-0018](../../../docs/adr/0018-function-analysis-optimization-applications.md)
§7: 30 identities (two written with `\equiv` under `auto`) and 8 false
ones. It is work package P4.9g of [docs/10](../../../docs/10-roadmap.md)
Phase 4.

Every problem stores its reference (`oracle_answer`): `L \equiv R` or
`L \not\equiv R`, decided by SymPy alone; incal is not used. Every problem
has a `full_steps` gate.

## Provenance

- **Author:** an AI agent (Claude, in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md).
- **Date:** 2026-12-23.
- **Problems:** the agent wrote every problem by hand, in the style of the
  identities of a precalculus course: Pythagorean, reciprocal and quotient
  identities, double and triple angles, sums of angles, fractions to
  combine; and false ones that a student might believe (`\sin 2x = 2\sin x`,
  `\cos 2x = 1 - \sin^2 x`). No exercise list was copied, and nothing was
  sampled. `tests/unit/test_analysis_corpora.py` checks that
  every input routes and that no two problems are the same.
- **Overlap:** 18 of the 38 inputs also appear in the unit tests
  (`tests/unit/test_identities.py`: 15 identities and 3 false ones),
  written while the proofs were built. The corpus is a regression gate
  whose references incal did not choose, not a set of problems incal has
  never seen.
- **Answers:** the agent did not work out any answer. The references come
  from SymPy 1.14.0 and mpmath 1.3.0, through the committed tool
  [`tools/analysis_corpus_check.py`](../../tools/analysis_corpus_check.py).
- **Dropped:** none. Every candidate was kept.
- **Input conventions:** [docs/04](../../../docs/04-latex-input.md) §4.6:
  `L = R` with task `prove`, or `L \equiv R` under `auto`; one variable.

## Contents

| category | prefix | task | problems | content |
|---|---|---|---:|---|
| identity | `id`, `auto` | `prove`, `auto` | 30 | one fraction (`\frac{1}{1-\sin x}+\frac{1}{1+\sin x}`), conjugates, double and triple angles, `\cos^4 x - \sin^4 x`, sums of angles (`\tan(x+\frac{\pi}{4})`), power reduction (`\sin^2 x\cos^2 x = \frac{1-\cos 4x}{8}`), a sum equal to 0 |
| false identity | `id` | `prove` | 8 | a double angle taken for twice the function, the sum of angles taken for a sum, `\sec x = \frac{1}{\sin x}`, `(\sin x + \cos x)^2 = 1` |
| **total** | | | **38** | |

## How the references were obtained

`tools/analysis_corpus_check.py` reads each problem with
`incal.parse.parse_latex`, routes it, and converts `L - R` to SymPy with
`incal.oracle.to_sympy`. It is an identity when `simplify` brings it to 0
(also after `expand_trig`, or rewritten in sines or in cosines), and it is
0 to `10^{−30}` at 12 points seeded by the problem, wherever both sides
are defined. It is false when it is not 0 by more than `10^{−20}` at one of
them. When `simplify` and the points disagree, the tool stops; they never
did.

`--check` decides every problem again; the CI job `analysis` runs it.
`tests/unit/test_analysis_corpora.py` decides each one again on its own at
12 other seeded points (SymPy, 60 digits).

## The gate

```bash
PYTHONHASHSEED=0 incal corpus run tests/corpora/identities_v1.toml --jobs 4 --check-answers --no-unknown-steps --p95-ms 2000
```

On 2026-12-23 (P4.9g): 38 `full_steps`, all gated. No step failed or was
left unchecked. All 38 answers are their references. p50 is 87 ms and
p95 659 ms with 3 jobs. The fingerprint is the same under `PYTHONHASHSEED`
0 and 12345, and with or without the answer engines.

`--check-answers` checks that the answer and the reference state the same
relation (`\equiv` or `\not\equiv`), each between the problem's own two
sides (shown equal by the verifier). The counterexample of a false identity
is recomputed by the checker at 50 digits: the point is real, both sides
are defined there and equal to the values shown, and those values differ by
more than `10^{−20}`. A counterexample that is not one fails, as does a
false identity answered as true.

## Limits (what is not in v1)

- Identities that are not trigonometric (`\cosh^2 x - \sinh^2 x = 1`: incal
  answers `id-not-proved`), and identities in two variables (ADR-0018 §7).
