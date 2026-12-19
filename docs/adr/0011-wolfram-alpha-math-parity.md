# ADR-0011: Wolfram|Alpha parity in mathematics — scope and non-goals

**Status:** Accepted (product owner, 2026-12-19)

## Context
The goal is to be as good as Symbolab **and** Wolfram|Alpha, or better.
Wolfram|Alpha is broader than Symbolab in two ways: its answer engine is
Mathematica (97.4% on a 106,812-integral benchmark, against 42.2% for SymPy),
and it covers far more than calculus. It also returns many result panels per
query, draws plots, understands typed English queries, and answers
non-math questions from curated data.

## Decision
| Aspect | Decision |
|---|---|
| Domain | **All of Wolfram\|Alpha's mathematics** (algebra, calculus and analysis, special functions, number theory, discrete math and combinatorics, linear algebra, complex analysis, differential equations, sums and recurrences, transforms, optimization, logic and sets, statistics, probability, numerics). No units, science, finance or general knowledge. |
| Result model | **One solution per query** (the requested task, with steps, answer, alternate forms of the answer and a decimal value where meaningful). No Wolfram-style result panels. |
| Plots | **None.** |
| Input | **LaTeX plus an explicit `task` field.** No typed-query language. |

"As good as Wolfram|Alpha" therefore means, for every math task in scope:
1. **answer coverage and quality** comparable to Mathematica's (achieved with a
   portfolio of open-source engines — see [13](../13-wolfram-alpha-parity.md));
2. **step-by-step coverage** at least as wide as Wolfram|Alpha's, with better
   explanations, alternative methods and visible verification.

## Consequences
- + A clear, measurable target: per-task benchmarks against published
  Mathematica results.
- + No knowledge-base curation, NLP grammar or plotting work.
- − The `task` vocabulary grows large (Wolfram|Alpha has hundreds of math
  query types); it is maintained as a registry with one entry per task.
- − Answer parity requires running several engines (Giac, FriCAS, Maxima,
  PARI/GP …) in production, not only SymPy.
