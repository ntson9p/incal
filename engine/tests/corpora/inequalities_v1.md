# Inequality corpus v1 (`inequalities_v1.toml`)

This corpus has 175 textbook-style inequalities in one real unknown. It
is work package P4.6 of [docs/10](../../../docs/10-roadmap.md) Phase 4.

Every problem stores the reference set of its real solutions in inequality
form (`oracle_set`, or `oracle_all_real`). The set comes from SymPy.
incal's verifier accepted it, with a confirmation from incal's own
certificates or from Giac. 174 problems have a `full_steps` gate: the
native methods of P4.6 solve them with verified steps. The one left over
is `x\sqrt{2}>2`: the linear method does not divide by an irrational
coefficient yet, so SymPy's set is shown alone.

## Provenance

- **Author:** an AI agent (Claude Opus 5.5 in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md).
- **Date:** 2026-12-21.
- **Problems:** the agent wrote every problem by hand, in the style of
  algebra and precalculus exercises. No exercise list was copied, and
  nothing was sampled, so there is no seed. A small scratch script, not
  committed, turned the agent's lists into this TOML file. Every input
  parses and routes as an inequality in one unknown (task `solve`), and no
  two problems are the same inequality.
  `tests/unit/test_inequality_corpus.py` checks both.
- **Answers:** the agent did not work out any answer. The sets come from
  SymPy 1.14.0 (`solveset` over the reals, through `incal.oracle`). incal's
  certificates and Giac 1.9.0 (`solve`, run as a subprocess through
  `incal.oracle.engines`) confirmed them, and incal's verifier accepted
  each set in the exact form stored here. The committed tool
  [`tools/inequality_corpus_check.py`](../../tools/inequality_corpus_check.py)
  does this work and documents it.
- **Input conventions:** [docs/04](../../../docs/04-latex-input.md) and
  ADR-0017.
  - The unknown is the one letter of the inequality: x in 173 problems,
    t and y in 1 each.
  - A chain such as `-3<2x+1\le 7` is one problem.
  - `\ln` is the natural logarithm and `\log_b` the logarithm to base b.
  - `|u|` and `\left|u\right|` are the absolute value.
  - `\sqrt[3]{u}` is the real cube root.
  - Decimals such as `0.5x` are exact.

## Contents

| category | prefix | problems | easy | medium | hard | full steps | content |
|---|---|---:|---:|---:|---:|---:|---|
| linear | `lin` | 28 | 13 | 11 | 4 | 27 | one and two steps, the unknown on both sides, dividing by a negative number, brackets, fractions, decimals, identities and contradictions, `≠`, an irrational constant or coefficient, other letters |
| chain | `chn` | 12 | 2 | 5 | 5 | 12 | `a < px + q \le b`; the unknown at the ends too (`x < 2x+1 < x+4`, `1 < x^2 < 4`) |
| quadratic | `qdr` | 28 | 10 | 13 | 5 | 28 | two rational zeros, a double zero, no real zero, irrational zeros, written products, `≠` |
| polynomial | `pol` | 18 | 0 | 10 | 8 | 18 | degree 3 and more: common factors, rational roots, quadratics in x², repeated factors |
| rational | `rat` | 24 | 5 | 11 | 8 | 24 | the unknown in a denominator: excluded numbers, a common denominator, a cancelled factor |
| absolute | `abs` | 21 | 5 | 10 | 6 | 21 | against a number or an expression, on both sides, isolated first, `≠` |
| radical | `rad` | 17 | 5 | 7 | 5 | 17 | even roots against a number or an expression, odd roots, isolated first |
| exponential | `exp` | 15 | 5 | 8 | 2 | 15 | against a number, two powers of one base, a base below 1, `e^x` |
| logarithmic | `log` | 12 | 2 | 4 | 6 | 12 | against a number, two logarithms of one base, a base below 1 |
| **total** | | **175** | **47** | **79** | **49** | **174** | |

The difficulty mix is 27 % easy, 45 % medium and 28 % hard. Five problems
use `≠`. The reference sets, in pieces joined by "or":

| category | problems | certificate | giac | dropped | none | 1 piece | 2 pieces | 3 pieces | all real |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| linear | 28 | 27 | 27 | 0 | 1 | 24 | 1 | 0 | 2 |
| chain | 12 | 12 | 12 | 0 | 0 | 10 | 2 | 0 | 0 |
| quadratic | 28 | 28 | 27 | 0 | 2 | 12 | 11 | 1 | 2 |
| polynomial | 18 | 18 | 17 | 0 | 0 | 5 | 12 | 1 | 0 |
| rational | 24 | 24 | 23 | 0 | 0 | 10 | 12 | 1 | 1 |
| absolute | 21 | 21 | 20 | 0 | 1 | 11 | 7 | 1 | 1 |
| radical | 17 | 15 | 17 | 0 | 1 | 15 | 1 | 0 | 0 |
| exponential | 15 | 14 | 15 | 0 | 1 | 13 | 0 | 0 | 1 |
| logarithmic | 12 | 11 | 12 | 0 | 0 | 10 | 2 | 0 | 0 |

Every set was confirmed by both sources, with these exceptions:

- 5 by the certificate alone: the `≠` problems, about which Giac is not
  asked.
- 5 by Giac alone. In `x\sqrt{2}>2`, `\sqrt{x}+1>3`, `2-\sqrt{x}\le 1`,
  `5\cdot 2^x<1` and `2\ln x-1>0`, the certificate cannot read the root,
  the coefficient or the constant term.

### Keys besides `id` and `latex`

The loader ignores unknown keys. The header of the TOML file also
describes them.

- `category`, `difficulty`: informational.
- `oracle`: always `"sympy"`. The reference set is SymPy's.
- `oracle_set`: the set in inequality form. These are its pieces in LaTeX,
  joined by "or", from left to right (`['x \le -2', 'x \ge 2']`,
  `['x = 0', 'x \ge 1']`, `['1 \le x < 2', 'x > 2']`). `[]` means there is
  no solution.
- `oracle_all_real`: `true` when every real number is a solution. It
  replaces `oracle_set`.
- `confirmed_by`: how the set was confirmed, besides agreeing with the
  inequality at test numbers.
  - `"certificate"`: incal's same-solutions verifier proves the inequality
    and the set equivalent. It uses the sign certificate, the monotone
    function reductions and scaled inequalities.
  - `"giac"`: Giac's `solve` gives the same set.
- `expect_status`: `"full_steps"`, the gate that `incal corpus run` checks.
  The tool only ever adds it.

## How the answers were obtained

`tools/inequality_corpus_check.py` (run from `engine/`):

1. It parses each problem with `incal.parse.parse_latex` and routes it with
   task `solve`. The result must be an inequality in one unknown.
2. It asks SymPy for the real solutions with `incal.oracle.solve_real`.
   This is `solveset` over the reals, without the numbers where the
   inequality is undefined. The adapter takes those numbers from the
   problem as written, because SymPy cancels `(x-2)/(x-2)`. A condition
   set is not stored.
3. It asks Giac for `solve(ineq, x)` through a warm Giac process. A chain
   is sent as the list of its two inequalities.
   - Giac answers with a list of pieces: a number, `x<a`, or
     `((x>a) and (x<=b))`. `[x]` means every real number and `[]` none.
   - Each side is read into incal IR with incal's own grammar. Nothing is
     passed to `eval`, `sympify` or `parse_expr`.
   - A floating-point number or a `rootof` is no answer.
   - Giac answers `[]` for `x\ne 3`, so it is not asked about `≠`.
4. It accepts SymPy's set only in the stored form: the inequality form of
   the interval answer, each piece printed with
   `incal.present.latex.to_latex` and parsed back. It also needs all of
   these:
   - The set agrees with the inequality at test numbers: inside each piece,
     at each finite end, and 1/1000 to either side of it. This is exact
     for rational numbers, else done at 50 digits.
   - At least one source confirms it:
     - the **certificate**, where
       `incal.verify.relations.same_solutions(inequality, set)` proves
       them equivalent; or
     - **Giac**, whose set the same verifier shows to be the same.

   A disagreement at a test number, a failed certificate, or a Giac set
   that the verifier shows to differ, drops the problem.
5. It writes `oracle`, `oracle_set` or `oracle_all_real`, and
   `confirmed_by` back into the file.

The run is deterministic: the tool re-executes itself with
`PYTHONHASHSEED=0` and works and writes in file order. To check the stored
sets without asking SymPy again:

```bash
python tools/inequality_corpus_check.py --check --quiet
```

This runs the test numbers, the certificate, and Giac for the sets that
Giac alone confirmed. CI runs it in the `equations` job.

### Dropped and replaced problems

One problem was replaced before the first commit. SymPy answers
`\log_2(x+3)\le\log_2(5-x)` with a condition set: it does not solve two
logarithms to base 2 compared with each other. The problem became
`\ln(x+3)\le\ln(5-x)`. incal's logarithm method solves both forms.

## The gate

The CI job `equations` runs the corpus under two hash seeds:

```bash
incal corpus run tests/corpora/inequalities_v1.toml --check-answers --no-unknown-steps --p95-ms 2000
```

With `--check-answers`, the verifier must show that every answer has the
reference's solutions. The answer is read from its inequality form (the
alternate form of the interval answer), or as `ℝ` or `∅`. At P4.6 the
results were:

- 174 problems with full steps and 1 answer only;
- 0 failed verifications and 0 unchecked steps;
- every answer equal to its reference set;
- p95 26 ms;
- the same native solutions under seeds 0 and 12345.
