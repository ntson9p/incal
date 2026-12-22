# System corpus v1 (`systems_v1.toml`)

This corpus has 182 textbook-style systems of equations. It is work
package P4.7 (and 8 systems of P4.9d-3) of [docs/10](../../../docs/10-roadmap.md) Phase 4.

Every problem stores the reference solutions of its system
(`oracle_solutions`). The solutions come from SymPy. incal's verifier
accepted them: each solution satisfies every equation, and incal's own
certificates or Giac confirm that none is missing. Every problem has a
`full_steps` gate: the native methods of P4.7 solve them with verified
steps. The 9 of category "beyond the methods" were the first methods'
(P4.7c) known limits, answered by SymPy; P4.7e gave them steps (see
[Limits](#limits-what-is-not-in-v1)). The 8 of category "cases" (P4.9d-3,
2026-12-22) have an equation with a common factor, as the systems of
Lagrange multipliers do: it splits the system into cases.

## Provenance

- **Author:** an AI agent (Claude Opus 5.5 in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md).
- **Date:** 2026-12-21.
- **Problems:** the agent wrote every problem by hand, in the style of
  algebra exercises. No exercise list was copied, and nothing was sampled,
  so there is no seed. A small scratch script, not committed, turned the
  agent's lists into this TOML file. Every input parses and routes as a
  system (task `solve`), and no two problems are the same system.
  `tests/unit/test_system_corpus.py` checks both.
- **Answers:** the agent did not work out any answer. The solutions come
  from SymPy 1.14.0 (`linsolve` for a linear system, `solve` over real
  symbols otherwise, through `incal.oracle.solve_system`). Giac 1.9.0
  (`solve`, run as a subprocess through `incal.oracle.engines`) and incal's
  certificates confirmed them, and incal's verifier accepted each one in
  the exact form stored here. The committed tool
  [`tools/system_corpus_check.py`](../../tools/system_corpus_check.py)
  does this work and documents it.
- **Dropped:** one candidate, `x^2+y^2=2, x^3+y^3=2`. Giac answers it with
  floating-point numbers, and the certificates cannot pair SymPy's
  irrational solutions, so nothing confirmed them. `x^2+y^2=5, xy=2` took
  its place.
- **Input conventions:** [docs/04](../../../docs/04-latex-input.md) and
  ADR-0017 §6.
  - 166 systems are equations separated by commas. 8 are written in an
    environment: `cases`, `array` with `\left\{ … \right.`, `aligned`
    (with `&=`) or `gathered`.
  - The unknowns are all the letters, in alphabetical order: x, y in 129
    problems; x, y, z in 27; w, x, y, z in 4; x alone in 5; other letters
    (a, b; u, v; p, q; s, t; p, q, r; a, b, c; a, b, c, d) in 9.
  - Sizes: 131 systems of two equations in two unknowns, 27 of three in
    three, 4 of four in four. 7 have fewer equations than unknowns or more:
    2 equations in 3 or 4 unknowns, 3 equations in 2. 5 are in one unknown.
  - Decimals such as `0.05x` are exact.

## Contents

| category | prefix | problems | easy | medium | hard | full steps | content |
|---|---|---:|---:|---:|---:|---:|---|
| substitution | `sub` | 25 | 8 | 14 | 3 | 25 | two linear equations, an unknown with the coefficient 1 or −1: equations solved for an unknown already, `x + y = …`, other letters |
| elimination | `elm` | 22 | 2 | 13 | 7 | 22 | two linear equations, no coefficient 1 or −1: equal and opposite coefficients, one or both equations multiplied |
| written forms | `lfm` | 22 | 5 | 12 | 5 | 22 | fractions, decimals, brackets, terms on either side, all terms on the left; `cases`, `array` with a brace, `aligned`, `gathered` |
| special linear | `lsp` | 16 | 4 | 9 | 3 | 16 | no solution (parallel lines), infinitely many (one equation a multiple of the other), an equation in one unknown, a system already solved |
| three unknowns | `ln3` | 20 | 0 | 8 | 12 | 20 | three linear equations in three unknowns, unique solutions and two with a free unknown |
| other linear | `lbg` | 15 | 0 | 7 | 8 | 15 | four unknowns, fewer equations than unknowns, more equations than unknowns, repeated, dependent and inconsistent equations |
| nonlinear | `nln` | 40 | 6 | 18 | 16 | 40 | a line with a circle, parabola, hyperbola or cubic; two conics with proportional squares; products and sums; exponentials, logarithms, roots, quotients, an absolute value, a sine; no solution |
| one unknown | `one` | 5 | 2 | 3 | 0 | 5 | several equations in one unknown: their common solutions |
| beyond the methods | `oth` | 9 | 0 | 2 | 7 | 9 | irrational coefficients, three equations that are not all linear, `x^2 + y^2 = 8, xy = 4`, a homogeneous quadratic, unknowns in denominators |
| cases | `cas` | 8 | 0 | 4 | 4 | 8 | an equation with a common factor: Lagrange systems `2x = 2\lambda x, 4y = 2\lambda y, x^2 + y^2 = 1` (with `\lambda` eliminated first, or a power `x^2` replaced), `xy = 2x, x^2 + y^2 = 4`, `x^2 y = x^2` |
| **total** | | **182** | **27** | **90** | **65** | **182** | |

The difficulty mix is 15 % easy, 49 % medium and 36 % hard. The reference
solutions:

| category | problems | certificate | giac | dropped | none | 1 solution | 2 solutions | 3 solutions | 4 solutions | free unknowns |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| substitution | 25 | 25 | 25 | 0 | 0 | 25 | 0 | 0 | 0 | 0 |
| elimination | 22 | 22 | 22 | 0 | 0 | 22 | 0 | 0 | 0 | 0 |
| written forms | 22 | 22 | 22 | 0 | 0 | 22 | 0 | 0 | 0 | 0 |
| special linear | 16 | 16 | 16 | 0 | 5 | 4 | 0 | 0 | 0 | 7 |
| three unknowns | 20 | 20 | 20 | 0 | 0 | 18 | 0 | 0 | 0 | 2 |
| other linear | 15 | 15 | 15 | 0 | 3 | 4 | 0 | 0 | 0 | 8 |
| nonlinear | 40 | 1 | 40 | 0 | 3 | 13 | 19 | 2 | 3 | 0 |
| one unknown | 5 | 1 | 5 | 0 | 1 | 4 | 0 | 0 | 0 | 0 |
| beyond the methods | 9 | 0 | 9 | 0 | 0 | 4 | 3 | 0 | 2 | 0 |
| cases | 8 | 0 | 8 | 0 | 0 | 0 | 2 | 0 | 4 | 0 |

Every linear system with rational coefficients was confirmed by both
sources: the linear certificate compares the system and its solutions
exactly. Two of the 8 cases have 6 solutions, which the table has no
column for. The other 60 were confirmed by Giac alone:

- the nonlinear systems, except `x^2+y^2=1, x^2+y^2=4` (no solution, shown
  by a combination of the equations);
- 4 of the systems in one unknown;
- the 8 cases;
- the 9 beyond the methods, among them the linear `x+y=\pi, x-y=1` and
  `\sqrt{2}x+y=1, x-y=0`: the linear certificate reads rational
  coefficients only.

### Keys besides `id` and `latex`

The loader ignores unknown keys. The header of the TOML file also
describes them.

- `category`, `difficulty`: informational.
- `oracle`: always `"sympy"`. The reference solutions are SymPy's.
- `oracle_solutions`: the solutions, each as its equations `u = value` in
  LaTeX, in the unknowns' order (`[['x = 3', 'y = 4'], ['x = 4', 'y = 3']]`).
  An unknown that is not given is free: it can be any real number, and
  the others are written in terms of it (`[['x = 2y + 3']]`). `[]` means
  there is no solution.
- `confirmed_by`: how the solutions were confirmed, besides each one
  satisfying every equation.
  - `"certificate"`: incal's system certificates
    (`incal.verify.systems.same_system_solutions`) prove the system and the
    solutions equivalent. For linear systems with rational coefficients
    this is exact, by the row spaces of the augmented matrices.
  - `"giac"`: Giac's `solve` gives the same solutions.
- `expect_status`: `"full_steps"`, the gate that `incal corpus run` checks.
  The scratch script set it for every problem the native methods solve
  with all steps verified; it only ever gets added.

## How the answers were obtained

`tools/system_corpus_check.py` (run from `engine/`):

1. It parses each problem with `incal.parse.parse_latex` and routes it with
   task `solve`. The result must be a system of equations; its unknowns
   are the router's, in alphabetical order.
2. It asks SymPy for the real solutions with `incal.oracle.solve_system`:
   `linsolve` for a linear system (its free unknowns are the later ones,
   as in row reduction), otherwise `solve` over real symbols, without the
   points where an equation is undefined.
3. It asks Giac for `solve([e1, e2, …], [x, y, …])` through a warm Giac
   process.
   - Giac answers with a list of points, each a list of values in the
     unknowns' order. A value that is its own unknown marks that unknown
     free; `[]` means no solution.
   - Each value is read into incal IR with incal's own grammar. Nothing is
     passed to `eval`, `sympify` or `parse_expr`.
   - A floating-point number, a `rootof` or a value with `re` or `im` is no
     answer.
4. It accepts SymPy's solutions only in the stored form: each equation
   printed with `incal.present.latex.to_latex` and parsed back, a free
   unknown left out. It also needs all of these:
   - Every solution satisfies every equation. The difference of the sides
     is shown to be 0, as an identity in the free unknowns. Both sides
     have a real value at the solution (at 50 digits, the free unknowns at
     sample numbers).
   - At least one source confirms it:
     - the **certificate**, where `same_system_solutions(system, solutions)`
       proves them equivalent; or
     - **Giac**, whose solutions the same verifier shows to be the same.

   A solution that does not satisfy an equation, a failed certificate, or
   Giac solutions that the verifier shows to differ, drops the problem.
5. It writes `oracle`, `oracle_solutions` and `confirmed_by` back into the
   file.

The run is deterministic: the tool re-executes itself with
`PYTHONHASHSEED=0`, works in file order and writes the file in file order.
`--check` only verifies what is stored. It uses the certificate where the
solutions were confirmed by it, and asks Giac again where Giac alone
confirmed them. The CI job `equations` runs it.

## The gate

```bash
PYTHONHASHSEED=0 incal corpus run tests/corpora/systems_v1.toml --jobs 4 --check-answers --no-unknown-steps --p95-ms 2000
```

On 2026-12-22 (P4.9d-3): 182 `full_steps`, all gated; the 174 of P4.7
unchanged (the same fingerprint), the 8 cases new.

On 2026-12-22 (P4.7e): 174 `full_steps`, all gated. No step failed or was
left unchecked. All 174 answers are shown to have the reference
solutions. p50 is 29 ms and p95 73 ms with 2 jobs. The fingerprint is the
same under `PYTHONHASHSEED` 0 and 12345. (On 2026-12-21, before P4.7e:
165 `full_steps` and 9 `answer_only`.)

`--check-answers` reads the answer as it is printed: the solutions joined
by "or", each in brackets when it has several equations joined by "and",
`u \in \mathbb{R}` for a free unknown, `(x, y) \in \varnothing` for none.
Then `same_system_solutions` must show that it has the reference's
solutions.

## Limits (what is not in v1)

The 9 systems of category "beyond the methods" were answered by SymPy
until P4.7e (2026-12-22), which added the methods they need:

- an irrational coefficient (`x+y=\pi, x-y=1`, `\sqrt{2}x+y=1, x-y=0`): a
  linear equation with real numbers (`(1 + \sqrt{2})x = 1`) is solved,
  and a root in a denominator is rationalized (`x = \sqrt{2} - 1`);
- three or more equations that are not all linear
  (`x+y+z=6, xy=2, z=3`; `x+y=2, x-y=0, x^2+y^2=2`): substitution in
  turn, an unknown at a time, and a check of any equation that has no
  unknown left;
- `x^2+y^2=8, xy=4`: `xy = 4` is solved for `x` by dividing by `y`, which
  is not 0 because `y = 0` would give `0 = 4`;
- a homogeneous quadratic (`x^2-3xy+2y^2=0`): it factors as
  `(x - y)(x - 2y) = 0`, and each factor gives a case;
- unknowns in denominators
  (`\frac{1}{x}+\frac{1}{y}=5, \frac{1}{x}-\frac{1}{y}=1`): adding cancels
  `\frac{1}{y}`, as for a linear system.

Still out of reach: systems where no equation can be solved for an
unknown and no unknown cancels (`x^2+y^2=2, x^3+y^3=2`), a homogeneous
quadratic whose factors have roots, next to an equation that is not
linear (`x^2-2xy-y^2=0, x^2+y^2=4`), and underdetermined nonlinear
systems with several cases (`x+y+z=1, x^2=1`). These are answered only.

Not in v1: systems with inequalities (refused with
`route-system-inequality`), systems with parameters (P4.8), and more than
6 unknowns.
