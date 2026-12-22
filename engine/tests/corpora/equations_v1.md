# Equation corpus v1 (`equations_v1.toml`)

331 textbook-style equations in one real unknown: 299 with finitely many
real solutions (1 to 5 values), 24 with no real solution and 8 that every
real number solves. This is work package P4.2 of
[docs/10](../../../docs/10-roadmap.md) Phase 4. Every problem stores the
reference set of its real solutions (`oracle_values`, or
`oracle_all_real`). The set comes from SymPy, and incal's verifier
accepted it with a confirmation from Giac or from its own certificates.
324 problems have a `full_steps` gate: the native rules solved them with
verified steps (246 when the corpus was made, 47 more with P4.3, 28 more
with P4.4, 3 more with P4.7e).

## Provenance

- **Author:** an AI agent (Claude Opus 5.5 in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md),
  following the brief summarized below.
- **Date:** 2026-12-21.
- **Problems:** the agent wrote every problem by hand from the brief, in the
  style of algebra exercises. No exercise list was copied from a textbook or
  website, and nothing was sampled (so there is no seed). A small scratch
  script, not committed, turned the agent's lists into this TOML file. It
  checked that every input parses and routes as an equation in one unknown
  (task `solve`), with the intended meaning (read back with
  `incal.present.text.to_text`), and that no two problems are the same
  equation (canonical form, also after renaming the unknown to x).
- **Answers:** the agent did not work out any answer. The sets come from
  SymPy 1.14.0 (`solveset` over the reals, through `incal.oracle`). Giac
  1.9.0 (`solve`, run as a subprocess through `incal.oracle.engines`) and
  incal's same-solutions certificates confirmed them, and incal's verifier
  accepted every value in the exact form stored here. The committed tool
  [`tools/equation_corpus_check.py`](../../tools/equation_corpus_check.py)
  does this work and documents it. See "How the answers were obtained".
- **Input conventions:** [docs/04](../../../docs/04-latex-input.md) and
  ADR-0017. The unknown is the one letter of the equation (x in 325
  problems; y and t in 2 each; z and a in 1 each). `\ln` is the natural
  logarithm, `\log_b` the logarithm to base b; `|u|` and `\left|u\right|`
  are the absolute value; `\sqrt[3]{u}` is the real cube root; decimals
  such as `0.5x` are exact.

### The brief (summary)

Write about 300 equations in one unknown with `family = "equation"`.
Cover linear equations (one and two steps, the unknown on both sides,
brackets, fractions and decimals, other letters), identities and
contradictions, pure powers, quadratics that factor (sum and product, the
AC method, common factors, perfect squares), quadratics with irrational
roots and without real roots, cubics and quartics with rational roots,
quadratics in x², written products, and equations to expand first. Add
equations the native rules do not solve yet (rational, radical,
absolute-value, exponential and logarithmic equations, and polynomials
without a rational root), so that the corpus measures what later work
packages add. Leave out trigonometric equations (their solutions are
families x = a + pk with k an integer) and equations with parameters: the
v1 reference format stores finite sets. Each problem gets `category`,
`difficulty`, an id `<prefix><nnn>` and varied notation. A dev tool must
find a verified reference set for every problem and write it back.
Problems without one are dropped (listed below). The run must be
deterministic and re-runnable, and a `--check` mode verifies the stored
sets.

## Contents

| category | prefix | problems | easy | medium | hard | full steps | content |
|---|---|---:|---:|---:|---:|---:|---|
| linear | `lin` | 42 | 23 | 19 | 0 | 42 | one and two steps, the unknown on both sides, brackets, fractions, decimals, irrational coefficients, other letters |
| identity | `idc` | 12 | 6 | 6 | 0 | 12 | identities (every real number) and contradictions (no solution), also after expanding squares |
| pure_power | `pow` | 30 | 21 | 8 | 1 | 30 | `x^n = k` once the power is isolated: even and odd n, k positive, negative or zero, perfect powers and surds |
| quadratic_factor | `qfa` | 43 | 21 | 20 | 2 | 43 | quadratics with rational roots: sum and product, the AC method, a common factor, perfect squares, rearranged first, fraction coefficients |
| quadratic_formula | `qfo` | 25 | 4 | 18 | 3 | 25 | quadratics with irrational roots: the quadratic formula, simplified surds |
| quadratic_no_root | `qno` | 11 | 7 | 4 | 0 | 11 | negative discriminant |
| cubic | `cub` | 26 | 5 | 15 | 6 | 26 | a rational root: common factors, the rational root test and division, repeated roots, a leftover quadratic with or without real roots |
| higher_degree | `qua` | 24 | 2 | 14 | 8 | 22 | quartics and higher: quadratics in x², common powers, rational roots, higher pure powers, quadratics in x³ |
| product | `prd` | 18 | 8 | 9 | 1 | 18 | written products and powers equal to zero |
| expand_first | `exn` | 17 | 1 | 13 | 3 | 17 | products and squares to expand and collect first |
| rational | `rat` | 20 | 4 | 11 | 5 | 20 | the unknown in a denominator; excluded values |
| radical | `rad` | 16 | 5 | 10 | 1 | 15 | square and cube roots; extraneous candidates |
| absolute_value | `abs` | 12 | 7 | 4 | 1 | 12 | one and two absolute values |
| exponential | `exp` | 16 | 7 | 7 | 2 | 16 | equal bases, logarithms, quadratics in `a^x` |
| logarithmic | `log` | 12 | 7 | 4 | 1 | 12 | definitions, combining logarithms, domains |
| no_rational_root | `hig` | 7 | 0 | 0 | 7 | 3 | cubics that need Cardano's formula; quartics with irrational roots |
| **total** | | **331** | **128** | **162** | **41** | **324** | |

Difficulty mix: 39 % easy, 49 % medium, 12 % hard. Solution sets: 1 value
117, 2 values 147, 3 values 24, 4 values 10, 5 values 1, no solution 24,
every real number 8.

### Keys besides `id` and `latex`

The loader ignores unknown keys. They are also described in the header of
the TOML file.

- `category`, `difficulty`: informational.
- `oracle`: always `"sympy"`. The reference set is SymPy's.
- `oracle_values`: the real solutions in LaTeX, in increasing order; `[]`
  when there is none.
- `oracle_all_real`: `true` when every real number is a solution (in place
  of `oracle_values`).
- `confirmed_by`: how the set was confirmed complete (each value always
  satisfies the equation as well). `"certificate"` means incal's
  same-solutions verifier proves the equation and the set equivalent.
  `"giac"` means Giac's `solve` gives the same set.
- `expect_status`: `"full_steps"`, the gate that `incal corpus run`
  checks. It only ever gets added.

## How the answers were obtained

`tools/equation_corpus_check.py` (run from `engine/`):

1. It parses each problem with `incal.parse.parse_latex` and routes it with
   task `solve` (`incal.router.route`). The result must be an equation in
   one unknown.
2. It asks SymPy for the real solutions (`incal.oracle.solve_real`:
   `solveset` over the reals). Condition sets, intervals and roots that
   SymPy cannot write in radicals are not stored. Families (`x = a + p k`)
   are stored as `oracle_families`; v1 has none (they are in
   [equations_trig_v1.md](equations_trig_v1.md)).
3. It asks Giac for `solve(lhs = rhs, x)` (real solutions by default)
   through a warm Giac process of `incal.oracle.engines`. Giac's list is
   read into incal IR with incal's own grammar; nothing is passed to `eval`,
   `sympify` or `parse_expr`. `[x]` (the unknown itself) means every real
   number, `[]` no solution. A list with floating-point numbers or a
   `rootof` counts as no answer.
4. It accepts SymPy's set only in the stored form (each value printed with
   `incal.present.latex.to_latex` and parsed back to the same value), and
   only when incal's verifier passes it (`passed` or `numeric`):
   - every value satisfies the equation: the difference of the two sides
     at the value is zero, by exact arithmetic, or by 50-digit evaluation
     together with SymPy's symbolic zero test; and
   - the set is confirmed complete in at least one way: a **certificate**,
     where `incal.verify.relations.same_solutions(equation, set)` proves
     them equivalent (Sturm's count of real roots for a polynomial with
     rational coefficients, linear equations, powers of a number), or
     **Giac**, whose set the same verifier shows to be the same, value by
     value.

   A failed certificate, or a Giac set that the verifier shows to differ,
   drops the problem.
5. It writes `oracle`, `oracle_values` or `oracle_all_real`, and
   `confirmed_by` back into the TOML file, in file order.

The run is deterministic: the tool re-executes itself with
`PYTHONHASHSEED=0` (SymPy's output order depends on string hashing).
`--check` re-verifies the stored sets: substitution and the certificate,
and Giac again for the sets that Giac alone confirmed. The CI job
`equations` runs it.

### Confirmations

| category | problems | certificate | giac | no solution | 1 value | 2 values | 3 values | 4 values | 5 values | all real |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| linear | 42 | 42 | 42 | 0 | 42 | 0 | 0 | 0 | 0 | 0 |
| identity | 12 | 12 | 12 | 4 | 0 | 0 | 0 | 0 | 0 | 8 |
| pure_power | 30 | 30 | 30 | 2 | 10 | 18 | 0 | 0 | 0 | 0 |
| quadratic_factor | 43 | 43 | 43 | 0 | 4 | 39 | 0 | 0 | 0 | 0 |
| quadratic_formula | 25 | 25 | 25 | 0 | 0 | 25 | 0 | 0 | 0 | 0 |
| quadratic_no_root | 11 | 11 | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 0 |
| cubic | 26 | 26 | 26 | 0 | 4 | 7 | 15 | 0 | 0 | 0 |
| higher_degree | 24 | 24 | 24 | 1 | 1 | 13 | 2 | 6 | 1 | 0 |
| product | 18 | 18 | 18 | 0 | 3 | 9 | 6 | 0 | 0 | 0 |
| expand_first | 17 | 17 | 17 | 0 | 1 | 15 | 1 | 0 | 0 | 0 |
| rational | 20 | 0 | 20 | 3 | 13 | 4 | 0 | 0 | 0 | 0 |
| radical | 16 | 0 | 16 | 1 | 12 | 3 | 0 | 0 | 0 | 0 |
| absolute_value | 12 | 1 | 12 | 1 | 3 | 7 | 0 | 1 | 0 | 0 |
| exponential | 16 | 0 | 16 | 1 | 11 | 4 | 0 | 0 | 0 | 0 |
| logarithmic | 12 | 0 | 12 | 0 | 10 | 2 | 0 | 0 | 0 | 0 |
| no_rational_root | 7 | 7 | 4 | 0 | 3 | 1 | 0 | 3 | 0 | 0 |
| **total** | **331** | **256** | **328** | **24** | **117** | **147** | **24** | **10** | **1** | **8** |

253 sets have both confirmations, 75 only Giac's (the non-polynomial
equations, which have no certificate yet) and 3 only the certificate (cubics
that need Cardano's formula, where Giac answers with `rootof`).

## Dropped problems

The agent wrote 335 problems. Four had no verified reference set and were
dropped (their ids are not reused):

| id | equation | why |
|---|---|---|
| `log006` | `\ln x+\ln(x-1)=\ln 6` | SymPy's set is {−2, 3}, but −2 is outside the domain: the verifier finds that ln(−2) + ln(−3) − ln 6 is 2πi, not 0, and refuses the set |
| `log007` | `\log_2(x)+\log_2(x-2)=3` | SymPy answers with a condition set |
| `log009` | `\log_5(2x+3)=\log_5(x+7)` | SymPy answers with a set difference (`Complement`) |
| `hig005` | `x^3-3x-1=0` | SymPy answers with an intersection with the real numbers (`Intersection`), not a list of values |

A later version can bring them back with a second source for the set, for
example Giac's set confirmed by a third oracle.

## What the corpus found (P4.2 baseline)

`incal corpus run tests/corpora/equations_v1.toml --check-answers
--no-unknown-steps` (2026-12-21): 246 full steps, 85 answers only (from
SymPy, checked), 0 unsolved. No verification fails, no step is left
unchecked, and every answer holds the reference set. p50 6 ms, p95 26 ms
per problem on 4 workers. The native solutions are the same under two hash
seeds.

Gaps that later work packages close:

- Linear equations with irrational coefficients (`lin029`
  `2x+\sqrt{2}=0`, `lin030` `\pi x=2`, `lin041` `\sqrt{3}x-3=0`) get an
  answer only.
- Quadratics in x³ (`qua015` `x^6-9x^3+8=0`, `qua021` `x^6-7x^3-8=0`) get
  an answer only.
- Cubics without a rational root (`hig001`, `hig002`, `hig008`) and the
  quartic `hig003` (a product of two quadratics, not written as one) get an
  answer only.
- Rational, radical, absolute-value, exponential and logarithmic equations
  (76 problems) get an answer only until P4.3 and P4.4 (P4.3 closes 47 of
  them; see below).
- Presentation: decimals become fractions without a step (`0.5x+1.2=3.7`
  shows "Subtract 6/5"); equations with fractions are not cleared of
  denominators first (`\frac{x+1}{2}=\frac{x-1}{3}` splits the fractions).

## After P4.3 (rational, radical and absolute-value equations)

The same run (2026-12-21): 293 full steps, 38 answers only, 0 unsolved; no
verification fails, no step is left unchecked, every answer holds the
reference set; p50 6 ms, p95 38 ms; the same native solutions under two hash
seeds. All 20 rational, 15 of the 16 radical and all 12 absolute-value
problems now have a `full_steps` gate. Left with an answer only:

- `rad011` `\sqrt{x}+\sqrt{x-5}=5`: two roots that are not alone on the two
  sides need squaring twice.
- The exponential and logarithmic equations (28 problems, P4.4) and the
  gaps listed above.

## After P4.4 (exponential and logarithmic equations)

The same run (2026-12-21): 321 full steps, 10 answers only, 0 unsolved; no
verification fails, no step is left unchecked, every answer holds the
reference set; p50 6 ms, p95 34 ms; the same native solutions under two hash
seeds. All 16 exponential and 12 logarithmic problems now have a
`full_steps` gate. Left with an answer only: `rad011`, the linear equations
with irrational coefficients (`lin029`, `lin030`, `lin041`), the quadratics
in x³ (`qua015`, `qua021`) and the polynomials without a rational root
(`hig001`, `hig002`, `hig003`, `hig008`).

## After P4.7e (real-number coefficients)

The same run (2026-12-22): 324 full steps, 7 answers only, 0 unsolved; no
verification fails, no step is left unchecked, every answer holds the
reference set; p50 10 ms, p95 45 ms on 2 workers; the same native solutions
under two hash seeds. The linear equations with irrational coefficients
(`lin029`, `lin030`, `lin041`) now have a `full_steps` gate: a linear
equation whose numbers are real is solved as one with rational numbers,
and a root left in the denominator is rationalized (`\sqrt{3}x-3=0` gives
`x = \frac{3}{\sqrt{3}}`, then `x = \sqrt{3}`). Left with an answer only:
`rad011`, the quadratics in x³ (`qua015`, `qua021`) and the polynomials
without a rational root (`hig001`, `hig002`, `hig003`, `hig008`).
