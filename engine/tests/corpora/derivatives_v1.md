# Derivative corpus v1 (`derivatives_v1.toml`)

500 textbook-style derivative problems (first-year calculus) for the Phase 1
exit criterion "≥ 98% full steps on the 500-problem derivative corpus"
([docs/10](../../../docs/10-roadmap.md)). The file holds problems only: no
expected answers and no `expect_status` gates yet.

## Provenance

- **Author:** an AI agent (Claude Opus 5.5 in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md),
  following the brief summarized and quoted below.
- **Date:** 2026-12-19.
- **Method:** every problem was written by hand by the agent from the brief
  (no sampling, so there is no seed). A small scratch script, not committed
  (as the brief asked), turned the agent's list into this TOML file and ran
  the checks listed under "Checks done".
- **Answers:** none are stored. Expected answers come from the oracles (SymPy
  now; Giac/FriCAS as they arrive), and every step is verified at runtime
  (CLAUDE.md; [docs/12 §5](../../../docs/12-development-workflow.md)).
  Problems where the oracles disagree or fail go to the triage list. Status
  gates (`expect_status`) are added after triage.
- **Input conventions:** [docs/04 §4.1](../../../docs/04-latex-input.md)
  (derivative problems) and the ambiguity table in docs/04 §2. The inputs were
  **not** fitted to the parser as it was on 2026-12-19. At that time, the
  Leibniz operands, primes, `\partial`, evaluation bars, top-level lists and a
  dependent `y` were still being built.

### The brief

Summary: write `engine/tests/corpora/derivatives_v1.toml` with exactly 500
derivative problems in LaTeX as people actually type it (mixing
`\left(…\right)` and plain brackets, `\frac{d}{dx}`, `\dfrac`, `y=…`, primes,
roots, logs, inverse trig, hyperbolic functions, `|x|`, …). Store no answers.
Each problem has `id`, `latex` (a TOML literal string, so backslashes stay
single), `task` only for tasks other than auto, and `category`. Do not set
`expect_status`. Group the problems by category, with a comment header for
each category and ids of the form `<prefix><nnn>`.

Category table, quoted from the brief (Markdown needs pipes escaped as `\|`):

| category | count | content |
|---|---|---|
| power-sum (`pow`) | 40 | polynomials, negative and fractional exponents, roots, `\frac{1}{x^3}`, `\frac{3}{\sqrt{x}}`, constants like `\pi x^2` |
| product (`prod`) | 40 | two and three factors, polynomial × trig/exp/log |
| quotient (`quot`) | 40 | rational functions, trig/exp/log quotients, constant numerator |
| chain (`chain`) | 60 | powers of polynomials, `\sqrt{…}`, `e^{…}`, `\ln(…)`, trig of inner, nested chains 2–3 deep |
| trig (`trig`) | 40 | all six trig functions, powers `\sin^2 x`, `\sec x\tan x`, combinations |
| inverse-trig (`itrig`) | 25 | `\arcsin`, `\arccos`, `\arctan`, `\tan^{-1}`, `\sin^{-1}`, `\operatorname{arcsec}` if the parser accepts it, with inner functions |
| exp-log (`explog`) | 40 | `e^x`, `a^x`, `2^{3x}`, `\ln`, `\log_b`, `\log` (base 10 assumption), `\ln\|x\|`, `\ln\left(\sqrt{…}\right)` |
| hyperbolic (`hyp`) | 15 | `\sinh`, `\cosh`, `\tanh`, with inner functions |
| mixed (`mix`) | 50 | realistic combinations of the rules above (product + chain, quotient + chain, …) |
| log-diff (`logd`) | 15 | `x^x`, `x^{\sin x}`, `(\ln x)^x`, `\left(1+\frac{1}{x}\right)^x`, products/quotients that are easier with logarithmic differentiation |
| higher-order (`high`) | 30 | `\frac{d^2}{dx^2}`, `\frac{d^3}{dx^3}`, `y''`, `f''`-style prime notation on expressions `(…)''` |
| at-a-point (`point`) | 25 | `\left.\frac{d}{dx}\left(…\right)\right\|_{x=2}`, `\frac{d}{dx}(…)\Big\|_{x=\pi}`, and `…,\ x=1` with `task = "differentiate"` |
| tangent-normal (`tan`) | 25 | `task = "tangent_line"` or `"normal_line"`, inputs `x^2,\ x=1`, `y=x^3-2x,\ x=2`, `\sin x,\ x=\frac{\pi}{4}`, `\sqrt{x},\ (4, 2)` |
| implicit (`impl`) | 25 | `x^2+y^2=25` with `task = "implicit_differentiate"`, `\frac{dy}{dx},\ x^3+y^3=6xy`, `xy+y^2=1` with task, trig/exp in y |
| partial (`part`) | 15 | `\frac{\partial}{\partial x}\left(x^2y+y^3\right)`, `\frac{\partial^2}{\partial x\partial y}(…)`, `\frac{\partial}{\partial y}`, functions of x, y, z |
| abs-piecewise-free (`abs`) | 5 | `\|x\|`, `\left\|x^2-4\right\|`, `x\|x\|` |
| word-free notation variants (`nota`) | 10 | `\frac{d}{dt}`, `\frac{d}{d\theta}`, `\frac{d}{du}`, `\dfrac{d}{dx}`, `\frac{\mathrm{d}}{\mathrm{d}x}`, `(…)'`, `\frac{d(x^2+1)}{dx}`, `y=…` with no derivative symbol (auto task) |

Quality rules, quoted from the brief:

- Problems must be well-posed on a real domain (no `\ln(-x^2-1)`), mostly with "nice" numbers, a few with ugly ones; points must lie in the domain; tangent/normal at points where the derivative exists (also include a couple where the tangent is horizontal and one where the normal is vertical).
- No duplicates (also no trivial variants like `x^2` vs `x^{2}`); vary difficulty: about 40% easy, 40% medium, 20% hard (hard = 3+ rules, nested chains, messy simplification).
- Spread the notation as people really type it; but keep every input inside the conventions of docs/04 §4.1 and the parser rules of docs/04 §2 (e.g. `\sin x^2` means `\sin(x^2)`; use `\sin^2 x` or `(\sin x)^2` for the square; `\frac{d}{dx}` applies to the whole following product, so wrap sums in brackets).
- Before finishing, check the file: `cd /home/user/incal/engine && .venv/bin/python -c "from pathlib import Path; from incal.corpus import load_corpus; c=load_corpus(Path('tests/corpora/derivatives_v1.toml')); print(len(c.problems))"` must print 500. Also write a tiny script (keep it in your scratch space, not in the repo) that counts problems per category and checks ids are unique and every `latex` field round-trips through TOML with single backslashes.
- The parser is being extended right now by another agent (Leibniz operands, primes, partial, evaluation bars, lists, dependent y); many of your inputs will NOT parse with the current parser — that is expected; do not adjust the inputs to the current parser, follow docs/04 §4.1. You may run `.venv/bin/python -m incal.cli.main solve '<latex>'` (or `.venv/bin/incal solve`) on a few inputs to see the current state, but do not modify any engine code.

## Contents

| category | prefix | count | easy | medium | hard | tasks |
|---|---|---:|---:|---:|---:|---|
| power-sum | `pow` | 40 | 19 | 16 | 5 | auto 38, differentiate 2 |
| product | `prod` | 40 | 22 | 12 | 6 | auto 38, differentiate 2 |
| quotient | `quot` | 40 | 19 | 15 | 6 | auto 38, differentiate 2 |
| chain | `chain` | 60 | 30 | 20 | 10 | auto 58, differentiate 2 |
| trig | `trig` | 40 | 17 | 16 | 7 | auto 39, differentiate 1 |
| inverse-trig | `itrig` | 25 | 10 | 9 | 6 | auto 24, differentiate 1 |
| exp-log | `explog` | 40 | 14 | 20 | 6 | auto 40 |
| hyperbolic | `hyp` | 15 | 6 | 7 | 2 | auto 15 |
| mixed | `mix` | 50 | 0 | 30 | 20 | auto 48, differentiate 2 |
| log-diff | `logd` | 15 | 0 | 7 | 8 | auto 13, differentiate 2 |
| higher-order | `high` | 30 | 13 | 11 | 6 | auto 30 |
| at-a-point | `point` | 25 | 11 | 10 | 4 | auto 19, differentiate 6 |
| tangent-normal | `tan` | 25 | 14 | 9 | 2 | tangent_line 17, normal_line 8 |
| implicit | `impl` | 25 | 6 | 11 | 8 | implicit_differentiate 22, differentiate 3 |
| partial | `part` | 15 | 7 | 5 | 3 | auto 15 |
| abs-piecewise-free | `abs` | 5 | 2 | 3 | 0 | auto 5 |
| notation-variants | `nota` | 10 | 9 | 1 | 0 | auto 10 |
| **total** | | **500** | **199 (39.8%)** | **202 (40.4%)** | **99 (19.8%)** | |

The `category` field holds the names in the first column. The loader ignores
it, so it is for reports and triage only.

### Difficulty mix

The author tagged each problem. The tags are not stored in the TOML, because
the brief fixes the fields.

- **easy:** one rule, or a sum of one-rule terms (power rule, a basic
  function, a linear inner function).
- **medium:** two rules (product/quotient with chain), or one rule after a
  rewrite (roots to powers, dividing term by term, a log or trig identity).
- **hard:** three or more rules, chains nested 2–3 deep, or messy
  simplification (for example the result collapses to a much simpler
  expression).

Difficulty by id, in file order (E easy, M medium, H hard; groups of ten:
`pow001–pow010`, `pow011–pow020`, …):

```text
pow     EEEEMEEEME MEEMMMEMEE EMEMEMMMMM MEEHMEHHHH
prod    EEEEEEMEEM EHHMEMEEEH MMEMHEEEEM HMMEEEMMEH
quot    EEEEEEEEEM MEMMMEMEMM EHMEEHMEEH MHMEMHHMEM
chain   EEEEEEEEEE EEMMEEEEEE EEMMEEMMHM MMMMMEHMHH HHMHEEMEEM EMHMHHMEEM
trig    EEEEEEMMMM MMMEMMEEMH MMHEHHHMHE EEEEMMEHEM
itrig   EEEEMMEMEM MHMMEEEHHH MMHHE
explog  EMEEEMMEEE MMEMMEEMMM MMHEEEMMHE HMMHHHMMMM
hyp     EEEEMEMMMH MEMMH
mix     MMMMMMHMMH MHMMHMHHMM HMMHMMHMHH HMMHMHMHMM MMHHHHMHMM
logd    MMHHMHMHMH HMMHH
high    EEEMEMEEEE MHMEMMMHHH MHEEEEMHMM
point   EEEMMEEEEM HMEMEMMMEM HHEMH
tan     EEEEEEEEEE EMEMMMEHMM HMMME
impl    EMEEMMMMMM HHEMEEHHHH MHHMM
part    EEHEMMEMHE EHMEM
abs     EMMME
nota    MEEEEEEEEE
```

## Conventions used

- `\frac{d}{dx}` is followed by one factor (`\frac{d}{dx}\sin(3x)`,
  `\frac{d}{dx}\frac{x}{x+1}`), by a bracketed operand (`\left(…\right)`,
  `(…)`, `\left[…\right]`, `[…]`), or by a juxtaposed product
  (`\frac{d}{dx}x^2\cos x`). Sums are always bracketed. An explicit `\cdot`
  appears only inside brackets.
- The function argument follows docs/04 §2. Where a function is followed by
  another factor, the function comes last or is bracketed (`e^x\tan x`, not
  `\tan x\,e^x`), because "argument = the following product of factors"
  makes `\cos^2x\,e^{\sin x}` mean `\cos^2\left(x e^{\sin x}\right)`.
- Points and parameters follow the top-level comma: `,\ `, `,\;`,
  `,\quad` or `, ` (English locale). Points are given as `x=a` or as `(a, b)`.
- Implicit problems use `task = "implicit_differentiate"`, with or without a
  leading `\frac{dy}{dx},\ `. Three equations with `y` on both sides of `=`
  use `task = "differentiate"` (`impl007`, `impl008`, `impl024`), as docs/04
  §4.1 allows.
- Prime notation contains apostrophes, which a TOML literal string cannot
  hold. Those 8 problems (`high009–013`, `high026`, `point024`, `nota006`) use
  TOML basic strings, where `\\` stands for one backslash. All other `latex`
  values are literal strings.

## Problems that need a decision or attention in triage

- `nota008` (`y=2x^4-\sqrt{x}`, auto task): the brief asks for a bare `y=…`
  with the auto task. docs/04 §4.1 lists `y = f(x)` under the task
  `differentiate`, and the router table (§4) does not cover an equation with
  two unknowns. The router has to decide this one.
- `explog003` (`a^x`) has a symbolic base. It is well-posed only for `a > 0`,
  which the input does not say.
- `explog034` uses a variable base (`\log_x 5`), which needs `x > 0, x ≠ 1`.
- Inputs that read as the same function on purpose (different textbook
  exercises, not duplicates): `trig013`/`chain008` (`2\sin x\cos x` and
  `\sin(2x)`); `trig022`/`trig002` (`\frac{\sin x}{\cos x}` and `\tan x`);
  `trig036`/`trig007`; `hyp003`/`quot022` (`\tanh x` and its exponential
  form); `trig035` and `hyp009` are identities equal to 1.
- Horizontal tangents: `tan005`, `tan006`. Vertical normal: `tan008`.
- `logd015` (`\sqrt[3]{\frac{x^2+1}{x^2-1}}`): with the current real cube root
  (`|u|^{1/3}\operatorname{sign}u`), SymPy leaves an unevaluated
  `Derivative(sign(1/(x^2-1)), x)`. Expect an oracle triage item.
- Cube and fifth roots (`pow007`, `pow026`, `pow029`, `pow034`, `pow039`,
  `pow040`, `chain014`, `mix043`, `logd015`) and absolute values (`abs*`,
  `explog010`, `explog014`, `explog021`, `trig027`) were "no verified answer"
  on 2026-12-19. `tan022` (`\sqrt[3]{x}`) could not run yet and will probably
  hit the same problem.

## Checks done

- `load_corpus` reads 500 problems.
- Ids are unique and numbered `001…` in each category. The per-category counts
  match the table. Every `latex` value decodes to the intended string with
  single backslashes. There are no `expect_status` keys and no unknown tasks.
  No two inputs are equal after normalizing `\left`/`\right`, `\dfrac`,
  spacing, single-character braces and bracket style.
- Well-posedness, checked with SymPy as the oracle: the operand of each
  problem was parsed with the current parser (with the new constructs removed
  by string surgery) and is real and finite at real sample points. So is its
  derivative, except for `logd015` (see above). At every point in the
  `point` and `tan` problems, f(a) and f'(a) exist. Every `(a, b)` lies on its
  curve: `tan004`, `tan010`, `tan013`, `tan017`, `tan020`, `tan022`. Every
  implicit curve has a real point where ∂F/∂y ≠ 0.
- Snapshot on 2026-12-19, before the Phase 1 parser work landed: 423/500
  inputs parse in full. The other 77 use the constructs being built: 25
  tangent/normal lists, 6 at-a-point lists, 18 evaluation bars, 15 `\partial`,
  8 primes and 5 `\frac{dy}{dx}`/`\frac{d(…)}{dx}`. `incal corpus run` gives
  answer_only 335, full_steps 31, invalid_input 77, partial_steps 7,
  unsolved 50, and 0 verification failures.
