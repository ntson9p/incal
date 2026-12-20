# Limit corpus v1 (`limits_v1.toml`)

531 textbook-style limit problems (first-year calculus): 466 with a finite
value, 46 with an infinite value (`\infty` 33, `-\infty` 13) and 19 that do
not exist (13 with different one-sided limits, 6 that oscillate). This is
work package P3.1 of [docs/10](../../../docs/10-roadmap.md) Phase 3. Every
problem stores a reference answer from an oracle (`oracle`,
`oracle_answer`), and incal's verifier accepted that answer. There are no
`expect_status` gates yet. They are set after triage of the limit solver.

## Provenance

- **Author:** an AI agent (Claude Opus 5.5 in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md),
  following the brief summarized below.
- **Date:** 2026-12-20.
- **Problems:** the agent wrote every problem by hand from the brief, in the
  style of first-year calculus exercises. No exercise list was copied from a
  textbook or website, and nothing was sampled (so there is no seed). A
  small scratch script, not committed, turned the agent's lists into this
  TOML file and checked that every input parses to a `Limit` with the
  intended meaning (read back with `incal.present.text.to_text`), that no
  two problems parse to the same limit (also after renaming the variable),
  and which parse assumptions are reported.
- **Answers:** the agent did not work out any answer. The answers come
  from oracles: SymPy 1.14.0 (through `incal.oracle`), then Giac 1.9.0,
  Maxima 5.46.0 and FriCAS 1.3.10 run as subprocesses through
  `incal.oracle.engines`. Every answer was then accepted by incal's verifier
  (`incal.verify`) in the exact form stored here. The committed tool
  [`tools/limit_corpus_check.py`](../../tools/limit_corpus_check.py) does
  this work and documents it. See "How the answers were obtained".
- **Input conventions:** [docs/04](../../../docs/04-latex-input.md). The
  limit variable is the variable under `\lim`. Every other letter is a real
  constant (category `parameters`; the answers need no case split on its
  sign). `\ln` is the natural logarithm, `\log` would be base 10 (unused).
  In `\lim_{n\to\infty}` the letter `n` is a real variable like `x`: the
  parser has no natural-number domain, so sequences are limits of functions
  of a real variable, and `(-1)^n` is avoided.

### The brief (summary)

Write about 500 problems in-house with `family = "limit"`, covering direct
substitution, factor-and-cancel, conjugates, rational and radical functions
at ±∞, standard trigonometric and exponential/log limits, indeterminate
powers (1^∞, 0^0, ∞^0), 0·∞ and ∞ − ∞, the growth hierarchy, L'Hôpital,
Taylor series, squeeze, one-sided limits, infinite limits, sequences,
inverse trigonometric and hyperbolic functions, and about 15 problems with
parameters. Each problem gets `category`, `difficulty`, an id
`<prefix><nnn>` and varied notation. A dev tool must find a verified oracle
answer for every problem and write it back: a value only when
`incal.verify.equivalent(limit, value)` passes it (`passed`/`numeric`), or,
when it returns `unknown` (never `failed`), when two oracles agree exactly.
"Does not exist" only for different one-sided limits found by the oracles
(stored as `left`/`right`) or for oscillation that two oracles report.
Problems without a verified answer are fixed or dropped (listed below). The
run must be deterministic and re-runnable, and a `--check` mode verifies
the stored answers.

## Contents

| category | prefix | problems | easy | medium | hard | content |
|---|---|---:|---:|---:|---:|---|
| direct | `dir` | 30 | 29 | 1 | 0 | direct substitution: polynomial, rational, root, trigonometric, exponential and log functions where they are continuous |
| factor-cancel | `fac` | 50 | 22 | 23 | 5 | 0/0 for rational functions: factor and cancel, difference quotients, complex fractions |
| conjugate | `conj` | 33 | 12 | 14 | 7 | 0/0 with square and cube roots: the conjugate or the cube-root identity |
| rational-infinity | `ratinf` | 40 | 34 | 4 | 2 | polynomials and rational functions at ±∞: dominant terms; finite, zero and infinite limits |
| radical-infinity | `radinf` | 30 | 8 | 16 | 6 | roots at ±∞: ∞ − ∞ removed with a conjugate, `\sqrt{x^2}=\|x\|` for x → −∞ |
| trig-standard | `trig` | 42 | 14 | 19 | 9 | `\frac{\sin u}{u}`, `\frac{\tan u}{u}`, `\frac{1-\cos u}{u^2}` with linear and non-linear u, shifted points, `\cot` |
| exp-log-standard | `explog` | 32 | 12 | 18 | 2 | `\frac{e^u-1}{u}`, `\frac{\ln(1+u)}{u}`, `\frac{a^u-1}{u}` at 0, at other points and at ∞ |
| indeterminate-power | `ipow` | 35 | 2 | 19 | 14 | 1^∞, 0^0, ∞^0: `(1+\frac{k}{x})^x`, `(1+\sin x)^{1/x}`, `x^x`, `x^{1/x}` |
| product-difference | `pd` | 30 | 2 | 19 | 9 | 0·∞ and ∞ − ∞: common denominators, a product as a quotient, logarithms of quotients |
| growth | `grow` | 25 | 6 | 14 | 5 | powers against exponentials and logarithms, `x\ln x` at 0⁺, exponentials of different bases |
| lhopital | `lh` | 30 | 2 | 17 | 11 | 0/0 and ∞/∞ where L'Hôpital's rule (once or twice) is the natural method |
| series | `ser` | 24 | 0 | 7 | 17 | Taylor expansions: `\frac{\sin x-x}{x^3}`, `\frac{e^x-1-x}{x^2}`, compositions |
| squeeze | `sq` | 15 | 4 | 10 | 1 | a bounded factor times one that tends to 0: `x\sin\frac{1}{x}`, `\frac{\sin x}{x}` at ∞ |
| one-sided | `side` | 32 | 9 | 17 | 6 | `0^{+}`/`0^{-}`, `\|x\|` and sign-like quotients, one-sided domains, and the limits that do not exist |
| infinite | `inf` | 21 | 11 | 10 | 0 | infinite limits and vertical asymptotes, one- and two-sided |
| sequences | `seq` | 30 | 8 | 15 | 7 | n → ∞: rational sequences, `\sqrt[n]{n}`, `(1+\frac{1}{n})^n`, geometric terms, roots and logs |
| inverse-hyperbolic | `invhyp` | 16 | 7 | 6 | 3 | `\frac{\arcsin u}{u}`, arctan at ±∞, sinh, cosh, tanh, `\operatorname{arsinh}` |
| parameters | `param` | 16 | 6 | 7 | 3 | other letters are real constants: `\frac{\sin ax}{\sin bx}`, `\lim_{x\to a}\frac{x^3-a^3}{x-a}`, `\lim_{h\to 0}` difference quotients |
| **total** | | **531** | **188** | **236** | **107** | |

Difficulty mix: 35 % easy, 44 % medium, 20 % hard. Points: 355 finite
(53 one-sided: 38 from the right, 15 from the left), 155 at `\infty` and
21 at `-\infty`. Variables: x 489 problems, n 30, h 8, t 3, θ 1.

### Keys besides `id` and `latex`

The loader ignores unknown keys. They are also described in the header of
the TOML file.

- `category`, `difficulty`: informational.
- `oracle`, `oracle_answer`: the reference answer and the oracle that gave
  it. `"sympy+giac"` means that the numeric evaluation could not settle the
  value and both oracles agree. For a limit that does not exist,
  `oracle_answer = '\text{DNE}'` and `oracle` names the oracles that claim
  it (for `dne = "sides"`, the oracle of the one-sided values).
- `confirmed_by`: the other oracles that give the same value.
- `dne`: `"sides"` (the one-sided limits differ) or `"oscillation"`.
- `left`, `right`: the one-sided limits of a `dne = "sides"` problem.

## How the answers were obtained

`tools/limit_corpus_check.py` (run from `engine/`):

1. It parses each problem with `incal.parse.parse_latex`. The result must be
   a `Limit`.
2. It asks every oracle the library's `limit` task: SymPy in process, then
   Giac, Maxima and FriCAS through the warm process pools of
   `incal.oracle.engines`, whose adapters write the `limit` request and read
   the answer (P3.2; before, the tool wrote the requests itself, and a full
   `--recompute` through the library rewrote this file unchanged). Engine
   output is read into incal IR by incal's own readers; nothing is passed
   to `eval`, `sympify` or `parse_expr`. A root with a symbolic index
   (`\sqrt[n]{n}`), which the engines' printers do not write, is sent to
   the engines as the principal power `n^{1/n}`.
3. It accepts a value only in the stored form (printed with
   `incal.present.latex.to_latex` and parsed back) and only when
   - `incal.verify.equivalent(limit, value)` says `passed` or `numeric`
     (the verifier evaluates the limit numerically along points approaching
     the limit point), the first such answer in the order SymPy, Giac,
     Maxima, FriCAS is stored, and at least one other oracle gives the same
     value; or
   - the verifier says `unknown` (never `failed`) and two oracles agree on
     the value exactly. An infinite value then also needs the growth with
     that sign seen numerically.

   No oracle may contradict the value: another value, a "no limit" claim,
   "the one-sided limits differ" (FriCAS's record, Giac's error
   "Unidirectional limits are distinct"), or an unsigned infinity (Giac and
   Maxima `infinity`) for a finite value drops the problem.
4. It stores "does not exist" only as
   - `dne = "sides"`: at a finite point, SymPy says there is no two-sided
     limit, no oracle gives a value, and the two one-sided limits are
     values accepted as in 3. that differ (the verifier fails their
     equality);
   - `dne = "oscillation"`: no oracle gives a value, SymPy says there is no
     limit, at least two engines say so too (Giac `undef` or
     `bounded_function`, Maxima `und` or `ind`, FriCAS `"failed"`), and the
     function keeps oscillating numerically on the approach (a spread of at
     least 0.1 and at least two changes of direction in each of the last
     four decades towards the point).
5. It writes `oracle`, `oracle_answer`, `confirmed_by`, and `dne`, `left`,
   `right` back into the TOML file next to the problem's other keys.

`--check` verifies the stored answers only. It asks the oracles again only
for the 2 two-oracle values and the 6 oscillation claims (and SymPy for the
13 `dne = "sides"` problems), and it exits with status 1 on any problem
without a verified answer. The default mode keeps every stored answer that
still verifies. `--recompute` asks the oracles again: two full recomputes
changed 0 problems. The tool re-executes itself with `PYTHONHASHSEED=0`,
because SymPy's output order depends on string hashing.

**Runtime** (4 worker processes on the development container): `--check`
took 1.5–3.4 s wall time, a full `--recompute` 10.6–17 s. The slowest
problems are the oscillation checks (`side015`–`side018`, about 1 s) and the
two-oracle values (`grow022`, `ser004`, 1–3 s).

## Oracle usage

| oracle | problems |
|---|---:|
| SymPy | 523 |
| SymPy + Giac (two oracles agree) | 2 |
| Giac + Maxima + FriCAS (oscillation) | 5 |
| Maxima + FriCAS (oscillation) | 1 |

SymPy gave the first verified answer for every value and for both sides of
every `dne = "sides"` problem. Verification of the stored forms: 510
`numeric`, 13 different one-sided limits (each side `numeric`), 6
oscillations, 2 two-oracle values. Of the 512 values, 507 are confirmed by
all three other oracles and 5 by two (`sq008` and `inf018`: FriCAS errors;
`sq011`: Giac errors; `grow022` and `ser004` are the two-oracle values,
which Maxima and FriCAS give too).

| category | giac+maxima+fricas | maxima+fricas | sympy | sympy+giac | dne-oscillation | dne-sides | finite | infinite |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| direct | 0 | 0 | 30 | 0 | 0 | 0 | 30 | 0 |
| factor-cancel | 0 | 0 | 50 | 0 | 0 | 0 | 50 | 0 |
| conjugate | 0 | 0 | 33 | 0 | 0 | 0 | 33 | 0 |
| rational-infinity | 0 | 0 | 40 | 0 | 0 | 0 | 28 | 12 |
| radical-infinity | 0 | 0 | 30 | 0 | 0 | 0 | 29 | 1 |
| trig-standard | 0 | 0 | 42 | 0 | 0 | 0 | 42 | 0 |
| exp-log-standard | 0 | 0 | 32 | 0 | 0 | 0 | 32 | 0 |
| indeterminate-power | 0 | 0 | 35 | 0 | 0 | 0 | 34 | 1 |
| product-difference | 0 | 0 | 30 | 0 | 0 | 0 | 26 | 4 |
| growth | 0 | 0 | 24 | 1 | 0 | 0 | 19 | 6 |
| lhopital | 0 | 0 | 30 | 0 | 0 | 0 | 30 | 0 |
| series | 0 | 0 | 23 | 1 | 0 | 0 | 24 | 0 |
| squeeze | 0 | 0 | 15 | 0 | 0 | 0 | 15 | 0 |
| one-sided | 5 | 1 | 26 | 0 | 6 | 12 | 12 | 2 |
| infinite | 0 | 0 | 21 | 0 | 0 | 1 | 0 | 20 |
| sequences | 0 | 0 | 30 | 0 | 0 | 0 | 30 | 0 |
| inverse-hyperbolic | 0 | 0 | 16 | 0 | 0 | 0 | 16 | 0 |
| parameters | 0 | 0 | 16 | 0 | 0 | 0 | 16 | 0 |

### Limits that do not exist

Different one-sided limits (`dne = "sides"`; SymPy for both sides, each
confirmed by Giac, Maxima and FriCAS):

| id | limit | left | right |
|---|---|---|---|
| side003 | `\lim_{x\to 0}\frac{\|x\|}{x}` | `-1` | `1` |
| side005 | `\lim_{x\to 3}\frac{x^2-9}{\|x-3\|}` | `-6` | `6` |
| side010 | `\lim_{x\to 0}e^{1/x}` | `0` | `\infty` |
| side012 | `\lim_{x\to 0}\arctan\frac{1}{x}` | `-\frac{\pi}{2}` | `\frac{\pi}{2}` |
| side013 | `\lim_{x\to 0}\frac{1}{1+e^{1/x}}` | `1` | `0` |
| side019 | `\lim_{x\to 0}\frac{x+\|x\|}{2x}` | `0` | `1` |
| side021 | `\lim_{x\to 0}\frac{\sqrt{x^2}}{x}` | `-1` | `1` |
| side023 | `\lim_{x\to 0}\frac{\sqrt{1-\cos 2x}}{x}` | `-\sqrt{2}` | `\sqrt{2}` |
| side024 | `\lim_{x\to 0}\frac{\|x\|}{\sin x}` | `-1` | `1` |
| side027 | `\lim_{x\to 0}\frac{2^{1/x}-1}{2^{1/x}+1}` | `-1` | `1` |
| side030 | `\lim_{x\to 1}\frac{\|x-1\|}{x^{2}-1}` | `-\frac{1}{2}` | `\frac{1}{2}` |
| side031 | `\lim_{x\to 0}\frac{x^2+\|x\|}{x}` | `-1` | `1` |
| inf021 | `\lim_{x\to 0}\frac{1}{x}` | `-\infty` | `\infty` |

Oscillation (`dne = "oscillation"`; SymPy says there is no limit in every
case): `side015` `\lim_{x\to 0}\sin\frac{1}{x}`, `side016`
`\lim_{x\to 0}\cos\frac{1}{x}`, `side017` `\lim_{x\to\infty}\sin x`,
`side018` `\lim_{x\to\infty}\cos 2x`, `side025` `\lim_{x\to\infty}x\sin x`
(Giac, Maxima and FriCAS), and `side026`
`\lim_{x\to 0}\frac{1}{x}\sin\frac{1}{x}` (Maxima `und`, FriCAS `"failed"`;
Giac answers an unsigned `infinity`).

### Two-oracle values (the numeric evaluation returned `unknown`)

| id | limit | value |
|---|---|---|
| grow022 | `\lim_{x\to\infty}\frac{\ln(\ln x)}{\ln x}` | `0` |
| ser004 | `\lim_{x\to 0}\frac{\cos x-1+\frac{x^2}{2}}{x^4}` | `\frac{1}{24}` |

All four oracles give these values; the verifier cannot settle them (slow
convergence for `grow022`, cancellation of four orders for `ser004`).

## Notation variants

`\left(…\right)` (102 problems), `\sqrt{…}` (88), `\sqrt[3]{…}`,
`\sqrt[4]{…}` and `\sqrt[n]{…}` (15), `|…|` and `\left|…\right|` (13),
`e^{…}` (60), `\exp(…)`, `\mathrm{e}`, `\ln` (63), `\log_2`, `\pi` (23),
`\sin^2 x`-style powers (7), `\sin 3x` (24) next to `\sin(3x)` (13), `\cot`,
`\sec`, `\csc` (11), `\arcsin`/`\arctan`/`\arccos` (13), `\tan^{-1}` (1),
`\sinh`/`\cosh`/`\tanh` (8), `\operatorname{arsinh}` (2), `0^{+}`/`0^{-}`
and `a^{+}`/`a^{-}` (53), `\infty`, `-\infty` and `+\infty` points,
`\rightarrow` (1), `\displaystyle\lim` (1). Parse assumptions reported: `e`
as a constant (64 problems), `inverse-trig-notation` (`invhyp014`) and
`fn-arg-product` (`param002`, `\sin ax` read as `\sin(ax)`).

## Dropped and replaced problems

Ten problems of the first full run (586 problems) had no verified answer.

| problem | why | outcome |
|---|---|---|
| `\lim_{x\to 0}\frac{\sin x-x+\frac{x^3}{6}}{x^5}` | all four oracles say `\frac{1}{120}`; the verifier fails it: "values differ: +inf ≠ 0.00833…" (verifier false negative, below) | replaced in place by `ser011` `\lim_{x\to 0}\frac{\sin 2x-2x}{x^{3}}` |
| `\lim_{x\to 0}\frac{\ln(1+x^2)-x^2}{x^4}` | all four say `-\frac{1}{2}`; "values differ: -inf ≠ -0.5" | replaced by `ser013` `\lim_{x\to 0}\frac{e^{x}-e^{-x}-2x}{x^{3}}` |
| `\lim_{x\to 0}\frac{\sin(\tan x)-\tan(\sin x)}{x^7}` | all four say `-\frac{1}{30}`; "values differ: 0.0 ≠ -0.0333…" | replaced by `ser016` `\lim_{x\to 0}\frac{\sqrt{1+2x}-1-x}{x^{2}}` |
| `\lim_{x\to 0}\frac{\cos(\sin x)-\cos x}{x^4}` | all four say `\frac{1}{6}`; "values differ: 0.0 ≠ 0.1666…" | dropped |
| `\lim_{x\to 0}\frac{1-\cos(x^{2})}{x^{4}}` | all four say `\frac{1}{2}`; "values differ: 0.0 ≠ 0.5" | dropped |
| five sequences with `\sqrt[n]{…}` (`\sqrt[n]{n}`, `\sqrt[n]{5}`, `\sqrt[n]{n^2}`, `n(\sqrt[n]{2}-1)`, `\sqrt[n]{2^n+3^n}`) | SymPy's value verified, but the engines' printers cannot write a root with a symbolic index, so no oracle confirmed it | kept: the tool now sends `\sqrt[n]{u}` to the engines as `u^{1/n}`; all three confirm |

After the contradiction rule of step 3 was added, a full recompute dropped
one more problem:

| problem | why | outcome |
|---|---|---|
| `\lim_{x\to 8}\frac{\sqrt[3]{x}-2}{x-8}` | SymPy, Maxima and FriCAS say `\frac{1}{12}` and the verifier passes it, but Giac answers an unsigned `infinity` (Giac finding below) | replaced in place by `conj021` `\lim_{x\to 1}\frac{\sqrt[3]{x}-1}{\sqrt{x}-1}` |

Besides these, the corpus was trimmed from 586 to 531 problems before the
final runs: 53 problems with verified answers were removed as
near-duplicates or to balance the categories, and 33 were relabelled
medium → easy, which changed no answer. Before any oracle was asked,
`ipow001` `\lim_{x\to\infty}(1+\frac{1}{x})^{x}` was changed to
`\lim_{x\to -\infty}` because it is `seq004` with the variable renamed.

## Findings for the engine

These were found while building the corpus. Nothing under `engine/src` was
changed.

1. **Parser: the `\lim` operand ends at a top-level `+`, `-` or `\cdot`.**
   `\lim_{x\to\infty}\sqrt{x^2+x}-x` parses as `\lim\sqrt{x^2+x}` minus x,
   `\lim_{x\to 1}x^2+1` as `(\lim x^2)+1`, and `\lim_{x\to 0}x\cdot\cot x`
   as `(\lim x)\cdot\cot x`. Users often write these without brackets. No
   assumption is reported. The corpus brackets such operands
   (`\left(…\right)`).
2. **Parser: factorials and floor are not supported.** `\lim_{n\to\infty}
   \frac{n!}{n^n}` raises "Factorials (`!`) come in a later version
   (Phase 7)", `\lfloor x\rfloor` "`\lfloor` is not supported yet". The
   corpus has neither.
3. **Parser: no natural-number variable.** `n` in `\lim_{n\to\infty}` is
   real, so `(-1)^n` and other sequence-only limits cannot be stated.
4. **Verifier false negatives for high-order cancellation.**
   `incal.verify.equivalent` fails correct values when the numerator
   cancels to fourth order or more (the five series problems above). At
   the last evaluation point t = 10^{-128} such a numerator needs about
   4·128 or more digits, more than the 3·2^k = 384 extra digits it gets, so
   it rounds to 0 or to a rounding residue and the evaluation settles on 0
   or ±∞. It says `failed`, not `unknown`.
   With slow convergence (`\frac{\ln\ln x}{\ln x}`) and four-order
   cancellation (`ser004`) it says `unknown`.
5. **SymPy adapter.** `incal.oracle.limit` lets SymPy's `ValueError` ("The
   limit does not exist since left hand limit = … and right hand limit =
   …") through instead of raising `OracleError`. The tool catches both.
   *Fixed after the merge:* the adapter now raises `OracleError` with
   SymPy's text (`test_oracle.py`).
6. **Giac 1.9.0 is wrong for cube roots that do not tend to 1.**
   `limit((x^(1/3)-2)/(x-8),x,8)` and `limit(((8+x)^(1/3)-2)/x,x,0)` answer
   `infinity`, `limit((x-27)/(x^(1/3)-3),x,27)` answers `0`, each after
   "Root of x^3+…"; `limit((x^(1/3)-1)/(x-1),x,1)` is right (`1/3`). The
   printer sends `surd(x,3)`, which Giac replaces by `x^(1/3)`
   ("Temporary replacing surd/NTHROOT by fractional powers"), with the same
   answer. An oracle portfolio that trusts Giac's limits needs a
   cross-check here.

## Baseline (2026-12-20)

`incal corpus run tests/corpora/limits_v1.toml` with P3.0 and P3.3 in place:
220 full steps (41%), 292 answer only, 19 unsolved, 0 verification failures.

| category | n | full steps | answer only | unsolved |
|---|---:|---:|---:|---:|
| direct | 30 | 28 | 2 | 0 |
| factor-cancel | 50 | 45 | 5 | 0 |
| conjugate | 33 | 25 | 8 | 0 |
| rational-infinity | 40 | 39 | 1 | 0 |
| radical-infinity | 30 | 23 | 7 | 0 |
| trig-standard | 42 | 0 | 42 | 0 |
| exp-log-standard | 32 | 0 | 32 | 0 |
| indeterminate-power | 35 | 0 | 35 | 0 |
| product-difference | 30 | 8 | 22 | 0 |
| growth | 25 | 16 | 9 | 0 |
| lhopital | 30 | 1 | 29 | 0 |
| series | 24 | 0 | 24 | 0 |
| squeeze | 15 | 6 | 9 | 0 |
| one-sided | 32 | 7 | 7 | 18 |
| infinite | 21 | 11 | 9 | 1 |
| sequences | 30 | 8 | 22 | 0 |
| inverse-hyperbolic | 16 | 3 | 13 | 0 |
| parameters | 16 | 0 | 16 | 0 |

The 19 unsolved are the limits that do not exist: the answer "does not
exist" comes with P3.6.

## Checks done

- `incal.corpus.load_corpus` loads the file: 531 problems, all
  `family = "limit"`, no `expect_status`.
  [`tests/unit/test_limit_corpus.py`](../unit/test_limit_corpus.py) checks
  that every problem parses to a `Limit`, ids are unique, no two problems
  parse to the same limit, and every problem has a reference answer (with
  `left`/`right` for `dne = "sides"`).
  `tests/unit/test_parse_v1.py::test_every_corpus_input_parses` passes.
- `python tools/limit_corpus_check.py tests/corpora/limits_v1.toml --check`:
  531 ok, 0 failures. Tampered copies fail as they should: a wrong value,
  a missing answer, a wrong one-sided value of a `dne = "sides"` problem,
  and an oscillation claim on a limit that exists.
- A second default run and two full `--recompute` runs changed 0 problems.
- `ruff check tools tests`, `ruff format --check tools tests` and
  `mypy --strict tools/limit_corpus_check.py` pass.
