# Integral corpus v1 (`integrals_v1.toml`)

1,009 textbook-style integral problems (first-year calculus): 820 indefinite
and 189 definite, including improper and divergent integrals. This is work
package P2.3 of [docs/10](../../../docs/10-roadmap.md) Phase 2. Every problem
stores a reference answer from an oracle (`oracle`, `oracle_answer`), and
incal's verifier accepted that answer. There are no `expect_status` gates
yet. They are set after triage of the integral solver.

## Provenance

- **Author:** an AI agent (Claude Opus 5.5 in Claude Code), working as the
  "Corpus" role of [docs/12 §6](../../../docs/12-development-workflow.md),
  following the brief summarized below.
- **Date:** 2026-12-19.
- **Problems:** the agent wrote every problem by hand from the brief, in the
  style of first-year calculus exercises. No exercise list was copied from a
  textbook or website, and nothing was sampled (so there is no seed). A
  small scratch script, not committed, turned the agent's lists into this
  TOML file and checked that every input parses to an `Integral` with the
  intended meaning (read back with `incal.present.text.to_text`) and that
  no two problems parse to the same integral.
- **Answers:** the agent did not work out any answer. The answers come
  from oracles: SymPy (through `incal.oracle`), then Giac 1.9.0, Maxima
  5.46.0 and FriCAS 1.3.10 run as subprocesses. Every answer was then accepted
  by incal's verifier (`incal.verify`) in the exact form stored here. The
  committed tool
  [`tools/integral_corpus_check.py`](../../tools/integral_corpus_check.py)
  does this work and documents it. See "How the answers were obtained".
- **Input conventions:** [docs/04 §4.2](../../../docs/04-latex-input.md)
  (integral problems) and the ambiguity table in docs/04 §2. The
  integration variable is the variable of the differential. Every other
  letter is a real constant (category `parameters`). `\log x` is the base-10
  logarithm (docs/04 §2, assumption `log-base-10`).

### The brief (summary)

Write about 1,000 problems in-house with `family = "integral"`: about 820
indefinite and 180 definite. The indefinite problems cover power rule,
table integrals, linearity and rewriting, u-substitution (linear arguments,
the derivative divides, back-solving), parts, trigonometric powers and
products, trigonometric substitution, partial fractions, completing the
square, rationalizing substitutions, exponential/log mixtures, hyperbolic
functions, parameters, and 2–3 % integrands without an elementary
antiderivative. The definite problems cover the FTC, substitution with
changed bounds, parts, trigonometry, partial fractions, symmetric intervals,
absolute values, improper integrals (infinite intervals, endpoint and
interior singularities), about 10 divergent integrals (`divergent = true`)
and the classics where the usual antiderivative jumps inside the interval.
Each problem gets `difficulty` and `category`, ids `<prefix><nnn>`, and
varied notation. A dev tool must find a verified oracle answer for every
problem and write it back: indefinite answers through
`incal.verify.antiderivative` (`passed` or `numeric`, with the
`ln(u) → ln|u|` repair), definite values through `incal.verify.equivalent`,
or through two independent oracles that agree when quadrature cannot
certify the value. A divergent problem needs an oracle's claim and a
numeric sign check. Problems without a verified answer are fixed or
dropped (listed below). The run must be deterministic and re-runnable, and
a `--check` mode verifies the stored answers.

## Contents

| category | prefix | problems | easy | medium | hard | content |
|---|---|---:|---:|---:|---:|---|
| power | `pow` | 70 | 32 | 26 | 12 | polynomials, roots, negative and fractional exponents, constants |
| basic-table | `tab` | 60 | 27 | 27 | 6 | `e^x`, `a^x`, the six trigonometric derivatives, `1/x`, inverse trigonometric and hyperbolic forms |
| rewrite | `rw` | 60 | 13 | 33 | 14 | linearity and algebra first: expand, split a fraction, divide polynomials, use an identity |
| u-substitution | `sub` | 115 | 39 | 61 | 15 | linear arguments `f(ax+b)`, the derivative divides, back-solving (`x\sqrt{x+1}`) |
| by-parts | `parts` | 80 | 24 | 35 | 21 | LIATE choices, repeated and cyclic parts, `\ln x`, inverse trigonometric functions |
| trig-powers | `trig` | 84 | 16 | 45 | 23 | odd and even powers of sin and cos, `\tan^m x\sec^n x`, cot and csc, product-to-sum |
| trig-substitution | `trigsub` | 50 | 0 | 26 | 24 | `\sqrt{a^2-x^2}`, `\sqrt{a^2+x^2}`, `\sqrt{x^2-a^2}` |
| partial-fractions | `pf` | 84 | 9 | 48 | 27 | distinct and repeated linear factors, irreducible quadratics, improper fractions |
| complete-square | `csq` | 35 | 3 | 22 | 10 | completing the square, leading to arctan, arcsin or a logarithm |
| rationalizing | `rat` | 38 | 0 | 21 | 17 | `u=\sqrt{x}`, `\sqrt[3]{x}`, `\sqrt{x+a}`, `e^x`, the half-angle substitution |
| exp-log | `explog` | 48 | 8 | 28 | 12 | exponent and log rules first, substitutions in `e^x` and `\ln x` |
| hyperbolic | `hyp` | 35 | 9 | 24 | 2 | table forms, powers, parts, inverse hyperbolic functions |
| parameters | `param` | 35 | 11 | 19 | 5 | letters other than the variable are real constants (`\int e^{ax}\sin(bx)\,dx`) |
| special-functions | `spec` | 26 | 0 | 13 | 13 | no elementary antiderivative: erf, erfi, Si, Ci, Ei, li, Shi |
| definite-basic | `def` | 38 | 33 | 5 | 0 | the FTC; reversed (`\int_2^1`) and empty (`\int_3^3`) intervals |
| definite-substitution | `defsub` | 25 | 5 | 19 | 1 | substitution with changed bounds |
| definite-parts | `defparts` | 15 | 3 | 10 | 2 | parts with bounds |
| definite-trig | `deftrig` | 15 | 2 | 10 | 3 | trigonometric integrals with bounds |
| definite-partial-fractions | `defpf` | 10 | 3 | 6 | 1 | rational functions with bounds |
| symmetry | `sym` | 17 | 8 | 6 | 3 | odd integrands on symmetric intervals (0), even integrands (twice the half) |
| absolute-value | `abs` | 10 | 2 | 7 | 1 | `\|x\|`, `\|x^2-1\|`, `\|\sin x\|`, split where the inside changes sign |
| improper-infinite | `imp` | 21 | 4 | 13 | 4 | convergent integrals over infinite intervals |
| improper-endpoint | `impend` | 12 | 1 | 8 | 3 | integrable singularity at an endpoint (`\int_0^1 \frac{dx}{\sqrt{x}}`) |
| interior-singularity | `inner` | 7 | 0 | 4 | 3 | removable or integrable singularity inside the interval |
| divergent | `div` | 12 | 5 | 5 | 2 | infinite interval, endpoint or interior singularity; `divergent = true` |
| discontinuous-antiderivative | `disc` | 7 | 0 | 0 | 7 | `\int_0^{2\pi}\frac{dx}{2+\cos x}` and friends: naive `F(b)-F(a)` with the usual antiderivative is wrong |
| **total** | | **1009** | **257** | **521** | **231** | |

The special functions make up 2.6 % of the corpus (26 problems). The
indefinite problems total 820 and the definite ones 189. Among the definite
problems, 52 are improper or divergent (`imp`, `impend`, `inner`, `div`).

### Keys besides `id` and `latex`

The loader ignores unknown keys. They are also described in the header of
the TOML file.

- `category`, `difficulty`: informational.
- `divergent = true`: the integral diverges. `oracle_answer` is then the
  oracle's claim: `\infty`, `-\infty` or `\text{divergent}` (no sign: only
  Maxima's "integral is divergent" for `\int_{-1}^{1}\frac{dx}{x}`).
- `split_at`: points inside the interval where the integrand is singular,
  removable or changes form (`|…|`). The tool checks the value against the
  sum of the pieces. 21 problems have one (`abs*`, `inner*`, `div006`,
  `div010`, `div012`, `disc006`).
- `oracle`, `oracle_answer`: the reference answer (an antiderivative without
  `+ C`, or the value) and the oracle that gave it. `"sympy+giac"` means
  that quadrature could not certify the value and both oracles agree.
- `oracle_form`: `ln-abs` / `real-root` / `ln-abs+real-root` when the answer
  was accepted only after a repair (see below).

## How the answers were obtained

`tools/integral_corpus_check.py` (run from `engine/`):

1. It parses each problem with `incal.parse.parse_latex`. The result must be
   an `Integral`.
2. It asks the oracles in the order SymPy, Giac, Maxima, FriCAS. The first
   verified answer wins. If that answer has more than 40 IR nodes, the tool
   also asks the remaining oracles and keeps the smallest verified answer.
   It tries an engine's answer first as SymPy reads it back
   (`from_sympy(to_sympy(…))`: folded constants, ordered terms), then as
   received. The engines' output is read by the tool's own small grammar
   into incal IR. Nothing is passed to `eval`, `sympify` or `parse_expr`.
3. It accepts an answer only when incal's verifier passes the stored form,
   that is, the answer printed with `incal.present.latex.to_latex` and
   parsed back:
   - indefinite: `incal.verify.antiderivative` returns `passed` or
     `numeric`. The verifier rejects an antiderivative that is not real
     where the integrand is real (SymPy's `\ln x` for `\frac{1}{x}`). Such
     an answer is tried again with `\ln|u|` for `\ln u`, keeping `\ln u`
     where the bars are not needed (`ln-abs`). It is also tried with real
     odd roots for powers such as `x^{4/3}` (`real-root`). The real-root
     form is tried first when the integrand has a real odd root, because
     the verifier samples only `[-4, 4]` and `(x+4)^{1/3}` would pass
     there.
   - definite: `incal.verify.equivalent(Integral, value)`, using 50-digit
     tanh-sinh quadrature, returns `numeric`. If quadrature cannot certify
     the value (`unknown`, never `failed`), the value is accepted when two
     oracles agree on it.
   - divergent: an oracle says so (`\infty`, `-\infty`, or Maxima's
     "divergent" / principal-value answer), and partial integrals towards
     each singular end grow in one direction, with the claimed sign.
4. It writes `oracle`, `oracle_answer` and `oracle_form` back into the TOML
   file next to the problem's other keys.

`--check` verifies the stored answers only. It re-asks the two oracles only
for the 7 two-oracle values, and it exits with status 1 on any problem
without a verified answer. The default mode keeps every stored answer that
still verifies. A second run of the default mode changed 0 problems.
`--recompute` asks the oracles again. Which oracle answers can then depend
on time limits where SymPy needs about 30 s (`rw028`, `rw056`, `tab058`,
`sym017`; the time limit is 30 s per oracle call). Between two full recomputes only `rw028` changed (SymPy's answer
in one run, Giac's in the other). The tool re-executes itself with
`PYTHONHASHSEED=0`, because SymPy's output order depends on string hashing.

**Runtime** (4 worker processes on the development container): `--check`
took 53–69 s wall time. A full `--recompute` took 3 min 14 s – 3 min 34 s.
The slowest problems in `--check` are `inner006` (≈ 20 s, two oracles
re-asked) and `imp015` (≈ 12 s).

## Oracle usage

| oracle | problems |
|---|---:|
| SymPy | 876 |
| Giac | 104 |
| Maxima | 16 |
| FriCAS | 6 |
| SymPy + Giac (two oracles agree) | 7 |

Verification of the stored forms: 650 `passed` (symbolic and 50-digit
numeric agreement), 340 `numeric`, 7 two-oracle values, 12 confirmed
divergences.

Per category (the `ln-abs` column counts both `ln-abs` forms, the
`real-root` column both real-root forms):

| category | fricas | giac | maxima | sympy | sympy+giac | ln-abs | real-root |
|---|---:|---:|---:|---:|---:|---:|---:|
| power | 0 | 5 | 1 | 64 | 0 | 0 | 10 |
| basic-table | 0 | 3 | 2 | 55 | 0 | 8 | 0 |
| rewrite | 0 | 3 | 2 | 55 | 0 | 12 | 0 |
| u-substitution | 1 | 9 | 1 | 104 | 0 | 9 | 2 |
| by-parts | 2 | 6 | 1 | 71 | 0 | 4 | 0 |
| trig-powers | 1 | 4 | 0 | 79 | 0 | 13 | 0 |
| trig-substitution | 1 | 19 | 1 | 29 | 0 | 6 | 0 |
| partial-fractions | 0 | 4 | 0 | 80 | 0 | 60 | 0 |
| complete-square | 0 | 3 | 0 | 32 | 0 | 2 | 0 |
| rationalizing | 1 | 9 | 2 | 26 | 0 | 7 | 3 |
| exp-log | 0 | 3 | 3 | 42 | 0 | 1 | 1 |
| hyperbolic | 0 | 6 | 0 | 29 | 0 | 2 | 0 |
| parameters | 0 | 19 | 0 | 16 | 0 | 5 | 0 |
| special-functions | 0 | 4 | 0 | 22 | 0 | 1 | 0 |
| definite-basic | 0 | 0 | 0 | 38 | 0 | 0 | 0 |
| definite-substitution | 0 | 2 | 0 | 23 | 0 | 0 | 0 |
| definite-parts | 0 | 1 | 0 | 14 | 0 | 0 | 0 |
| definite-trig | 0 | 0 | 0 | 15 | 0 | 0 | 0 |
| definite-partial-fractions | 0 | 0 | 0 | 10 | 0 | 0 | 0 |
| symmetry | 0 | 0 | 2 | 15 | 0 | 0 | 0 |
| absolute-value | 0 | 0 | 0 | 10 | 0 | 0 | 0 |
| improper-infinite | 0 | 1 | 0 | 14 | 6 | 0 | 0 |
| improper-endpoint | 0 | 1 | 0 | 11 | 0 | 0 | 0 |
| interior-singularity | 0 | 0 | 0 | 6 | 1 | 0 | 0 |
| divergent | 0 | 0 | 1 | 11 | 0 | 0 | 0 |
| discontinuous-antiderivative | 0 | 2 | 0 | 5 | 0 | 0 | 0 |

Why the other engines were needed: SymPy answers real odd roots
(`\sqrt[3]{…}`, mapped to `real_root`) and many `\sqrt{a^2-x^2}` integrals
with cases, which `incal.oracle.integrate` refuses. With parameters
(`\int x^n\,dx`, `\int e^{ax}\sin(bx)\,dx`), SymPy answers with cases on
the parameters. Sometimes SymPy gives no answer at all, or an answer of
over 100 nodes (for example `\int \frac{2^{x+1}-5^{x-1}}{10^x}\,dx`).

### Repaired forms

- **`ln-abs` (129):** tab010 tab018 tab023 tab028 tab033 tab046 tab047
  tab054 rw003 rw006 rw008 rw014 rw019 rw020 rw021 rw022 rw037 rw038 rw039
  rw050 sub034 sub061 sub064 sub070 sub076 sub080 sub082 sub085 sub086
  parts025 parts036 parts073 parts078 trig007 trig008 trig009 trig010
  trig024 trig025 trig049 trig059 trig062 trig064 trig071 trig074 trig075
  trigsub006 trigsub035 trigsub036 trigsub039 trigsub045 trigsub050 pf001
  pf002 pf004 pf006 pf007 pf010 pf011 pf012 pf013 pf014 pf015 pf016 pf017
  pf018 pf019 pf020 pf021 pf022 pf023 pf027 pf028 pf029 pf031 pf033 pf034
  pf035 pf036 pf038 pf039 pf041 pf043 pf044 pf045 pf047 pf048 pf049 pf050
  pf053 pf055 pf057 pf060 pf061 pf062 pf064 pf065 pf066 pf067 pf069 pf071
  pf072 pf073 pf076 pf077 pf078 pf079 pf080 pf081 pf082 pf083 pf084 csq010
  csq014 rat010 rat017 rat018 rat026 rat027 rat034 explog022 hyp004 hyp019
  param007 param013 param014 param026 param027 spec023
- **`real-root` (15):** pow012 pow036 pow038 pow045 pow048 pow057 pow058
  pow059 pow063 pow069 sub019 sub099 rat003 rat015 explog041
- **`ln-abs+real-root` (1):** rat004

### Two-oracle values (quadrature returned `unknown`)

| id | integral | value |
|---|---|---|
| imp003 | `\int_{-\infty}^{0}e^{x}\,dx` | `1` |
| imp005 | `\int_{-\infty}^{\infty}\frac{dx}{1+x^2}` | `\pi` |
| imp015 | `\int_e^{\infty}\frac{dx}{x(\ln x)^2}` | `1` |
| imp017 | `\int_{-\infty}^{\infty}\frac{dx}{x^2+2x+2}` | `\pi` |
| imp018 | `\int_{-\infty}^{\infty}e^{-x^2}\,dx` | `\sqrt{\pi}` |
| imp019 | `\int_0^{\infty}\frac{\sin x}{x}\,dx` | `\frac{\pi}{2}` |
| inner006 | `\int_0^3 \frac{dx}{\sqrt[3]{(x-1)^2}}` | `3 + 3 \cdot 2^{\frac{1}{3}}` |

### Divergent problems

All 12 claims were confirmed numerically: the partial integrals grow, with
the claimed sign. SymPy answered 11 of them (`\infty`, or `-\infty` for
`div009` `\int_0^1\frac{\ln x}{x}\,dx`). Maxima answered `div012`
`\int_{-1}^{1}\frac{dx}{x}` ("integral is divergent", no sign).

## Notation variants

Differentials: `\,dx` 792 problems, `\frac{dx}{…}` 163, `dx` with no spacing
command (`\left(…\right)dx`, `…dx`) 42, `\frac{x\,dx}{…}` 6, `\mathrm{d}x` 3,
`\frac{\mathrm{d}x}{…}` 2, `\;dx` 1. Variables: x 972 problems, t 23,
θ 8, u 5, y 1.

Other notation in the inputs: `\left(…\right)` (42 problems) and
`\left[…\right]`, `\left|…\right|` and bare `|…|` (12), `\sqrt[3]{…}` and
`\sqrt[4]{…}` (27), `x^{\frac{p}{q}}` and `x^{2/3}`, negative exponents (52),
`e^{…}` (140), `\exp(…)` (4), `\mathrm{e}`, `\ln` (82), `\log` (base 10, 2),
`\log_b` (4), `\sin^2 x`-style powers (130), `\cos(2x)` (25) next to
`\sin 3x` (27), `\tan^{-1}`, `\sin^{-1}`, `\sinh^{-1}`, `\cosh^{-1}`,
`\tanh^{-1}` (5), `\arctan`/`\arcsin` (17), `\operatorname{…}` (`sech`,
`csch`, `arcsec`; 9), `\sinh`/`\cosh`/`\tanh` (41),
`\cdot`, `\tfrac`, `\dfrac`, `\int\limits`, `\displaystyle\int`,
`\int^{b}_{a}` (upper bound first), `\pi/4`-style and `\frac{\pi}{2}` bounds,
`\infty` bounds (26), decimals (`\int 0.5x^2\,dx`, `\int_{0}^{0.5}`),
reversed and empty intervals.

## Dropped and replaced problems

Eight problems of the first full run (990 problems) had no verified answer.
They were replaced in place, so their ids now name the new problems:

| id | dropped problem | why | replacement |
|---|---|---|---|
| tab028 | `\int \frac{dx}{\|x\|\sqrt{x^2-1}}` | no readable oracle answer: SymPy fails ("Invalid comparison of non-real zoo"), Giac answers with a complex constant `atan(i)`, Maxima and FriCAS leave it unevaluated | `\int \left(\sec^2 x-\frac{1}{x}\right)dx` |
| tab057 | `\int \frac{1}{\sqrt{1-x^2}}-\frac{1}{\|x\|\sqrt{x^2-1}}\,dx` | ill-posed: the two terms are never real at the same x; no oracle answer | `\int \frac{1+\sin^2 x}{\cos^2 x}\,dx` |
| spec013 | `\int \sin(x^2)\,dx` | SymPy's Fresnel answer does not survive the LaTeX round trip (see the printer finding below); Giac and Maxima answer with complex erf, FriCAS with `fresnelS` | `\int \frac{e^{x}}{x+1}\,dx` |
| trigsub001 | `\int \sqrt{1-x^2}\,dx` | verifier false negative at the domain boundary (below); every oracle's answer was rejected | `\int \sqrt{2-x^2}\,dx` |
| trigsub014 | `\int \sqrt{1-4x^2}\,dx` | same (x = 1/2) | `\int \sqrt{3-4x^2}\,dx` |
| parts074 | `\int \arcsin^2 x\,dx` | same (x = 1) | `\int x\arctan(2x)\,dx` |
| parts078 | `\int \frac{\arcsin x}{x^2}\,dx` | same (x = 1) | `\int \frac{\arctan x}{x^2}\,dx` |
| sub017 | `\int \frac{1}{\sqrt{1-9x^2}}\,dx` | same, as rounding near x = 1/3 | `\int \frac{1}{\sqrt{2-9x^2}}\,dx` |

The replacements with irrational domain boundaries (`\sqrt{2}`,
`\sqrt{3}/2`, `\sqrt{2}/3`) avoid the verifier's rational sample points.
The classics `\int\sqrt{1-x^2}\,dx`, `\int\arcsin^2 x\,dx` and
`\int\frac{dx}{\sqrt{1-9x^2}}` should return once the verifier skips
boundary points. Nineteen indefinite problems were then added to reach 820
(`sub111`–`sub115`, `trig081`–`trig084`, `pf081`–`pf084`, `rat036`–`rat038`,
`explog046`–`explog048`).

Before any oracle was asked, review of the parsed inputs changed some
problems. `\int \sin x\sqrt{\cos x}\,dx` (sub063) and
`\int \sin^3 x\sqrt{\cos x}\,dx` (trig061) became
`\sin x\,\sqrt{\cos x}`: under docs/04's rule, a function's argument is the
whole following product, so the original inputs mean
`\sin(x\sqrt{\cos x})`. A duplicate and two near-duplicates were rewritten
(parts024, sub031, tab053).

## Findings for the engine

These were found while building the corpus. Nothing under `engine/src` was
changed.

1. **Parser:** a unary plus in a bound is rejected.
   `\int_{0}^{+\infty}e^{-x}dx` raises ParseError "Something is missing
   before `+`.". The corpus writes `\infty`.
2. **Parser convention (not a bug, but a trap for users):**
   `\int \sin x\sqrt{\cos x}\,dx` parses as `\sin(x\sqrt{\cos x})` (docs/04
   §2, assumption reported). `\,` ends the argument.
3. **Printer round trip:** `to_latex` prints SymPy's Fresnel S as
   `\operatorname{S}(…)`, and `parse_latex` reads that back as a symbol `S`
   times `(…)`. The verifier then reports "derivatives differ at S=5/2,
   x=-20/7".
4. **Verifier false negatives at domain boundaries:**
   `incal.verify.antiderivative` can sample a point where the integrand is
   finite and real but the candidate's derivative is singular, such as an
   endpoint of the domain of `\sqrt{1-x^2}`. It then fails correct answers:
   "the derivative is not real at x=1, where the integrand is" for
   `\sqrt{1-x^2}`, `\arcsin^2 x`, `\frac{\arcsin x}{x^2}`, and for Giac's and
   Maxima's answers to `x^2\sqrt{1-x^2}` (trigsub007 passed only with
   FriCAS's larger form, at other sample points). It also says "x=-2" for
   the simplified FriCAS answer to `\frac{\sqrt{x+2}}{x}` (rat037). Near a
   singular boundary point that binary floating point does not represent
   exactly, it fails by rounding: "derivatives differ at x=1/3:
   2.73548686400323e+25 ≠ 2.73549860361561e+25" for
   `\frac{1}{\sqrt{1-9x^2}}`. Because the sample points depend on the
   answer's form, a correct answer passes or fails depending on its form.
   Suggested fix: skip sample points where the integrand or the
   candidate's derivative is not finite, or is not real in a neighbourhood.
5. **Verifier sampling window:** the samples lie in `[-4, 4]`, so SymPy's
   principal-power answer `(x+4)^{1/3}…` to `\int x\sqrt[3]{x+4}\,dx` passed,
   although it is not real for x < −4, where the integrand is. The tool
   now tries real roots first.
6. **Quadrature:** `incal.verify.equivalent` returns `unknown` for simple
   infinite-range integrals (`\int_{-\infty}^0 e^x\,dx = 1`,
   `\int_{-\infty}^{\infty}\frac{dx}{1+x^2} = \pi`, the Gaussian, Dirichlet's
   integral). Those 7 values rely on two agreeing oracles.

## Checks done

- `incal.corpus.load_corpus` loads the file: 1,009 problems, all
  `family = "integral"`, no `expect_status`.
- Every input parses to an `Integral` with the intended meaning (read back
  with `to_text`), and no two problems parse to the same integral. The only
  assumptions reported are the expected ones: `log-base-10` (2 problems),
  `inverse-trig-notation` (5) and `e` as a constant.
  `tests/unit/test_parse_v1.py::test_every_corpus_input_parses` passes.
- `python tools/integral_corpus_check.py tests/corpora/integrals_v1.toml
  --check`: 1009 ok, 0 failures. Tampered copies fail as they should: a
  wrong antiderivative, a value off by 10⁻¹², a missing answer, a wrong
  divergence sign, and a changed two-oracle value.
- `ruff check tools`, `ruff format --check tools` and
  `mypy --strict tools/integral_corpus_check.py` pass.
