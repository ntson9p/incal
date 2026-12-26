# 10 · Roadmap

## Planning assumptions

- **One developer** working with AI coding agents
  ([ADR-0010](adr/0010-agent-assisted-development.md)); **backend only**
  ([ADR-0009](adr/0009-backend-only-scope.md)); LaTeX input; English text.
- Agents write most code, tests, rule templates and corpora. The developer
  designs the contracts, reviews, and judges mathematical correctness and step
  quality. **The binding constraint is the developer's review time, not code
  writing.** The [development workflow](12-development-workflow.md) is built
  to make review fast (automatic gates, rendered step diffs).
- Durations below are **estimates with wide uncertainty**. Re-estimate after
  Phase 1 using measured velocity (rules merged per week, review hours per
  rule family).

```mermaid
gantt
    dateFormat  YYYY-MM-DD
    axisFormat  %b %Y
    section v1 calculus backend
    P0 Contracts and foundations    :p0, 2027-01-04, 6w
    P1 Parser, derivatives, algebra :p1, after p0, 8w
    P2 Integrals and oracle portfolio :p2, after p1, 12w
    P3 Limits                       :p3, after p2, 8w
    v1.0 calculus backend           :milestone, after p3, 0d
    section Wolfram|Alpha-level breadth
    P4 Equations, functions, optimization :p4, after p3, 10w
    P5 Series, sums, recurrences, ODEs, transforms :p5, after p4, 12w
    P6 Linear algebra, multivariable and vector, complex :p6, after p5, 10w
    P7 Numbers, number theory, special functions, discrete, logic :p7, after p6, 10w
    P8 Statistics, probability, K-12, geometry :p8, after p7, 8w
```

v1.0 (derivatives, integrals, limits — verified, with steps, behind an API)
lands roughly **7–9 months** after the start. Symbolab-like breadth comes
with Phases 4–6, roughly **15–18 months** after the start. Wolfram|Alpha-level
breadth in mathematics ([ADR-0011](adr/0011-wolfram-alpha-math-parity.md),
[13](13-wolfram-alpha-parity.md)) comes with Phases 7–8, roughly **19–24
months** after the start. Answer parity keeps improving after that (ODEs,
PDEs; risk R16).

## Phase 0 — Contracts and foundations (≈ 4–6 weeks)

The contracts everything else is generated against. **Review these by hand
with the most care**; mistakes here multiply.

| Deliverable | Notes |
|---|---|
| Repo skeleton, CI (lint, `mypy --strict`, tests, determinism check), `CLAUDE.md` | conventions agents must follow |
| `incal.ir`: nodes, paths, printer (LaTeX + text), basic matcher | [03](03-math-core-ir.md) |
| `incal.core`: rule registry, goal rules, strategy combinators, simple best-first search, step-tree schema | [05](05-step-engine.md) |
| `incal.verify` v1: exact-rational and high-precision sampling | [07](07-verification-and-quality.md) |
| `incal.oracle.sympy_adapter` (pinned SymPy ≥ 1.15) | readability normalizations |
| `incal.present` + Fluent messages (English) | |
| `incal.report` static HTML report with diff mode; `incal` CLI; corpus runner; golden-file workflow | the review tools come **first** |

Exit criteria

- A hand-written derivative rule set (power, sum, constant multiple) runs end
  to end: LaTeX → steps → verified → HTML report.
- The verifier catches 100% of a set of deliberately wrong steps.
- CI proves determinism (two runs, byte-identical output).

## Phase 1 — Parser, derivatives, algebra core (≈ 6–8 weeks)

| Deliverable | Agent-parallel work packages |
|---|---|
| LaTeX parser v1: normalizer, tokenizer, Pratt parser, every row of the ambiguity table, errors | one package per ambiguity group; differential tests against SymPy's parsers |
| Derivative solver: all rules, higher order, at a point, tangent/normal, implicit, logarithmic, partial | one package per rule group + corpus of 500 problems |
| Algebra sub-steps: fractions, like terms, distribution, exponent/log rules, basic factoring, target-directed "Simplify" | one package per rule group |
| `incal_service`: FastAPI, worker pool with limits, SQLite cache and unsolved log | small |

Exit criteria: ≥ 98% full steps on the 500-problem derivative corpus; 0
verification failures; p95 < 2 s; developer review of 50 rendered solutions.

## Phase 2 — Integrals and the oracle portfolio (≈ 10–12 weeks)

| Deliverable | Agent-parallel work packages |
|---|---|
| Adapter: SymPy `manualintegrate` rule tree → `incal` steps — **deferred**: it completes 5 of 123 sampled Rubi rows that the native rules miss, and 1 verifies ([13 §3.7](13-wolfram-alpha-parity.md#37-from-an-answer-to-steps)) | ≈ 60 rule classes → templates, in parallel |
| Native rules for the most used methods (substitution, parts, partial fractions) | per method |
| Definite and improper integrals with continuity/singularity checks, symmetry shortcuts, numeric fallback | |
| **Oracle portfolio v1** ([ADR-0012](adr/0012-oracle-portfolio.md)): FriCAS, Giac and Maxima adapters (warm subprocess pools, reader grammars, normalization), per-task verification, ranking, stop rule, `--complete` mode | one package per engine adapter; one for selection |
| **Rubi provider spike** — **done**: no provider at runtime for now ([ADR-0016](adr/0016-no-runtime-rubi-provider.md), [research/spikes/rubi](../research/spikes/rubi/README.md)) | three agents build the three candidates (Symja sidecar, `rubi-integrate`, own compiler prototype) in parallel against the same benchmark; the developer picks |

Exit criteria: ≥ 95% full steps on a ~1,000-problem textbook integral corpus;
measured coverage on a stratified Rubi-suite sample; 0 verification failures;
p95 < 4 s. Parity dashboard v1: verified-solve and optimal-form rates per
engine and for the portfolio on that sample.

**Status (2026-12-20): met.** Textbook corpus: 1,000 of 1,009 with full
steps (the other 9 are definite integrals with a verified answer), 0
verification failures, p95 3.2 s under load. Rubi sample: 691 of 1,200
verified (57.6%), 198 with full native steps
([dashboard v1](../research/parity/rubi_sample_v1.md)).

## Phase 2.5 — Groundwork for integration breadth (≈ 2–3 weeks)

Decided after the Rubi spike ([ADR-0016](adr/0016-no-runtime-rubi-provider.md)).
Each item is needed by any future Rubi provider and raises the portfolio's
answers now. Upper bounds are the dashboard v1 failures (of 509) that the
item alone blocks, or helps with.

| Deliverable | Failed rows it can fix |
|---|---|
| **Special functions in the IR**: elliptic integrals F, E, Π (incomplete and complete), ₂F₁, incomplete Γ(a, x), Eₙ, ψ; numeric evaluation, derivatives, LaTeX in and out; readers for FriCAS, Maxima, SymPy and Rubi's Mathematica answers | ≈ 45 from engine answers, and 321 Rubi answers become gradable |
| FriCAS's Weierstrass forms (`weierstrassPInverse`, `weierstrassZeta`): to the IR, or rewritten into elliptic integrals | 77 |
| **Real forms** for engine answers rejected as not real, as verified rewrites | 52 |
| **Maxima's sign questions** answered case by case, each case verified under its conditions ([ADR-0015](adr/0015-answers-under-parameter-conditions.md)) | 61 |
| Verifier: enough sample points where the integrand is real only on a narrow set | 30 |

Exit criteria: dashboard v2 on the same sample with no row lost; 0
verification failures on every corpus; latency budget unchanged.

Status (2026-12-20): special functions in the IR, real forms, Maxima's sign
questions as cases and narrow-domain sampling are done (P2.5a–d);
FriCAS's Weierstrass forms (P2.5e) remain. Dashboard v2
([rubi_sample_v2.md](../research/parity/rubi_sample_v2.md)): 748 of 1,200
verified (62.3%, 691 in v1), 201 with full native steps (198), no row
lost; Rubi's answer is gradable on 1,105 rows (879). 0 verification
failures on every corpus; latency budget unchanged.

## Phase 3 — Limits (≈ 6–8 weeks) → v1.0

Native limit solver ([06 §3](06-solvers-by-domain.md)): substitution,
factor/cancel, conjugates, dominant terms, standard limits, indeterminate
powers, L'Hôpital with guards, series, squeeze, one-sided limits, sequences.

| Work package | Deliverable |
|---|---|
| P3.0 Contracts | `\lim` problems routed end to end (task `limit`, [04 §4.3](04-latex-input.md)): the existing limit layer's steps, else SymPy's value; every value checked against the limit evaluated numerically, never against SymPy's own evaluation of it |
| P3.1 Corpus | ≈ 500 textbook-style limits with oracle answers (`tests/corpora/limits_v1.toml`), by category of [06 §3](06-solvers-by-domain.md) |
| P3.2 Portfolio | Giac, Maxima and FriCAS limits next to SymPy; a value is shown when the numeric check passes, or when it cannot decide and two engines agree |
| P3.3 Algebraic methods | 0/0 by factoring and cancelling, conjugates, dominant terms at `±∞`, common denominators for `∞ − ∞` |
| P3.4 Standard limits | `\frac{\sin u}{u}`, `\frac{1-\cos u}{u^2}`, `\frac{e^u-1}{u}`, `\frac{\ln(1+u)}{u}`, `(1+\frac{k}{u})^u` with a substitution `u = g(x)`; indeterminate powers through `e^{g\ln f}` |
| P3.5 L'Hôpital and series | L'Hôpital with its guards (each application checked: 0/0 or ∞/∞, derivatives exist, loop and growth stops); Taylor series (P3.5d) where L'Hôpital's rule would be needed twice or more, or finds nothing |
| P3.6 One-sided limits and "does not exist" | both one-sided limits for `\|x\|`, piecewise forms and jumps; "does not exist" as an answer with its reason; squeeze for bounded × vanishing |
| P3.7 Sequences | integer `n`: `\sqrt[n]{n} → 1`, geometric sequences, the growth hierarchy, sequences that differ from the function's limit |
| P3.8 Parameters | limits with symbols other than the variable (`\frac{\sin ax}{x}`, `x \to a`, difference quotients in `h`): no sign guessed, nothing divided by a parameter; L'Hôpital's rule, factor and cancel with parameters in the coefficients and the point |

Status (2026-12-21): P3.0 and P3.1 done (531 limits in
`tests/corpora/limits_v1.toml`, every answer from the oracles, [limits_v1.md](../engine/tests/corpora/limits_v1.md));
P3.3 has its four methods (factor and cancel, conjugate, highest power, common
denominator; [06 §3](06-solvers-by-domain.md)). Baseline on the corpus:
220 full steps (41%), 292 answer only, 19 unsolved (18 of them one-sided
limits and "does not exist"); 0 verification failures. P3.4 in progress:
the standard limits, two-sided limits from matching one-sided steps, and
`f^g = e^{g \ln f}` bring the corpus to 339 full steps (64%), 173 answer
only, 19 unsolved, 0 verification failures, no row worse; trig standard
limits 30 of 42, exp/log 25 of 32, indeterminate powers 25 of 35 (all 0
before). P3.5 in progress: L'Hôpital's rule (form and `g' ≠ 0` checked,
the derivatives as subproblems), `\cosh u - 1` and `\operatorname{arsinh} u`
in the table and a general split bring the corpus to 409 full steps (77%),
103 answer only, 19 unsolved, 0 verification failures, no row worse;
L'Hôpital 26 of 30 (11 before), series 18 of 24 (0 before), trig 37 of 42,
exp/log 31 of 32. P3.5b: rewrites for `0 · ∞` and `∞ - ∞` (a product
as one quotient, sines and cosines for `\tan`, `\cot`, `\sec`, `\csc`,
one fraction of non-rational quotients, logarithms combined, the dominant
term factored out, roots with a variable index as powers) bring the corpus
to 448 full steps (84%), 64 answer only, 19 unsolved, 0 verification
failures, no row worse; products and differences 26 of 30 (10 before),
indeterminate powers 31 of 35, sequences 23 of 30. P3.6 in progress:
absolute values written without bars on one side, `\sqrt{u^2} = |u|`, both
one-sided limits compared ("does not exist" when they differ), oscillation
shown by two sequences of points that the verifier evaluates, and SymPy's
"no limit" as a confirmation (never against steps that find a value) bring
the corpus to 470 full steps (88.5%), 61 answer only, 0 unsolved, 0
verification failures, no row worse; one-sided 30 of 32 (9 before),
infinite 21 of 21. P3.5c: exponentials with other bases (an exact rate
`q + Σ k_p \ln p` in the growth order, and a quotient divided by its
dominant exponential, `\frac{3^x + 2^x}{3^x - 2^x}`) bring the corpus to
480 full steps (**90.4%**, the exit target), 51 answer only, 0 unsolved,
0 verification failures, no row worse; growth 23 of 25, sequences 27 of
30, indeterminate powers 33 of 35. P3.2 done: limit values come from the
oracle portfolio (SymPy first, then Giac, Maxima and FriCAS;
[13 §3.8](13-wolfram-alpha-parity.md)). A value is used when the numeric
check passes, or when it cannot decide and two engines agree with no
engine against (the solution then names them, and its check stays
"unknown"). On the corpus: no row worse and no answer changed; the two
answer-only rows that the numeric check cannot decide (`grow022`,
`ser004`) are now confirmed by Giac, Maxima and FriCAS. With SymPy left
out, the engines give the same value on every row except one "does not
exist". P3.8: limits with parameters (never divided by, their sign never
guessed; L'Hôpital's rule, and factor and cancel over polynomials with
parameters in the coefficients and the point) bring the corpus to 495 full
steps (**93.2%**), 36 answer only, 0 unsolved, 0 verification failures,
no row worse; parameters 15 of 16 (0 before; `\frac{\sin ax}{\sin bx}`
needs the condition `b ≠ 0`). P3.5d: Taylor series with exact rational
coefficients and a tracked order (one step that shows the expansions and
the leading terms; [06 §3](06-solvers-by-domain.md)), used where nothing
else finds the limit or where L'Hôpital's rule would be applied twice or
more, bring the corpus to 509 full steps (**95.9%**), 22 answer only, 0
unsolved, 0 verification failures, no row worse and no answer changed; 39
rows use series (25 of them replace two or three L'Hôpital steps); series
22 of 24 (`e` in a coefficient is refused), products and differences 30 of
30, radicals at `±∞` 27 of 30, trig 42 of 42. SymPy 1.14's limit is wrong
for `\frac{\coth x - 1/x}{x}` and `\frac{x \operatorname{csch} x - 1}{x^2}` (`-∞`; its own
series, Giac and mpmath give `\frac{1}{3}` and `-\frac{1}{6}`): the numeric
check turns that value down and the series give the steps. Review: 50
solutions drawn with a fixed seed (12 derivatives, 25 integrals, 13 limits;
49 with full steps, 1 answer only) wait for the developer's ratings
([reviews/phase3-exit-review.md](reviews/phase3-exit-review.md); the packet
comes from `engine/tools/review_packet.py`).

v1.0 hardening (2026-12-21). The limit corpus is a CI gate (job `limits`): the
509 problems with full steps keep them (`expect_status`), no verification
fails, every answer is shown equal to the corpus reference by the verifier
(`incal corpus run --check-answers`: 501 identical, 11 equal in another form
such as `\frac{1}{e}` for `e^{-1}`, 19 "does not exist"), p95 stays under 2 s
(0.69 s measured; requirement N3 allows 4 s), and the native solutions are the
same under two hash seeds. Limit steps state conditions on parameters (H4,
docs/06 §3): dividing by a limit that holds parameters needs it not to be 0,
so `\lim_{x\to 0}\frac{\sin ax}{\sin bx} = \frac{a}{b}` now has full steps for
`b ≠ 0` (510 full steps; no other solution of the limit corpus or of the
definite integrals changed). The public input path is fuzzed (H2,
`engine/tools/fuzz_input.py`: random token runs, mutated corpus problems and
inputs at the edges of the limits). The first run, 3000 inputs parsed and 1500
solved, found no parser failure but 19 solver crashes or timeouts (7 groups by
exception and place). Their causes: dense polynomials of degree `10^{100}`,
power towers at sample points, `e^{Nx}` as a power of `e^x` for a 100-digit
`N`, square parts of 32-digit numbers by trial division, `2^{depth}`
normalizations of nested functions, a 5000th derivative, integers too long to
print. Each has a bound now (docs/04 §5.1): at most 100 digits in a number, 64
levels of nesting, derivatives up to order 10, polynomial degrees up to 1000,
and numeric checks that refuse astronomically large values; recursion or
memory exhaustion in a solver gives `unsolved` instead of an exception, and
every failure document carries a stable `error_key`. No solution of the
derivative, integral or limit corpora changed (the two Phase 0 golden failure
documents gained their `error_key`). A second fuzz run with the same seed
found no crash; 4 inputs still take over 30 s, of three slow shapes that the
service's time limit bounds (docs/04 §5.1). The service runs end to end with
the real engine and the answer engines (H3, `service/tests/test_engines.py`;
the CI job `service` installs FriCAS, Giac and Maxima): it hands over the
engine's documents unchanged (integrals, limits, failures with their
`error_key`), and the answer engines answer under the workers' 1 GB memory
cap. Three faults were found and fixed: a worker killed at its time limit left
its answer engines computing unattended (FriCAS was seen at 1.4 GB, 50 s after
its worker was gone; a worker is now killed together with the processes it
started); the engine's `work_units` leaked into every answer and into the
cache (now sent only with the timings); and `/v1/version` listed SymPy alone
(the workers now report every engine with its version). CI found a fourth on
Ubuntu 26.04: its FriCAS (1.3.12, built with GCL 2.7) reserves 6.5 GB of
address space at start-up and aborts under the engines' 2 GiB address-space
limit, so it was silently left out. FriCAS's 2 GiB now hold its process
group's resident memory (measured every 0.2 s while it works), and CI runs the
live engine tests on Ubuntu 24.04 and 26.04. The numeric limit
check no longer trusts one evaluation per stage (H5, docs/07 §1.4): each stage
is evaluated with 2 and 4 extra digits per digit of `10^{2^k}`, doubling up to
32 until two evaluations agree, and an exact 0, or no value at all, counts only
at the most digits (it is what `1 + t^8` leaves once rounded to 1, and what
dividing by that gives). One evaluation with 3 extra digits gave no value for
`\frac{\cos x - 1 + x^2/2}{x^4}` (`ser004`, the only limit with full steps
whose check was "unknown"; now numeric) and a wrong value near 0 for
`\frac{(1+t^8)-1}{t^8}`, `\frac{\sin(\tan t)-\tan(\sin t)}{t^7}`,
`\frac{t^4}{\cos t-1+t^2/2}` (24) and `t^2(\sqrt{t^4+1}-t^2)` at `∞`, so it
could have passed a wrong answer 0 (`engine/tests/unit/test_improper.py`). On
the limit corpus only `ser004` changed and no integral solution changed; the
limit corpus run takes about 10% longer (27 s against 24 s on 4 workers; p50
85 → 103 ms, p95 0.71 s as before). The v1 contract is frozen (H6, docs/09
§1.3): the OpenAPI document and the JSON Schema of `incal.solution/1` are
committed in `service/contract/` and compared with the code by tests; every
document the engine produces (all statuses, every optional part, with and
without timings) is checked key by key against the same types; the rules of
what v1 may still change are written down, and `CHANGELOG.md` lists the
contract and the 1.0 candidate. Freezing found two inconsistencies, both
fixed: a failure document had no `timings_ms` even when asked for (every
document has them now), and docs/09 described an events endpoint and a
response that did not exist (it now shows a real document). Release steps,
once the review passes: version 1.0.0 in `engine/` and `service/`, the
contract regenerated (its `info.version`), golden files and changelog
updated, tag `v1.0.0`.

Exit criteria: ≥ 90% full steps on a 500-problem limit corpus; 0 verification
failures; the developer (optionally with a teacher) rates 50 random calculus
solutions ≥ 4/5. **v1.0: public API for derivatives, integrals and limits.**

## Phase 4 — Equations, functions, optimization (≈ 10 weeks)

Equations of all kinds, inequalities, systems; function analysis (domain,
range, parity, period, asymptotes, extrema, concavity); applications of
derivatives and integrals (area, volume, arc length); optimization in one and
several variables, including constrained optimization with Lagrange
multipliers; named numerical methods (Newton, bisection, secant, fixed
point) with iteration tables; trig identity proofs.

The phase is developed on the branch `phase-4`, cut from the v1.0 release
candidate ([12 §2](12-development-workflow.md)); it is merged into `main`
after `v1.0.0` is tagged. Its semantics are in
[ADR-0017](adr/0017-equations-and-solution-sets.md): a step on equations
keeps the same real solutions, and the verifier checks that by
certificates. The work packages, in order:

| Package | Content | Status |
|---|---|---|
| P4.0 | Contracts: statements and sets in the IR (`And`, `Or`, `In`, `FiniteSet`, `Interval`, `Union`, `ℝ`, `ℤ`), the `solve` task, the answer format, the same-solutions verifier with its certificates, an exact Sturm sequence; linear equations with steps; SymPy's real solutions (`answer_only`) where no method applies | done |
| P4.1 | Polynomial equations: pure powers and roots; factoring (common power, product and sum, the AC method, rational roots and division, quadratics in `x^2`), the zero product, the quadratic formula (also in `x^2`). Not yet: products of quadratics without rational roots, completing the square | done |
| P4.2 | Equation corpus v1 with oracle expectations, a CI gate (0 failed, 0 unknown steps) | done |
| P4.3 | Rational, radical and absolute-value equations: domains stated, squaring with its condition, candidates checked. Not yet: two roots that are not alone on the two sides (squaring twice), answers such as `x ≠ 1` (sets, P4.6) | done |
| P4.4 | Exponential and logarithmic equations: injective functions, the domain of logarithms. Not yet: two bases that are not powers of one number (`2^x = 3^{x+1}`), logarithms to different bases, `a^x + a^{-x}`, a coefficient that is not whole (`\frac{1}{2}\ln x`) | done |
| P4.5 | Trigonometric equations: general solutions with `k ∈ ℤ` from the unit circle, the reciprocal functions, a linear argument, polynomials in one function, common factors, homogeneous equations, the Pythagorean identity, double angles; families combined or tidied at the end. Not yet: `a\sin x + b\cos x = c`, `\sin A = \sin B`, sums to products, `\tan` next to `\sin` or `\cos`; solutions in an interval (with systems, P4.7) | done |
| P4.6 | Inequalities: the parser's `<`, `\le`, `\ne`, chained; answers as intervals (the inequality form as an alternate form); linear inequalities and chains, sign charts of polynomials and fractions, absolute values, roots, powers and logarithms; the sign certificate. Not yet: an irrational coefficient of the unknown (`x\sqrt{2} > 2`), periodic inequalities, two logarithms or powers of different bases, a fraction whose numerator is 0 (`\frac{x}{x} \ge 1`) | done |
| P4.7 | Systems (`cases`, `array`, `aligned`, comma lists): two linear equations by substitution (a coefficient ±1) or elimination, more by rows with back substitution, free unknowns stated; two nonlinear equations by substitution with cases, or by eliminating proportional squares; several equations in one unknown; the system certificates; since P4.7e also real-number coefficients, three or more equations by substitution in turn, dividing by an unknown that cannot be 0 (`xy = 4`), a homogeneous quadratic factored, and unknowns in denominators. Not yet: systems where no unknown can be isolated or eliminated (`x^2+y^2=2, x^3+y^3=2`), a homogeneous quadratic with irrational factors next to a nonlinear equation, underdetermined nonlinear systems with several cases, systems with inequalities | done |
| P4.8 | Parameters (ADR-0015): the unknown after a comma, the main case with its conditions, for linear and quadratic equations, linear inequalities and systems; numerical roots with a "may be incomplete" flag (Sturm's theorem for polynomials, interval arithmetic in `[-20, 20]` otherwise); the named methods `newton`, `secant`, `fixed_point`, `bisection` with an iteration table. Not yet: the excluded cases of a parameter solved (`a = 0`), parameters in other equations (radicals, logarithms, trigonometry), complex roots, a method on a root of even multiplicity, other methods | done |
| P4.9 | Function analysis, applications of derivatives and integrals, optimization, trig identity proofs ([ADR-0018](adr/0018-function-analysis-optimization-applications.md)): a task per property (domain, range, intercepts, parity, period, asymptotes, critical points, monotonicity, local extrema, concavity, inflection points); maximum and minimum on an interval, on the domain, in several variables and under equality constraints (Lagrange multipliers); area, volume by disks, washers and shells, arc length, a decimal when an integral has no closed form; trigonometric identity proofs with an exact certificate, counterexamples for false ones; four corpora with SymPy references checked claim by claim. Not yet: an overview of all properties in one answer, parameters, three variables, inequality constraints, parametric and polar curves, hyperbolic and logarithmic identities, `|\sin x|`'s period with steps | done |

P4.2 (2026-12-21): the equation corpus v1 (`tests/corpora/equations_v1.toml`,
331 equations in one unknown, [equations_v1.md](../engine/tests/corpora/equations_v1.md))
stores the real solutions of every problem: SymPy's set, accepted by incal's
verifier and confirmed by Giac (328) or by incal's certificates (256). The CI
job `equations` runs it with `--check-answers --no-unknown-steps`: 246 full
steps (each a `full_steps` gate), 85 answers only, 0 failed verifications,
0 unchecked steps, every answer equal to its reference set, p95 26 ms, the
same native solutions under two hash seeds; it also re-verifies the stored
sets (`tools/equation_corpus_check.py --check`). The 85 answers only are the
rational, radical, absolute-value, exponential and logarithmic equations
(P4.3, P4.4), linear equations with irrational coefficients, quadratics in
`x^3` and polynomials without a rational root. Making the corpus showed that
SymPy's real solutions of `\ln x+\ln(x-1)=\ln 6` include −2, outside the
domain; the verifier refuses that set, and the pipeline does not show it.

P4.3 (2026-12-21): rational, radical and absolute-value equations with
steps. A rational equation states where it is defined (`x ≠ a` for the zeros
of the denominators), is multiplied by the least common denominator, solved,
and its candidates are checked against the exclusions. A root is isolated
and raised to its index, keeping `B ≥ 0` for an even root; an absolute value
is isolated and split into its two cases, keeping `B ≥ 0`. The steps on
`E and C` carry the condition along; the last step keeps the candidates
that satisfy it. New certificates: times a polynomial with no zero on the
domain, raised to a power, absolute value split, no solution in a part
(`incal.verify.relations`). The equation corpus now has 293 full steps (all
47 new ones gated) and 38 answers only, with 0 failed or unchecked steps and
p95 38 ms; the one radical equation left is `\sqrt{x}+\sqrt{x-5}=5`.
Fixed on the way: polynomial methods read `\frac{x}{x}` as 1 and
`\sqrt{x}\sqrt{x}` as `x`, forgetting where they are undefined (`\frac{x}{x}=1`
was answered "every real number"); the "every real number" certificate now
fails for an equation undefined somewhere, and the answer check drops a
value of SymPy's where the equation is undefined (so `\ln x+\ln(x-1)=\ln 6`
is answered `x = 3`).

P4.4 (2026-12-21): exponential and logarithmic equations with steps. A
power of a base `a > 0`, `a ≠ 1` takes each positive value once: equal
powers of one base (or of a common base, `4^x = 2^{x+3}`) have equal
exponents; a power equal to a number is written as a power of the base when
it is one (`2^x = 32`, `2^x = \sqrt{2}`), else solved by a logarithm
(`x = \log_2 3`), and has no solution for a number that is not positive; a
polynomial in one power (`9^x - 4\cdot 3^x + 3 = 0`, `2^{x+1} + 2^x = 12`)
is written in that power, collected, and factored. A logarithm takes each
value once on the positive numbers: `\log_a u = k` gives `u = a^k` (no
condition: `a^k > 0`); `\log_a u = \log_a w` gives `u = w`, keeping `u > 0`;
sums of logarithms to one base with whole coefficients state where each one
is defined, are combined into one logarithm on each side (the product and
power rules hold there; a number is written as a logarithm), and their
candidates are checked; a polynomial in one logarithm is solved for it by
the polynomial methods, then for `x`. New certificates: exponentials,
logarithms, both sides defined where the stated conditions hold, and "in
terms of one expression" (two statements that depend on `x` only through
one `t(x)` and have the same solutions as statements in `t`). The equation
corpus now has 321 full steps (all 28 exponential and logarithmic problems
gated) and 10 answers only, with 0 failed or unchecked steps and p95 34 ms.

P4.5 (2026-12-21): trigonometric equations with steps. `f(u) = c` for
`\sin`, `\cos`, `\tan` is read on the unit circle: the angles in one turn
(from the table of special values, else `\arcsin`, `\arccos`, `\arctan`)
plus a whole number of periods, or no solution when `c` is out of range;
`\sec`, `\csc`, `\cot` become the function they invert. A linear argument
is solved for `x` family by family (`-k` written as `k`). Other equations
are brought to that form: a polynomial in one function is solved for it
(the substitution of P4.4), a common factor is taken out, a homogeneous
equation in `\sin u` and `\cos u` is divided by a power of `\cos u` (which
is not 0 at any solution), even powers of one function are rewritten by
`\sin^2 u + \cos^2 u = 1`, and a double angle by its formula. At the end,
families that repeat sooner are combined (`\sin x\cos x = 0` gives
`x = \frac{\pi k}{2}`), else each first angle is put between 0 and the
period and the families are listed in order. Semantics (ADR-0017 §3,
clarified): a statement with `k` is solved by `x` when it holds for some
integer `k`. New certificates: general solution, reciprocal function,
division by a power of the cosine, families by residues. A trigonometric
corpus ([equations_trig_v1.md](../engine/tests/corpora/equations_trig_v1.md),
92 equations, references as families from SymPy confirmed by Giac with
`all_trig_solutions`) has 87 full steps, all gated, and 5 answers only
(the "not yet" list), with 0 failed or unchecked steps and p95 under 0.4 s;
the equation corpus v1 is unchanged. Making it showed that SymPy 1.14
evaluates `\tan\left(\frac{3\pi}{4} + \pi k\right)` to 1 for an integer `k`
(the 50-digit check caught it; the oracle adapter now gives SymPy
`\frac{\sin u}{\cos u}` there), and that a power after a substitution
printed as `(\cos x)^{2}`.
Fixed on the way: `1x + 0 = 27` counted as solved (no step wrote `x = 27`);
the SymPy answer check of logarithms to a base other than `e` (SymPy leaves
`\log_2 x+\log_2(x-2)=3` unsolved; the equation times `\ln 2` is now
tried); and the numerical identity check, which found no sample point under
a condition such as `x > 4`, now also draws from wider ranges when the usual
points are not enough.

P4.6 (2026-12-21): inequalities with steps. The parser reads `<`, `>`,
`\le`, `\ge`, `\ne` and chains (`-3 < 2x + 1 \le 7`); the answer is a set
in interval notation (`x \in \left(-\infty, 1\right] \cup
\left[5, \infty\right)`), with the inequality form as an alternate form,
and SymPy's set (without the numbers where the inequality is undefined,
taken from the problem as written) is the `answer_only` fallback. Methods:
linear inequalities (dividing by a negative number turns the sign
around) and chains on all three parts; a sign chart for polynomials and
fractions (everything moved to one side, a common denominator that is not
multiplied away, factors, zeros, one test number in each interval, the
irrational zeros found by their own equation steps); an absolute value
between or outside a bound (both sides squared when both are absolute
values); a root raised to its index (for an even root only where it is
defined, and with the sign of the other side in two cases); powers and
logarithms taken off both sides (turned around for a base below 1, the
logarithm's argument kept positive); `and`/`or` solved part by part, then
intersected or joined. Certificates (ADR-0017 §3): the sign certificate
(statements on the signs of rational functions decided exactly, cell by
cell), "without a monotone function" (a power, logarithm, root or absolute
value taken off an inequality), and "inequalities scaled". An inequality
corpus ([inequalities_v1.md](../engine/tests/corpora/inequalities_v1.md),
175 inequalities, references from SymPy confirmed by the certificate (170)
or Giac (170)) has 174 full steps, all gated, and 1 answer only, with 0
failed or unchecked steps and p95 26 ms; the equation corpora are unchanged.
Making it showed that Giac answers `[]` for `x \ne 3` (so it is not asked
about `≠`) and that SymPy leaves two logarithms to base 2 unsolved.

P4.7 (2026-12-21): systems of equations with steps. The parser reads a
system written as `\begin{cases}`, `array` with `\left\{ … \right.`,
`aligned`, `gathered` and their relatives, or as equations separated by
commas; its unknowns are its letters in alphabetical order. The answer is
`x = 3 \text{ and } y = 2`, an "or" of such solutions, `x = 2 - y
\text{ and } y \in \mathbb{R}` (the later unknowns free, as in row
reduction), or `\left(x, y\right) \in \varnothing`, with the points as
the alternate form; SymPy's solutions (`linsolve`, else `solve` over real
symbols) are the `answer_only` fallback. Methods, the teacher's pick
confirmed by the product owner: two linear equations by substitution when
an unknown has the coefficient 1 or −1, otherwise by elimination with the
smallest whole-number multipliers; three or more (or a different number of
equations and unknowns) by rows (`R_2 \to R_2 - 2R_1`, whole numbers, a
common factor divided out, `0 = 0` dropped, `0 = c` ends with no solution),
then back substitution; two nonlinear equations by substitution (one case
for each value of the unknown found first, cases without a solution
dropped) or, when the squares of an unknown are proportional, by
eliminating them; several equations in one unknown by their common
solutions. Each step highlights the equations it changes. Certificates
(ADR-0017 §6): one unknown, item by item, exact linear row spaces,
substitution, combination of equations, cases. A system corpus
([systems_v1.md](../engine/tests/corpora/systems_v1.md), 174 systems,
references from SymPy confirmed by the certificate (122) and Giac (174))
has 165 full steps, all gated, and 9 answers only (the "not yet" list),
with 0 failed or unchecked steps and p95 39 ms; the equation and
inequality corpora are unchanged. Making it showed that Giac answers
`x^2+y^2=2, x^3+y^3=2` with floating-point numbers (the problem was
dropped).

P4.7e (2026-12-22): the 9 systems that P4.7 answered only now have
verified steps. A linear equation whose numbers are real (`\pi`,
`\sqrt{2}`) is solved like one with rational numbers, and a root left in
a denominator is rationalized. Three or more equations that are not all
linear are solved by substitution in turn: an unknown at a time, the
values worked out, an equation with no unknown left checked. `xy = 4` is
solved for `x` by dividing by `y`, which cannot be 0 because `y = 0`
would give `0 = 4`. A homogeneous quadratic (`x^2-3xy+2y^2=0`) is
factored, `(x - y)(x - 2y) = 0`, and each factor gives a case. Unknowns
in denominators (`\frac{1}{x}+\frac{1}{y}=5`) are eliminated as in a
linear system. New certificates: division by `c w^k` when the equation
is false at `w = 0`, the zero product in several unknowns, a combination
of equations on an unchanged domain, and an equation dropped once it
holds. The system corpus has 174 full steps, all gated, with 0 failed or
unchecked steps and p95 73 ms. The equation corpus gains 3 (`lin029`,
`lin030`, `lin041`: 324 full steps, 7 answers only). The trigonometric
equation and inequality corpora are unchanged.

P4.8 (2026-12-22): parameters, numerical roots and named numerical
methods (ADR-0017 §7–§9; the product choices of 2026-12-21 and
2026-12-22). **Numerical roots** (P4.8a) are the last method for an
equation that the exact methods and SymPy leave unsolved: Sturm's theorem
counts and isolates the real roots of a polynomial, halved exactly; other
equations are searched by interval arithmetic in `-20 \le x \le 20`, and
the answer says when it may miss solutions outside (`complete: false`).
Each value `x \approx 1.1673` is certified on its own: exactly one root
within half a unit of the last digit, and no other root. **Parameters**
(P4.8b): the unknown is the letter after a comma (`A=\pi r^2,\ r`), else
`x`, `y`, `z`, `w`, `t`; the other letters are real parameters. Linear and
quadratic equations, linear inequalities and systems are solved in the
main case: each step states the condition it needs (`a \ne 0`,
`A \ge 0`), the answer lists them, and a note names the case left out.
New certificates are exact identities in the unknown and the parameters,
with signs read from the conditions; `tests/unit/test_parameters.py`
compares 47 answers with SymPy at sampled parameter values and shows that
each condition is needed. **Named methods** (P4.8c): the tasks `newton`,
`secant`, `fixed_point` and `bisection` (`x^3-2x-5=0,\ x_0=2`;
`2 \le x \le 3`; `n=4`), each iteration a step the verifier recomputes,
then a table; without `n` the method runs until 6 decimal places agree and
the root is certified as above. A numerical corpus
([numeric_v1.md](../engine/tests/corpora/numeric_v1.md), 72 problems: 28
with task `solve`, 44 with a method) stores the real roots to 40 digits
(SymPy's `real_roots`, or an mpmath sign scan confirmed by SymPy's
`nsolve`) and the `n`-th values (SymPy): 72 full steps, all gated, every
answer matching the references, 0 failed or unchecked steps, p95 332 ms.
The equation, trigonometric equation, inequality and system corpora are
unchanged. Making it showed a precision bug in the reference tool itself
(polynomial roots read at 15 digits), which the corpus test caught.

P4.9 (2026-12-23): function analysis, optimization, applications of
integrals and trigonometric identity proofs
([ADR-0018](adr/0018-function-analysis-optimization-applications.md); the
product choices of 2026-12-22). **Analysis** (P4.9b, P4.9c): eleven tasks,
one per property, each answered with claims (`\text{increasing on } …`)
that the verifier certifies from facts it computes itself: the domain, the
derivatives and their sign charts, limits for asymptotes. **Optimization**
(P4.9d): the closed-interval method in one variable; critical points, the
second-derivative test and global certificates in several; Lagrange
multipliers under equality constraints, with the system solved by cases.
**Applications** (P4.9e): the region from its curves and bounds, area,
volume about any line by washers or shells, arc length, each integral by
incal's own rules, or a decimal when none has a closed form. **Identities**
(P4.9f): the more complicated side rewritten into the other with named
identities, both sides to one form, or the difference of the sides brought
to 0; an exact certificate (rational functions of `\tan\frac{w}{2}`), and a
counterexample for a false identity. **Corpora** (P4.9g): four corpora
written in-house ([analysis_v1.md](../engine/tests/corpora/analysis_v1.md),
142 problems; [optimization_v1.md](../engine/tests/corpora/optimization_v1.md),
36; [applications_v1.md](../engine/tests/corpora/applications_v1.md), 37;
[identities_v1.md](../engine/tests/corpora/identities_v1.md), 38), their
references from SymPy alone (`tools/analysis_corpus_check.py`, confirmed by
numbers at 50 digits), checked by `--check-answers` claim by claim and by
mathematics (`incal.corpus_claims`). The CI job `analysis` runs them: 253
full steps, all gated, 0 failed or unchecked steps, every answer equal to
its reference, p95 at most 780 ms (1486 ms for the applications), the same
under two hash seeds and without the answer engines. The older corpora are
unchanged. Making the corpora showed where SymPy's answers are not the
ADR's: the period of `\sin^2 x` (SymPy: `2\pi`), the domain of `x^{2/3}`
(SymPy: ℝ); the tool corrects the first and refuses the second.

## Phase 5 — Series, sums, recurrences, ODEs, transforms (≈ 12 weeks)

Taylor, Laurent, Puiseux and asymptotic series; convergence tests; finite and
infinite sums and products (telescoping, known series, Gosper/Zeilberger
through the portfolio); recurrences and generating functions; first- and
second-order ODEs, initial-value problems, numeric ODE methods (Euler,
Runge–Kutta); Laplace, Fourier, Mellin and Z
transforms and inverses; Fourier series. (Compiled Rubi rules are not part
of it: the Phase 2 spike did not choose that route,
[ADR-0016](adr/0016-no-runtime-rubi-provider.md).)

The phase is developed on the branch `phase-5`, cut from `main` after the
merge of Phase 4. The order is the product owner's choice of 2026-12-23:
sums and series ([ADR-0019](adr/0019-sums-and-series.md)), then ODEs, then
transforms. ODEs and transforms start with their own contracts and product
questions. The work packages, in order:

| Package | Content | Status |
|---|---|---|
| P5.0 | Contracts for sums and series: ADR-0019; `Sum`, `Product`, factorials and binomials in the IR, the parser, the printers and the SymPy adapter; the tasks `convergence`, `taylor` and `series` and their inputs | done (2026-12-23) |
| P5.1 | Values of factorials and binomials (`3! = 6`); finite sums and products: linearity, the power-sum formulas, geometric sums, telescoping with partial fractions, `k \cdot k!`; the induction certificate; then products, the binomial theorem, sums of sines and cosines, absolute values, sums from `-n` to `n`, parts of a row of binomials (of 106 textbook problems 92 have full steps, one has a term without a value, 9 have no elementary closed form and 4 were left, see P5.7; values from the engines were measured and not built, [ADR-0019](adr/0019-sums-and-series.md) §7) | done (2026-12-23) |
| P5.2 | Convergence of series of numbers: the tests of ADR-0019 §6 with their certificates, absolute and conditional; limits of sequences over the whole numbers, also those that do not exist (`(-1)^n`). 371 textbook series with references from SymPy, checked bounds or textbook theorems all have full steps with the same verdict; of 80 more, collected as a test, one has a second letter (P5.4) and one is ambiguous. What is not decided is listed in [ADR-0019](adr/0019-sums-and-series.md) (Consequences) | done (2026-12-23) |
| P5.3 | Values of infinite sums and products: geometric, telescoping, known series (`e`, `\ln 2`, `\frac{\pi^2}{6}`, `\coth`, `\binom{2n}{n}`, Fourier), Euler's products; proven enclosures, which confirm the values and give a decimal next to the verdict where no value is known. 335 textbook sums and products have the value that SymPy and mpmath find. Values from the engines were measured and not built ([ADR-0019](adr/0019-sums-and-series.md) §7) | done (2026-12-23) |
| P5.4 | Power series: for which numbers they converge, with the radius of convergence and each end decided on its own; also in powers of `\ln x`, `\frac{1}{x}` or `x^2 - 1`, and with other letters (`\sum \frac{(x-a)^n}{b^n}`); their sums as functions (`\sum \frac{x^n}{n} = -\ln(1-x)` for `-1 \le x < 1`), checked with proven enclosures all over the interval. 82 textbook series agree with SymPy and mpmath: whether they converge at 1,029 single numbers, and their sums at 345. Also a letter in an exponent: `\sum \frac{1}{n^p}` converges for `p > 1`, `\sum \frac{1}{n^p (\ln n)^2}` for `p \ge 1` (29 more series, 203 numbers). What is not solved is listed in [ADR-0019](adr/0019-sums-and-series.md) (Consequences) | done (2026-12-23) |
| P5.5 | `taylor`: series with their general term and the numbers for which they are the function, each end decided on its own, about any centre; polynomials of a degree up to 20, from the derivatives, a known series, a long division or the parts of the function. 333 textbook functions agree with coefficients from mpmath and SymPy, and at single numbers with where the series holds. In more than 800 random problems no answer was wrong; those left without one are long rational functions at centres such as `\frac{\pi}{4}`. What is not solved is listed in [ADR-0019](adr/0019-sums-and-series.md) (Consequences) | done (2026-12-24) |
| P5.6 | `series`: Laurent, Puiseux and asymptotic expansions, at a number, on one side of it, and at infinity: with the general term and the numbers for which it is the function when there is a simple one, else the first terms with `O(\ldots)`; the other side in a note; Stirling's series for `n!` and `\Gamma`, and `\operatorname{erf}`, `\operatorname{Ei}` and `\operatorname{li}` for large arguments. 484 textbook expansions agree with coefficients that mpmath finds from values of the function, and in more than 600 random problems no answer was wrong. The sets in the answers of `taylor` and `series` are now shown to be right on the whole of them. What is not solved is listed in [ADR-0019](adr/0019-sums-and-series.md) (Consequences) | done (2026-12-24) |
| P5.7 | Recurrences: linear with constant coefficients (characteristic equation), first order with any coefficients, those that a new sequence makes linear, several sequences, `T(n) = 2T(\frac{n}{2}) + n`, and `a_n` with constants when no first value is given; 116 textbook recurrences agree with their elements. `generating_function`: `G(x)`, where it converges, and `a_n` (65 textbook sequences). Zeilberger's algorithm, which proves sums of binomial coefficients by a recurrence (`\sum_{k=0}^{n} \binom{2k}{k}\binom{2n-2k}{n-k} = 4^n`), and gives the recurrence when there is no formula (`\sum \binom{n}{k}^3`): of 168 sums 151 are answered, 139 of them proven, and in about 1,900 random ones no value was wrong. What is not solved is listed in [ADR-0019](adr/0019-sums-and-series.md) (Consequences) | done (2026-12-24) |
| P5.8 | Corpora for sums, series, expansions and recurrences: 560 problems written by an agent that had not seen incal ([series_v1.md](../engine/tests/corpora/series_v1.md)), with references by SymPy and mpmath that CI computes again. The engine of P5.7 solved 537 of them with full steps, and no answer was wrong. New methods for what was left: exponents such as `n^2` and `n!`, one bound for every `x`, signs taken out of an angle or a logarithm, two sums in the other order, differences over a row of binomials, second-order recurrences with `n` in the coefficients. Now 555 are solved; the other 5 are known limits, listed there. The CI job `series` checks every answer, every step and that the results do not depend on the hash seed | done (2026-12-24) |
| P5.9 | Contracts for differential equations ([ADR-0020](adr/0020-differential-equations.md)), with the product owner's choices of 2026-12-24: a formula for `y` when it is simple, every solution in the answer, the first terms of a series and decimal values when there is no formula, two linear equations now and larger systems in Phase 6. The parser reads derivatives in every usual notation, differentials, starting values and systems; the router names what is not supported. The check of answers is built before the solvers: it finds the solutions that an answer leaves out. On 75 textbook equations SymPy's own answers have every solution for 40 and miss some for 21 | done (2026-12-24) |
| P5.10 | First-order equations: direct integration, separable, linear, exact, Bernoulli, homogeneous, substitutions, Riccati and Clairaut; the solutions that a method loses; starting values and the largest interval on which the answer holds; letters with their conditions. Every step is checked by what it says about the solutions; a test changes the steps on purpose, and none of the changed ones passes. 317 textbook equations have full steps and all solutions that were followed by numbers, and in 430 random equations no answer was wrong (49 had none). What is not solved is listed in [ADR-0020](adr/0020-differential-equations.md) (Consequences) | done (2026-12-24) |
| P5.11 | Equations of the second and higher order: linear ones with constant coefficients (characteristic equation, undetermined coefficients, variation of parameters), Cauchy–Euler, with one solution that is easy to see; equations that are a derivative as they stand, without `y` or without `x`; starting values and values at two places; letters with their conditions. 267 textbook equations have full steps and all solutions that were followed by numbers, and in 300 random equations no answer was wrong (33 had none). Random testing also found an incomplete answer that the check had accepted; the check is stricter now. What is not solved, such as eigenvalue problems, is listed in [ADR-0020](adr/0020-differential-equations.md) (Consequences) | done (2026-12-25) |
| P5.12 | Two linear equations for two functions, solved as one equation for one of them: with constant coefficients, also of a higher order, and with others when that equation has a formula; starting values, values at two places, the largest interval, letters. The check counts the constants that the solutions must have. 129 textbook systems have the solutions that were followed by numbers, and in 360 random systems no answer was wrong (100 had none). Random testing also showed that a wrong sign for negative numbers could pass a check whose random places were all positive; every check now looks at both sides of 0. What is not solved is listed in [ADR-0020](adr/0020-differential-equations.md) (Consequences) | done (2026-12-25) |
| P5.13 | Equations without a simple formula, with the product owner's choices of 2026-12-25: a formula with an integral that has no closed form, as a last resort; power series, with the names of the functions (Airy, Bessel) in a note; decimal values; formulas with rounded roots of the characteristic equation; systems of two equations that are not linear, with starting values; the tasks `euler`, `improved_euler` and `runge_kutta` with tables. The answers of the engines were measured and not built; what they showed became methods with steps (a new variable, a new function, solutions with a polynomial, both signs of a root at once). 94 equations with a series or first terms, and 357 and 366 equations with formulas, agree with solutions that were followed by numbers, and in 500 random equations no answer was wrong. The checks also found that `y = 0` was accepted for `y' = y\sqrt{y-c^2}`, where the root has no real value; that is fixed. What is not solved is listed in [ADR-0020](adr/0020-differential-equations.md) (Consequences) | done (2026-12-25) |
| P5.14 | Corpora for differential equations: 480 problems written by an agent that had not seen incal ([ode_v1.md](../engine/tests/corpora/ode_v1.md)), with solutions followed by numbers as references, which CI computes again. The engine of P5.13 solved 461 of them with full steps, and 4 of these answers were wrong or left out solutions. Fixed, and new methods for what was left: names such as `T_a` and `E_0` and the current `i`; equations in which `y'` is not alone, also with the slope as a parameter; a combination of `x` and `y` as the new unknown; more integrating factors; solutions of `y''=f(y)` that turn round; values with letters at two places. The checks look for solutions that a family only comes near to, and at the parts of a root that is split. Now all 480 are solved, 371 with a formula, and no answer disagrees with its reference. The CI job `odes` checks every answer, its form, every step and that the results do not depend on the hash seed. What is not solved is listed in [ADR-0020](adr/0020-differential-equations.md) (Consequences) | done (2026-12-25) |
| P5.15 | Laplace transforms ([ADR-0021](adr/0021-integral-transforms.md)), with the product owner's choices of 2026-12-26: step functions `u(t-a)` in the answer and the same function in pieces in a note; differential equations by Laplace for step functions, impulses and pieces, and for others on request; functions in pieces in transforms and differential equations now, in integrals and limits later. Transforms with their region or a proof that there is none, inverses, derivatives, integrals and convolutions, periodic functions, letters with their conditions; differential equations, two of them, and integral equations. The check asks no engine: it works out transforms of sums exactly and others by quadrature, and tests a solution of an equation without transforms. 381 textbook problems agree with references found without the engine, in about 600 random problems no answer was wrong, and of about 1,900 steps changed on purpose none passed. What is not solved is listed in [ADR-0021](adr/0021-integral-transforms.md) (Consequences) | done (2026-12-26) |
| P5.16 | Fourier series; Fourier, Mellin and Z transforms; corpora and gate; the phase's exit review | |

## Phase 6 — Linear algebra, multivariable and vector calculus, complex analysis (≈ 10 weeks)

Matrices with row-operation steps, determinants, inverses, rank, null and
column spaces, eigen problems, diagonalization; vectors; partial
derivatives, gradients, iterated integrals; divergence, curl, line and
surface integrals; complex numbers, poles, residues, residue-theorem
integrals, harmonic conjugates.

## Phase 7 — Numbers, number theory, special functions, discrete math, logic (≈ 10 weeks)

Arbitrary precision, repeating decimals, base conversion, continued
fractions, closed-form recognition (PSLQ); factorization, primality,
divisors, totient, modular arithmetic, CRT, Diophantine equations (PARI/GP
adapter); special-function evaluation and identities (mpmath,
python-flint); combinatorics, partitions, sequence identification; truth
tables, normal forms, Boolean simplification, set algebra.

## Phase 8 — Statistics, probability, K-12, geometry (≈ 8 weeks)

Descriptive statistics, regression fits, confidence intervals, hypothesis
tests; distributions and random variables; dice, coin and birthday
problems; pre-algebra and arithmetic with K-12 conventions (mixed numbers);
analytic geometry and triangle solving without plots. Optionally additional
explanation languages and plain-text input ([08](08-input-formats-cost.md)).

## Continuous work (every phase)

- Weekly: triage `incal stats` (unsolved / partial / failed) → new rule work
  packages for agents.
- Every merge: automatic gates ([12](12-development-workflow.md)).
- Monthly: review 50 random rendered solutions; upgrade dependencies behind
  adapters, gated by the corpora.
- Monthly from Phase 2: update the parity dashboard
  ([13 §6](13-wolfram-alpha-parity.md#6-measuring-parity-within-licence-terms))
  and turn the largest gaps into work packages.
