# 01 · Requirements and scope

## 1. Product statement

`incal` takes a math problem written in **LaTeX** and returns:

1. the **result** (exact where possible, with a decimal approximation when useful);
2. a **step-by-step solution** that a student can follow: every step shows the
   expression before and after, the rule that was used, and a short
   explanation, with sub-steps that can be expanded or collapsed;
3. optional extras: alternative methods, alternate forms of the answer, and
   domain/assumption notes.

## 2. Hard constraints

| ID | Constraint | Consequence for the design |
|---|---|---|
| C1 | **No LLM** in the core: no calls to an AI/LLM API and no locally hosted LLM. | Every answer and every step comes from deterministic algorithms and hand-written rules. Text is generated from templates. |
| C2 | **LaTeX is the input format.** | We need a LaTeX parser that turns presentation markup into math meaning (see [04](04-latex-input.md)). Other formats are optional adapters (see [08](08-input-formats-cost.md)). |
| C3 | **Cover as many problem types as possible.** | The architecture must make adding a new problem type cheap: a plug-in "solver" per problem family on a shared core (expression tree, rules, verification, rendering). |

## 3. Decisions already taken with the product owner (2026-12-19)

| Topic | Decision | Record |
|---|---|---|
| Deployment | Server API + web front end; mobile apps can later use the same API. | [ADR-0002](adr/0002-server-side-solver.md) |
| Licensing | The project is open source; GPL components are acceptable. | [ADR-0006](adr/0006-open-source-gpl.md) |
| Order of work | Calculus slice first (derivatives → integrals → limits) with the algebra sub-steps they need. | [ADR-0007](adr/0007-calculus-first.md) |
| Core language | Python, with SymPy as the main computer-algebra library. | [ADR-0003](adr/0003-python-sympy-core.md) |
| Project license | AGPL-3.0-or-later. | [ADR-0006](adr/0006-open-source-gpl.md) |
| Product surface | **Backend core only**: library, CLI, HTTP API, static HTML report for reviewing steps. No GUI or visual math input. | [ADR-0009](adr/0009-backend-only-scope.md) |
| Input formats in v1 | **LaTeX only.** | [ADR-0009](adr/0009-backend-only-scope.md), [08](08-input-formats-cost.md) |
| Explanation language | **English** first; all text through message keys so languages can be added later. | [ADR-0009](adr/0009-backend-only-scope.md) |
| Team | One developer with AI coding agents; LLMs used only at development time, never at runtime. | [ADR-0010](adr/0010-agent-assisted-development.md) |

## 4. Functional requirements

| ID | Requirement |
|---|---|
| F1 | Accept a LaTeX string plus an optional explicit task (`integrate`, `limit`, `solve`, `simplify`, …). Infer the task from the LaTeX when it is not given (`\int` → integrate, `\lim` → limit, `=` → solve). |
| F2 | Report what the parser assumed (for example "`e` is Euler's number", "`f(x)` is a function call", "`\log` is base 10") and let the caller switch to another reading (API `overrides`). |
| F3 | Reject malformed input with a precise, friendly error that points at the position. Never silently drop part of the input. |
| F4 | Return the final answer in LaTeX, a plain-text form, and (where meaningful) a decimal value. |
| F5 | Return a **step tree**: ordered steps, each with before/after expressions, the changed sub-expression highlighted, a rule name, an explanation, and collapsible sub-steps. |
| F6 | Show conditions and assumptions introduced by steps (`x ≠ 0`, `+ C`, `ln\|x\|`, extraneous roots, domain of validity, cases). |
| F7 | Offer alternative methods when several exist (for example substitution vs. parts). |
| F8 | When full steps are not available, show the steps that worked, mark the gap honestly, and still give a verified answer if the answer engine has one. |
| F9 | Every displayed answer is **verified** independently of the method that produced it (see [07](07-verification-and-quality.md)). |
| F10 | Explanations are localizable (message keys plus parameters); English only in v1. |
| F11 | No plots or graphs (decided 2026-12-19, [ADR-0011](adr/0011-wolfram-alpha-math-parity.md)). |
| F12 | A public, versioned JSON API and a CLI on the same engine; a static HTML report for human review of steps. |

## 5. Non-functional requirements

| ID | Requirement | Target (initial) |
|---|---|---|
| N1 | Correctness | 0 known wrong answers shown as verified; every wrong-answer report becomes a regression test. |
| N2 | Determinism | Same input + same engine version ⇒ byte-identical solution (stable rule order, seeded random checks). Required for caching and testing. |
| N3 | Latency | p50 < 1 s, p95 < 4 s for calculus-course problems; hard timeout 15–20 s with a clear "too hard" message. |
| N4 | Robustness | Hostile input cannot hang or crash the service: size and depth limits, per-request CPU/memory/time limits, process isolation, no `eval`. |
| N5 | Scalability | Stateless solver workers scale horizontally; solutions cached by canonical problem hash. |
| N6 | Extensibility | A new problem family is a new plug-in with its own rules, templates and tests; no change to the core. |
| N7 | Client-friendly output | Every expression is returned as LaTeX and as plain text, so any client can render accessible math (e.g. KaTeX's MathML output). |
| N8 | Observability | Every unsolved / unverified / timed-out problem is logged (anonymized) and feeds the rule-development backlog. |
| N9 | Portability | The math engine is a pure Python library with no web dependencies, so it can later run in the browser (Pyodide) or in a desktop app without a rewrite. |

## 6. Problem catalog (target coverage)

Goal: match the breadth of Symbolab's calculators **and of Wolfram|Alpha's
mathematics** over time ([ADR-0011](adr/0011-wolfram-alpha-math-parity.md)).
§6.1–6.4 cover the Symbolab-style families; §6.5 adds what Wolfram|Alpha covers
beyond them ([gap analysis](research/04-wolfram-alpha-math-gap.md)). "Phase"
refers to the [roadmap](10-roadmap.md). "Steps source" says where the step-by-step logic
comes from; "Oracle" is the independent engine used to compute or check the
answer (see the two-engine design in [02](02-architecture.md)).

Difficulty: ★ easy to give human-like steps, ★★ medium, ★★★ hard.

### 6.1 Calculus (v1 focus)

| Problem type | Example LaTeX | Steps source | Oracle | Diff. | Phase |
|---|---|---|---|---|---|
| Derivative (rules: power, product, quotient, chain, trig, exp/log, inverse trig, hyperbolic) | `\frac{d}{dx}\left(x^2\sin x\right)` | own rules | SymPy `diff` | ★ | 1 |
| Higher-order derivative | `\frac{d^3}{dx^3}e^{2x}` | own rules (repeat) | SymPy | ★ | 1 |
| Derivative at a point, tangent/normal line | `f'(2)`, tangent of `x^3` at `x=1` | own rules + evaluation | SymPy | ★ | 1 |
| Logarithmic differentiation | `\frac{d}{dx}x^x` | own rules | SymPy | ★★ | 1 |
| Implicit differentiation | `x^2+y^2=25,\ \frac{dy}{dx}` | own rules | SymPy `idiff` | ★★ | 1 |
| Partial derivatives | `\frac{\partial}{\partial y}(x^2y^3)` | own rules | SymPy | ★ | 1 |
| Indefinite integral (textbook methods) | `\int x e^x\,dx` | SymPy `manualintegrate` tree → own rules | SymPy `integrate`, Giac | ★★ | 2 |
| Indefinite integral (beyond textbook) | `\int \frac{1}{x^4+1}dx` | native rules; else an engine's answer with a check derivation ([ADR-0016](adr/0016-no-runtime-rubi-provider.md)) | SymPy, Giac, FriCAS | ★★★ | 2–3 |
| Definite integral (FTC) | `\int_0^1 x^2\,dx` | antiderivative + evaluation + discontinuity check | SymPy, mpmath quadrature | ★★ | 2 |
| Improper integral | `\int_1^\infty \frac{dx}{x^2}` | limit of definite integral | SymPy, mpmath | ★★ | 2 |
| Area between curves, volume of revolution, arc length | `\int_0^1 (x-x^2)dx` (generated) | set-up template + integral steps | SymPy | ★★ | 4 |
| Limit (substitution, factor/cancel, rationalize, standard limits) | `\lim_{x\to 2}\frac{x^2-4}{x-2}` | own limit strategy | SymPy `gruntz`, Giac | ★★ | 3 |
| Limit (L'Hôpital, indeterminate powers, series) | `\lim_{x\to 0^+}x^x` | own limit strategy | SymPy, Giac, numeric | ★★★ | 3 |
| One-sided limits, limits at infinity, non-existence | `\lim_{x\to 0}\frac{\|x\|}{x}` | own limit strategy | SymPy, numeric | ★★ | 3 |
| Squeeze theorem cases | `\lim_{x\to0}x\sin\frac1x` | own limit strategy | SymPy | ★★★ | 3 |
| Critical points, extrema, monotonicity, concavity, inflection | `f(x)=x^3-3x` | composite: derivative + solve + sign chart | SymPy | ★★ | 4 |
| Taylor / Maclaurin series | `taylor` task | own rules (derivatives at a point, known-series composition) | SymPy `series`, Maxima `taylor` | ★★ | 3 |
| Series convergence tests | `\sum_{n=1}^\infty \frac{1}{n^2}` | own test strategy (divergence, p, ratio, root, comparison, integral, alternating) | SymPy `is_convergent`, numeric | ★★★ | 5 |
| Finite/infinite sums | `\sum_{k=1}^{n}k^2` | own rules (telescoping, geometric, formulas) | SymPy `summation` | ★★ | 5 |
| First-order ODEs (separable, linear, exact, Bernoulli, homogeneous) | `\frac{dy}{dx}=xy` | own rules, one method per form ([ADR-0020](adr/0020-differential-equations.md)) | own check of the equation and of missing solutions; engines | ★★ | 5 |
| Second-order linear ODEs (const. coeff., undetermined coeff., variation of parameters, Cauchy–Euler) | `y''+3y'+2y=0` | same | same | ★★★ | 5 |
| Laplace / inverse Laplace transform | `\mathcal{L}\{t e^{t}\}` | table + properties + partial fractions | own check, no engine ([ADR-0021](adr/0021-integral-transforms.md)) | ★★ | 5 |
| Double / triple integrals (iterated) | `\int_0^1\int_0^x xy\,dy\,dx` | repeated single-integral steps | SymPy | ★★ | 6 |
| Gradient, divergence, curl, directional derivative | `\nabla f` | own rules | SymPy | ★ | 6 |
| Multivariable limits | `\lim_{(x,y)\to(0,0)}` | path tests + polar | SymPy, numeric | ★★★ | 6 |
| Fourier series | task, or `f(x)=x,\ -\pi<x<\pi,\ f(x+2\pi)=f(x)` | coefficient integrals | own check, no engine ([ADR-0022](adr/0022-fourier-z-and-mellin.md)) | ★★★ | 5 |

### 6.2 Algebra and pre-calculus (sub-steps for calculus first, standalone later)

| Problem type | Steps source | Diff. | Phase |
|---|---|---|---|
| Simplify / combine like terms / expand / fraction arithmetic | own algebra rules | ★★ | 1 (as sub-steps) |
| Factor: GCF, difference of squares, trinomials, grouping, cubes, rational-root theorem | own rules + SymPy `factor` as oracle | ★★ | 1–2 |
| Polynomial long division, partial-fraction decomposition | own rules | ★★ | 2 |
| Exponent, radical and logarithm rules | own rules | ★ | 1 |
| Trig identities and simplification | own rules + target-directed search | ★★★ | 2–4 |
| Linear, quadratic, polynomial equations | own rules | ★/★★ | 4 |
| Rational, radical, absolute-value equations (with extraneous-root checks) | own rules | ★★ | 4 |
| Exponential, logarithmic, trigonometric equations | own rules | ★★★ | 4 |
| Inequalities (linear, polynomial/rational via sign chart, absolute value) | own rules | ★★ | 4 |
| Systems of equations (substitution, elimination, matrices) | own rules | ★★ | 4 |
| Function analysis: domain, range, inverse, composition, parity, intercepts, asymptotes, periodicity | composite | ★★ | 4 |
| Complex numbers (arithmetic, polar form, roots) | own rules | ★★ | 6 |
| Completing the square, vertex form, conic sections | own rules | ★★ | 4–6 |

### 6.3 Linear algebra

| Problem type | Steps source | Diff. | Phase |
|---|---|---|---|
| Matrix arithmetic, transpose, trace | own rules | ★ | 6 |
| Determinant (cofactor expansion, row reduction) | own rules | ★ | 6 |
| RREF, rank, inverse (Gauss–Jordan with named row operations) | own rules | ★★ | 6 |
| Eigenvalues/eigenvectors (characteristic polynomial → roots → null spaces) | own rules | ★★★ | 6 |
| Vectors: dot, cross, norm, projection, angle | own rules | ★ | 6 |

### 6.4 Pre-algebra, arithmetic, number theory, statistics

Fractions, decimals, order of operations, percent, GCD/LCM, prime
factorization, mean/median/mode/standard deviation. All ★ and fully rule-based;
scheduled in Phases 7–8 because they matter for the K-12 audience but are not
on the calculus path.

### 6.5 Wolfram|Alpha-level breadth

What Wolfram|Alpha's mathematics covers beyond the Symbolab-style families.
Engines: see the oracle portfolio in [13](13-wolfram-alpha-parity.md).

| Area | Typical tasks | Steps source | Oracles | Phase |
|---|---|---|---|---|
| Series and asymptotics | Laurent, Puiseux and asymptotic expansions at any point and order | own rules (known-series composition) | SymPy `series`, Maxima, Giac | 3 / 5 |
| Sums and products | closed forms (Gosper, Zeilberger), infinite sums to constants (ζ, Catalan), infinite products, convergence | own rules (telescoping, known series, partial fractions) + convergence tests | SymPy `summation`, Maxima `simplify_sum`, Giac, FriCAS | 5 |
| Recurrences | linear recurrences (characteristic equation), generating functions | own rules | SymPy `rsolve`, Maxima `solve_rec` | 5 |
| Integral transforms | Laplace, Fourier, Mellin, Z-transform and inverses | table + properties + partial fractions | own checks, no engine ([ADR-0021](adr/0021-integral-transforms.md), [ADR-0022](adr/0022-fourier-z-and-mellin.md)) | 5 |
| Optimization | extrema of one/several variables, constrained (Lagrange multipliers), linear programming | own rules (critical points, Hessian test, Lagrange system) | SymPy, Giac | 4 |
| Named numerical methods | Newton, bisection, secant, trapezoid, Simpson, Euler, Runge–Kutta — with iteration tables | own implementations (mpmath), every iteration a step | mpmath | 4 / 5 |
| Complex analysis | poles, residues, Laurent series, residue-theorem integrals, harmonic conjugates | own rules | SymPy, Maxima | 6 |
| Vector analysis | gradient, divergence, curl, line and surface integrals | own rules | SymPy | 6 |
| Numbers | arbitrary precision (π to 1000 digits), repeating decimals, base conversion, continued fractions, closed-form recognition of decimals (PSLQ) | algorithmic steps (long division, Euclid) | mpmath, python-flint (Arb), PARI/GP | 7 |
| Number theory | factorization, primality, nth prime, divisors, totient, modular inverses, CRT, linear and Pell Diophantine equations | own rules (Euclid, extended Euclid, CRT) | PARI/GP, SymPy `ntheory` | 7 |
| Special functions | evaluation, identities, derivatives and integrals of Γ, ζ, Bessel (`J_n` in derivatives, Laplace and Mellin transforms since P5.16), erf, elliptic, hypergeometric, polylog, Lambert W | rule tables | mpmath, SymPy, Maxima, FriCAS | 7 |
| Discrete math | binomials, permutations, partitions, Stirling numbers, Frobenius number, sequence identification (finite differences, linear-recurrence guessing) | own rules | SymPy, PARI/GP, FriCAS `guess` | 7 |
| Logic and sets | truth tables, CNF/DNF, Boolean simplification, set algebra | own rules (De Morgan, distributivity, …) | SymPy `logic`, `sets` | 7 |
| Proof-style steps | verify a trig identity, induction for sum formulas, convergence proofs | own templates | SymPy | 4 / 5 |
| Statistics | descriptive statistics, regression fits, confidence intervals, hypothesis tests | own formulas, every computation a step | exact arithmetic, mpmath | 8 |
| Probability | distributions, expectations of random variables (`X\sim\mathrm{Poisson}(7.3)`, `E[3X^4-7]`), dice/coins/birthday problems | own rules | SymPy `stats` | 8 |
| Abstract algebra (low priority) | permutations, finite groups, finite fields, quaternions | own rules | SymPy, PARI/GP | 8+ |
| Analytic geometry (no plots) | distances, conic identification, triangle solving (laws of sines/cosines) | own rules | SymPy | 8 |

## 7. Out of scope (for now)

- Wolfram|Alpha features excluded by [ADR-0011](adr/0011-wolfram-alpha-math-parity.md):
  result panels ("pods"), plots of any kind, typed English queries, and
  non-math knowledge (units, science, finance, "famous problems",
  definitions).
- Fractional calculus, knot theory, tilings and other niche Wolfram|Alpha
  topics — reconsidered after Phase 8.

- Word problems in natural language (would need NLP; conflicts with C1 unless
  done with templates).
- Proofs (geometry proofs, epsilon-delta proofs) — maybe later as fixed templates.
- Interactive tutoring that checks a *student's* own steps. The rule design
  keeps this possible later (the IDEAS approach, see [05](05-step-engine.md)).
