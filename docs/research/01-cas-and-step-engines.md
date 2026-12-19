# Survey: open-source building blocks for a deterministic step-by-step solver (checked 2026-12-19)

**How I checked:** I read the primary sources directly: shallow git clones of the repos, raw source files, release notes, and the PyPI, npm, crates.io and Hackage registries. `gh`/the GitHub API were blocked in this session, so commit dates come from the clones. Anything I could not confirm is marked "unverified".

## 1. SymPy
- **Basics:** Python, BSD-3-Clause, permissive.
  - Latest stable is 1.14.0 (2025-04-27). 1.15.0rc3 came out 2026-11-17, and development is very active. ([PyPI](https://pypi.org/project/sympy/#history))
- **Browser:** Pyodide 314.0.8 (2026-11-13) ships sympy 1.14.0. ([lockfile](https://cdn.jsdelivr.net/pyodide/v314.0.8/full/pyodide-lock.json))
- **`integral_steps`** returns a tree of `Rule` objects ([source](https://github.com/sympy/sympy/blob/master/sympy/integrals/manualintegrate.py)). The rule classes are:
  - Structural: Constant, ConstantTimes, Power, NestedPow, Add, URule (substitution), Reparameterization, Parts, CyclicParts, Rewrite, CompleteSquare, Piecewise, Heaviside, DiracDelta, Derivative, Ratint, Alternative, DontKnow.
  - Elementary: Sin, Cos, Sinh, Cosh, Exp, Reciprocal, Arcsin, Arcsinh, Arctan, ReciprocalSqrtQuadratic, SqrtQuadraticDenom, SqrtQuadratic.
  - Orthogonal polynomials: Jacobi, Gegenbauer, ChebyshevT/U, Legendre, Hermite, Laguerre, AssocLaguerre.
  - Special functions: Ci, Chi, Ei, Si, Shi, Li, Erf, OwensT, FresnelC/S, Polylog, UpperGamma, EllipticF/E.
  - The strategies include trig substitution, sin/cos, tan/sec and cot/csc power rules, product-to-sum, partial fractions, Euler and Chebyshev substitutions.
- **New in 1.15** ([notes](https://github.com/sympy/sympy/wiki/Release-Notes-for-1.15)):
  - `branch=True` keeps every applicable method as an `AlternativeRule`, so you can show alternative solution paths.
  - `max_depth` caps how deep sub-integrals go.
  - New techniques: Bioche substitutions, Euler substitution, Chebyshev binomial differentials.
- **Weaknesses:** Coverage is narrower than `integrate()`. On the 106,812-integral suite, SymPy 1.12's full `integrate()` solved only 42.2%. There are gaps; for example ∫1/cos x → `DontKnowRule` ([#26587](https://github.com/sympy/sympy/issues/26587), still open).
- **SymPy Gamma** ([repo](https://github.com/sympy/sympy_gamma)): last commit 2024-03.
  - It pins `sympy==1.6.2` and imports `evaluates`/`_manualintegrate`, which current SymPy no longer has, so it needs porting.
  - `diffsteps.py` has derivative rules (Constant, ConstantTimes, Power, Add, Mul, Div, Chain, Trig, Exp, Log). This is useful BSD-licensed reference code.
  - sympygamma.com returned HTTP 503 today.
- **`dsolve`:** `allhints` has about 50 methods, including separable, exact, linear, Bernoulli, Riccati, homogeneous coefficients, Euler, undetermined coefficients, variation of parameters, Liouville, Airy/Bessel, hypergeometric, power series and Lie group.
  - `classify_ode` returns the applicable hints in order.
  - The `*_Integral` hints return unevaluated integrals, which you can use as a step skeleton. There is no step text.
- **`parse_latex`:** The default is still `backend="antlr"`.
  - It hard-requires `antlr4-python3-runtime` 4.11.x, while the current runtime is 4.13.2.
  - The Lark backend was added in 1.13 and greatly extended in 1.15: `\operatorname`, chained relations, Leibniz higher derivatives, consistent `LaTeXParsingError`, and `parse_latex_lark_all`, which returns every reading of an ambiguous input. Lark is pure Python and MIT-licensed.
- **Limits:** no step facility.

## 2. Rubi
- **Licence and status:** MIT for both the rules and the test suite ([repo](https://github.com/RuleBasedIntegration/Rubi)).
  - Reference implementation is Mathematica only. Last version is 4.17.3.0; the last commit was 2024-02.
  - After Albert Rich's death, the de facto custodians treat Rubi as "frozen" ([Norman & Jeffrey, SCSS 2024](https://ceur-ws.org/Vol-3754/paper12.pdf)).
- **Rule count:** The site says "over 6700" ([site](https://rulebasedintegration.org/)); the paper says "almost 7500".
  - I counted 7,530 unique `Int[...] :=` lines across the 221 `.m` files, plus about 740 utility-function definitions in `IntegrationUtilityFunctions.m` (7.8k lines, sparsely commented).
- **Format:** one-line Mathematica rules, `Int[pattern, x_Symbol] := rhs /; cond`, plus notebooks and PDFs.
  - Porting means emulating Mathematica pattern-matching semantics.
- **Steps:** `Steps`, `Step` and `Stats` (in `ShowStepRoutines.m`), plus a `ShowStep` spelling of the rules.
- **Test suite:** 72,678 problems with optimal antiderivatives, in Mathematica, Maple, Maxima and Axiom syntax; [12000.org](https://www.12000.org/my_notes/CAS_integration_tests/reports/summer_2024/indexchapter1.htm) also has a SymPy-format version.
- **Benchmark results (Summer 2024, 106,812 integrals):**

| System | Solved |
|---|---|
| Mathematica | 97.4% |
| Rubi 4.17.3 | 93.1% |
| Maple | 83.8% |
| FriCAS | 77.2% |
| Giac | 57.5% |
| Reduce | 54.3% |
| Maxima | 52.5% |
| SymPy | 42.2% |

- **Ports:**
  - **SymPy's old `integrals.rubi`** (rules from 4.10.8, MatchPy-based): present in 1.11.1, gone in 1.12. The release notes give no reason (unverified). Its own docstring warns of long load times, and a 2026 mailing-list post says earlier versions took about an hour to load.
  - **`rubi-integrate` 0.0.3** (Aug 2026, MIT, pre-alpha, F. Bonazzi) ([PyPI](https://pypi.org/project/rubi-integrate/), [thread](https://groups.google.com/g/sympy/c/Ui6azxZsT9U)): runs on OmniMatch, an MIT fork of MatchPy. The first call takes about 22 s. It offers `return_matched_rules` and `return_trace`, a trace of accepted and rejected rules — a ready-made rule trace.
  - **Symja:** full rule set (see §8).
  - **[Mathics3-Rubi](https://github.com/Mathics3/Mathics3-Rubi):** MIT, Rubi 4.17, work in progress (Oct 2026).
  - **Julia:** [SymbolicIntegration.jl](https://docs.sciml.ai/SymbolicIntegration/dev/methods/rulebased/) `RuleBasedMethod` (MIT, about 3,400 rules; `verbose=true` prints each rule applied). [RUBISymbolicIntegration.jl](https://discourse.julialang.org/t/ann-gruntzlimit-jl-rischintegrate-jl-rubisymbolicintegration-jl-symj-jl/140334) was announced Oct 2026; its licence is unverified.
  - **Reduce:** "Corrundum.red", a research effort.
  - **CortexJS Compute Engine:** a rule pack (see §6).
  - **Maxima/FriCAS:** no ports found (unverified).

## 3. Giac/Xcas
- **Basics:** C++, GPL-3.0, with a commercial dual licence available on request.
  - Stable 2.0.0-21 (Feb 2026). It is the CAS kernel for GeoGebra and HP Prime. ([page](https://xcas.univ-grenoble-alpes.fr/backup/giac.html))
- **Browser:** [geogebra/giac](https://github.com/geogebra/giac) builds WebAssembly with Emscripten (last commit 2026-12-17).
- **`step_infolevel`:** produces printf-style text messages, not structured output, as I counted in the source:
  - about 30 messages in integration (rational fractions, Hermite reduction, substitutions, back-substitution);
  - 25 in derivatives (linearity, product, quotient, power);
  - 23 in `desolve` (linear and separable ODEs);
  - also `rref` row operations and Euclid/extended-Euclid steps;
  - **zero** in `series.cc` and `solve.cc`, so no steps for limits or equation solving.
- **Strength:** fast, broad, and the best open CAS that runs in the browser.

## 4. Maxima, FriCAS, Reduce
- **Maxima:** GPL-2.0 (with an "or later" option). Latest is 5.50.0 (Aug 2026). No step facility found; I am not certain one doesn't exist. A browser build on ECL-WASM exists only as an experimental demo. Solved 52.5%.
- **FriCAS:** BSD-3-Clause, 1.4.0 (Oct 2026). Most complete open Risch implementation and the best open CAS at 77.2%. No steps; only an experimental WASM port.
- **Reduce:** mostly BSD, with some GUI parts GPL. Latest snapshot 2026-03-08. [Web REDUCE](https://reduce-algebra.sourceforge.io/web-reduce) runs in the browser. No steps; solved 54.3%.

## 5. Fast cores
- **SymEngine:** C++, MIT, v0.16.1 (Dec 2026), Python bindings.
  - Fast arithmetic, differentiation and series, but no integration or limits, so it cannot be the step engine.
- **FLINT:** C, LGPL-3.0-or-later, 3.6.0 (Jun 2026). `python-flint` 0.9.0 is "MIT AND LGPL-3.0-or-later".
  - Very fast polynomial and factoring arithmetic. LGPL is fine server-side or when dynamically linked; it is awkward for iOS and WASM bundles.

## 6. CortexJS Compute Engine
- **Basics:** TypeScript, MIT, v0.227.0 (2026-12-18) ([repo](https://github.com/cortex-js/compute-engine)).
  - About 160 minor versions shipped between July and December 2026, so it is very fast-moving and expect API churn.
- **Strengths:** best-in-class LaTeX ↔ MathJSON parsing and serializing, and it runs natively in the browser.
- **Steps:** `expr.explain('simplify'|'solve'|'D'|'Integrate')` returns structured steps.
  - Each step has a stable id suitable for localization, from a registry of about 250 labels.
- **Integrate explanations** need the opt-in Rubi pack ([guide](https://epsil.dev/compute-engine/guides/integration-rules/)).
  - The pack covers 6,645 rules from Rubi chapters 1–3, 5–7 and parts of 4 and 8; its own load report says about 2,600 compiled rules.
  - Its own per-chapter success rates: about 90% for chapter 1, about 48–72% for the others.
- **Gaps:** no explanations for limits or ODEs; `solve` explanations cover univariate equations and linear inequality systems.

## 7. JavaScript libraries
- **mathsteps** (Apache-2.0): last npm release 0.2.0 (2017), last commit 2023, effectively dead.
  - It gave genuine step-by-step simplification and linear-equation solving using `changeType` and `substeps`. It is a good design reference, but covers algebra only.
- **Algebrite** (MIT): last release 1.4.0 (2021), dormant. No steps.
- **nerdamer** (now Apache-2.0): 2.1.0 (Nov 2026), revived in TypeScript. Has integrate, limit and solve, but no steps.
- **math.js** (Apache-2.0): 15.3.0 (Nov 2026). Has derivative and simplify, no integration, no steps.

## 8. Symja and Mathics
- **Symja** ([repo](https://github.com/axkr/symja_android_library)): Java 21, last commit 2026-12-15.
  - **Licensing:** the parser, core and external modules are LGPL-3.0, and Rubi lives in core. The gpl, api and io modules are GPL-3.0.
  - **Integration:** the full Rubi rule set.
  - **Steps:** `TraceForm(expr, depth, level)` returns a structured step tree at "Rule", "Algebra" or "Arithmetic" detail. It renders to TeX or MathML, and there is a JSON export.
  - **Explanation sentences:** for D (16), Integrate (23 plus per-Rubi-rule descriptions taken from Rubi's ShowStep variant) and QuarticSolve.
  - **Input and browser:** `ToExpression(…, TeXForm)` takes LaTeX. Browser support is a CheerpJ experiment.
- **Mathics3:** Python, GPL-3.0, 10.0.1 (May 2026). Rubi support is work in progress; no step system.

## 9. Other step-oriented projects
- **[IDEAS](https://hackage.haskell.org/package/ideas)** (Utrecht/Open University, Haskell, Apache-2.0, 1.9.1, Sep 2026): an academic framework for rule- and strategy-based step feedback. Its math domain package (`ideas-math`) is GPL and dormant since 2015.
- **thales** (Rust, Apache-2.0, 0.4.3): a tiny CAS that applies L'Hôpital's rule repeatedly.
- **Small 2025–26 GitHub apps** (Calculin, OpenMath, calculus-ai999x, MasterMath): small and unvetted, mostly wrappers around SymPy or JS libraries. Not foundations.
- **MathXpert** (Beeson): commercial, not open source.

## Key gap
No library gives step-by-step explanations for limits (L'Hôpital, standard limits, squeeze), series, or general equation solving. You will need to write your own rule engines for these, using SymPy's `gruntz` or Giac as a hidden oracle to check answers.

## (a) Comparison

| Component | Lang | License | Latest | Browser | Steps |
|---|---|---|---|---|---|
| SymPy | Py | BSD-3 | 1.14 / 1.15rc (Nov 2026) | Pyodide | Integration rule tree; ODE hints |
| Rubi | Mathematica rules | MIT | 4.17.3 (frozen) | via ports | Rule-level, best coverage |
| rubi-integrate | Py | MIT | 0.0.3 (Aug 2026) | likely (pure Python, unverified) | Rule trace |
| Giac | C++ | GPL-3 / commercial | 2.0.0-21 | WASM | Text: integrate, diff, ODE, rref |
| Maxima | Lisp | GPL-2 | 5.50.0 | experimental | No |
| FriCAS | SPAD/Lisp | BSD-3 | 1.4.0 | experimental | No |
| Reduce | Lisp | BSD | 2026-03 | Web REDUCE | No |
| SymEngine | C++ | MIT | 0.16.1 | unverified | No |
| FLINT | C | LGPL-3+ | 3.6.0 | unverified | No |
| Compute Engine | TS | MIT | 0.227.0 | native | Structured: simplify, solve, D, Integrate |
| mathsteps | JS | Apache-2 | 2017 (dead) | yes | Algebra |
| nerdamer / math.js / Algebrite | JS | Apache / Apache / MIT | 2026 / 2026 / 2021 | yes | No |
| Symja | Java | LGPL-3 core / GPL-3 | Dec 2026 | CheerpJ (experiment) | Structured trees: D, Integrate (Rubi), quartic |
| Mathics3 | Py | GPL-3 | 10.0.1 | unverified | No |

## (b) Recommendation

**Closed-source or commercial, shipped to desktop, mobile or browser — use permissive components only:**
- **Core:** SymPy (BSD) on a server, or Pyodide for offline use.
- **Step layer:** write your own, building on:
  - `integral_steps(branch=True)` for textbook-style integration;
  - Rubi's MIT rules for breadth, either by forking `rubi-integrate`/OmniMatch or writing your own translator. Write human-readable templates for each rule family, because raw Rubi steps are terse.
  - SymPy Gamma's `diffsteps` ported to current SymPy for derivatives;
  - `classify_ode` plus per-hint templates for ODEs;
  - new rule engines for limits, series and solving.
- **LaTeX:** the Lark backend, extended, or Compute Engine's parser.
- **Browser client:** evaluate Compute Engine (MIT) seriously. It is the only permissive library with structured `explain()` and Rubi in JS, but pin versions because of the churn.
- **Avoid in shipped binaries:**
  - GPL components: Giac, Maxima, Mathics, Symja's GPL modules.
  - LGPL components (FLINT, Symja core): use them only if they can stay dynamically linked and replaceable, which is hard on iOS and WASM.
- **Server-side checks:** plain GPL (not AGPL) tools such as Giac or FriCAS can run on your own server as hidden answer checkers without triggering copyleft, since copyleft applies on distribution. Confirm with a lawyer. Giac's commercial licence is another option.

**Open-source product (GPL-3 acceptable):**
- The same SymPy + Rubi core.
- Add Giac (WASM) as the fast in-browser engine and verifier; its `step_infolevel` text can seed step templates.
- Add FriCAS as the strongest open Risch integrator, as an oracle.
- If the JVM is acceptable, Symja is the most complete ready-made option: full Rubi plus structured `TraceForm` step trees.
