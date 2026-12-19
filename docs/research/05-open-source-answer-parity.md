# Research 05 — Can open-source engines match Mathematica's answers?

*December 2026. Desk research from primary sources (benchmark reports, PyPI
metadata, wheel contents, engine source code, papers). Numbers in §1 marked
"computed" come from Abbasi's per-integral SQLite database (Summer 2024
edition, 106,812 rows), not from his summary pages. Anything that could not be
checked against a source is marked *unverified*. Companion to
[04 — Wolfram|Alpha math gap](04-wolfram-alpha-math-gap.md); design
consequences are in [13 — Wolfram|Alpha parity](../13-wolfram-alpha-parity.md).*

Versions current in Dec 2026: SymPy 1.14.0 (1.15 in release candidates;
1.14 pins `mpmath<1.4`), Giac 2.1.0, Maxima 5.50.0, FriCAS 1.4.0,
passagemath 10.8.17, python-flint 0.9.0, cypari2 2.2.9, egglog 14.0.0.

## 1. Indefinite integration

**Abbasi Summer 2024** (Mathematica 14, Rubi 4.17.3 *running on Mathematica*,
Maple 2024, FriCAS 1.3.10, Giac 1.9.0-99, Maxima 5.47, SymPy 1.12, Reduce CSL).
"Solved" = an antiderivative was returned; "A" = optimal-form grade.

| System | Solved | Grade A |
|---|---|---|
| Mathematica | 97.37% | 73.46% |
| Rubi | 93.14% | 84.74% |
| Maple | 83.76% | 58.11% |
| FriCAS | 77.21% | 50.54% |
| Giac | 57.51% | 37.65% |
| Reduce | 54.34% | n/a |
| Maxima | 52.54% | 36.59% |
| SymPy | 42.17% | 24.09% |

**Union of open engines (computed from the database):**

| Ensemble | Solved | Grade A |
|---|---|---|
| Rubi + FriCAS | 98.09% | 89.36% |
| Rubi + FriCAS + Giac + Maxima + SymPy + Reduce | **98.30%** | **90.41%** |
| Same, without Rubi | 83.28% | 61.13% |
| SymPy + Giac + FriCAS | 82.33% | 58.56% |

- After Rubi + FriCAS each extra engine adds little: Giac +186 integrals,
  Reduce +161, Maxima +151, SymPy +103.
- 858 integrals are solved by Mathematica and by no open engine; 1,849 the
  other way round; 948 by nothing.
- **Time budgets.** With every engine in parallel and a 5 s limit the open
  union still solves 97.93% (A 90.09%); with 1 s, 92.53%. Mathematica alone
  with a 5 s cut-off solves 82.35%. Median times: Rubi 0.41 s, FriCAS 0.09 s,
  SymPy 0.46 s (SymPy p99: 108 s).

**Caveats that the design must carry:**

1. **Abbasi did not verify the open engines' answers** (the `*_verified`
   column is 0 for FriCAS, Giac, Maxima, SymPy, Reduce). "Solved" may include
   wrong answers — our own verifier is mandatory (see the spike in
   [`research/spikes/portfolio/`](../../research/spikes/portfolio/)).
2. **The suite is biased towards Rubi:** 90,745 of 106,812 integrals come from
   Rubi's own test suite. On the 3,764 that do not (MIT, Blake, tables,
   Goursat) Mathematica solves 94.71% (A 88.2%), the open union 91.34% (A
   **61.1%**), Rubi 67.6%, FriCAS 77.1%. The Mathematica-only integrals cluster
   in Blake's algebraic set (207) and Rubi's algebraic-function files (427).
3. **Rubi's numbers are Rubi on Mathematica.** A port does not inherit them.
4. **Shortest answer is not best answer.** Picking the open answer with the
   smallest leaf count gives grade A 88.5% of the time versus 92.0% for an
   oracle choice; the misses are mostly grade C (needless complex numbers or
   special functions, 3,433 cases). A fixed priority (Rubi > FriCAS > Giac >
   Maxima > SymPy) gives 89.6%.

**Rubi outside Mathematica:**

| Port | State | Notes |
|---|---|---|
| SymPy `integrals.rubi` | removed in 1.12 | confirmed from wheels (present in 1.11.1) |
| `rubi-integrate` 0.0.3 (PyPI, MIT) | pre-alpha, Aug 2026 | SymPy + OmniMatch matcher, ~7,700 rules; installs and runs (our spike) |
| SymJIntegrate.jl (Julia, MIT) | active | self-reported 92.4% verified on a 2,990-problem stratified Rubi sample (Giac 53.8%, SymPy 31.2%) — evidence that a port can work |
| OpenSymbolicRules/Integration | v0.1.0-draft, MIT | JSON export of Rubi 4.17.3.0 (7,375 rules); README says conversion incomplete |
| Mathics3-Package-Rubi | in development | 1–2 min load time |
| Symja (Java, GPL-3) | mature | imports Rubi wholesale; candidate sidecar |

Norman & Jeffrey (2024) explain why porting is hard: Rubi relies on
Mathematica's commutative pattern matching with default arguments and on
`Simplify`; their Reduce port solved about 7%. They report that Rubi's author
has died, so 4.17.3 is expected to be the final rule set.

**Definite integrals:** no head-to-head benchmark exists. Candidates: SymPy
`meijerint`, Maxima `defint`, Giac/FriCAS via antiderivative + Newton–Leibniz
with pole checks. Verify with python-flint `acb.integral` (rigorous bounds).

**Packaging:** FriCAS (BSD-3) ships inside the `passagemath-fricas` wheel
(94 MB, bundles the binary; driven as a subprocess). Giac (GPL-3) runs
in-process via `passagemath-giac` (`giacpy` on PyPI is Windows-only). Maxima
(GPL) via `passagemath-maxima` (ECL, in-process) or a subprocess. Reduce (BSD)
subprocess only.

## 2. ODEs and PDEs

**Abbasi, report of 16 Dec 2026** (28,076 ODEs from Kamke, Murphy and
textbooks; 3 min CPU limit; solutions not checked):

| ODE class | Maple 2026.1 | Mathematica 15 | SymPy 1.14 |
|---|---|---|---|
| All | 96.56% | 95.36% | 71.52% |
| First order | 96.99% | 94.91% | 70.97% |
| First order, nonlinear in y′ | 97.59% | 93.38% | 55.45% |
| Second-order linear | 98.36% | 97.14% | 68.94% |
| — homogeneous, non-constant coefficients | 96.96% | 94.82% | **33.32%** |
| Second-order nonlinear | 81.46% | 76.42% | **17.72%** |
| Third and higher order | 96.84% | 96.29% | 84.39% |
| Systems | 96.10% | 95.44% | 88.81% |

- No current benchmark covers Maxima, FriCAS or Giac ODE solvers.
- PDEs: only 2020-era figures (2,013 PDEs: Maple 2020.2 89.51%, Mathematica
  12.2 72.56%; *unverified for current versions*). SymPy `pdsolve` is mostly
  first-order linear.

## 3. Sums, products, recurrences

- SymPy: Gosper, `rsolve` (`rsolve_poly`, `rsolve_ratio`, `rsolve_hyper` =
  Petkovšek), `guess`. **No Zeilberger** (checked in source).
- Maxima: `zeilberger`, `simplify_sum`, `solve_rec`, `nusum`.
- FriCAS: `guess` package.
- ore_algebra (GPL-2+, Kauers): creative telescoping, guessing, rigorous
  numerics for D-finite functions; installs without Sage via passagemath.
- No published comparison with Mathematica.

## 4. Limits and series

SymPy uses Gruntz; FriCAS has `MrvLimitPackage` (Gruntz–Gonnet MRV, verified in
source); Reduce uses MRV; Maxima uses heuristics plus `tlimit`; Giac's method is
*unverified*. No comparative benchmark — we build our own (spike below).

## 5. Equation solving

- Polynomial systems: msolve (GPL-2.0; its 2021 paper claims it is usually
  faster than Maple and Magma on zero-dimensional systems), Singular
  (`passagemath-singular`).
- Real roots: FLINT/Arb root isolation.
- Inequalities and quantifier elimination: Redlog (Reduce), QEPCAD B
  (licence *unverified*). SymPy is mainly univariate here.
- General: SymPy `solveset`, Giac `solve`. No benchmarks.

## 6. Number theory and combinatorics

PARI/GP (GPL-2+; `cypari2` wheels bundle PARI), FLINT (LGPL-3; `python-flint`
MIT wrapper), CADO-NFS (LGPL-2.1+; RSA-120 in ≈1.9 h wall-clock). OEIS data is
CC BY-SA 4.0, so an offline copy with attribution is allowed. **This area can
match Mathematica.**

## 7. Special functions and rigorous numerics

- python-flint `acb`: hypergeometric, Bessel, Airy, Coulomb, elliptic and
  modular functions, polylog, zeta zeros, rigorous integration. FLINT's exact
  types (`ca`, `qqbar`) are not exposed.
- mpmath (BSD): broad, but **no Mathieu, Heun or spheroidal functions**
  (SciPy has Mathieu/spheroidal in double precision only).
- Closed-form recognition: mpmath `identify`, `findpoly`, `pslq`; RIES (GPL-3,
  subprocess).

## 8. Simplification and "alternate forms"

Generate candidates with several engines (SymPy `simplify`/`fu`/`radsimp`/
`logcombine`/`rewrite`, Giac `tsimplify`/`texpand`/`lncollect`, Maxima
`radcan`/`trigreduce`), keep only those **proven equivalent** (random-point
test, then symbolic zero test), rank with a Mathematica-style complexity that
penalises `i` and special functions absent from the input (§1 shows leaf count
alone is not enough). egglog 14 (MIT, equality saturation) is research-grade;
AC blow-up is a risk.

## 9. Plotting (not needed — ADR-0011 excludes plots)

Recorded for later: SymPy `plot_implicit` uses Tupper's interval method; the
`adaptive` package does adaptive sampling; matplotlib renders SVG.

## 10. Orchestration — and whether to build on Sage

- **Sage** (`integrate(algorithm=…)`: maxima, sympy, fricas, giac,
  `mathematica_free` — the last calls Wolfram's website and is forbidden for
  us). Default chain Maxima → Giac → SymPy, first answer wins, **no
  verification**.
- **Maple** also tries methods in sequence; Barket, England & Gerhard (2025)
  trained a small tree-transformer to pick the best method (~90% optimal).
  Not an LLM, but still a learned model; we do not need it for v1.
- **OSCAR** is Julia (GPL-3+).
- **passagemath** (GPL-2+, compatible with AGPL-3; Python 3.11–3.14; Linux,
  macOS, WSL for Giac/Maxima/FriCAS). Wheel sizes: Giac 43 MB, PARI 79 MB,
  FLINT 51 MB.
- **Recommendation:** use individual passagemath packages, or the plain
  distribution binaries, as *engine providers* inside isolated workers. Do not
  adopt Sage's symbolic layer as the core; keep our IR (ADR-0004) with SymPy
  as the primary oracle.

## 11. Gap summary by area

| Area | Open engines | Gap to Mathematica |
|---|---|---|
| Indefinite integrals | Rubi port + FriCAS (+ Giac, Reduce, Maxima, SymPy) | Coverage at Mathematica's level **if** a Rubi port reaches ~90%; otherwise ~83% vs 97%. Answer quality ~27 points of grade A below on non-Rubi suites. |
| Definite integrals | SymPy `meijerint`, Maxima, FriCAS, Arb checks | moderate–large (conditions, branch cuts) |
| ODEs | SymPy + own Kovacic/symmetry methods, FriCAS | large: 71.5% vs 95.4%; nonlinear 2nd order 18% vs 76% |
| PDEs | SymPy, numerics | very large |
| Sums and recurrences | Maxima, SymPy, ore_algebra, FriCAS `guess` | moderate (no benchmark) |
| Limits and series | SymPy Gruntz, FriCAS MRV, Reduce | small–moderate (no benchmark) |
| Polynomial systems | msolve, Singular | about even |
| Transcendental equations, inequalities | SymPy, Giac, Redlog, QEPCAD | moderate |
| Number theory | PARI, FLINT, CADO-NFS | about even |
| Special-function numerics | Arb, mpmath | small; breadth gaps (Heun, Mathieu) |
| Simplification | multi-engine candidates + verification | moderate (`FullSimplify` with assumptions) |

## 12. Recommended orchestration (adopted in doc 13)

1. Internal form: our IR; per-engine printers and parsers; normalize names
   (`%e`, `%i`, `ln`), special-function conventions (elliptic parameter vs
   modulus) and branch conventions.
2. Workers: each engine in its own pre-started pool with hard wall-clock kill,
   memory limit and periodic recycling (Maxima keeps `assume` state;
   in-process Giac/ECL can hang the process).
3. Tiers: tier 0 (< 200 ms) own rules and tables; tier 1 in parallel — Rubi
   port, FriCAS, Giac, Maxima at 2–5 s, SymPy 5–10 s. After the first
   *verified* answer wait a short grace period (~300 ms) for simpler forms,
   then cancel the rest.
4. Verification before acceptance: integrals by differentiation +
   random-point zero test; ODEs by substitution (`checkodesol`); equations by
   substitution; sums against `nsum`; limits need two agreeing engines or
   numeric sequence agreement; definite integrals against `acb.integral`.
   Unverifiable answers are labelled.
5. Selection: complexity = leaf count + penalties (`i` in real problems,
   special functions not in the input, nested radicals, discontinuities on
   the real line); ties broken by engine priority.
6. Regression harness: import Abbasi's databases (licence *unverified* — ask
   the author) and track verified-solve and grade-A rates per engine.

## 13. Where matching Mathematica is unrealistic

- Curated data and natural-language input — out of scope (ADR-0011).
- Nonlinear / non-constant-coefficient ODEs and PDEs — invest in Kovacic,
  Lie symmetries, hypergeometric/Bessel-form recognition; fall back to
  validated numerical solutions.
- Algebraic integrals (Blake/Trager cases) — rely on FriCAS, accept a gap.
- Definite integrals with generated conditions, exotic special functions —
  rigorous numerical value + PSLQ/RIES recognition, labelled as numerical or
  conjectural.
- **A Rubi port's performance is the largest single risk** — prototype on
  `rubi-integrate` / OpenSymbolicRules before committing.

## Sources

- Integration reports and database: <https://www.12000.org/my_notes/CAS_integration_tests/reports/summer_2024/indexchapter1.htm>,
  <https://www.12000.org/my_notes/CAS_integration_tests/reports/summer_2024/DATA_BASE/indexchapter1.htm>
- ODE report: <https://www.12000.org/my_notes/CAS_ode_tests/index.htm>,
  <https://www.12000.org/my_notes/CAS_ode_tests/reports/maple_2026_1_mma_15/Ch2.htm>
- PDE figures (2020): <https://groups.google.com/g/sci.math.symbolic/c/aw7morV0IPU>
- Norman & Jeffrey 2024: <https://ceur-ws.org/Vol-3754/paper12.pdf>
- Rubi ports: <https://pypi.org/project/rubi-integrate/>,
  <https://github.com/SymJ-jl/SymJIntegrate.jl>,
  <https://github.com/OpenSymbolicRules/Integration>,
  <https://github.com/Mathics3/Mathics3-Package-Rubi>,
  <https://github.com/axkr/symja_android_library>
- Rubi licence: <https://raw.githubusercontent.com/RuleBasedIntegration/Rubi/master/LICENSE>
- FriCAS: <https://github.com/fricas/fricas/releases>,
  <https://raw.githubusercontent.com/fricas/fricas/master/src/algebra/mrv_limit.spad>
- Giac, Maxima: <https://www-fourier.univ-grenoble-alpes.fr/~parisse/giac.html>,
  <https://sourceforge.net/projects/maxima/files/>,
  <https://maxima.sourceforge.io/docs/manual/Package-zeilberger.html>,
  <https://maxima.sourceforge.io/docs/manual/Package-solve_005frec.html>
- ore_algebra: <https://github.com/mkauers/ore_algebra>
- msolve: <https://github.com/algebraic-solving/msolve>, <https://arxiv.org/pdf/2104.03572>
- passagemath, OSCAR: <https://github.com/passagemath/passagemath>,
  <https://raw.githubusercontent.com/oscar-system/Oscar.jl/master/LICENSE.md>
- Sage interfaces: <https://doc.sagemath.org/html/en/reference/calculus/sage/symbolic/integration/integral.html>
- Maple algorithm selection: <https://arxiv.org/abs/2508.06383>
- CADO-NFS, OEIS licence, RIES: <https://cado-nfs.gitlabpages.inria.fr/>,
  <https://oeis.org/wiki/The_OEIS_End-User_License_Agreement>,
  <https://www.mrob.com/pub/ries/index.html>
