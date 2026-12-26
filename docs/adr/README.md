# Architecture decision records

Short records of the decisions that shape `incal`. Each has a status:
**Accepted** (decided), **Proposed** (recommended, awaiting confirmation), or
**Superseded**.

| # | Decision | Status |
|---|---|---|
| [0001](0001-deterministic-rule-based-core.md) | Deterministic, rule-based core; no LLM | Accepted |
| [0002](0002-server-side-solver.md) | Server-side solver behind an API | Accepted |
| [0003](0003-python-sympy-core.md) | Python engine with SymPy as the main CAS | Accepted |
| [0004](0004-own-expression-ir.md) | Own expression IR without automatic evaluation | Accepted |
| [0005](0005-own-latex-parser.md) | Own LaTeX parser with explicit ambiguity rules | Accepted |
| [0006](0006-open-source-gpl.md) | Open source under AGPL-3.0-or-later; GPL components allowed; Giac as second oracle | Accepted |
| [0007](0007-calculus-first.md) | Calculus slice first | Accepted |
| [0008](0008-two-engines-and-verification.md) | Separate answer and step engines, mandatory verification | Accepted |
| [0009](0009-backend-only-scope.md) | Backend core only; no GUI; LaTeX-only input; English first | Accepted |
| [0010](0010-agent-assisted-development.md) | Solo developer with AI coding agents; LLMs only at development time | Accepted |
| [0011](0011-wolfram-alpha-math-parity.md) | Wolfram\|Alpha parity in mathematics: scope and non-goals | Accepted |
| [0012](0012-oracle-portfolio.md) | Oracle portfolio of open-source engines, verified and ranked | Accepted |
| [0013](0013-phase-0-dependencies.md) | Phase 0 dependency set: SymPy, mpmath; own Fluent subset; vendored KaTeX; TOML corpora | Accepted |
| [0014](0014-service-dependencies.md) | HTTP service in a separate package: FastAPI, Pydantic, Uvicorn; SQLite cache; process pool with limits | Accepted |
| [0015](0015-answers-under-parameter-conditions.md) | Answers real only for some parameter values are verified under derived conditions and shown with them | Accepted |
| [0016](0016-no-runtime-rubi-provider.md) | No Rubi provider at runtime for now; groundwork (special functions, real forms, sign cases) first | Accepted |
| [0017](0017-equations-and-solution-sets.md) | Equations: statements and sets in the IR, the `solve` task, steps as equivalences checked by certificates, real solutions by default | Accepted |
| [0018](0018-function-analysis-optimization-applications.md) | Function analysis, optimization, applications and identity proofs: a task per property, claims in the IR, facts and claim certificates | Accepted |
| [0019](0019-sums-and-series.md) | Sums, products and series: value or verdict, convergence proven before any value, `taylor`, `series` and `convergence` tasks | Accepted |
| [0020](0020-differential-equations.md) | Differential equations: a formula for `y` when it is simple, every solution in the answer, a check for missing solutions that asks no engine | Accepted |
| [0021](0021-integral-transforms.md) | Integral transforms: Laplace transforms with their region, step functions and impulses in the answer, differential and integral equations, a certificate that asks no engine | Accepted |
| [0022](0022-fourier-z-and-mellin.md) | Fourier series, Fourier, Z and Mellin transforms: definitions and forms of the answers, regions and strips in the answer, certificates from the definitions | Accepted |
