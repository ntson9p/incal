# Architecture decision records

Short records of the decisions that shape `incal`. Each has a status:
**Accepted** (decided), **Proposed** (recommended, awaiting confirmation), or
**Superseded**.

| # | Decision | Status |
|---|---|---|
| [0001](0001-deterministic-rule-based-core.md) | Deterministic, rule-based core; no LLM | Accepted |
| [0002](0002-server-side-solver.md) | Server-side solver behind an API, web front end | Accepted |
| [0003](0003-python-sympy-core.md) | Python engine with SymPy as the main CAS | Accepted |
| [0004](0004-own-expression-ir.md) | Own expression IR without automatic evaluation | Accepted |
| [0005](0005-own-latex-parser.md) | Own LaTeX parser with explicit ambiguity rules | Accepted |
| [0006](0006-open-source-gpl.md) | Open source; GPL components allowed; Giac as second oracle | Accepted (project license: Proposed) |
| [0007](0007-calculus-first.md) | Calculus slice first | Accepted |
| [0008](0008-two-engines-and-verification.md) | Separate answer and step engines, mandatory verification | Accepted |
