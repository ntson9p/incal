# Design documents

Read in this order. Start with the executive summary if you only have five minutes.

| # | Document | What it answers |
|---|---|---|
| 00 | [Executive summary](00-executive-summary.md) | The recommended solution, decisions and evidence on one page |
| 01 | [Requirements and scope](01-requirements-and-scope.md) | Constraints, requirements, full problem catalog with phases |
| 02 | [System architecture](02-architecture.md) | Components, request flow, deployment, technology choices |
| 03 | [Math core: expression IR](03-math-core-ir.md) | Why and how we represent expressions ourselves |
| 04 | [LaTeX input](04-latex-input.md) | Parser pipeline, ambiguity rules, task inference, errors |
| 05 | [Step engine](05-step-engine.md) | Rules, strategies, search, step-tree model, explanations |
| 06 | [Solvers by domain](06-solvers-by-domain.md) | Derivatives, integrals, limits in detail; later families in outline |
| 07 | [Verification and quality](07-verification-and-quality.md) | How every step is checked; tests; metrics; release gates |
| 08 | [Input formats and cost](08-input-formats-cost.md) | MathML, plain text, OCR, …: value, effort, recommendation |
| 09 | [API, CLI and review report](09-api-cli-and-report.md) | JSON API, response format, CLI, static HTML report; future clients |
| 10 | [Roadmap](10-roadmap.md) | Phases, deliverables, exit criteria, estimates |
| 11 | [Risks](11-risks.md) | Risk register with mitigations |
| 12 | [Development workflow](12-development-workflow.md) | How one developer with AI agents builds this safely: work packages, CI gates, review |
| 13 | [Wolfram\|Alpha parity](13-wolfram-alpha-parity.md) | What "as good as Wolfram\|Alpha" means, the oracle portfolio, steps for every answer, how parity is measured |
| — | [Decision records](adr/README.md) | One page per architectural decision |
| — | [Research notes](research/) | Surveys of CAS engines, I/O ecosystem, step-generation methods, the Wolfram\|Alpha gap, open-source answer parity |
| — | [Feasibility spikes](../research/spikes/README.md) | Measured experiments behind the key decisions |
