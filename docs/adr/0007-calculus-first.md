# ADR-0007: Calculus slice first

**Status:** Accepted (product owner, 2026-12-19)

## Decision
Build derivatives → integrals → limits first, with only the algebra sub-steps
they need; then equations/functions, series/ODEs, linear algebra, and K-12
breadth ([roadmap](../10-roadmap.md)).

## Consequences
- + Matches the target examples (antiderivatives, integrals, limits,
  derivatives); derivatives prove the whole pipeline early; integrals are the
  flagship.
- + The algebra sub-steps built for calculus are reused later by the equation
  solvers.
- − K-12 algebra users wait until Phase 4.
