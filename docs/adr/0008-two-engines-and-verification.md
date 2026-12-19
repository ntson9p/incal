# ADR-0008: Separate answer and step engines, mandatory verification

**Status:** Accepted

## Context
The algorithms that compute answers best (Risch, Gruntz) produce no
human-readable steps; human-style rules cover less. Both kinds of code have
bugs (the spike found a wrong antiderivative in SymPy 1.14). Exact zero
testing is undecidable in general.

## Decision
Every solution is produced by the step engine and checked against an
independent answer engine (oracle). Every step is verified (exact rational
sampling, high-precision numeric sampling, optional interval arithmetic,
symbolic as a bonus). Unverifiable results are labelled or withheld. See
[07](../07-verification-and-quality.md).

## Consequences
- + Breadth from the oracle on day one; graceful degradation to "answer only".
- + Strong correctness guarantees without AI.
- − Extra CPU per request (mitigated by caching); verification code must
  itself be carefully tested.
