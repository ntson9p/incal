# ADR-0004: Own expression IR without automatic evaluation

**Status:** Accepted

## Context
Step-by-step output must show expressions the way a student wrote them and
change them one rule at a time. SymPy objects evaluate and canonicalize on
construction (`sec(x)**2 → cos(x)**(-2)`, `log(8, 2) → 3`), reorder terms,
and have no stable sub-expression addresses for highlighting.

## Decision
All parsing, rules, steps and rendering use `incal.ir`: immutable,
hash-consed trees that never simplify on construction, with paths for
highlighting and print hints. SymPy is reached through a two-way adapter with
readability normalizations. See [03](../03-math-core-ir.md).

## Consequences
- + Full control of what each step shows; highlighting; stable caching keys.
- − A few weeks to build IR, printer, matcher and adapter; two representations
  to keep in sync (covered by round-trip property tests).

## Alternatives
- SymPy with `evaluate=False` (leaky; re-evaluates in many operations).
- CortexJS MathJSON (TypeScript; wrong language for the engine).
