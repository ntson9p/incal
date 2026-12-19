# ADR-0003: Python engine with SymPy as the main CAS

**Status:** Accepted (product owner, 2026-12-19)

## Context
The engine needs integration, limits, factoring, series, ODE solving and
polynomial algorithms. Writing a CAS from scratch would take years.

## Decision
Write the engine in Python 3.13. Use SymPy ≥ 1.15 (BSD) as the main answer
engine and algorithm library, accessed only through `incal.oracle` adapters.

## Evidence
Spike ([research/spikes](../../research/spikes/README.md)): SymPy 1.15rc3's
`manualintegrate` produced complete textbook step trees for 81/81 test
integrals in 13.7 s total; 1.14 managed 70/81 in 49 s.

## Consequences
- + Largest permissive CAS; existing step sources (`manualintegrate`,
  `classify_ode`); easy for mathematicians to contribute.
- − 10–100× slower than C/C++/Rust: mitigated by worker pools, caching,
  memoization, and moving hot paths to native libraries if needed.
- − SymPy auto-simplifies and changes APIs between versions: mitigated by our
  own IR ([ADR-0004](0004-own-expression-ir.md)) and pinned versions.

## Alternatives
- Rust/C++ CAS from scratch (fast, small WASM; years of work).
- TypeScript + CortexJS Compute Engine (browser-native; weak at integrals,
  limits, ODEs).
