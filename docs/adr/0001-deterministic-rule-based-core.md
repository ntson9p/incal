# ADR-0001: Deterministic, rule-based core; no LLM

**Status:** Accepted (product requirement)

## Context
The product must solve math problems and explain them step by step without
calling an LLM API or hosting an LLM. Users must be able to trust every step.

## Decision
All answers come from computer-algebra algorithms; all steps come from
hand-written rules and strategies; all text comes from localized templates.
Same input and engine version produce the same output.

## Consequences
- + Reproducible, testable, cacheable, cheap to run, no hallucinated steps.
- + Steps can be verified mechanically ([ADR-0008](0008-two-engines-and-verification.md)).
- − Coverage of steps grows only as fast as rules are written; the long tail
  falls back to "answer only".
- − Natural-language word problems are out of scope.

## Alternatives
- LLM-generated explanations on top of CAS answers (rejected by requirement;
  also unverifiable prose).
