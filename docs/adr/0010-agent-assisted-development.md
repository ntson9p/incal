# ADR-0010: Solo developer with AI coding agents; LLMs only at development time

**Status:** Accepted (product owner, 2026-12-19)

## Context
One developer builds `incal`, with extensive help from AI coding agents. The
product requirement forbids LLMs in the solving core ([ADR-0001](0001-deterministic-rule-based-core.md)).

## Decision
- **LLMs are allowed at development time only**: to write code, rules, tests,
  message texts and documentation, which are then reviewed and committed.
  The shipped engine never calls an LLM and never loads a model.
- **Agent output is trusted only through mechanical checks**: every rule and
  every expected answer in a test is verified by the verifier and an
  independent CAS — never by an agent's claim. See
  [12 · Development workflow](../12-development-workflow.md).
- The architecture favours small, uniform, independently testable units
  (one rule, one ambiguity case, one template) so that many agents can work
  in parallel against stable contracts.

## Consequences
- + Code-writing throughput stops being the bottleneck; the plan can cover
  more problem families sooner.
- − The developer's **review time** becomes the bottleneck, especially for
  pedagogical quality and for rule guards (side conditions), where subtle math
  bugs hide. Mitigated by automatic gates and by reviewing rendered step
  diffs instead of code alone.
- − Bus factor of one: mitigated by thorough docs, ADRs, `CLAUDE.md`, and
  tests as executable specification.
