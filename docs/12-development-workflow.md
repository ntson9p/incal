# 12 · Development workflow: one developer with AI agents

`incal` is built by one developer with AI coding agents
([ADR-0010](adr/0010-agent-assisted-development.md)). Agents make code
writing cheap; **review becomes the bottleneck**, and agent-written math code
fails in specific ways (a missing side condition, a sign error in a template,
a test that only asserts what the code already does). This workflow keeps
throughput high while making those failures visible.

The product rule stays absolute: **LLMs are used to build `incal`, never by
`incal`.** Nothing in the shipped engine calls a model.

## 1. Principles

1. **Contracts first, by hand.** The IR, the rule/strategy API, the step-tree
   schema, the verifier and the report are designed and reviewed carefully in
   Phase 0. Everything else is generated against them.
2. **Small, uniform work units.** One rule group, one ambiguity group, one
   template set, one corpus. Each is independently testable and mergeable, so
   many agents can work in parallel without conflicts.
3. **Trust mechanics, not claims.** A rule is correct because the verifier and
   an independent CAS agree on every test case — never because an agent says
   so. Expected answers in tests are computed by oracles, not written by
   agents.
4. **Independent tests.** The agent that writes adversarial tests for a rule
   group does not see the implementation (the same idea as the two-engine
   design).
5. **Review rendered math.** The developer reviews the HTML report's step
   diffs first and code second.
6. **Determinism everywhere.** Same input, same output, in tests and in
   production.

## 2. A work package

Every task given to an agent follows the same template.

| Part | Content |
|---|---|
| Spec | the family/rule group, links to the design sections, 5–10 worked examples written or approved by the developer |
| Deliverables | rules + Fluent message texts + unit tests + golden examples + corpus additions |
| Constraints | conventions in `CLAUDE.md`; no new dependency without an ADR; no SymPy calls outside `incal.oracle` |
| Acceptance | all automatic gates (§3) green; corpus report attached; HTML diff of changed solutions attached |

Agents work on separate branches/worktrees; each package lands as one pull
request.

A phase that starts while the previous one is still being released lives on
a `phase-N` branch cut from the release candidate (Phase 4 starts on
`phase-4` from the frozen v1 contract, while `main` waits for the v1.0.0
tag). CI runs on every `phase-*` branch; the branch merges into `main` once
the release is tagged, and fixes made on `main` meanwhile are merged into it.

## 3. Automatic gates (CI)

| Gate | Catches |
|---|---|
| `ruff`, `mypy --strict` | style drift, type errors |
| Unit + property tests (Hypothesis), in eight parallel parts (`engine/tools/shard_tests.py`) with one coverage gate | wrong rules, missing guards |
| **Verification of every golden and corpus solution** (0 failures allowed) | wrong steps or answers |
| **Coverage non-regression** per family (full / partial / answer-only) | a change that breaks other problems |
| **Determinism**: run the corpus twice with different `PYTHONHASHSEED`, compare bytes | hidden set/dict-order or randomness bugs |
| Latency budget per family | accidental exponential searches |
| **No-LLM / no-network guard**: dependency allowlist for `engine/`; banned imports (`openai`, `anthropic`, `transformers`, `torch`, `requests`, `httpx`, …) via an import linter; engine tests run with network disabled | violations of the core constraint |
| No `sympify` / `eval` / `parse_expr` on strings | security hole |
| Golden files changed ⇒ PR must carry the rendered diff | silent changes to steps |

## 4. Human review (the developer)

Review in this order; stop at the first problem.

1. **Rendered step diffs** (HTML report): are the steps correct, natural,
   not too long? Is the chosen method the one a teacher would use?
2. **Guards and side conditions** of new rules: domains, `≠ 0`, branch cuts,
   `n ≠ −1`, absolute values in logarithms, intervals for trig substitutions.
   This is where subtle math bugs hide.
3. **Message texts**: short, present tense, say *why* for non-obvious choices.
4. **Code**: only what touches the contracts or performance.

Monthly, review 50 random solutions from production or the corpora with the
rubric in [07](07-verification-and-quality.md) (correct · clear · appropriate
method · not too long). If a math teacher is available occasionally, this is
the most valuable place for their time.

## 5. Corpora generated with agents

- Agents generate textbook-style problems per family and difficulty (in
  LaTeX), so corpora are license-clean and as large as needed.
- **Expected answers come from oracles** (SymPy, Giac, FriCAS), never from
  the agent. Problems on which oracles disagree or fail go to a triage list.
- Each corpus records its generator prompt and seed for reproducibility; the
  corpus itself is committed, so the build never depends on an agent.
- External corpora (Rubi test suite, MIT) complement the generated ones.

## 6. Suggested agent roles

| Role | Does | Does not |
|---|---|---|
| Builder | implements one work package | change contracts |
| Adversary | writes edge cases and property tests from the spec alone | read the implementation |
| Corpus | generates problem sets; runs oracles; files disagreements | write expected answers by hand |
| First reviewer | checks conventions, gates, report completeness | approve merges |
| Spike team | builds competing prototypes in parallel (e.g. the three Rubi providers) on one benchmark | choose the winner |

## 7. Known failure patterns to watch for

- A rule without its guard (`∫x^n` applied at `n = −1`; `\ln(ab) = \ln a +
  \ln b` without positivity).
- Template sign or factor errors that the final-answer check misses because a
  later step compensates (per-step verification catches these).
- `simplify(...) == 0` used as proof (it fails on true identities and is not
  allowed as the only check).
- Snapshot tests that freeze whatever the code produced without review.
- Rules that rewrite back and forth (loops), caught by search budgets and
  latency gates.
- Non-determinism from iterating over sets of symbols.

## 8. `CLAUDE.md`

The repository root contains a `CLAUDE.md` with the project's conventions and
pointers into these documents, so every agent session starts with the same
rules.
