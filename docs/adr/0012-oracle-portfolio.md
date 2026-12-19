# ADR-0012: Oracle portfolio of open-source engines, verified and ranked

**Status:** Accepted (product owner, 2026-12-19: the full portfolio of SymPy, Rubi rules, FriCAS, Giac and Maxima, with PARI/GP added in Phase 7)

## Context
[ADR-0011](0011-wolfram-alpha-math-parity.md) sets the target: answers
comparable to Mathematica's across all of Wolfram|Alpha's mathematics. No
single open engine is close to that:
- On Abbasi's 106,812-integral benchmark, SymPy solves 42.2%, Giac 57.5% and
  FriCAS 77.2%. The union of open engines including Rubi solves **98.3%**,
  against Mathematica's 97.4%
  ([research 05](../research/05-open-source-answer-parity.md)).
- Engines also return **wrong answers**. In our 88-problem spike SymPy
  returned 2 and FriCAS 1. The union solved 87 problems, against 79 for SymPy
  alone and 85 for the best single engine (Maxima)
  ([spike 3](../../research/spikes/README.md#spike-3-multi-engine-portfolio)).
- Sage already combines engines, but uses a first-answer-wins chain with no
  verification.

ADR-0006 already made Giac the second oracle and FriCAS optional.

## Decision
1. Run a **portfolio** of engines behind `incal.oracle`. Each engine has one
   adapter with the same contract (`capabilities`, `solve`): SymPy (in
   process); FriCAS, Giac, Maxima (with `maxima-share`) and PARI/GP as warm
   **subprocess pools**; mpmath and python-flint for numerics. Rubi's MIT
   rule set will be compiled into `incal` rules; the method is decided by
   the Phase 2 spike. Engines are added per task as the roadmap needs them.
2. Every candidate answer is **verified** before it can be shown
   ([13 §3.5](../13-wolfram-alpha-parity.md#35-verification-per-task)).
   Verified candidates are **ranked** by form complexity with penalties,
   then by engine priority per task. The result does not depend on which
   engine finished first.
3. GPL engines run **only as separate processes** that talk through pipes.
   No GPL-2-only code is linked into the AGPL engine.
4. Engine output is read by **our own per-engine grammars** into `incal.ir`,
   never by `sympify`/`eval`.
5. Every solution records the engines and versions it used. Without the
   engines, `incal` still runs on SymPy alone, with lower coverage.

## Alternatives considered
- **SymPy only.** Simplest, but 42% vs 97% on integrals and many gaps
  elsewhere. Rejected as the end state; kept as the minimal configuration.
- **Build on Sage or passagemath's symbolic layer.** Sage has every
  interface, but is large and pins Python versions, and its symbolic layer
  would replace our IR (ADR-0004). Rejected as the core. Individual
  passagemath wheels remain an option for packaging engines.
- **Use Mathematica or the Wolfram Engine at runtime.** Proprietary. A
  production licence is required, and that conflicts with ADR-0006 and
  self-hosting. Rejected.
- **One fallback chain (Sage-style).** Cheaper, but returns unverified and
  often non-optimal forms. Rejected.

## Consequences
- \+ Answer coverage near Mathematica's where open engines are strong:
  integrals (with Rubi), limits, sums, number theory, polynomial systems.
- \+ Cross-checking between engines strengthens verification.
- \+ Engine output is never trusted blindly; wrong answers become log entries,
  not user-visible errors.
- − Operations get more complex: five or more engine runtimes, warm pools,
  and a container of about 500 MB. Risk R17 in [11](../11-risks.md).
- − Each adapter needs a printer, a reader grammar, normalization rules and
  per-engine tests. This is a good fit for agent work packages.
- − Latency and CPU go up, because engines run in parallel. Budgets per task
  and the stop rule keep p95 bounded.
- − Engine upgrades can change answers. Versions are pinned and recorded, and
  upgrades are gated by the corpora.
