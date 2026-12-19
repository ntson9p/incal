# 05 · The step engine

The step engine produces **human-style derivations**. It is the product's core
value and the part that grows forever, so it is designed for *adding rules
cheaply and safely*.

Design sources ([research](research/03-step-generation-methods.md)):
Photomath's rule = pattern + transformation + texts; the IDEAS framework's
strategy combinators; SymPy's `manualintegrate` rule trees; mathsteps' step
records with change groups; Rubi's rule base; search over rewrite rules with a
pedagogical cost.

## 1. Vocabulary

| Term | Meaning | Example |
|---|---|---|
| **Goal** | A task to accomplish on an expression | `Integrate(x·e^x, x)`, `Limit(sin x / x, x→0)`, `Simplify(…)` |
| **Rule** | One named, explainable move | power rule, u-substitution, L'Hôpital, "combine like terms" |
| **Strategy** | How to combine rules for a goal: order, choice, repetition | "try table → linearity → substitution or parts → …" |
| **Step** | A recorded rule application: before, after, why | "Apply integration by parts with u = x, dv = e^x dx" |
| **Solution** | A tree of steps + final answer + conditions | — |

## 2. Rules

There are two kinds of rule, and both are explainable steps.

### 2.1 Rewrite rules (expression → equivalent expression)

Used for algebra, trig identities, and the local derivative rules.

```python
@rewrite_rule(
    id="alg.combine_like_terms",
    pattern=Add(Mul(a_, t_), Mul(b_, t_), rest___),  # AC matching
    guard=lambda m: m.a.is_number and m.b.is_number,
    cost=1, level="pre-algebra",
    text="combine-like-terms",          # Fluent message key (short + long variants)
)
def combine_like_terms(m, ctx):
    return Add(Mul(fold(m.a + m.b), m.t), *m.rest)
```

### 2.2 Goal rules (goal → sub-goals + how to combine their results)

Used where the problem splits into smaller problems: linearity of integrals,
substitution, parts, L'Hôpital, case splits.

```python
@goal_rule(
    id="int.parts",
    goal=Integrate, cost=4, level="calc2",
    text="integration-by-parts", method_note="method-integration-by-parts",
)
def integration_by_parts(goal, ctx):
    for u, dv in liate_candidates(goal.integrand, goal.var):   # ordered: LIATE
        yield Plan(
            bindings={"u": u, "dv": dv},
            subgoals=[Differentiate(u, goal.var), Integrate(dv, goal.var)],
            then=lambda du, v: Plan(
                show=Sub(Mul(u, v), Integral(Mul(v, du), goal.var)),
                subgoals=[Integrate(Mul(v, du), goal.var)],
                then=lambda w: Sub(Mul(u, v), w),
            ),
        )
```

Key property: **solvers call solvers.** The derivative `du` inside integration
by parts, or `f'` and `g'` inside L'Hôpital's rule, are solved by the
derivative solver and appear as collapsible sub-solutions. Every problem
family therefore benefits from every other one.

### 2.3 Rule metadata

| Field | Purpose |
|---|---|
| `id` | stable, namespaced (`int.parts`, `lim.lhopital`, `alg.factor.diff_squares`); used in logs, tests, analytics |
| `pattern` / `goal` + `guard` | when the rule applies; guards check side conditions (`n ≠ −1`, `c` free of `x`) |
| `cost` | pedagogical cost: small for familiar moves, large for advanced ones; drives the search |
| `level` | curriculum level (pre-algebra … university); lets a user ask for "high-school methods only" |
| `text` | message key for short and long explanations |
| `method_note` | optional key for a "how this method works" card |
| `adds_conditions` | conditions to record (`x ≠ 0`, `θ ∈ (−π/2, π/2)`, extraneous-root check) |
| `inverse` / `buggy_twin` | optional, for a future "check my steps" tutor (IDEAS-style diagnosis) |

Rules live in Python modules grouped by family, are registered declaratively,
and each has unit tests and at least one golden example.

## 3. Strategies

A small combinator language, modelled on IDEAS:

| Combinator | Meaning |
|---|---|
| `seq(a, b, …)` | apply in order; all must succeed |
| `first(a, b, …)` | the first one that applies (deterministic preference) |
| `alt(a, b, …)` | all that apply are explored by the search (§4) |
| `repeat(s)` / `fixpoint(s)` | apply while it changes something |
| `attempt(s)` | apply if possible, otherwise do nothing |
| `somewhere(s, order=innermost)` | apply at some sub-expression (traversal) |
| `when(guard, s)` | conditional |
| `label(key, s)` | group the resulting steps under one collapsible parent with a title |

Example — the top-level integration strategy:

```python
integrate = label("integrate", first(
    table_lookup,                          # ∫x^n, ∫e^x, ∫1/(1+x²), …
    linearity,                             # split sums, pull out constants
    alt(                                   # explored by search, cheapest wins
        derivative_divides,                # ∫ f(g(x)) g'(x) dx
        u_substitution,
        parts_liate, tabular_parts, cyclic_parts,
        trig_powers, product_to_sum,
        partial_fractions, complete_the_square,
        trig_substitution, rationalizing_substitution, weierstrass,
        rewrite_then(integrate),           # algebraic rewrite, then retry
    ),
    rubi_provider,                         # breadth (Phase 2–3)
    answer_only,                           # oracle answer, marked "no steps"
))
```

## 4. Search: choosing the best human-like path

Many goals have several valid derivations. The engine explores an **AND/OR
tree** (OR = alternative rules, AND = all sub-goals of a goal rule) with
**best-first search** under a budget.

- **Cost of a solution** = Σ rule costs + α·(number of steps) + β·(peak
  expression size) + γ·(special functions in the answer) + δ·(complex numbers
  introduced) + ε·(final-answer "ugliness": size compared with the oracle's
  answer or Rubi's optimal antiderivative).
- **Weights** are tuned against a set of solutions written by teachers (the
  golden set), so "best" means "closest to what a teacher would do".
- **Memoization** by the canonical key of each goal: the same sub-integral
  reached by two paths is solved once.
- **Budgets**: wall time, number of expanded nodes, depth (guards against
  loops such as repeated parts or L'Hôpital cycling).
- **Determinism**: ties broken by rule id, then by canonical order.
- **Alternatives**: keep the best solution per *first method* (substitution vs
  parts vs …) to offer "Solve another way".

### 4.1 Target-directed simplification

Free-form "simplify" is ill-defined, and blind rewriting produces long,
aimless step lists. Instead:

1. Ask the oracle for the **target** form (SymPy `cancel`, `factor`,
   `trigsimp`, … depending on the goal), and verify target ≡ start.
2. Search for a short path of **teaching rules** from start to target
   (A* with a tree-edit-distance heuristic).
3. If no path is found within budget, show one step "Simplify" with the
   target and mark it as an algebraic simplification (still verified).

Optionally, an e-graph (equality saturation, e.g. the MIT-licensed `egglog`
Python package) can find the target and a raw proof; the raw proof is then
regrouped into teaching steps. This is an optimization to evaluate, not a
dependency.

**As built in Phase 1** (`incal.algebra.terms`, `incal.algebra.simplify`):
the target is not asked of SymPy but computed by a deterministic normal form
of our own (terms `c·Π bᵢ^eᵢ` with exact rational coefficients), so the
path is a fixed sequence of verified stages, each shown only if it changes
something:

| Stage | Rule id | What it does |
|---|---|---|
| 1. Simplify each term | `alg.simplify_terms` | multiply numbers, merge powers, negative powers as fractions; odd roots merged (`∛x·∛x² = x`), whole powers out of roots, `\|u\|² = u²` for real `u`, `e^{R ln w} = w^R` |
| 2. Take out a common factor | `alg.factor_common` | `e^x sin x + e^x cos x → e^x(sin x + cos x)`, clears fractions in a fraction |
| 3. Expand | `alg.expand` | distribute products over sums; expand small powers of sums when the result is smaller (`(x−1)² + (x+1)² → 2x² + 2`) |
| 4. Combine like terms | `alg.combine_like_terms` | collect, order polynomials by degree |
| 5. Cancel common factors | `alg.cancel` | shared powers of a sum's terms, then polynomial GCDs in one variable (`x`, or `sin x`) via exact `Q[x]` arithmetic |
| 6. Use identities | `trig.identities` | Pythagorean (circular and hyperbolic) and quotient/reciprocal identities (`−sin x/cos x → −tan x`, `1/cos² x → sec² x`) |

Every rewrite is sound for real values (or agrees as principal values, the
semantics the verifier evaluates); domain-dependent laws are guarded
(`√(x²)` stays, `(x³)^{1/4}` is not rewritten). Tangent and normal lines end
in slope-intercept form `y = mx + c` with `c` evaluated separately.

## 5. The step tree (data model)

```text
Step {
  id               stable within the solution
  rule_id          "int.parts"
  kind             rewrite | goal | subproblem | group | gap | info | check   (case_split: Phase 1)
  level            major | minor | trivial      (default display depth)
  title            {key, params}                (localized)
  explanation      {key, params}                (short; long variant on demand)
  method_note      key?                         (link to a method card)
  before, after    IR                            (rendered to LaTeX by the presenter)
  focus_before     [paths]                       (highlight what is being changed)
  focus_after      [paths]                       (highlight the result)
  bindings         {u: IR, du: IR, …}            (shown as "Let u = …")
  conditions_added [Condition]
  case             Condition?                    (for case branches)
  children         [Step]                        (sub-steps / sub-solutions)
  alternatives     [Solution]?                   ("another method")
  verification     {status: passed | numeric | unknown | failed, method}
}

Solution {
  problem: IR, task, assumptions[], answer: IR, answer_alt_forms[],
  conditions[], steps: [Step], engine_version, timings, status
}
```

Display rules:

- Default view shows `major` steps; `minor` are one click away; `trivial`
  (e.g. `1·x → x`) are folded into the parent's "after" expression.
- A `goal` step's children are: the problem rewritten in terms of the
  sub-goals, one `subproblem` step per sub-goal (whose children are that
  sub-solution's steps), and a final "combine" step.
- A `label` group (kind `group`) renders as a titled, collapsible block ("Simplify",
  "Find du").
- A `gap` step means "this transformation was done by an algorithm without
  step-by-step support" and names it, e.g. *"Integrated using the Risch
  algorithm"* — honest, never hidden.
- A `check` step is a side derivation under the step it checks (level L1,
  [13 §3.7](13-wolfram-alpha-parity.md#37-from-an-answer-to-steps)): under
  a gap that an engine closed with an antiderivative, "Check by
  differentiating" works out `d/dx` of the answer with the derivative rules
  and arrives at the integrand. A check changes nothing. The conditions its
  steps state are not the solution's, and its status does not weaken the
  solution's. A check that does not verify in full is dropped, not shown.

## 6. Explanations and localization

- Every text is a **message key + parameters**; parameters may be math (IR,
  rendered to LaTeX) or words. Files use **Project Fluent** (`.ftl`), which
  handles plural/gender/grammar differences between languages.

  ```ftl
  integration-by-parts =
      Apply integration by parts: { $formula }, with { $u } and { $dv }.
  integration-by-parts-why =
      We choose { $u } because it becomes simpler when differentiated (LIATE order).
  ```

- Three text levels, as Photomath does: **title** (≤ 6 words), **short
  explanation** (one sentence), **long explanation** (why this rule, on demand).
- **Method cards** (one per method: "Integration by parts", "L'Hôpital's
  rule", …) are hand-written Markdown per locale, linked from steps.
- Style guide for authors: present tense, "we", no jargon without a method
  card, always state *why* a non-obvious choice was made (choice of `u`,
  choice of substitution).

## 7. Conditions, cases and domains

- Rules declare the conditions they introduce; they are shown at the step and
  collected into the solution's `conditions` (e.g. "for x ≠ 0").
- Parameters create **case splits** (`∫x^n dx` with symbolic `n`: `n ≠ −1`
  and `n = −1`; `ax = b`: `a ≠ 0`, `a = 0`).
- Policy defaults (configurable): `∫\frac{1}{x}dx = \ln|x| + C`; always show
  `+ C`; trig substitutions state the interval of θ; equation solving checks
  for extraneous roots after squaring or multiplying by expressions.

## 8. "Wrap first, own later"

To get breadth quickly without giving up control:

1. **Wrap**: adapters translate existing step sources into our step tree
   - SymPy `manualintegrate` rule trees (BSD; 81/81 textbook integrals in the
     spike) — one template per rule class (≈ 60 classes);
   - SymPy `classify_ode` hints for ODEs;
   - a Rubi provider for integration breadth (Phase 2 spike).
2. **Own**: re-implement the most-used wrapped rules as native `incal` rules
   (better text, better intermediate forms, consistent highlighting). The
   usage analytics (§ observability in [02](02-architecture.md)) decide the
   order.

The step tree format is the same either way, so API clients and the
verifier never know the difference.

## 9. Developer tooling

- `incal explain "<latex>"` CLI: prints the step tree, the rules tried, the
  search frontier, and timings.
- A rule-explorer notebook/web page showing every rule that matches a given
  expression and why the others' guards failed.
- Golden-file workflow: `pytest --update-golden` writes new step trees for
  review; a reviewer approves the diff in the pull request.
