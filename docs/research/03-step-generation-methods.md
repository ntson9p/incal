# Research report: building a deterministic step-by-step math solver (December 2026)

**Summary.** Every commercial solver with public details builds its steps from hand-written, human-style rules and heuristics. None of them traces the internals of a CAS algorithm. Where LLMs appear, they sit on the edges: reading photos, chat, and extra "explanations". The best open design pieces are IDEAS (a strategy combinator language), Photomath's rule = pattern + transformation + texts, SymPy's `manualintegrate` rule tree, mathsteps' step records, and Rubi's rule set and test suite.

Anything I couldn't confirm from a primary or official source is marked "unverified".

## 1. Commercial products

**Wolfram|Alpha**
- The step programs are Wolfram Language code. The 2009 announcement says they use "a combination of basic algorithms and heuristics… a logical formulation of the natural methods used by humans", built on Mathematica pattern matching (https://blog.wolframalpha.com/2009/12/01/step-by-step-math/).
- The 2017 update says the steps are not precomputed, and that it does not trace the algorithms Mathematica uses to get the answer (such as Risch): it "take[s] the approach a human would most likely take", searching for substitutions or parts. It adds collapsible sub-steps and hints, and says the solutions are reviewed by PhD-level staff (https://blog.wolfram.com/2017/09/07/a-new-level-of-step-by-step-solutions-in-wolframalpha/).
- Wolfram's own documentation says the limit answers come from Mathematica's `Limit`, which "doesn't necessarily perform the computation the same as a human would". So the answer engine and the step engine are separate.
- Wolfram's 2025 LLM features (Notebook Assistant) are separate products. I found no evidence that W|A's steps use an LLM.

**Symbolab**
- Built by EqsQuest (Israel) and launched in 2011 as a semantic search engine for math. Course Hero bought it in October 2020; it is now part of Learneo (https://en.wikipedia.org/wiki/Symbolab).
- Its only patent I found, US 9,323,741, covers search over math expressions with a Dynamic HMM, not step generation (https://patents.justia.com/assignee/eqsquest).
- Wikipedia says it "relies on machine learning". The technical detail behind that is unverified.
- Today the solver page says "AI explanations are generated using OpenAI technology" and carries a disclaimer on its AI chat (https://www.symbolab.com/solver). So the LLM is an add-on layer; that the core step engine is deterministic is likely but unverified.

**Photomath (Google)**
- Google completed the acquisition in 2023.
- Neural networks read the image (OCR). Then "a problem-solving algorithm… expert system" produces "machine-generated solution steps"; Plus adds "third-level steps" (https://support.google.com/photomath/answer/14328660).
- Its engineering blog describes an in-house DSL ("PMS") run by a C++ interpreter. Each rule has a template (pattern), a transformation, and texts (a brief one and an in-depth one), and a step is an expression, the transformed expression, and texts (https://medium.com/photomath-engineering/advantages-of-using-functional-programming-in-photomath-step-by-step-solutions-e3909f899871).
- This is the closest public analogue to what you want to build.

**Microsoft Math Solver**
- It descends from Microsoft Math 1.0–4.0 (2006–2011). Its pipeline is a query analyzer (parse tree), then "solver engines that generate solutions and steps".
- It was retired on 7 July 2025 (https://en.wikipedia.org/wiki/Microsoft_Math_Solver).
- Whether it reused the desktop engine is unverified.

**Mathway, MathPapa, Cymath**
- Mathway: first used in 2008 by Bagatrix Solutions (per its trademark record). Chegg bought it in June 2020 for about $100M (https://www.businesswire.com/news/home/20200604005631/en). How its engine works is not public (unverified).
- MathPapa: a one-person product by Robert Ikeda. Its internals are not public.
- Cymath: says it "combines AI and heuristics". Its internals are not public.

**Maple** (an open, documented reference point)
- `Student:-Calculus1:-ShowSolution` shows steps for derivatives, integrals and limits.
- `Student:-ODEs:-ODESteps` (Maple 2021) shows steps for separable, linear, Bernoulli, exact and constant-coefficient ODEs (https://aws.webstore.maplesoft.com/products/maple/new_features/Maple2021/PDFs/SolutionSteps.pdf).

## 2. Academic and open frameworks

**IDEAS** (Heeren, Jeuring, Gerdes; Haskell package `ideas` 1.9.1, Apache-2.0)
- A strategy is a context-free grammar whose alphabet is rewrite rules.
- Combinators: sequence `<>`, choice `<|>`, a fixed point (giving `many`/`repeat`), left-biased choice, `not`/`check`, and traversals (`somewhere`, `oncetd`, `bottomUp`).
- `label` attaches hints or text without changing what the strategy accepts.
- Because a strategy is a grammar, checking a student's steps becomes a parsing problem. The same strategy gives you worked solutions (`derivation`), next-step hints (`allfirsts`), and diagnosis, including "buggy rules" and "buggy strategies" for common mistakes.
- It is used by Math-Bridge, which is built on ActiveMath.
- Sources: https://cs.ou.nl/members/bastiaan/StrategiesForExercisesJournal.pdf and https://hackage.haskell.org/package/ideas

**Aplusix** (Nicaud et al.): a library of correct and *incorrect* rewrite rules plus heuristic search, used to diagnose the step a student took from expression A to B (https://hal.archives-ouvertes.fr/hal-00962025).

**Stratego, Maude, ELAN**: general strategy languages for term rewriting. They are useful for design ideas, not as runtimes for this product.

**Heuristic integrators**
- SAINT (Slagle, 1961) used tree search. SIN (Moses, 1967) organised its methods to mimic an expert, starting with cheap checks such as derivative-divides (https://dspace.mit.edu/handle/1721.1/6900).
- That staged "cheap pattern first, heavy algorithm last" design is still the right template.

**Rubi**
- Over 6,700 rules arranged as a decision tree on the form of the integrand. MIT license (https://rulebasedintegration.org/, https://github.com/RuleBasedIntegration/Rubi).
- It can show steps: `Steps`/`Step` collect `RubiRule[…]` and `RubiIntermediateResult[…]` objects.
- The rules aim for optimal (small) antiderivatives, not for teaching. Many rules are reduction formulas that students never see. The project has been frozen since Albert Rich died in 2023.

**SymPy `manualintegrate`** (BSD)
- `integral_steps()` returns a tree of rule objects: `URule`, `PartsRule`, `CyclicPartsRule`, `RewriteRule`, `PiecewiseRule`, `AlternativeRule`, `DontKnowRule`, and others.
- SymPy Gamma's `intsteps.py` and `diffsteps.py` turn those trees into prose.
- `classify_ode` lists every ODE method ("hint") that applies, without solving. It is a good method selector for ODE steps.

**mathsteps** (Socratic/Google; Apache-2.0; archived 2024)
- Each step records `oldNode`, `newNode`, `changeType`, nested `substeps`, and `changeGroup` marks on the nodes that changed, for highlighting.
- Rules apply one change and then restart the search. Each rule chooses whether to look at parents or children first.
- It flattens + and × into n-ary nodes but keeps the student's own subtraction and division forms when printing.
- Source: https://dev.to/evykassirer/stepping-into-math-open-sourcing-our-step-by-step-solver

**Search-based step generation**
- Lioubartsev (KTH, 2016) treats choosing steps as a graph search over small rewrite rules with A* variants and a complexity heuristic. A survey of students rated the solutions "competent" but below human-written ones (https://www.diva-portal.org/smash/get/diva2:945222/FULLTEXT01.pdf).
- O'Rourke et al. used Answer Set Programming to enumerate every valid solution for small algebra problems (unverified; the PDF was unreachable).

**E-graphs (egg)**
- Equality saturation finds a simplest equivalent form. egg's "explanations" give back the proof as a linear sequence of rewrites.
- Finding the minimal proof is NP-complete. A greedy O(n log n) method gives small proofs (Flatt et al., FMCAD 2022, https://arxiv.org/abs/2209.03398).
- The raw rewrite sequences are fine-grained and not teaching-oriented, so they need regrouping before display.

**Limits**
- Gruntz's MRV algorithm (ETH thesis, 1996) is the right *answer* engine but produces no human-style steps.
- Human-style limit strategies run: direct substitution → factor or rationalize → standard limits → L'Hôpital (guard against loops) → series → squeeze theorem.

## 3. Making steps readable

- **Granularity:** steps form a tree with levels (Photomath has three; Wolfram uses hint blocks with expandable sub-steps; mathsteps uses `substeps`). Group related micro-rules (for example "add fractions") into one parent step.
- **Highlighting:** store the tree path of the rewritten subterm, as in mathsteps' `changeGroup`, and colour both the "before" and "after" terms.
- **Text:** use a message key plus parameters, rendered through translation templates (ICU MessageFormat or Fluent). Keep a short and a long text per rule, as Photomath does, plus a method note ("Integration by parts: ∫u dv = uv − ∫v du").
- **Domain conditions:**
  - Carry assumptions explicitly: dividing by x adds x ≠ 0; squaring both sides means re-checking for extraneous roots; ∫1/x gives ln|x| + C.
  - Prefer antiderivatives that stay continuous on the largest possible intervals (Jeffrey and Rich's method for spurious discontinuities in trigonometric integrals: https://reduce-algebra.sourceforge.io/manual/manualse191.html).
  - Split into cases as explicit branch nodes and present piecewise results.

## 4. Correctness without AI

- **Theory:** deciding whether an expression is zero is undecidable for expressions built with sin, exp and abs (Richardson 1968, https://en.wikipedia.org/wiki/Richardson%27s_theorem). Any verifier is therefore heuristic.
- **Per-step check:**
  - Evaluate before and after at random points in the assumed domain, using high precision (mpmath, or Arb in FLINT 3). Interval arithmetic (ball enclosures) separates "definitely nonzero" from "unknown".
  - Avoid branch cuts and poles; use complex points only where you mean complex semantics.
  - For polynomials, random evaluation is a probabilistic proof (Schwartz–Zippel).
- **Final checks:**
  - Integrals: differentiate and compare. Antiderivatives may differ by constants that change between intervals, so test that d/dx(F − G) = 0, not that F = G.
  - Equations: substitute the roots back.
  - ODEs: check the residual.
  - Limits: evaluate numerically along sequences approaching the point.
- **Cross-checks:** in CI, compare against a second CAS (SymPy, Maxima, FriCAS, Giac). Not at runtime.
- **Pitfalls:**
  - Numeric false positives: cancellation, and points that happen to lie on a special subset.
  - √(x²) ≠ x.
  - Branch cuts of log, √ and arcsin.
  - L'Hôpital cycles.
  - Integrands like 1/(x−a) where the parameter is unknown.

## 5. Test corpora

| Corpus | Size / format | License | Notes |
|---|---|---|---|
| Rubi test suite | 72,000+ problems, each with an "optimal antiderivative"; in Mathematica, Maple, Maxima and Axiom syntax | MIT | https://github.com/RuleBasedIntegration |
| Abbasi integration tests, Summer 2024 | 106,812 integrals | see site | Solve rates: Mathematica 97.4%, Rubi 93.1%, Maple 83.8%, FriCAS 77.2%, Giac 57.5%, Maxima 52.5%, SymPy 42.2%. Grades A/B/C/F by antiderivative quality and size (https://12000.org/my_notes/CAS_integration_tests/reports/summer_2024/indexchapter1.htm) |
| SymPy tests | e.g. `integrals/tests/test_manual.py`, ODE tests | BSD | |
| mathsteps tests | algebra step tests | Apache-2.0 | |
| DeepMind mathematics_dataset | generated problems, answers only | Apache-2.0 | |
| MATH | 12,500 competition problems with written solutions | MIT | content comes from competition problems; check provenance |
| AMPS | about 5M Mathematica-generated problems; 37 of 100 modules include LaTeX step-by-step solutions | license not stated | |
| GSM8K | arithmetic word problems | MIT | |
| Lample & Charton integration data | | CC BY-NC 4.0 | non-commercial only |
| OpenStax Calculus | textbook exercises | CC BY-NC-SA 4.0 | non-commercial only |

## Design recommendations

**1. Use two engines.**
- An *answer engine*: a full CAS (SymPy, Giac or FriCAS class) running Risch-style or Rubi-style integration, Gruntz limits and `dsolve`.
- A *step engine*: rules written for teaching.
- The step engine's result must agree with the answer engine's (verified) before steps are shown.

**2. Step data model.** Steps form a tree. Each step holds:
`{rule_id, before, after, focus_paths[], bindings (u=…, du=…), assumptions_added[], side_conditions[], case_branch?, children[], level (major/minor/trivial), text_key + params, method_note_key, verified: pass|fail|unknown}`.
Include `Alternative` nodes so you can offer "another method".

**3. Rules.** Each rule is a guarded pattern plus a transformation, with:
- a teaching cost and a curriculum level,
- short and long text keys,
- an optional inverse or buggy twin, for diagnosing student steps later.

Write rules as data in a DSL, as Photomath does, not scattered through code.

**4. Strategies.** Use IDEAS-style combinators with labels. Labels become collapsible groups and hint text. Each domain gets an ordered strategy, for example for integrals: table lookup → linearity → derivative-divides / u-substitution → parts (LIATE order) → trig identities → partial fractions → trig substitution → Weierstrass → Rubi-like reductions → fallback.

**5. Choosing the "best" path.**
- Search the AND/OR tree (integrals split into sub-integrals) with bounded best-first or A* search and memoisation.
- Cost = sum of rule costs (familiarity and level), plus expression size (leaf count), plus penalties for special functions or complex numbers, plus the number of steps.
- Break ties deterministically so the same input always gives the same steps.
- Tune the weights against a small set of solutions written by human teachers.
- Use an e-graph only to find the *target* simplified form; then replay a teaching rule set toward that target.

**6. When the step engine fails.**
- Show the steps that worked, then a clearly marked gap ("solved by algorithm X"), then the verified answer.
- If even the answer engine fails or verification is unknown, say so instead of showing an unchecked result.
- Log every failure and feed it back into rule development, using the corpora above as regression tests.
