## Wolfram|Alpha math gap analysis (sources checked Dec 19, 2026)

**Summary.**
- Wolfram|Alpha (W|A) answers come from the Wolfram Language/Mathematica engine. Step-by-step solutions come from a separate set of heuristic step generators that cover less ground, and they are behind the Pro paywall.
- Mathematica leads open CAS engines by a wide margin:
  - **Integrals:** 97.4% vs SymPy 42.2%.
  - **ODEs:** 95.4% vs SymPy 71.5%.
- Using W|A's website or API as a stored oracle is barred by its terms. The Free Wolfram Engine is allowed "for demos and testing" during development, but there are grey areas (section 6).

---

### 1. Mathematics catalog (wolframalpha.com/examples/mathematics, 21 categories)

- **Elementary / Common Core:** arithmetic, exact fractions, order of operations, mixed numbers, evaluating expressions.
- **Numbers:**
  - integers, repeating decimals (`.0357142857...`), complex arithmetic
  - irrational/algebraic/transcendental tests (`Is sin(pi/17) an algebraic number?`)
  - **number recognition** (`-0.283882181415`, `express 4.8675 through pi and e`)
  - arbitrary precision (`pi to 1000 digits`), base conversion, number names, Roman/Mayan numerals, constants
- **Algebra:** equations and systems; symbolic solving (`a x^2+b x+c=0 for x`); factoring; partial fractions; simplification (`cos(arcsin(x)/2)`); domain and range; quaternions; finite groups and permutations; finite fields; matrices.
- **Calculus & analysis:**
  - indefinite, definite and improper integrals; higher and partial derivatives; one-sided limits
  - finite/infinite sums and products; Taylor/Laurent series at a point to order n
  - Fourier and Laplace transforms; **fractional calculus** (Caputo); vector analysis (grad, curl)
  - continuity and discontinuities; sequences; applications (area between curves, inflection points)
- **Differential equations:**
  - linear, nonlinear and inhomogeneous ODEs; IVPs; parameters
  - "find ODEs satisfied by sin 2x / J₂(x)"
  - numerical ODE methods by name (Runge–Kutta, implicit midpoint, adaptive RKF, Euler)
- **Mathematical functions:** domain/range, continuity, special functions (`zeta`, `sn(2.1,0.5)`, `d/dx Si(x)^2`), injective/surjective, period, parity, number-theoretic functions, integral/limit representations.
- **Trigonometry:** exact values, inverse trig, expand/factor identities, trig equations, laws of sines/cosines, spherical trig, RMS of periodic functions, closed-form value tables.
- **Linear algebra:** vector properties, cross product, linear independence (including symbolic and complex entries), matrix properties, products, row reduction, row/column/null space, eigenvalues, determinants.
- **Complex analysis:** poles (including within regions), residues, analytic function from a given real part, harmonic conjugate, Riemann surfaces, complex plots.
- **Discrete math:**
  - combinatorics (binomials, Frobenius number, partitions)
  - **sequence identification and continuation** (`5, 14, 23, ...`)
  - recurrence solving; graphs (named graphs, edge lists); lattices
- **Number theory:** factorization, nth prime, Diophantine equations, divisors/gcd, digit sums, continued fractions, special numbers.
- **Applied math:**
  - optimization: single-variable, multivariable, and constrained (`maximize e^x sin y on x^2+y^2=1`)
  - named numerical methods (Newton, bisection, trapezoid, Euler)
  - dynamical systems, game theory, fractals, packing
- **Logic & sets:** truth tables, DNF, logic circuits, set algebra/Venn diagrams, transfinite numbers.
- **Statistics:** descriptive statistics; linear, cubic and exponential fits; t-intervals, z-tests, sample size; random variables (`X~Poisson(7.3), EV[3X^4-7]`).
- **Probability:** dice, coins, poker, birthday problems, Bernoulli trials, probability formulas, distributions.
- **Plotting:** 1-variable and multiple curves, log scales, implicit curves, quadric surfaces, 2D/3D parametric, 3D surfaces, **inequality regions**, number lines, polar plots.
- **Geometry:** plane and solid figures, conic identification, transformations, polyhedra, higher-dimensional shapes, curves and surfaces, tilings, knots.
- **Knowledge-only categories:** continued fractions, definitions, famous problems.

Step-by-step coverage (Pro): arithmetic, statistics, differential equations, **proofs** (trig identities, induction, convergence of sums), algebra, trig, discrete math, geometry, calculus, linear algebra. Wolfram says this spans "over 200 topics" across math, chemistry and physics.

### 2. How results are built: pods, scanners and assumptions

From the API documentation:
- "Each category of output is contained in a rectangular pod" made of subpods, and "each pod is produced by a software component called a scanner."
- Wolfram|Alpha "ranks possible interpretations" of the query, shows the most plausible, and links to the others.
- Default time budgets: parse 5 s, scan 3 s, individual pod 4 s, format 8 s, total 20 s.
- Pods that time out are reported and can be recalculated. An async mode returns partial results.
- Pods have **states**, such as `DecimalApproximation__More+digits`, `Approximate form`, and `Step-by-step solution`.

**Verified pod set for `sin(x)`** (raw API XML in a public gist; the date of that capture is unknown). Format is pod (scanner):
- Input (Identity)
- Plots (Plotter)
- Alternate form (Simplification)
- Roots (Reduce)
- Properties as a real function (FunctionProperties)
- Series expansion at x=0 (Series)
- Derivative
- Indefinite integral
- Identities
- Global maxima/minima (GlobalExtrema)
- Alternative/Series/Integral representations (MathematicalFunctionData)
- Definite integral over a half-period, and mean square (InterestingDefiniteIntegrals)

Step-by-step states were attached to Roots, Derivative, Integral and the extrema pods.

**For numbers (verified in the docs):** pods for `pi` include Decimal approximation (Numeric scanner, "More digits") and Continued fraction (ContinuedFraction scanner).

**Typical pods for other inputs (from experience, not re-verified live; the site renders with JavaScript):**
- Fractions such as 1/7: repeating decimal, Egyptian fraction, number line, percent.
- Equations: real and complex solutions, root plot, number line.
- Integrals: Plots of the integral, Alternate forms, Series expansions; definite integrals add a visual area and Riemann sums.

**Assumption types relevant to math:**
- **Function:** "log 20" as natural vs base-10 log
- **AngleUnit:** sin(30) in degrees vs radians
- **ListOrTimes:** "3 x" as a product vs a list
- **ListOrNumber:** "1,234.5"
- **I:** imaginary unit vs a variable
- **NumberBase**
- **MixedFraction:** "3 1/2"
- **CoordinateSystem**
- **Clash:** e.g. pi as a constant vs a movie
- **FormulaSolve / FormulaVariable / FormulaSelect**

*Implication for incal:* build a registry of deterministic, time-budgeted "analyzers" (each one like a scanner) that turn one parsed object into ranked result cards. Add an explicit `Interpretation` object that carries the alternatives the user can switch between.

### 3. Step-by-step solutions

Features:
- Wolfram lists "Show Intermediate Steps", "Choose a Method" and "Show Hints".
- "Next step" and "Show all steps" buttons are reported by Hackaday and the Wolfram blog; the same 2017 post introduced drill-down intermediate steps (only one expanded at a time).
- Method choice for quadratics (factoring vs completing the square) was documented in a 2015 ASEE paper, and the 2014 blog lists multiple methods for ODEs.
- Definite-integral steps (2014) use antiderivative + fundamental theorem of calculus, with continuity checks and domain splitting at discontinuities.
- Long arithmetic, box-method multiplication and polynomial long division were added in 2022.
- Wolfram says solutions are "reviewed by a team of PhD's" (its own claim).

Access:
- The pricing page now says the free **Basic** tier does **not** include step-by-step solutions. (In 2017, signed-in free users got 3 per day.)
- **Pro:** $5/mo billed yearly; 2× computation time; Problem Generator.
- **Pro Premium:** $8.25/mo; 3× computation time.

Known gaps:
- When there is no closed form, it returns a numeric answer with no steps (ASEE 2015).
- Steps are absent for some queries; Wolfram's reply was that it keeps adding them.
- Users have reported step output disappearing from the API and Pro steps cutting off.
- Lack of steps for special-function or hard integrals: plausible because steps and answers come from different engines, but **unverified**.

### 4. Input handling and LLM involvement

**Input formats:**
- Natural language plus Wolfram Language syntax.
- TeX has been accepted since 2010, but the blog says it is "definitely not a reimplementation of TeX". Readers reported failures with `\,`, `\!`, `\left/\right`, `\limits` and extra braces; current status is **unverified**.
- API: "For mathematical queries, Wolfram|Alpha will also accept input formatted using presentation LaTeX or MathML."
- Math Input 2D template editor since 2021.
- Photo input in the apps (Pro).

**NLU:** The FAQ answers the "does it use AI?" question with "Not in a traditional sense", and describes linguistic methods "mostly unlike traditional NLP". I found **no evidence that W|A's own front end uses an LLM** (unverified for 2026).

**LLM products are on the outbound side**, i.e. W|A as a tool *for* LLMs:
- ChatGPT plugin (March 2023)
- LLM API
- Foundation Tool
- Cloud/Local MCP servers
- Agent One API (LLM + Wolfram)
- Notebook Assistant (needs Mathematica 14.1+)

**Engine:** W|A is implemented in the Wolfram Language (more than 15 million lines per Wolfram).

### 5. Weaknesses a new product could beat

1. **Steps are paywalled.** The free tier gets answers only.
2. **Steps cover less than answers.** Hard, numeric and special-function results often have no derivation.
3. **Timeouts.** "Standard computation time exceeded" on the free tier; Pro only multiplies the budget by 2–3×.
4. **Silent ambiguity choices.** `1/2x` is read as `(1/2)x`; `6÷2x` is read as `3x`. A community report shows mixed numbers being concatenated silently.
5. **Answer quality.** Only **73.5%** of Mathematica's integrals got Abbasi's grade A (optimal form and size), against 84.7% for Rubi. Many W|A antiderivatives are correct but not in textbook form.
6. **Dense output.** Reviews call it "overwhelming for beginners"; Symbolab is the usual pick for learning.
7. **No verification evidence or explicit conditions.** No checks (e.g. differentiating the antiderivative back) are shown. My inference: generic-case results come without the domain or branch conditions that applied.
8. **Restrictive terms.** No caching or self-hosting is allowed, and automation is banned.
9. **Fragile LaTeX handling** (see section 4).

### 6. Licensing: using Wolfram products as a development-time oracle

**Free Wolfram Engine for Developers** (legal.wolfram.com/terms/wolfram-engine/; no date on the page):
- Permitted: "Development but not production of software applications", including "pre-production/pre-distribution development of a product for Yourself or Your organization", and "Open-source projects approved by Wolfram".
- Prohibited: "running the Free Engine in a production software application;" and "running the Free Engine expressly to produce output for commercial or organizational use;"
- Data from Wolfram's **online services** (its knowledge data, not local symbolic computation) may not be "used to construct a database, stored (in whole or in part) in databases".
- FAQ: "You can use it during the development phase, and you can use for it for demos and testing." Also: it "does not permit you to use it for the express purpose of producing output", and "does not permit end-user use, except when this use is for further development." "You must get a production license before deploying your product."
- Benchmarking, comparison and publishing results are **not addressed** anywhere in the terms.
- **Reading:** a local differential test (compute with incal and with the Engine, compare, discard Wolfram's output) fits "testing". Grey areas are committing a Mathematica-generated reference corpus to a public AGPL repo, and running the Engine in public CI. Get written confirmation from wolframengine@wolfram.com, or apply for "approved open-source project" status. Never call `WolframAlpha[]` from the Engine.

**W|A API terms** (products.wolframalpha.com/api/termsofuse; no date on the page):
- Prohibits: "access, cache, store, retain or in any way compile any copies or portion of any Wolfram|Alpha content"; "use any means, including … script or programming, to scrape or mine the data"; "train artificial intelligence ("AI") models using data from the Services."
- "Your API Client is prohibited from caching Wolfram|Alpha content."
- Free tier is 2,000 non-commercial calls per month.

**Website terms** (wolframalpha.com/termsofuse):
- Use is allowed "only by a human being using a conventional web browser to manually enter queries one at a time"; "ad hoc, personal, non-commercial use only".
- "You are not allowed to use Wolfram|Alpha to create something that is likely or intended to be reused as a data source … or that in some other way serves as a replacement or alternative to using Wolfram|Alpha itself."

**Conclusion:** the W|A website and API are **not usable** as a stored or automated benchmark oracle. Only manual, ad hoc spot checks are allowed.

**Safer oracles:**
- Mathics, Giac, FriCAS, Maxima.
- Rubi's rule set and test suite. The Rubi JOSS repository is MIT-licensed; the license of the main repository is not verified.
- Abbasi's integral test files. These come from the Rubi suite, so check the licensing of the copies on 12000.org before redistributing them.

### 7. Engine benchmarks (Nasser Abbasi, 12000.org)

**Integration, Summer 2024 edition** (still the latest on an index dated 2025-08-31; 106,812 integrals):

| System | Solved | Grade A |
|---|---|---|
| Mathematica 14 | **97.367%** | 73.46% |
| Rubi 4.17.3 | 93.136% | 84.74% |
| Maple 2024 | 83.761% | 58.11% |
| FriCAS 1.3.10 | 77.213% | 50.54% |
| Giac 1.9 | 57.511% | 37.65% |
| Reduce | 54.34% | n/a |
| MuPAD | 52.841% | n/a |
| Maxima 5.47 | 52.537% | 36.59% |
| SymPy 1.12 | **42.166%** | 24.09% |

**ODEs, July 4, 2026** (28,076 ODEs, 3 minutes CPU each; the page describes **no verification** of solutions):

| System | Solved |
|---|---|
| Maple 2026.1 | 96.563% |
| Mathematica 15 | 95.355% |
| SymPy 1.14 | **71.524%** |

- FriCAS, Maxima and Giac are not part of the ODE test.
- The Kamke-only report (Nov 2024, 5 minutes per problem) gives Maple 88.61% and Mathematica 87.94%.

**Limits and sums:** I found **no published solve-rate benchmark**. Candidate test material: the Wester problem set (Maxima's `test_limits.mac`), Gruntz's thesis comparisons, and the 2023 study on limits outside the domain (Mathematica vs SymPy/Sage).

---

## Ranked checklist: math features W|A has that Symbolab-like solvers typically lack

1. **Engine breadth.** Hard integrals (target ≥ Rubi + FriCAS level), nonlinear ODEs, special-function closed forms. The gap with SymPy is about 55 points on integrals and 24 on ODEs.
2. **Analysis of a bare input.** Typing just an expression returns roots, alternate forms, domain/range/parity/period, derivative, integral, series, extrema, limits at ±∞ and plots.
3. **Explicit interpretation with switchable assumptions.** Log base, degrees vs radians, i as unit or variable, implicit multiplication, mixed numbers.
4. **Exact and arbitrary-precision numerics.** Decimal expansions, repeating decimals, continued fractions, closed-form recognition, algebraic/transcendental tests.
5. **Series and asymptotics.** Taylor, Laurent and Puiseux at any point and order.
6. **Sums and products.** Closed forms, plus convergence tests with steps.
7. **Integral transforms** (Laplace, Fourier, inverses) and **recurrence solving / sequence identification**.
8. **Numerical methods named step by step.** Newton, bisection, trapezoid, Euler, Runge–Kutta, with tables.
9. **Plotting breadth.** Implicit curves, inequality regions, 3D, parametric, polar, complex, number lines.
10. **Optimization.** Multivariable and constrained (Lagrange multipliers).
11. **Linear algebra depth.** Null/row/column spaces, symbolic linear independence, decompositions.
12. **Complex analysis.** Poles and residues in regions, harmonic conjugates.
13. **Proof-style steps.** Trig identity verification, induction, convergence.
14. **Statistics and probability.** Regression fits, inference tests, expectations of random variables.
15. **Logic and sets.** Truth tables, normal forms, Venn diagrams.
16. **Lower priority:** fractional calculus, groups and finite fields, quaternions, function-representation knowledge, geometry objects, game theory.

**Where incal can beat W|A outright:**
- Free, unlimited steps.
- A step derivation for every answer it returns.
- Verification certificates and explicit conditions shown to the user.
- Textbook-optimal antiderivative forms.
- Strict LaTeX parsing that reports ambiguity instead of guessing silently.
- Self-hosting and a cacheable API.

### Sources
- https://www.wolframalpha.com/examples/mathematics (and its subpages: /calculus-and-analysis, /algebra, /discrete-mathematics, /applied-mathematics, /linear-algebra, /number-theory, /differential-equations, /statistics, /geometry, /mathematical-functions, /probability, /plotting-and-graphics, /complex-analysis, /trigonometry, /logic-and-set-theory, /numbers)
- https://www.wolframalpha.com/examples/pro-features/step-by-step-solutions
- https://www.wolframalpha.com/pro/step-by-step-math-solver
- https://www.wolframalpha.com/pro/pricing
- https://www.wolframalpha.com/pro
- https://www.wolframalpha.com/faqs/
- https://products.wolframalpha.com/api/documentation
- https://products.wolframalpha.com/api
- https://products.wolframalpha.com/llm-api/documentation
- https://gist.github.com/onewheelskyward/12744bf7bb9f13e4e4cb6a648809a6ed
- https://blog.wolfram.com/2017/09/07/a-new-level-of-step-by-step-solutions-in-wolframalpha/
- https://blog.wolframalpha.com/?p=25741 (2014)
- https://blog.wolframalpha.com/?p=28738 (2014, definite integrals)
- https://blog.wolframalpha.com/?p=4285 (2009/2019)
- https://blog.wolfram.com/2022/08/26/step-by-step-arithmetic-methods-with-wolframalpha-pro/
- https://blog.wolframalpha.com/?p=9112 (TeX input, 2010)
- https://blog.wolfram.com/2021/08/26/a-new-way-to-ask-wolframalpha-questions-with-math-input/
- https://hackaday.com/2017/09/12/wolfram-alpha-shows-its-work
- https://peer.asee.org/54472.pdf (Farahani & Zhang, ASEE PSW 2015)
- https://www.wolfram.com/for-agents.md
- https://writings.stephenwolfram.com/2023/03/chatgpt-gets-its-wolfram-superpowers/
- https://www.wolfram.com/mathematica/how-mathematica-made-wolframalpha-possible.html
- https://community.wolfram.com/groups/-/m/t/335149
- https://community.wolfram.com/groups/-/m/t/3741202
- https://plus.maths.org/content/comment/10880
- https://www.jotform.com/ai/best-math-ai/
- https://legal.wolfram.com/terms/wolfram-engine/
- https://www.wolfram.com/engine/faq/
- https://products.wolframalpha.com/api/termsofuse
- https://www.wolframalpha.com/termsofuse
- https://www.12000.org/my_notes/CAS_integration_tests/reports/summer_2024/indexchapter1.htm
- https://www.12000.org/my_notes/CAS_integration_tests/S1.htm
- https://www.12000.org/my_notes/CAS_ode_tests/index.htm
- https://groups.google.com/g/fricas-devel/c/R_XV6KKoJ9k/m/gvMGM0WOBQAJ
- https://math.unm.edu/~wester/cas_review.html
- https://aimspress.com/aimspress-data/era/2023/3/PDF/era-31-03-090.pdf



