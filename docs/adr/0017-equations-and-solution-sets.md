# ADR-0017: Equations: relations, solution sets and their verification

**Status:** Accepted (2026-12-21). The technical contract is in force on
the `phase-4` branch. The product defaults in "Defaults" were chosen to
match what Symbolab and Wolfram|Alpha show first; the product owner
confirmed all three on 2026-12-21.

## Context
Phase 4 (docs/10) adds equations of all kinds, inequalities, systems,
function analysis, optimization, applications and named numerical methods.
Everything in Phases 1–3 maps an expression to a **value**: a step states
`before ≡ after`, and the verifier checks it by evaluating both sides at
random points (docs/07 §1.3). An equation is different:

- its answer is a **solution set**: finitely many numbers, none, every real
  number, or a family such as `π/6 + 2πk`;
- its steps relate **statements**: `2x + 3 = 7` and `x = 2` are not equal
  as values. They have the same solutions. Random points cannot check that,
  because a random point solves neither equation;
- some classic moves change the solution set. Squaring both sides adds
  roots, and multiplying by an expression that can be zero adds its zeros.
  Textbooks repair this with an "extraneous roots" check at the end;
- the IR has `Eq`, `Ne`, `Lt`, `Le`, `Gt`, `Ge`, but no `and`, `or`, sets or
  intervals (docs/03 §2 lists them as planned).

The v1 contract is frozen (docs/09 §1.3). Within v1 it may grow, but
nothing may be renamed or removed. Tasks, rule ids and message keys are
open sets.

## Decision

### 1. Statements and sets in the IR
New nodes, all printed in LaTeX and plain text, compared, hashed and keyed
like every other node:

| Node | Meaning | LaTeX |
|---|---|---|
| `And(items…)` | all hold (an equation with the conditions it is solved under) | `x^2 = x + 2 \text{ and } x \ge 0` |
| `Or(items…)` | at least one holds (cases, roots) | `x = 2 \text{ or } x = 3` |
| `In(element, set)` | membership | `x \in \left(-2, 2\right)` |
| `FiniteSet(items…)` | `{a, b}`; with no items, the empty set | `\left\{2, 3\right\}`, `\varnothing` |
| `Interval(lo, hi, left_open, right_open)` | an interval; `±∞` ends are open | `\left[1, 3\right)` |
| `Union(items…)` | union of sets | `\left(-\infty, 1\right) \cup \left(3, \infty\right)` |
| `NamedSet(REALS \| INTEGERS)` | ℝ, ℤ | `\mathbb{R}`, `\mathbb{Z}` |

An **integer parameter** of a family of solutions is a `Sym` with the
existing `INTEGER` domain, named `k` (then `m`, `n`, … if the problem uses
`k`). The answer states `k \in \mathbb{Z}` as a condition.

The connective words (`\text{ and }`, `\text{ or }`) are English, like the
rest of the first release (ADR-0009). They move into the message files
when a second locale arrives.

### 2. The `solve` task and routing
- New task `solve`. An equation in one unknown is solved for it.
- `auto` routes an equation to `solve`, except `y = f(x)`, which keeps its
  v1 reading ("find dy/dx", assumption `assume-explicit-function`). An
  equation that `auto` rejected with `route-unsupported` in v1 now gets a
  solution. That is an addition, not a change of the contract.
- The unknown is chosen as for the other tasks: `x`, else `t`, else the only
  symbol. Equations with parameters (`ax + b = 0`) are answered under
  conditions on the parameters (ADR-0015). They come in a later work
  package. Until then `solve` refuses them with a named error key.
- Inequalities (`<`, `\le`, `>`, `\ge`, `\ne`, chained `a < x < b`) and
  systems (`\begin{cases}`, or equations separated by commas) route to
  `solve` when their packages land. Their parser support comes with them.

### 3. What a step on statements means
**A step states that `before` and `after` have the same real solutions in
the unknown**, for every value of the integer parameters, wherever the
solution's conditions on other symbols hold. Every step of an equation
solution is an equivalence. There are no "may add roots" steps.

*Clarified 2026-12-21 (P4.5).* A statement with an integer parameter `k`
is solved by `x` when it holds for **some** integer `k`: its solutions are
the union of its families over `k \in \mathbb{Z}`. Steps keep that set. A
step that holds for each `k` separately (`2x = \frac{\pi}{3} + 2\pi k` to
`x = \frac{\pi}{6} + \pi k`) keeps it too, but some steps keep only the
set: the general solution of `\sin u = c` (no `k` before, `k` after),
writing `-k` as `k`, adding a period to a first angle, and combining
families (`\frac{\pi}{4} + \pi k` or `\frac{3\pi}{4} + \pi k` is
`\frac{\pi}{4} + \frac{\pi k}{2}`).

- Squaring keeps its condition: `\sqrt{A} = B` becomes
  `A = B^2 \text{ and } B \ge 0`.
- Multiplying by an expression keeps its exclusions: `\frac{A}{D} = C`
  becomes `A = CD \text{ and } D \ne 0`.
- Taking logarithms or using a log law keeps its domain: `\ln A = \ln B`
  becomes `A = B \text{ and } A > 0` (and `B > 0` where it is not implied).

The candidates are filtered in a visible **check step**:
`\left(x = 2 \text{ or } x = -1\right) \text{ and } x \ge 0` becomes `x = 2`,
because `-1 \ge 0` is false. This is the textbook's extraneous-root check,
done as an equivalence: each kept candidate satisfies the conditions, and
each dropped one fails them. Both are checked by evaluating at that number.

The verifier cannot check "same solutions" by sampling. It checks a step
by finding a **certificate**, an identity or a finite computation that
implies the equivalence. It tries them in turn and never needs to know
which rule made the step.

Most certificates rest on the statement's **domain**: the real `x` where
it is defined. That means every denominator is nonzero, every radicand of
an even root is at least 0, every argument of a logarithm is positive, and
the conditions the statement itself states (`… \text{ and } x \ne 1`)
hold. A step that drops a denominator without stating its exclusion
(`\frac{x}{x} = 1` to `1 = 1`) changes the domain, so it has no
certificate.

| Certificate | Holds when |
|---|---|
| same domain | the domains before and after are the same set. Compared as conditions on normalized polynomials (`x - 1 \ne 0` and `x \ne 1` are one condition), exactly |
| scaled | on that domain, `lhs − rhs` after is `M·(lhs − rhs)` before, and `M` vanishes nowhere on it. `M` is a nonzero constant (moving terms, dividing by a number, v1's "same difference" and "solved, linear"), or a polynomial whose real zeros are all excluded (clearing denominators, checked with Sturm's theorem) |
| roots of a polynomial | `before` is `P(x) = 0` with rational coefficients. `after` lists distinct numbers, each a root, and Sturm's theorem (exact, own code) counts exactly that many real roots |
| no real root | a nonzero constant, or a polynomial with no real root (Sturm) |
| power of a number | `x^n = k` for a real number `k`: as many real roots as the parity of `n` and the sign of `k` give (two, one or none), each listed value a root. The sign of an irrational `k` is read at 50 digits, so the step is `numeric` unless `k` is rational |
| every real number | `lhs − rhs ≡ 0`, and the domain is ℝ |
| zero product | `A_1 A_2 \cdots = 0` becomes `A_1 = 0 \text{ or } A_2 = 0 \text{ or } …`. The product of the `A_i` is `c·(lhs − rhs)` for a constant `c ≠ 0`, and the domain is unchanged |
| domain stated | `after` is `before \text{ and } C`, with each condition of `C` true on the domain of `before` |
| candidates checked | `(x = a_1 \text{ or } …) \text{ and } C` becomes the `a_i` that satisfy `C`. Each `a_i` is checked by evaluating `C` at that number |
| structure | `And`/`Or` with items equivalent one by one; one item replaced by several (an equation by its solutions); flattening, dropping repeats and `x \in \varnothing`, and dropping an item of an `Or` that has no solution (of an `And` that always holds) |
| set form | `x = a \text{ or } x = b` and `x \in \{a, b\}`; a chained inequality and its interval |
| squared, with its condition | `\sqrt{A} = B` becomes `A' = B' \text{ and } B \ge 0`, with `A' ≡ A` and `B' ≡ B^2` |
| injective function | `f(L) = f(R) ⇔ L = R` for `f` one-to-one on the range: `e^u`, `a^u`, odd powers and roots, `\ln` and `\log_a` with `L, R > 0` stated or implied |
| general solution (P4.5) | `f(u) = c` for `f` among `\sin`, `\cos`, `\tan` becomes `u = a_i + p k`, `p` the period of `f`: each `a_i` solves it, no two are equal modulo `p`, and there are as many as `f` takes the value `c` in one period (two, one or none; read exactly from `c^2` when `c` is a product or quotient of rationals and square roots of rationals, else at 50 digits) |
| reciprocal function (P4.5) | `\sec u = c` and `\cos u = d` with `c d = 1`; likewise `\csc` and `\sin`, `\cot` and `\tan`; `\cot u = 0` and `\cos u = 0` |
| divided by a power of the cosine (P4.5) | `P(\sin u, \cos u) = 0`, homogeneous of degree `n`, becomes `Q(\tan u) = 0` with `P = \cos^n u \cdot Q(\tan u)`, and `P \ne 0` where `\cos u = 0` (there `\sin u = \pm 1`) |
| families (P4.5) | two lists of values and families `a + p k` with the same residues modulo a common period (every `p` a rational multiple of `\pi`, at most 48 residues), each residue matched by the comparison |
| signs (P4.6) | both statements are built from `<`, `\le`, `>`, `\ge`, `\ne`, `=` on rational functions of `x` (absolute values allowed), sets and `and`/`or`: the critical points (zeros of every numerator and denominator, isolated by Sturm's theorem, exact) cut ℝ into cells, and both statements have the same truth at each critical point and inside each cell, evaluated exactly at a rational point or an isolated root. Square roots of rationals are placed exactly; other numbers by value at 50 digits, which makes the step `numeric`. A wrong step fails with a witness |
| without a monotone function (P4.6) | an inequality whose side has an increasing or decreasing function outside is rewritten without it, with the conditions under which it is defined: `a^u ⋚ a^v`, `a^u ⋚ c`, `\log_a u ⋚ c`, `\log_a u ⋚ \log_a w` (turned around for `0 < a < 1`), odd and even roots (an even root in two cases by the sign of the other side), `\lvert u \rvert ⋚ c`. The result is compared again |
| inequalities scaled (P4.6) | `f ⋚ 0` becomes `g ⋚' 0` with `g = c·f` for a number `c ≠ 0` (an identity, as in "scaled") on the same domain, `⋚'` the same for `c > 0` and turned around for `c < 0`: moving terms and dividing by a number when the sides are not rational functions |

Rule-specific certificates (trigonometric general solutions, substitution
`u = e^x`) join this list with their packages. The three inequality certificates apply only when
one of the statements has an order relation, an interval, or a `≠` without
an equation, so equation steps keep theirs. Each is tested with wrong
steps that it must reject. A step with no certificate is `unknown`. The
corpus gate allows none.

### 4. The answer and its check
- **Answer**: the solved statement. A single root is `x = 2`. Several are
  `x = 2 \text{ or } x = 3`. With no real solution it is `x \in \varnothing`,
  and when every real number solves it, `x \in \mathbb{R}`. A family reads
  `x = \frac{\pi}{6} + 2\pi k \text{ or } x = \frac{5\pi}{6} + 2\pi k`, with
  `k \in \mathbb{Z}` in `conditions`. The set itself (`\left\{2, 3\right\}`)
  is an alternate form. Inequalities answer in interval notation
  (`x \in \left[1, 3\right)`), with the inequality form as an alternate form.
- **Check of the answer**, independent of the steps:
  1. *Every solution satisfies the original equation*: exact evaluation
     where the numbers are rational, otherwise 50 digits plus the symbolic
     upgrade (docs/07 §1.3). For a family, several integers `k` are tried
     (drawn from 1 to 12 with the problem's seed), and the symbolic test
     is told that `k` is an integer.
  2. *No solution is missing*: for a polynomial with rational
     coefficients, Sturm's count of distinct real roots. Otherwise the
     oracle's solution set (SymPy `solveset` over ℝ; other engines through
     the portfolio later) must agree, compared as sets of numbers. A family
     is compared as residues modulo a common period, so `nπ + π/2` equals
     SymPy's `2nπ + π/2` together with `2nπ + 3π/2`.
  3. *An inequality's set* (P4.6) is checked by the sign certificate when
     it applies. Otherwise the answer must agree with the inequality at test
     numbers (inside each piece, at each finite end and a little to either
     side of it), and SymPy's set must agree with it. The verifier compares
     the two sets, and the step is then at best `numeric`. SymPy's set
     leaves out the numbers where the inequality is undefined. The adapter
     reads them from the problem as written, because SymPy cancels
     `\frac{x-2}{x-2}`. Periodic inequalities are refused: SymPy answers
     them within one period only.
- **Status**: as in v1. `full_steps` needs verified steps and an answer that
  the check accepts. `answer_only` shows the oracle's verified set, with the
  L1 check derivation (substitute each solution, docs/13 §3.7).

### 5. Defaults (product choices, confirmed 2026-12-21)
1. **Real solutions.** The unknown is real, as in Symbolab and as in
   Wolfram|Alpha's first result. A polynomial with non-real roots says so
   in a step ("no real solutions: the discriminant is negative"). Complex
   solutions become a separate task `solve_complex` later, an addition to
   the open set of tasks.
2. **General solutions with `k \in \mathbb{Z}`** for periodic equations, as
   both reference products do. A restricted interval (`0 \le x < 2\pi`) is
   honoured when the input states it (a system with an inequality).
3. **Numerical roots when no closed form exists** (`x^5 - x - 1 = 0`,
   `x = \cos x`): roots found by bracketing and refinement, shown as
   `x \approx 1.1673` and marked `numeric`. For equations that are not
   polynomial, the search covers a window, and the answer says that roots
   outside it are not ruled out ("may be incomplete", docs/13 §3.5).

## Consequences
- The IR, printers, normal forms and the oracle adapter (`solveset` results:
  finite sets, ℤ-periodic image sets, intervals, unions) grow by the nodes
  of §1. `CRootOf` and `ConditionSet` are not read; they mean "no closed
  form" (default 3) or "no answer".
- The verifier gains `incal.verify.relations` (certificates) and an exact
  Sturm sequence on `incal.algebra.poly`. Neither imports SymPy.
- Work packages (docs/10 Phase 4): P4.0 contracts, P4.1 polynomial
  equations, P4.2 equation corpus, then rational, radical and absolute-value
  equations, exponential and logarithmic ones, trigonometric ones,
  inequalities, systems, parameters, numerical roots and named numerical
  methods, function analysis, applications of derivatives and integrals,
  optimization, and trig identity proofs.
- Changing a default of §5 later is a change of behaviour, not of the
  schema. It would be released with a changelog entry.
