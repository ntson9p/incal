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
Items 1 to 3 were confirmed with P4.0, items 4 and 5 with P4.7.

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
4. **Free unknowns of a system** (confirmed 2026-12-21, P4.7). When a
   system has infinitely many solutions, the answer writes the other
   unknowns in terms of the free ones and states each free one:
   `x = 2 - y \text{ and } y \in \mathbb{R}`, as both reference products
   do. The free unknowns are the later ones, as in row reduction.
5. **The method for a linear system** (confirmed 2026-12-21, P4.7), one
   path per problem: two equations by substitution when an unknown has the
   coefficient `±1` in one of them, otherwise by elimination; three or
   more by elimination on the rows (`R_2 \to R_2 - 2R_1`) and back
   substitution. This is the shortest path without early fractions, as a
   teacher would choose.

### 6. Systems of equations (P4.7)
- **Input.** A system is the whole input: `\begin{cases} x + y = 5 \\ x - y = 1
  \end{cases}`, also with `dcases`, `rcases`, `array` (its column
  specification is skipped), `aligned`, `align`, `gathered`, `gather` or
  `eqnarray` (with or without `*`), with or without `\left\{ … \right.`
  around it; or equations separated by commas (`x + y = 5, x - y = 1`).
  A `&` next to a relation sign (`x + y &= 5`, `x + y & = & 5`) or at either
  end of a line only aligns. Anywhere else it starts a second column, as in
  a piecewise function, and is the error `parse-system-cell`. A line may
  end with `,`, `;` or `.`. A line that is not a relation is
  `parse-system-row`.
- **IR and routing.** A system is `And(equations…)` with the print hint
  `system`, written as `\begin{cases}`. `auto` and `solve` route a system
  (at least one equation) to the kind `system`. Its unknowns are all its
  letters in alphabetical order (`x, y, z`), at most 6; parameters
  (ADR-0015) come with P4.8. A system with an inequality in it (a restricted
  interval) is refused with `route-system-inequality` until it is solved.
- **Meaning of a step.** As in §3, with the tuple of unknowns in place of
  the unknown: both sides have the same real solutions `(x, y, …)`, the
  points where every equation holds and is defined.
- **Answer.** One solution: `x = 3 \text{ and } y = 2`, with the point
  `\left(x, y\right) = \left(3, 2\right)` as alternate form. Several:
  `\left(x = 2 \text{ and } y = 3\right) \text{ or } \left(x = 3 \text{ and } y = 2\right)`,
  with `\left(x, y\right) \in \left\{\left(2, 3\right), \left(3, 2\right)\right\}`.
  None: `\left(x, y\right) \in \varnothing`. Infinitely many: default 4.
- **Certificates** (`incal.verify.systems`). Statements are first brought
  to cases (a disjunctive normal form): `and` over `or` is distributed,
  `u \in \mathbb{R}` and `0 = 0` are dropped, and a case with `0 = 5` or
  `\left(x, y\right) \in \varnothing` has no solution.

| Certificate | Holds when |
|---|---|
| one unknown | both statements use at most one of the unknowns: the certificates of §3 in it |
| item by item | two `and` with as many items, paired (the same ones together, the others in order), each pair the same in one unknown (§3) or, for an equation in several, scaled: `lhs − rhs` after is a nonzero number times before (an identity) and both are defined on the same set; or divided (P4.7e): after is before divided by `c w^k`, a nonzero number times a power of an unknown, defined where before is and `w ≠ 0`, and before reads an equation between different numbers where `w = 0` (`xy = 4` to `y = \frac{4}{x}`: `0 = 4`), so no solution has `w = 0`. Covers solving one equation for an unknown, and an equation in one unknown solved inside a system |
| zero product (P4.7e) | an equation becomes `d_1 = 0 \text{ or } … \text{ or } d_k = 0` (written any way, `x = 2y`) for polynomials without denominators whose product, each to the same power, is a nonzero number times `lhs − rhs` of the equation (an identity): `(x - y)(x - 2y) = 0` to `x = y \text{ or } x = 2y`; `(x - y)^2 = 0` to `x = y` |
| linear systems | every equation is linear with rational coefficients (read exactly): both inconsistent, or both consistent with augmented matrices of the same row space (equal ranks of each and of both stacked), by exact Gaussian elimination. Two consistent linear systems have the same solutions exactly then, so a wrong step fails, with a point that solves one side only. Checks every step of a linear system and its answer |
| substitution | an equation `u = E` (`E` free of `u`) is on both sides, and each other equation after is, item by item, the one before with `u` replaced by `E`; an equation that then holds between numbers may be dropped (P4.7e) |
| combination | equations without roots or logarithms, and with the same excluded points on both sides (P4.7e: `x ≠ 0` for `\frac{1}{x}`; a denominator `c u^k w^m` excludes `u = 0` and `w = 0`): those on both sides are kept, and each other one after is `a` times its counterpart before plus numbers times kept ones, `a ≠ 0` (the numbers found exactly at random rational points where everything is defined, then the identity checked). Such a step can be undone where both sides are defined, and neither has a solution elsewhere, so it keeps the solutions |
| cases | the same cases; or the cases paired one to one, each pair by the certificates above, as written (P4.7e) or after dropping cases without a solution (an equation in one unknown with no real root, contradicting linear equations, an item that `u = E` in the case makes an equation between different numbers) |

- **Methods** (`incal.solvers.system`, P4.7; §5 items 4 and 5). One path
  per problem:
  - two linear equations in two unknowns: substitution when an unknown has
    the coefficient `±1` in one of them (that equation solved for it, the
    value put into the other, then back), otherwise elimination: both
    equations multiplied by the smallest whole numbers that make the
    coefficients of one unknown equal or opposite, then subtracted or
    added;
  - other linear systems (three or more equations, or a different number of
    equations and unknowns): every equation written `a x + b y + … = c` with
    whole numbers, then rows: a pivot with the coefficient `±1` where there
    is one (rows swapped to bring it up), `R_j \to m R_j - k R_r` with the
    smallest whole numbers, a common factor divided out, `0 = 0` dropped,
    `0 = c` (`c ≠ 0`) giving no solution; then back substitution from the
    last row; the unknowns no equation gives are free (`y \in \mathbb{R}`);
  - two nonlinear equations in two unknowns: substitution (an equation in
    one unknown solved first, else one written `u = E`, else one solved for
    an unknown with a rational coefficient), one case for each value, the
    cases without a solution dropped; or, when the terms with one unknown
    are proportional in both (`x^2 + y^2 = 25`, `x^2 - y^2 = 7`), a
    combination that removes it;
  - several equations in one unknown: each solved, the common solutions
    kept;
  - since P4.7e: two equations where one is homogeneous of degree 2
    (`x^2 - 3xy + 2y^2 = 0`) and factors with rational coefficients: every
    term moved to the left, factored, each factor set to 0 and solved for
    the unknown every factor has, then substitution in each case;
    reciprocals of the unknowns (`\frac{1}{x} + \frac{1}{y} = 5`) read
    as negative powers, so the combination that removes an unknown is
    found as for proportional squares; an equation `c w^k u + R = S` solved
    for `u` by dividing when it reads `0 = c'` with `c' ≠ 0` at `w = 0`
    (`xy = 4`), tried after the other choices;
  - since P4.7e, any other system of three or more equations: substitution
    in turn. An equation in one unknown left is solved first, else one is
    solved for an unknown as above; the value goes into every other
    equation, the numbers are worked out, and an equation with no unknown
    left is checked (dropped when it holds, no solution when it does not);
    with several cases, only equations in one unknown are solved. Then
    back substitution in reverse order, the unknowns not given free.
  - since P4.9d-3, when no method above applies: **cases by a common
    factor** (`incal.solvers.system.cases`), the method of the systems of
    Lagrange multipliers. While no equation has a common factor, an
    unknown is brought to `u = E` from an equation where it appears
    linearly with a rational coefficient (the unknowns taken from the
    last, so a multiplier `\lambda` goes first) and put into the other
    equations; failing that, a power `u^k = E` is put in where `u` appears
    only as `u^k` (`x^2 = 2y^2` into `x^2 + y^2 = 3`); after each, the
    methods above are tried again. Then the equation with a common factor
    is written with 0 on the right and the factor taken out (`2x = 2\lambda
    x` to `2x(1 - \lambda) = 0`: a rational number times powers of
    unknowns times a polynomial, read exactly), each factor set to 0 (`x =
    0 \text{ or } \lambda = 1`, a linear factor solved for its first
    unknown with a rational coefficient), one case for each factor, and
    each case solved as a system of its own by these methods (a case may
    split again, at most 3 deep). A step for each case holds the case's
    steps and is checked by them (the case's part of the statement, from
    its system to its solutions). Last, the solutions of the cases are put
    together, each point once, in order; none when no case has one. The
    zero-product certificate also accepts a different power for each
    factor (`x^2(y - \lambda) = 0` to `x = 0 \text{ or } y = \lambda`):
    the powers `m_i \ge 1` whose degrees add up to the equation's are
    tried (at most 24), each by the identity `f = c \prod d_i^{m_i}` with
    `c ≠ 0`, and a product of polynomials is 0 exactly where one of them
    is.

  An equation in one unknown inside a system is solved by the equation
  methods, as one step holding their steps; since P4.7e that includes a
  linear equation whose numbers are real but not all rational (`(1 +
  \sqrt{2})x = 1`, the sign of each coefficient decided exactly or at 50
  digits), its value rationalized when a root is left in the denominator
  (`\frac{1}{\sqrt{2} + 1}` to `\sqrt{2} - 1`). After a number is put in,
  a fraction that it made a number is worked out (`\frac{1}{\frac{1}{3}}`
  to `3`). Each step highlights the
  equations it changes (focus only; the verifier checks the whole
  statement). Every other system is SymPy's answer (`answer_only`).
- **Check of the answer.** First the certificates above between the system
  and its answer (exact for linear systems). Otherwise every solution is
  substituted into every equation (exact or at 50 digits; with free
  unknowns, an identity in them) and must not make a side undefined, and
  SymPy's real solutions (`linsolve` for linear systems, else `solve` over
  real symbols, without points where an equation is undefined) must be the
  same points.
- **Corpus answers.** A system corpus stores each solution as its
  equations (`oracle_solutions = [['x = 3', 'y = 4'], ['x = 4', 'y = 3']]`,
  an unknown not given being free, `[]` for none), and `incal corpus run
  --check-answers` needs `same_system_solutions` to show the answer and the
  reference the same.

### 7. Numerical roots (P4.8a; default 3 of §5)
- **When.** Last: native steps with exact values first, then SymPy's exact
  answer, then numerical roots. SymPy is not asked when the equation is a
  polynomial with rational coefficients and a factor of degree 4 or more
  that is irreducible over ℚ (SymPy's `factor_list`): its radical forms are
  unreadable, and `solveset` can take its whole time limit on them
  (`x^4 - 4x + 1`). The numerical method is then the last method of the
  equation solver, so a polynomial factor left after exact factoring is
  solved numerically inside the other steps: `(x - 1)(x^3 - 3x + 1) = 0`
  gives `x = 1` exactly and three values `≈`.
- **IR and form.** `Approx(x, d)`, written `x \approx 1.1673` (text
  `x ~= 1.1673`), with `d` a decimal (`Dec`, negated for a negative value).
  The parser reads `\approx` so that answers parse back. A problem with
  `\approx` is refused by the router (`route-solve-form`). A value has
  4 decimal places, or more so that it has 4 significant digits
  (`0.0001234`), and keeps its trailing zeros. The same answer to 15
  significant digits is an alternate form. A root that is a rational number
  with denominator at most 12, and solves the equation exactly, is written
  exactly (`2^x = x^2`: `x = 2`, `x = 4` and `x \approx -0.7667`).
- **Meaning.** `x \approx d`, with `d` written to `k` decimal places, is one
  solution `r` with `|r - d| \le \tfrac{1}{2}10^{-k}`. A statement whose
  items are such values and exact values `x = c` has the solutions of `E`
  when every interval `[d - h, d + h]` holds exactly one solution of `E`,
  every `c` solves `E`, the intervals and the `c` are apart, and `E` has no
  other solution where the step's conditions hold. A step to such a
  statement is at best `numeric`, because a rounded value is never exact.
- **Polynomials** with rational coefficients (degree at most
  `poly.MAX_DEGREE`), on their squarefree part: Sturm's theorem counts the
  real roots; they are isolated between integers, then tenths, hundredths
  and so on, and each interval is halved, exactly in rationals, until both
  ends round to the same value. Steps: `eq.bracket_roots` (`P = 0` to
  `P = 0 \text{ and } x \in (1, 2)`, with the sign of `P` at the ends, a
  `passed` step by the sign certificate of §3) and `eq.refine_roots` (to
  `x \approx 1.1673`, by bisection). The certificate of the answer is exact:
  Sturm's count in each `(d - h, d + h]` is 1, `P(d \pm h) \neq 0`, and the
  count on ℝ equals the number of values.
- **Other equations** `f(x) = 0`, `f = L - R` built from the functions the
  verifier evaluates (`incal.verify.intervals`): interval arithmetic
  (mpmath `iv`, rounded outward, 120 bits) on `f` and on its derivatives,
  taken by a small differentiator in the verifier that does not use the
  solvers. On an interval, `0 \notin F(I)` means no root. `0 \notin F'(I)`
  (or `F'(I) \ge 0` or `\le 0` when `f` has no absolute value, so `f` is
  analytic and not constant), with `f` of opposite signs at the ends, means
  exactly one root. The search covers the window `[-20, 20]`, cut to the
  bounds that the domain conditions give (`x > 0` for `\ln x`), by halving
  intervals down to a width of `10^{-12}`. Points where the equation is
  undefined and `|f|` is above `10^{6}` on both sides are poles, judged by
  value, which keeps the result `numeric`.
- **Outside the window.** On `[20, ∞)`, the root-free conclusion holds when
  `F` excludes 0, or when for some derivative `f^{(j)}`, `j \le 3`,
  `F^{(j)}` keeps the sign `s` on the tail and `f^{(j-1)}, …, f` have the
  sign `s` at 20. Then each one moves away from 0 (`2^x - x^2`: `f'' > 0`,
  `f'(20) > 0`, `f(20) > 0`). On `(-∞, -20]` the same holds with the
  sign `(-1)^{j-i} s` for `f^{(i)}`. When a tail cannot be decided, the
  answer holds only in the window, on that side (`x \le 20` when the left
  tail is free of roots). The steps and the answer then carry the
  condition `-20 \le x \le 20` (shown in `conditions`), and the answer
  document says `complete: false` with the window in `searched` and a note
  (`answer-incomplete`). A periodic equation such as `\tan x = x` is
  always in this case. An interval of width `10^{-12}` inside the window
  that is not a pole (a multiple root, an end of the domain) cannot be
  decided: there is no numerical answer then. No root in the window and
  a tail not decided is no answer either. The steps are `eq.move_all`
  (to `f(x) = 0`), `eq.bracket_roots` and `eq.refine_roots`; when no root
  is anywhere, `eq.no_real_roots` (`x \in \varnothing`), as for a
  polynomial whose Sturm count is 0.
- **Check of the answer**, independent of the steps: the certificate of the
  meaning above. For a polynomial it is Sturm's. Otherwise each `≈` interval
  must hold one root (sign change and monotonic), each exact value must
  solve the equation (substitution, §4) with one root in an interval around
  it, and the rest of the window must be root-free. This is covered by
  halving intervals in the verifier's own search, plus the tails. A
  missing root fails with its interval; a value with no root within
  `h` fails too. SymPy is not asked. The same certificate decides a
  claim of no solution for an equation that is not a polynomial
  (`e^x = x`). A failure is only claimed when every condition of the
  step on `x` is a bound the search reads; under another condition
  (`x \ne 3`) the root found may be one it excludes, and the verdict is
  `unknown`.

### 8. Parameters (P4.8b; confirmed 2026-12-22)
- **The unknown.** For `solve` (and `auto`), the unknown is the letter
  written after a comma: `A=\pi r^2,\ r`; for a system one letter for each
  unknown, `x+y=a,\ x-y=b,\ x,\ y`. The letters must be distinct and appear
  in the problem (`route-solve-unknown-absent`). Without them the unknown
  is `x`, else `y`, `z`, `w`, `t` in that order; for a system with more
  letters than equations, the letters of that list (when there are enough
  of them), else all letters. Every other letter is a **parameter**, a real
  number (`Problem.parameters`). An equation with several letters and none
  of the list, and no comma, is refused (`route-solve-unknown`). `auto`
  keeps the v1 readings: an explicit function (`y = mx + b`, `A=\pi r^2`)
  is differentiated; an equation with exactly one of `x, y, z, w, t` among
  other letters (`ax + b = 0`) is solved for it.
- **Main case and conditions.** A step that needs a condition on the
  parameters says so and adds it (`Step.conditions_added`): dividing by `a`
  needs `a \ne 0` (`eq-divide-parameter`: "That needs a ≠ 0; the case a = 0
  is left out"), a square root of `s` needs `s \ge 0`, the quadratic formula
  `a \ne 0` and `b^2 - 4ac \ge 0` (unless the discriminant is plainly
  nonnegative), dividing an inequality by `a` takes `a > 0` (or, for a
  coefficient written with a minus sign, `-a` negative for `a > 0`, the sign
  turning around). Where the problem itself is defined only for some values
  (`\frac{x}{b} = c`: `b \ne 0`), a first step `eq.parameter_domain` (or
  `ineq.parameter_domain`) states it. Conditions are written simply:
  positive factors left out (`\frac{A}{\pi} \ge 0` is `A \ge 0`), `a^2 > 0`
  as `a \ne 0`, `a - b > 0` as `a > b`, `bc - ab \ne 0` as `c \ne a` after
  taking out the common factor `b` (itself `\ne 0` by the domain). The
  answer document lists every condition in `conditions` (an `a \ne 0`
  implied by `a > 0` is left out), and, when a step left a case out, a
  note (`answer-main-case`): "This answer holds when a ≠ 0. The case a = 0
  is not solved here." The excluded cases are named, not solved (a later
  addition: a case split would be another answer form).
- **Methods.** Equations polynomial in the unknown, of degree 1 in it or in
  a power of it (`x^3 = a`, `V=\frac{4}{3}\pi r^3`), or of degree 2:
  `solvers.equation.literal`. Each side is kept as written when nothing on
  it needs collecting. A sum over monomial denominators in the parameters
  is first multiplied by their least common multiple
  (`eq-clear-denominators-parameter`). Linear: move the terms with the
  unknown left and the others right, take out the unknown when several
  terms have it (`(a + b)x = c`, `eq.factor_unknown`), divide (or multiply
  by `\frac{1}{c}` for a fraction). A pure power: then a root (an odd one
  for any value, an even one with its condition). Degree 2: with no
  constant term, take out `x` (`x(ax + b) = 0`) and solve each factor;
  otherwise the quadratic formula. When the unknown cancels and the rest
  depends on the parameters (`x + a = x + b`), there are two cases and the
  problem is not solved. Linear inequalities: the same steps, then the
  interval (`x \in (\frac{b}{a}, \infty)`), its inequality form an
  alternate form. Systems: the system methods of §6 with the equation
  methods above inside. With parameters only on the right-hand sides the
  equations are not read as rows of numbers, so substitution is used even
  when no coefficient is `±1` (a known limit: elimination would avoid early
  fractions). Letters in the coefficients (`ax + y = 1`) work when
  substitution reaches an equation linear in one unknown.
- **Verification** (`incal.verify.parametric`, without SymPy). A step is
  checked where all the conditions of the derivation hold. The certificates
  are exact identities in the unknown and the parameters, checked by the
  usual comparison (exact rational evaluation), with signs read from the
  structure and the conditions (`Facts`): `f = 0` and `g = 0` are the same
  when `g ≡ k f` for a nonzero rational `k`, or `g f_k ≡ f g_k` for leading
  coefficients proven nonzero; `f = 0` and its values when the leading
  coefficient is nonzero and `f ≡ c \prod (x - v_i)` (a single value
  solving a linear equation; `\pm s^{1/n}` for an even pure power);
  `f > 0` and `g > 0` when `g ≡ k f` with `k > 0` known; a zero product
  when `f ≡ \prod g_i`; values defined (denominators nonzero, even
  radicands nonnegative) by the conditions. Systems: rows with rational
  coefficients and right-hand sides in the parameters are compared as in
  §6, the right-hand sides combining the same way (an identity); a point
  with letters in the coefficients solves the system when it satisfies
  every equation and the determinant is nonzero by the conditions; the
  random points of the system certificates take values for the
  parameters too, and denominators in the parameters count in a domain.
  An answer with parameters is accepted only with steps whose
  verification is not `unknown`; SymPy's answer and numerical roots are
  not used: they do not say where they hold.

### 9. Named numerical methods (P4.8c; confirmed 2026-12-22)
- **Tasks.** `newton`, `secant`, `fixed_point` and `bisection`, one task per
  method. The input is one equation in one letter, then its starting values
  after commas: `x^3-2x-5=0,\ x_0=2` (Newton, fixed point),
  `x^3-2x-5=0,\ x_0=2,\ x_1=3` (secant), `x^3-2x-5=0,\ 2 \le x \le 3`
  (bisection; `<` works too). `n=4` asks for 4 iterations. A fixed-point
  iteration needs the equation as `x = g(x)`. The parser reads `x_0`,
  `x_{12}` as one letter (a letter with a number index), so these also work
  as unknowns of a system (`x_1+x_2=3,\ x_1-x_2=1`). Under `solve` or
  `auto`, an equation with starting values is refused with
  `route-method-task` (choose a method); wrong inputs with
  `route-method-form`, `route-method-start`, `route-method-iterations`,
  `route-method-unknown`, `route-method-fixed-point`.
- **Start.** Without one, the method starts where `f` changes sign between
  whole numbers `k, k+1` in `[-20, 20]`, nearest 0 first (`0, -1, 1, -2,
  …`), `f(x) = 0` being the equation with every term on the left (`x -
  g(x)` for a fixed point), `f` defined on `[k, k+1]` (interval
  arithmetic). Newton and the fixed-point iteration start from the end with
  the smaller `|f|`, the secant method from both, bisection from the
  interval. The step (`num.start`) shows `f` at both ends. A bisection
  interval that is given is checked the same way (`num.bracket`).
- **Steps.** Newton's method first shows `f'(x)` (`num.derivative`, with
  the derivative solver's steps inside). Each iteration is one step that
  states one value: the previous value, as shown, put into the formula,
  then its value: `x_1 = 2 - \frac{2^3 - 2 \cdot 2 - 5}{3 \cdot 2^2 - 2}`
  becomes `x_1 = 2.1`. A value is exact (`=`) when it is a decimal of at
  most 8 places, else rounded to 8 places (`\approx`), and the next
  iteration starts from the rounded value, so every step can be checked on
  its own. Bisection: the midpoint and `f` there (`m_1 = \frac{2 + 3}{2}`,
  `f(m_1) = 2.5^3 - 2 \cdot 2.5 - 5`), with places enough for the sign;
  the explanation says which half keeps the root. A table (`num.table`, an
  IR `Table` printed as `\begin{array}`) lists the values: `n, x_n`, or for
  bisection `n, a_n, b_n, m_n, f(m_n)`.
- **Stopping and the answer.** With `n`, the method takes `n` iterations
  and the answer is the last value (`x_2 \approx 2.09456812`, note
  `answer-method-iterate`). Otherwise it stops once the last two values
  agree to 6 decimal places (bisection: both ends of the interval), at most
  60 iterations; the answer is the last value to 6 places, `x \approx
  2.094551` (note `answer-method-root`: the method finds one root, and the
  equation may have others; `complete: false`). It is stated only when
  interval arithmetic shows exactly one solution within half a unit of the
  last digit (`num.root`); fewer places when 6 cannot be shown
  (`num-root-fewer`); `x = c` when the last value makes `f` exactly 0. A
  method that cannot go on is refused with a reason: `f'(x_n) = 0`
  (`iteration-derivative-zero`), values beyond `10^6`
  (`iteration-diverges`), no agreement after 60 iterations
  (`iteration-no-convergence`), a value outside the domain
  (`iteration-undefined`), no sign change (`iteration-no-start`,
  `iteration-bracket-sign`), no root confirmed (`iteration-no-root`, a
  multiple root).
- **Verification** (`incal.verify.iteration`, no SymPy). A step from `L =
  E` to `L = D` or `L \approx D`, the right sides numbers, is checked
  without knowing the method: `E = D` by exact rational arithmetic, or `E`
  within `\tfrac{1}{2}10^{-k}` of the `k`-place decimal `D` (exactly for a
  rational `E`, else by interval arithmetic with outward rounding); a list
  of such statements item by item. A statement about the unknown itself
  (`x = 2`) is left to the certificates of equations. A table is checked
  against the statements it lists, in order. The root step goes from `E
  \text{ and } x \in (d - h, d + h)` to `x \approx d` and is checked by the
  numerical-root certificate of §7. That the formula in each step is the
  method's (the right `f'`, the previous value) is visible to the reader
  and tested against SymPy, not checked by the verifier: the answer does
  not rest on it, since the root is certified on its own.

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
