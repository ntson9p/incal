# 06 · Solvers by problem family

Each problem family is a plug-in (`incal.solvers.<family>`) made of: goal
types, rules, a strategy, message files, an oracle mapping, and tests. This
document specifies the calculus families in detail (v1 scope,
[ADR-0007](adr/0007-calculus-first.md)) and outlines the later ones.

## 0. Shared algebra sub-steps (`incal.algebra`)

Every calculus solution ends or pauses with algebra, so these rules come
first. They are used through target-directed simplification
([05 §4.1](05-step-engine.md)).

| Group | Rules |
|---|---|
| Arithmetic | fold numbers, fraction arithmetic (common denominator, reduce), signs |
| Polynomials | combine like terms, distribute, special products, long division, synthetic division |
| Factoring | GCF, difference of squares, trinomials (sum–product, ac-method), grouping, sum/difference of cubes, rational-root theorem + synthetic division; SymPy `factor` as oracle/target |
| Rational expressions | common denominators, cancel common factors (record excluded values), partial-fraction decomposition (set-up by denominator factors; coefficients by cover-up or by equating coefficients → small linear system with its own steps) |
| Exponents & radicals | product/quotient/power rules, negative and fractional exponents, rationalize denominators |
| Logarithms | product/quotient/power rules, change of base, `e^{\ln u}=u` with domain |
| Trigonometry | reciprocal, Pythagorean, double/half-angle, power-reduction, product-to-sum, sum/difference; special values table |
| Completing the square | `ax²+bx+c → a(x+h)²+k` |

## 1. Derivatives (Phase 1)

**Strategy.** Recursive descent on the outermost structure; each rule creates
sub-goals for inner derivatives, which become collapsible sub-steps.

| Structure | Rule (id) | Notes |
|---|---|---|
| constant, `x` | `d.const`, `d.identity` | trivial steps folded by default |
| `c·f` | `d.const_multiple` | |
| `f ± g` | `d.sum` | |
| `x^n`, `\sqrt[n]{x}` | `d.power` | rewrite radical to power as a visible step |
| `f·g`, `f·g·h` | `d.product` | generalized product rule for 3+ factors |
| `f/g` | `d.quotient` | or "rewrite as product" when the numerator is constant (cheaper) |
| `f(g(x))` | `d.chain` | shows `u = g(x)`, `du/dx` as a sub-solution |
| `e^x`, `a^x`, `\ln x`, `\log_a x` | `d.exp`, `d.ln`, … | |
| trig, inverse trig, hyperbolic | `d.sin` … `d.arctanh` | table-driven |
| `f^g` (variable base and exponent) | `d.log_diff` | logarithmic differentiation |
| `\|f\|` | `d.abs` | `\frac{f}{\|f\|}f'`, condition `f ≠ 0` |

Then a **"Simplify"** group turns the raw result into a readable form (factor
out common factors, combine fractions), targeting the oracle's `factor` /
`cancel` / `together` form with the shortest teaching path.

Variants: higher order (repeat with simplification in between), value at a
point, tangent/normal line (point-slope form), implicit differentiation
(differentiate both sides with `y = y(x)`, collect `\frac{dy}{dx}`, solve),
partial derivatives (other variables treated as constants; stated in a step).

Oracle: SymPy `diff`. Verification: numeric comparison at random points.

## 2. Integrals (Phase 2)

### 2.1 Indefinite integrals: tiers

| Tier | Source | Coverage expectation | Status in design |
|---|---|---|---|
| T0 | table of standard integrals + linearity | basics | native rules; also with letters: `\int \frac{dx}{ax^2+bx+c}` by `4a(ax^2+bx+c) = (2ax+b)^2+4ac-b^2` (`incal.solvers.integral.quadratic_letters`) |
| T1 | textbook methods: derivative-divides, u-substitution, parts (LIATE, tabular, cyclic), trig powers, product-to-sum, partial fractions, completing the square, trig substitution, rationalizing substitutions, Weierstrass, Euler substitutions | all of a standard Calculus II course | **wrap** SymPy 1.15 `manualintegrate` (81/81 in the spike), then port to native rules |
| T2 | Rubi (~7,500 rules, MIT) | ≈93% of the 106k-integral benchmark | **measured, not used at runtime for now** ([ADR-0016](adr/0016-no-runtime-rubi-provider.md)); the provider interface stays |
| T3 | oracle answer only (SymPy Risch/Meijer-G/heurisch, Giac, FriCAS) | whatever they solve | `gap` step: "computed by algorithm X" + verified answer |

**Rubi provider spike (Phase 2): done.** The three candidates below were
built and measured on a 1,200-problem sample of the Rubi test suite
([research/spikes/rubi](../research/spikes/rubi/README.md)): Symja
verifies 33.5%, `rubi-integrate` 23.3%, a 471-rule compiler prototype
6.5%, and each adds only 2–3% to what the oracle portfolio verifies. The
decision ([ADR-0016](adr/0016-no-runtime-rubi-provider.md)) is no provider
at runtime for now, and groundwork first. The candidates as planned:

1. **Symja** (Java; full Rubi; structured `TraceForm` step trees; LGPL/GPL —
   acceptable under the open-source decision) as a sidecar service.
2. **`rubi-integrate`** (Python, MIT, pre-alpha, rule trace via
   `return_trace`; ~22 s first-call load, then cached in a warm worker).
3. **Own Rubi compiler**: translate the Mathematica rule files into `incal`
   patterns (needs optional wildcards, AC matching, and ~740 utility
   functions). Largest effort (estimated 3–6 engineer-months), best long-term
   control.

Recommended path: ship T0–T1 first; run the spike; adopt the cheapest
candidate that meets the quality bar; keep the provider interface so the
implementation can change later.

**Readable answers.** Prefer the antiderivative that a teacher would write:
`\ln|x|` rather than `\log(x)`, real forms over complex ones, no spurious
piecewise conditions, smallest size (Rubi's "optimal antiderivative" is a
useful size reference). Add `+ C` once at the end.

**Special functions.** Integrals that *define* a special function are table
entries too, with a linear argument: `e^{-u^2}` (erf), `e^{u^2}` (erfi),
`\frac{e^u}{u}` (Ei), `\frac{\sin u}{u}` (Si), `\frac{\cos u}{u}` (Ci),
`\frac{\sinh u}{u}` (Shi), `\frac{\cosh u}{u}` (Chi), `\frac{1}{\ln u}` (li); the
step states the function's definition. Answers stay real wherever the
integrand is: `\operatorname{Ci}(|u|)` and `\operatorname{Chi}(|u|)`, since
`\operatorname{Ci}(u)` is not real for `u < 0` (conventions in
`incal.solvers.integral.special`). Rewrites (a square in the exponent, a
shifted exponent, `\sin u\cos u = \frac12\sin 2u`), substitution (also
`u = \ln x`) and parts (`dv = x^{-n}dx`, `dv = x e^{cx^2}dx`) reach them.

**Fractions inside a denominator** (P5.11; separated differential equations need
them): `\frac{1}{1+\frac{1}{x}} = \frac{x}{x+1}` (`int.clear_fractions`),
`\frac{1}{1+ae^{-x}} = \frac{e^x}{e^x+a}` (`int.clear_exponential`), and
`\frac{e^x-1}{e^x+1} = -1 + \frac{2e^x}{e^x+1}` (`int.divide_exponential`).

### 2.2 Definite and improper integrals

1. Find the antiderivative `F` (steps from §2.1, as a sub-solution).
2. **Check continuity of `F` and integrability of `f` on `[a, b]`.** Naive FTC
   is wrong when `f` has a singularity inside the interval
   (`\int_{-1}^{1}\frac{dx}{x^2}` diverges; FTC would give −2) or when `F` has
   a jump (Weierstrass substitution:
   `\int_0^{2\pi}\frac{dx}{2+\cos x}=\frac{2\pi}{\sqrt3}`, naive FTC gives 0).
   Singular points split the integral into improper pieces.
3. Evaluate `F(b) − F(a)` with arithmetic steps; for infinite bounds or
   singular endpoints, evaluate limits (sub-solutions from the limit solver).
4. Shortcuts as rules: odd/even symmetry on symmetric intervals, substitution
   with changed bounds (as an alternative to back-substitution).
   **Absolute values** (`int.abs_split`, `int.abs_sign`): split `[a, b]` at
   the zeros of each argument (located exactly: polynomial roots, zeros of
   `\sin`/`\cos` of a linear argument) where it changes sign, and on each
   part replace `|g|` by `g` or `−g`; the parts are sub-problems, then added.
   **Removable singularities** (`int.removable_singularity`): cancel a common
   factor (after multiplying by a conjugate for `\sqrt{x} − \sqrt{2}`) when the
   result is continuous on `[a, b]` and the integrand is undefined only at
   finitely many exactly located points.
   **Improper integrals** (`incal.solvers.integral.improper`): the points
   where the integrand is not defined are the exact zeros of its danger
   functions (denominators, logarithm arguments, …); the integral is split
   there (`int.improper_split`) and a part improper at both ends once more
   at a simple point, so that each part is improper at one end. Each part
   follows the definition: `\int_a^\infty f = \lim_{t\to\infty}\int_a^t f`
   (`int.improper_infinite`, `int.improper_endpoint` from inside at a
   singular bound), FTC on `[a, t]`, the values, then the limit solver (§3).
   An infinite limit means divergence (`int.improper_diverges`); parts that
   diverge with opposite signs give no value ("diverges").
5. Verification: compare with `mpmath.quad` (high precision) and the oracle.
6. If no antiderivative exists in closed form: numeric value, labelled as
   approximate, plus special-function form when the oracle has one.

## 3. Limits (Phase 3)

No open-source library provides limit steps, so this solver is fully native.
Limit values come from the oracle portfolio (`incal.oracle.answers.limit`,
P3.2, [13 §3.8](13-wolfram-alpha-parity.md)): SymPy's Gruntz algorithm
first, then Giac, Maxima and FriCAS when SymPy's value does not pass the
numeric check. A value is used when the limit evaluated numerically agrees
with it, or, where that evaluation cannot decide, when two engines give it
and no engine says otherwise. "No limit" from an engine is never a value;
SymPy's still confirms steps that find none (P3.6, below).

**In place now** (`incal.solvers.limit`, used by improper integrals): an
exact bottom-up analysis gives each part a fact (limit, side of approach,
growth order `e^{aT}T^b(\ln T)^c`, with an exact rate `a = q + Σ k_p \ln p` so that `3^T = e^{T \ln 3}` compares with `e^T` and `2^T`, P3.5c) from continuity, rational functions by
dominant terms or cancelled factors, standard limits (`e^u`, `\ln u`,
`\arctan u`, `\operatorname{erf} u`, `\operatorname{Si} u`, …), the limit
laws when no indeterminate form arises, growth comparison for `0·∞`, and the
squeeze theorem for a bounded factor. Steps: substitution, the limits of the
parts (`lim.combine`) with their facts as sub-steps, then arithmetic. `∞ − ∞`
and exact ties of growth orders are left to the full solver below. Limit
problems are routed to it (task `limit`, [04 §4.3](04-latex-input.md));
where it gives no steps, the portfolio's value is shown alone, naming its
engine, and checked again against the limit evaluated numerically.

**Algebraic methods** (`incal.solvers.limit.methods`, P3.3): when no fact
applies directly, the body is rewritten into one with the same limit and
the new limit is solved again (at most four rewrites, cheapest solution
wins, ties keep the first method):

| Method | When | Steps |
|---|---|---|
| factor and cancel | 0/0 at a finite point, polynomial factors | `\frac{x^2-1}{x-1} = \frac{(x-1)(x+1)}{x-1} = x+1` (`t ≠ p` while `t → p`) |
| conjugate | `A − B` with a square root, → 0 at a point or `∞ − ∞` at `±∞` | times `\frac{A+B}{A+B}`, then the difference of squares |
| highest power | a quotient at `±∞` that the leading terms cannot decide (roots) | divide by `t^k`, term by term; under a root `t^k = \sqrt{t^{2k}}` for `t > 0`, `-\sqrt{t^{2k}}` for `t < 0`, `k` odd |
| common denominator | a sum of quotients of polynomials | one quotient, then factor and cancel |
| standard form (P3.4) | a factor `N(u)` of a standard limit with `u → 0` | multiply and divide by `u^m` (`\frac{\sin 3x}{x} = \frac{\sin 3x}{3x} \cdot \frac{3x}{x}`), then simplify the rest, a rational function |
| split the fraction (P3.4) | a numerator that is a sum of pieces that each have a limit over the denominator (standard factors, bounded or finite pieces) | `\frac{\sin x - \sin 2x}{x} = \frac{\sin x}{x} - \frac{\sin 2x}{x}`, `\frac{x + \sin x}{x} = 1 + \frac{\sin x}{x}` at `∞` |
| inside a continuous function (P5.3) | `f(g)` where nothing else applies, `lim g = L` and `f` is continuous at `L` (`\cos\frac{\pi x}{3x+1}`) | `lim f(g) = f(lim g)` (`lim.continuous`); the inner limit is solved with its own steps |
| `e^{g \ln f}` (P3.4) | `f^g` with a variable base `f > 0` and exponent (`1^∞`, `0^0`, `∞^0`) | `f^g = e^{g \ln f}`; the exponential is continuous, so the limit goes into the exponent, which is solved on its own |
| L'Hôpital's rule (P3.5) | `\frac{f}{g}` with `\frac{0}{0}` or `\frac{∞}{∞}` on every side of the approach, and `g' ≠ 0` near the point | `\lim \frac{f}{g} = \lim \frac{f'}{g'}`, the two derivatives shown as subproblems, then the new quotient simplified when that helps; the rewrite stands only once the new limit is found |
| a product as one quotient (P3.5b) | `0 · ∞` | reciprocal factors go down (`\frac{1}{x}\ln(1+x) = \frac{\ln(1+x)}{x}`, `x e^{-x^2} = \frac{x}{e^{x^2}}`), else an algebraic factor `a` becomes `\frac{1}{1/a}` (`x\left(\frac{\pi}{2} - \arctan x\right) = \frac{\pi/2 - \arctan x}{1/x}`); the quotient must be `\frac{0}{0}` or `\frac{∞}{∞}` |
| sines and cosines (P3.5b) | `\tan`, `\cot`, `\sec`, `\csc` of the variable | `\cot x = \frac{\cos x}{\sin x}`, `\sec^2 x = \frac{1}{\cos^2 x}`, … (`x \cot 2x`, `\sec x - \tan x`) |
| one fraction (P3.5b) | a sum with quotients that are not all rational | over the product of the different denominators (`\frac{1}{x} - \frac{1}{\sin x} = \frac{\sin x - x}{x \sin x}`) |
| logarithms combined (P3.5b) | `\ln A ± \ln B`, in the body or one factor | `\ln A - \ln B = \ln\frac{A}{B}`, `\ln A + \ln B = \ln(AB)`, with `A, B > 0` near the point checked |
| the dominant term (P3.5b) | `∞ - ∞` where one term has the largest order | `x - \ln x = x\left(1 - \frac{\ln x}{x}\right)`; each other term over it tends to 0 by the growth hierarchy |
| a root as a power (P3.5b) | `\sqrt[n]{a}` with an index that depends on the variable, `a > 0` | `\sqrt[n]{n} = n^{1/n}`, then `e^{g \ln f}` |
| absolute values on one side (P3.6) | `\|u\|` as `t → p^{+}`, `t → p^{-}` or `t → ±∞`, where `u` keeps one sign | `\|u\| = u` where `u > 0`, `\|u\| = -u` where `u < 0` (`\frac{\|x\|}{x} = \frac{x}{x}` as `x → 0^{+}`) |
| `\sqrt{u^2}` (P3.6) | the square root of a square | `\sqrt{u^2} = \|u\|`, then absolute values on one side |
| the dominant exponential (P3.5c) | a quotient at `±∞` whose denominator has one fastest-growing term, an exponential (a term with a finite limit counts as order zero), and whose numerator has no finite limit | divide both by it, term by term (one step when the denominator is that exponential alone), each quotient of exponentials written as one power base by base over the primes: `\frac{3^x + 2^x}{3^x - 2^x} = \frac{1 + (2/3)^x}{1 - (2/3)^x}`, `\frac{5}{2^{2x+1}} = \frac{5}{2 \cdot 4^x}` |
| parameters (P3.8) | a limit with symbols other than the variable (`\frac{e^{ax} - e^{bx}}{x}`, `\frac{(x+h)^3 - x^3}{h}`, `x \to a`) | the same methods, none of which divides by a parameter or needs its sign: L'Hôpital's rule, factor and cancel with parameters in the coefficients and the point |

**Standard limits** (`incal.solvers.limit.standard`, P3.4): as `u → 0`
with `u ≠ 0` near the point, `\frac{N(u)}{u^m} → c` for `\sin u`, `\tan u`,
`\arcsin u`, `\arctan u`, `\sinh u`, `\tanh u`, `\operatorname{arsinh} u` (`m = 1`, `c = 1`),
`1 - \cos u` and `\cosh u - 1` (`m = 2`, `c = \frac{1}{2}`), `e^u - 1` (`c = 1`), `a^u - 1`
(`c = \ln a`) and `\ln(1 + u)` (`\ln v` is read with `u = v - 1`, a rational
`v` in lowest terms: `\ln\frac{x+1}{x-1}` has `u = \frac{2}{x-1}`). The
analysis reads such a quotient, or its reciprocal, as one fact; inside a
product it stays one factor, and so does a rational function (its
parts' orders could cancel). Such a numerator that tends to 0 has the
order of `u^m`. `u ≠ 0` near the point holds when `u` keeps one sign,
has a known order, or is continuous there (hence analytic) and not 0 at a
nearby point. A two-sided limit at a finite point is read from the facts
when the right and the left give the same steps. When the only direct
reading of the body is the compressed fact "cancel the common factor", the
methods are tried first, so factor and cancel is shown.

**One-sided limits and "does not exist"** (`incal.solvers.limit.sides`,
P3.6): a two-sided limit at a finite point is also solved from both sides
when its body has an absolute value or a `\sqrt{u^2}`, or when nothing else
finds a limit; the cheaper solution wins. When the one-sided limits agree,
that is the limit (`lim.sides_agree`); when they differ, the limit does not
exist (`lim.sides_differ`); both one-sided limits are subproblems.
`h \sin u` and `h \cos u` with `u → ±∞` and `h` tending to a nonzero number
or to `±∞` oscillate (`lim.oscillates`): the step names two sequences of
points `t_k → p` (from `u = c + 2πk`) along which the body tends to
different values (`\sin\frac{1}{x}` at 0: along `\frac{2}{π + 4πk}` it is 1,
along `\frac{2}{3π + 4πk}` it is −1). L'Hôpital's rule never concludes "does
not exist": it says nothing when the new quotient has no limit, so such a
chain is refused. The other rewrites are equalities near the point, so "does
not exist" carries back through them. A rational body is read as one only
when no fraction inside it is undefined at the point (`2x + \frac{x}{x}`
reads as `2x + 1`, but it is not continuous at 0).

"Does not exist" is verified like a value: for a jump or a pole, from both
sides numerically; for an oscillation, by evaluating the body along the
step's sequences at `k = 10^3, …, 10^8` (each must tend to the point, from
the side of the approach, and the two must give different values). A
number against "does not exist" fails. SymPy's "no limit" (the sides
differ, an interval answer, or complex infinity from both sides of a
finite point) confirms steps that find none, and is shown alone, checked
numerically, when there are no steps; it never overrides steps that find a
value.

```mermaid
flowchart TD
    S["lim f(x), x→a"] --> D{Direct substitution<br/>defined & continuous?}
    D -- yes --> DONE[Value]
    D -- "c/0, c≠0" --> SIDE[One-sided analysis<br/>→ ±∞ or does not exist]
    D -- indeterminate --> F{Form}
    F -- "0/0" --> Z[factor & cancel · conjugate ·<br/>standard limits · substitution]
    F -- "∞/∞" --> I[divide by dominant term ·<br/>growth hierarchy]
    F -- "∞−∞" --> M[common denominator · conjugate]
    F -- "0·∞" --> Q[rewrite as quotient]
    F -- "1^∞, 0^0, ∞^0" --> E["y = f^g, take ln,<br/>limit of g·ln f, exponentiate<br/>or standard limit (1+k/x)^x"]
    Z & I & M & Q & E --> L{Still indeterminate?}
    L -- yes --> H[L'Hôpital<br/>loop guard] --> L
    L -- no --> DONE
    L -- "still stuck" --> T[Series expansion<br/>leading terms]
    T --> DONE
    F -- bounded × vanishing --> SQ[Squeeze theorem] --> DONE
```

Details:

- **Order matters for pedagogy:** algebraic methods (factor, conjugate,
  dominant term, standard limits) are cheaper in the cost model than
  L'Hôpital (a rewrite costs 0.3, L'Hôpital 1.5), so
  they are preferred when they work.
- **Standard limits** table: `\frac{\sin u}{u}`, `\frac{1-\cos u}{u^2}`,
  `\frac{e^u-1}{u}`, `\frac{\ln(1+u)}{u}`, `(1+\frac{k}{u})^u`, with
  substitution `u = g(x)` when `g(x) → 0`.
- **L'Hôpital guard:** each application checks the form (`\frac{0}{0}` or
  `\frac{∞}{∞}` from every side), that both derivatives are found and that
  `g'` is not 0 near the point. The search stops after four rewrites in
  all, so cycles such as `\frac{\sqrt{x^2+1}}{x} \to \frac{x}{\sqrt{x^2+1}}`
  end; a limit met again with as many rewrites left is not searched again.
- **Absolute values** (P3.6): on one side of the point an absolute value is
  written without bars; at the point both one-sided limits are found, and
  when they differ "the limit does not exist" with both values shown.
  Piecewise functions and `\lfloor x\rfloor` will take the same route.
- **Exponential rates** (P3.5c): `a^T` with a rational `a > 0` grows like
  `e^{T \ln a}`, and `\ln a` is kept as a sum over the primes of `a`. The
  logarithms of the primes and 1 are independent over the rationals, so a
  rate is 0 only when every coefficient is: ties are exact (`4^T` and
  `2^{2T}`), and the sign of a nonzero rate is read numerically, with more
  digits until it is clear.
- **Parameters** (P3.8): a symbol other than the variable (`a` in
  `\frac{\sin ax}{x}`, `x` in `\frac{(x+h)^2 - x^2}{h}`) is a number whose
  value is not known, so it may be 0 or negative. Its sign is never
  guessed: a parameter times parts with finite limits has a finite limit
  (continuity, the limit laws, functions continuous on all of ℝ, positive
  integer powers, `u^n` for `u` tending to a positive number), but its side
  and speed are not known, and anything that needs them (an infinite
  product, `\ln`, `\sqrt{}`) is left alone.
  The methods hold for every value of the parameter: L'Hôpital's rule, and
  factor and cancel over polynomials whose coefficients and point hold
  parameters (`\frac{x^2 - a^2}{x - a} = x + a`, division by `t - p` with
  Horner's scheme, a remainder 0 only when its normal form is 0). A
  standard limit with `u = ax` is not used: dividing by `a` needs `a ≠ 0`,
  which the problem does not need.
- **Conditions on parameters** (v1.0 hardening H4): the quotient law
  divides by the limit of the denominator, which must not be 0. When that
  limit holds parameters (`b` for `\frac{\cos x}{b}`, `a` for
  `\frac{1}{x+a}` at 0) and its normal form is not 0, the step states the
  condition `b ≠ 0` (`Step.conditions_added`); every fact and step that
  rests on it states it too, and the solution lists it with the answer
  (`\lim_{x\to 0}\frac{x}{b+x} = 0` for `b ≠ 0`; it is 1 for `b = 0`).
  L'Hôpital's rule needs `g' ≠ 0` near the point: when `g'` tends to such
  a limit, it holds where that limit is not 0 (`\frac{\sin ax}{\sin bx}`
  gives `\frac{a}{b}` for `b ≠ 0`). An expression whose normal form is 0
  (`a - a`) is never divided by, and a constant is its own limit (no law
  divides by `c` in `\frac{1}{c}`). The explanation of a step that
  substitutes, combines limits or uses L'Hôpital's rule says why it needs
  the condition (`lim-*-condition` messages); the checks run where the
  conditions hold. A part of the analysis that is worked out and then not
  used may add its conditions too: the conditions stated may be more than
  needed, never fewer.
- **Taylor series** (P3.5d, `incal.solvers.limit.series`): the body is
  expanded in powers of `u = t - p` (of `u = 1/|t|` at `±∞`, so `u > 0`
  there) with exact rational coefficients, from the series of `\sin`,
  `\cos`, `\tan`, `\cot`, `\sec`, `\csc` and their hyperbolic forms, `e^u`,
  `\ln(1 + u)`, `(1 + u)^k`, `\arctan`, `\arcsin`, `\operatorname{artanh}`
  and `\operatorname{arsinh}`, composed as the body composes them (`e^{\sin
  x}`, `\ln \cos x`, `\sqrt[3]{x^3 + x^2}` at `∞`). Each series carries the
  order up to which it is known (`O(u^o)`) through sums, products,
  quotients, powers and compositions, so a leading term is read only when
  it is known; 6, 10 and 16 terms are tried in turn. Refused: an irrational
  coefficient (`e^{1 + u}`, `\ln(2 + u)`, a point such as `π`), a
  fractional power of `u`, `\sqrt{u^2} = |u|` on both sides of the point
  (`\sqrt{u^4} = u^2`, odd roots and `u > 0` are fine), parameters, and
  exponents above 64. One step (`lim.series`) shows the expansions used
  (three terms and the `O(·)`), the leading terms of the numerator and the
  denominator (or of the whole body), and the value; it is verified
  numerically like every limit step. The series are used where nothing
  else finds the limit and where the solution found applies L'Hôpital's
  rule twice or more (`\frac{\tan x - \sin x}{x^3}`, `\frac{1}{x} -
  \frac{1}{\ln(1 + x)}`); one L'Hôpital step, often followed by a standard
  limit, stays, as the method of a first course. Their cost (5.0) is above
  that of every solution with at most one L'Hôpital step in the corpus, so
  rewrites that end in series never displace one, and a solution that
  reaches series only after rewrites is replaced by the series of the
  limit itself.
- **Sequences** (P5.2, `incal.solvers.limit.sequences`; `n → ∞` over the
  whole numbers): the strategy above, because a limit over the real numbers
  is also one over the whole numbers. It is extended by the growth order
  `\ln n ≪ n^p ≪ a^n ≪ n! ≪ n^n`, small powers with signs
  (`(-\frac{2}{3})^n → 0`), the largest exponential taken out of each sum
  (`\frac{(2^n+3^n)5^n}{(4^n+5^n)3^n}`), and irrational exponents
  (`n^{\sqrt{2}}`). A sequence with signs is split into its classes
  (`n = 2m` and `n = 2m + 1`): equal limits are the limit, different ones
  show that there is none. `\sin n` and `\sin(\ln n)` have none because
  their values come close to every number between -1 and 1.
- **Verification:** oracle value(s) must agree; numeric evaluation along
  `a ± 10^{-k}` (or `10^{k}`) with high precision and extrapolation as a
  sanity check.

## 4. Later families (outline)

Equations have started (Phase 4, [ADR-0017](adr/0017-equations-and-solution-sets.md)):
`incal.solvers.equation` solves, each step checked to keep the same real
solutions:

- linear equations and pure powers `a x^n + b = c x^n + d` by inverse
  operations (simplify each side, cancel shared terms, move the unknown,
  move the numbers, divide), a pure power ending with its root;
- other polynomial equations by moving every term to the left, clearing
  common factors, factoring (a common power of `x`; rational roots one at
  a time from degree 3; a quadratic, also in `x^2`, with rational roots by
  two numbers with the right product and sum) and the zero product, each
  factor then solved by these same methods; a quadratic without rational
  roots by the quadratic formula, also one in `x^2`.

The other kinds below follow in the order of docs/10's Phase 4 work
packages.

| Family | Strategy outline | Sub-solvers used | Oracle |
|---|---|---|---|
| **Equations** (linear, quadratic, polynomial, rational, radical, absolute value, exponential, logarithmic, trigonometric) | isolate by inverse operations; quadratic: factor / formula / completing the square (alternatives); polynomial: rational roots + division; rational: LCD with excluded values; radical: isolate and square + extraneous-root check; abs: cases; exp/log: equal bases or take logs; trig: principal solutions + period | algebra | SymPy `solveset`, substitution check |
| **Inequalities** | linear and chains; critical points + sign chart (polynomials, fractions with a common denominator); abs: between/outside a bound; roots and their domain; powers and logs taken off both sides; interval notation answer (P4.6, `incal.solvers.inequality`) | equations | SymPy `solveset` over ℝ, without the numbers where the problem is undefined |
| **Systems** | two linear equations: substitution when an unknown has the coefficient ±1, else elimination with the smallest whole-number multipliers; more, or a different number of equations and unknowns: rows (`R_2 → R_2 − 2R_1`) and back substitution, free unknowns stated `y ∈ ℝ`; two nonlinear equations: substitution with one case per value, or eliminating proportional squares; one unknown: the common solutions (P4.7, `incal.solvers.system`) | equations | SymPy `linsolve`, else `solve` over real symbols |
| **Function analysis** | domain (denominators, radicands, log args), range, intercepts, parity, asymptotes (limits), extrema & monotonicity (derivative + sign chart), concavity & inflection (2nd derivative) | derivatives, limits, equations | SymPy `calculus.util` |
| **Finite sums and products** | first terms, written out when there are at most 6; power sums; geometric; polynomial times `q^k`; telescoping (partial fractions, logarithms, conjugates, sines and tangents, Gosper's algorithm); a row of `\binom{n}{k}` (binomial theorem, Vandermonde, half rows); powers `k^n` over a row with alternating signs as differences taken `n` times (P5.8); a recurrence for the sum by Zeilberger's algorithm, solved, or given as the answer (P5.7); absolute values split where the sign changes; two sums in the other order (P5.8); products by factorials, telescoping and doubling (P5.1, `incal.solvers.sums`; the order is in [ADR-0019](adr/0019-sums-and-series.md) §8) | algebra, recurrences | induction (`incal.verify.sums`), the certificate of a recurrence (`incal.verify.telescoping`), the same places in another order (`incal.verify.sum_ranges`); the terms added up by SymPy |
| **Convergence of series** | the form (geometric, p-series, sums of these, telescoping) → term test → absolute values, alternating series test, Dirichlet's test → root (n-th powers) → comparison / limit comparison → ratio (factorials, exponentials) → comparison for logarithms → integral test (P5.2, `incal.solvers.series`; the order is in [ADR-0019](adr/0019-sums-and-series.md) §8) | limits, derivatives, integrals | each hypothesis by the verifier's expansions and inequalities, and its own verdict (`incal.verify.convergence`); references by SymPy |
| **Values of infinite sums and products** | geometric → polynomial times `q^n` → split into convergent series → limit of the partial sums (telescoping) → known series (`e^x`, `\ln`, `\arctan`, `\zeta(2k)`, `\coth`, `\binom{2n}{n}`, Fourier) → an integral from 0 to 1; products: partial products, exponents, Euler's products (P5.3, `incal.solvers.series.values`, `known`, `products`; the order is in [ADR-0019](adr/0019-sums-and-series.md) §8) | finite sums, limits, definite integrals | exact values and term by term, else proven enclosures (`incal.verify.enclosures`); references by SymPy and extrapolated partial sums |
| **Power series** | where: geometric, else root or ratio test → `\lvert x-a \rvert < R` solved → each end as a series of numbers → the interval, also for other bases (`\ln x`, `\frac{1}{x}`); a letter in an exponent (`\sum \frac{\ln n}{n^p}`): limit comparison → the first exponent that is not 1 → the border on its own; exponents such as `n^2` and `n!`; one bound for every `x` (`\sum \frac{\cos nx}{n^2}`, P5.8); its sum: geometric and its derivatives → known series (`e^x`, `\ln`, `\arctan`, `(1+x)^{\alpha}`, …) → an integral (P5.4, `incal.solvers.series.power`, `exponents`, `functions`; the order is in [ADR-0019](adr/0019-sums-and-series.md) §8) | convergence and values of series of numbers, limits, inequalities | the growth of the coefficients and single numbers (`incal.verify.power_series`, `exponents`); proven enclosures all over the interval (`incal.verify.series_functions`); references by SymPy and mpmath at single numbers |
| **Taylor series and polynomials** | series: the pattern of the derivatives (`e^x`, `\sin x`, `(1+x)^{\alpha}`) → integration term by term (`\ln`, `\arctan`, `\arcsin`) → known series after partial fractions, laws of logarithms and addition formulas, about any centre → where it holds, each end on its own; polynomial: table of the derivatives → first terms of the series → long division for a quotient of polynomials → expansions of the parts put into one another → sums and products part by part (P5.5, `incal.solvers.taylor`; the order is in [ADR-0019](adr/0019-sums-and-series.md) §8) | derivatives, integrals, power series | exact coefficients without derivatives (`incal.verify.local`), proven enclosures all over the interval (`incal.verify.taylor`); references by mpmath and SymPy |
| **Expansions** (`series`) | Laurent series: known series with a power of `x-a` in front, partial fractions → a sum that ends → a series in another letter (`\frac{1}{x}`, `\sqrt{x}`, `e^{-2x}`, `x\ln x`), with the largest term taken out of logarithms → first terms with `O(\ldots)`: the parts written so that their expansions are known, the largest term of `w` taken out in `w^r`, `\ln w` and `e^w`, then multiplied and added (P5.6, `incal.solvers.expansions`; the order is in [ADR-0019](adr/0019-sums-and-series.md) §8) | Taylor series, power series | exact expansions on each side of the point and at infinity (`incal.verify.expansions`), the error from values close to the point (`incal.verify.expansion_check`), where the series is the function (`incal.verify.full_expansion`, `defined`, `pieces`); references by mpmath from values of the function |
| **Recurrences** | geometric and arithmetic → `a_{n+1} = ra_n + d` by its fixed point → adding the differences → characteristic equation, with one solution for the right side → first order with `n` in the coefficients → second order with `n` in them by `n!\,a_n` or `a_{n+1} - r(n)a_n` (P5.8) → a new sequence that makes it linear (`\frac{1}{a_n}`, `\log_b a_n`, `a_n^2`, `2\cos\theta_n`) → a sequence that repeats; several sequences by putting one into the other; `T(\frac{n}{b})` for the powers of `b` (P5.7, `incal.solvers.recurrences`; the order is in [ADR-0019](adr/0019-sums-and-series.md) §8) | equations, finite sums and products | the formula satisfies the recurrence for every `n` and has the first values (`incal.verify.recurrences`); the formula, evaluated by SymPy, against the elements worked out one by one |
| **Generating functions** | the recurrence times `x^n`, added up → solved for `G(x)` → partial fractions → known series → `a_n`; a formula for `a_n`: known series, else the sum of its power series (P5.7, `incal.solvers.recurrences.generating`) | recurrences, power series, partial fractions | coefficients that follow from the recurrence, exact for fractions of polynomials (`incal.verify.generating`); the function at single numbers, by SymPy, against the elements added up |
| **Differential equations** | first order (P5.10, `incal.solvers.odes`): the solver recognises the form itself, in this order: `y' = f(x)` → separable → linear (integrating factor) → exact → Bernoulli → exact with a factor in `x`, in `y` or `x^ay^b` → homogeneous, `u = ax+by+c`, two lines that meet → Riccati with one solution found by trying → a combination of `x` and `y` as the new unknown (`u = e^y`, `u = xy`, `u = x^2+y^2`); when `y'` is not alone: Clairaut → solved for `y'` → the slope as a parameter (P5.14); then `y = …` when it is simple, the solutions that a division lost, the starting value and the largest interval. Higher order (P5.11): `y^{(n)} = f(x)` → constant coefficients (characteristic equation, undetermined coefficients, variation of parameters) → Cauchy–Euler → the whole equation as a derivative → `y''` without `y` or without `x`, or the same for `cy` as for `y` (`v = \frac{y'}{y}`) → a new variable that makes the coefficients constant, a new function that takes `y'` out → one solution found by trying, and `y = uy_1` → two solutions that are a polynomial times a power and an exponential function (P5.13). Both orders also on an interval where the factor of the highest derivative is not 0. Two linear equations for two functions (P5.12, `incal.solvers.odes.systems`): an equation with one function alone → a function without a derivative put into the other equation → two equations combined until one of these comes up; then one equation for one function; with starting values also functions that stay at their value (P5.13). Without a simple formula (P5.13): an integral without a closed form stays in the answer → rounded roots of the characteristic equation → a power series, with its general term when the recurrence has two terms, also next to a place where the factor of `y''` is 0 (Frobenius), with the names of the functions (Airy, Bessel, Legendre, Hermite, Kummer) in a note → first terms for every other equation, and for systems with starting values; with starting values also decimal values of the solution. `euler`, `improved_euler` and `runge_kutta` give the table of the method (`incal.solvers.iteration.odes`). The order is in [ADR-0020](adr/0020-differential-equations.md) §6 | integrals, equations, expansions | the answer solves the equation, has the given values, holds on the interval, and no solution is missing (`incal.verify.odes`, `ode_solutions`, `ode_systems`, `ode_intervals`; series, decimals and tables: `ode_series`, `ode_numbers`, `ode_decimals`, `ode_tables`), and every step says something true about the solutions (`incal.verify.ode_steps`, `ode_system_steps`); no engine is asked. References by numbers (`tools/ode_references.py`, `tools/higher_ode_references.py`, `tools/ode_system_references.py`, `tools/ode_series_references.py`, and `tools/ode_corpus_check.py` for the 480 problems of the corpora) |
| **Laplace transforms** | transform: table → linearity → impulses → step functions (`e^{-as}`) → shift for `e^{at}` → division by `t` (integral) → multiplication by `t^n` (derivatives) → derivatives, integrals, convolutions → periodic functions → written as a sum; inverse: table → linearity → delay → division, partial fractions, completed square, shift → `F'(s)` for logarithms and arctangents → longer tables; linear differential equations with constant coefficients, two of them, and integral equations with a convolution: both sides transformed → values at 0 → solved for `Y(s)` → inverse (P5.15, `incal.solvers.laplace`; [ADR-0021](adr/0021-integral-transforms.md) §5–§7) | partial fractions, derivatives, integrals | no engine: exact transforms of the parts, quadrature for other functions (`incal.verify.transforms`); an equation is checked without transforms between its places (`ode_pieces`) or by quadrature (`ode_areas`) |
| **Fourier series** | half of the period → even or odd → `a_0`, `a_n`, `b_n` by integration → a number `n` with denominator 0 on its own → only the terms that are not 0 → where the series is the function; sums of waves by trigonometric formulas; sine, cosine and complex series (P5.16, `incal.solvers.fourier_series`; [ADR-0022](adr/0022-fourier-z-and-mellin.md) §4) | integrals, trigonometric formulas | no engine: every coefficient from exact integrals over the parts (`incal.verify.fourier_series`) |
| **Fourier transforms** | the definition → linearity → table → functions without a formula → impulses → `e^{iat}`, `\cos at`, `\sin at` → shift in time → `t^n` → partial fractions → functions in parts; the inverse with the same rules and duality (P5.16, `incal.solvers.fourier`; [ADR-0022](adr/0022-fourier-z-and-mellin.md) §5) | integrals, partial fractions | no engine: values and impulses of both sides at random places (`incal.verify.fourier_transforms`, `spectra`) |
| **Z transforms** | table → linearity → impulses and steps → delay and advance → `a^n` → `n` → sums and convolutions; inverse: `\frac{X(z)}{z}` in partial fractions, `z^{-k}`, table, regions; linear recurrences with an input: both sides transformed → first values → solved for `Y(z)` → inverse (P5.16, `incal.solvers.z`; [ADR-0022](adr/0022-fourier-z-and-mellin.md) §6) | partial fractions, recurrences | no engine: the sum added up and the mean over a circle (`incal.verify.z_transforms`); a recurrence at 40 places and more (`z_recurrences`) |
| **Mellin transforms** | table → powers of `x`, `x^p`, `bx`, `\ln x` → linearity, with powers that fall out → derivatives and integrals → partial fractions → hyperbolic functions → convolution; inverse: one normal form for products of Gamma functions and sines → table → residues for another strip → simple fractions → factors `s-r` above and below (P5.16, `incal.solvers.mellin`; [ADR-0022](adr/0022-fourier-z-and-mellin.md) §7) | partial fractions, derivatives | no engine: the integral at several `s` and the strip measured (`incal.verify.mellin`) |
| **Linear algebra** | row operations recorded as named steps (`R_2 ← R_2 − 3R_1`); determinant by cofactor (≤ 3×3) or row reduction; inverse by `[A\|I]`; rank/RREF; eigenvalues via `\det(A−λI)` → characteristic polynomial → roots → null spaces | equations | SymPy `Matrix` |
| **Multivariable** | partial derivatives, gradient, directional derivative, iterated double/triple integrals (inner first, each a sub-solution), polar/cylindrical/spherical changes with Jacobian | derivatives, integrals | SymPy |
| **Pre-algebra / statistics** | fraction and decimal arithmetic, order of operations, GCD/LCM, prime factorization, percent; mean/median/mode/variance | — | Python exact arithmetic |
