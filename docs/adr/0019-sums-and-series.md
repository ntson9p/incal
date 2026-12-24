# ADR-0019: Sums, products and series

**Status:** Accepted (2026-12-23). The product owner chose the order of
Phase 5 (§1), what an infinite sum answers (§5) and what `taylor` answers
(§5) on 2026-12-23 (each the recommended option). The technical contract
is in force on the `phase-5` branch; §3, §6 and §8 were completed with
convergence and the limits of sequences (P5.2) the same day. For `series`
(P5.6) the product owner chose the form of the answer and what is said about
the two sides of a point (§5) on 2026-12-24, again the recommended options.

## Context
Phase 5 (docs/10) is series, sums, recurrences, ODEs and transforms. It
starts with sums and series because their convergence tests use the
finished limit and integral solvers.

Sums and series differ from the problems so far in three ways.

- **The letter of a sum is a whole number.** `(-1)^n`, `\cos \pi n` and
  `n!` have simple values only for whole `n`, and `\sum_{k=1}^{n}` has none
  for `n = \frac{1}{2}`.
- **An infinite sum may have no value.** "Converges" and "diverges" are
  statements about the terms, each resting on a theorem (a convergence
  test), like the claims of ADR-0018.
- **A numerical value proves nothing by itself.** For limits and integrals
  the verifier compares with a numerical value. mpmath's `nsum` (30
  digits, three acceleration methods and Euler–Maclaurin) was measured on
  16 series on 2026-12-23:

  | Series | `nsum` | True value |
  |---|---|---|
  | `\sum (-1)^n` | 0.5 (three methods) | diverges |
  | `\sum 2^n` | −1 (two methods) | diverges |
  | `\sum \frac{1}{n}` | 10.92 or 6.46 | diverges |
  | `\sum \sin \frac{1}{n}` | 10.73 or 6.27 | diverges |
  | `\sum_{n \ge 2} \frac{1}{n \ln^2 n}` | 1.93997 (**three methods agree**) | 2.10974 |
  | `\sum \frac{\sin n}{n^2}` | 1.0139591 or 1.0139648 | 1.0139591 |
  | `\sum \frac{1}{n^{3/2}}` | right with two methods of four | 2.6123753 |

  It gave a number for all five divergent series, and a wrong number on
  which three methods agree. So convergence is proven before any value is
  looked at, and a value is compared only with an enclosure (§6).

The v1 contract is frozen (docs/09 §1.3): tasks, rule ids and message keys
are open sets, and the solution schema may only gain optional fields.

## Decision

### 1. Order of Phase 5 (confirmed 2026-12-23)
Sums and series (this ADR), then differential equations, then transforms.
ODEs and transforms get their own ADRs, with their product questions, when
their work starts. The work packages are in docs/10.

### 2. Tasks

| Task | Input | Answer |
|---|---|---|
| `auto` | a sum or a product, finite or infinite | its value; for an infinite one without a known value, whether it converges |
| `convergence` | an infinite sum (the sum itself, not only its terms) | whether it converges, absolutely or conditionally; for a power series, where |
| `taylor` | a function, optionally a centre and a degree | the series, or the polynomial of that degree |
| `series` | a function and a point (also `\infty`, `-\infty`, and one side: `0^+`) | its expansion there: Taylor, Laurent (at a pole), Puiseux (at a branch point) or asymptotic (at `\infty`), with a general term when there is a simple one, otherwise the first terms and `O(\ldots)` |
| `auto`, `solve` | one or more recurrences, with or without first values | the closed form of each sequence |
| `generating_function` (confirmed 2026-12-24) | a recurrence for one sequence, a formula `a_n = n^2`, or partial sums `a_n = \sum_{k=1}^{n} \frac{1}{k}` | its generating function `G(x) = \sum a_n x^n`, and the closed form of a recurrence |

### 3. Inputs (docs/04 §4.7)
- **Sums and products:** `\sum_{k=1}^{n} k^2`, `\sum_{n=1}^{\infty} \frac{1}{n^2}`,
  `\prod_{k=1}^{n} \frac{k+1}{k}`, and `\sum_{n \ge 1} \frac{1}{n^2}`
  (the upper bound is `\infty`). One index, one letter, with both bounds.
- **What the sum covers:** the product after it, including `\cdot`,
  `\times` and `/`: `\sum_{n=1}^{\infty} n \cdot 2^{-n}` is the sum of
  `n \cdot 2^{-n}`. A `+` or `-` ends it: `\sum_{k=1}^{n} k + 1` is the
  sum, plus 1. When the index occurs after the end
  (`\sum_{k=1}^{n} k^2 + k`), the input is refused with a message that
  asks for brackets (`parse-sum-scope`): reading it either way could
  answer a problem that was not asked.
- **Whole numbers:** the index, and every letter in a bound, are whole
  numbers everywhere in the problem. `i` and `e` are letters when they
  are an index.
- **Limits of sequences** (P5.2): `n`, `m` and `k` are read as whole
  numbers in `\lim_{n\to\infty}`, because running to infinity they mean a
  sequence. The solution lists this as the assumption `sequence` when it
  can make a difference (`\sin(n\pi)`, `(-1)^n`); its other reading is
  `real`. Other letters, and other points, stay real.
- **`0^0` in a series** (P5.2): in an infinite series a term `0^0` counts
  as 1, the convention of power series, and the solution says so
  (`series-zero-power`). It never changes the verdict. A finite sum with
  such a term has no value, because its value would depend on it.
- **Factorials and binomials:** `n!` binds before a power: `n!^2` is
  `(n!)^2`, `2n!` is `2(n!)`. `2^n!` is refused (`parse-factorial-scope`):
  write `2^{n!}` or `(2^n)!`. `\binom{n}{k}`, `\dbinom`, `\tbinom`. The
  double factorial `n!!` is not read.
- **A list with dots** (`1 + \frac{1}{2} + \frac{1}{4} + \cdots`) is not
  read: several general terms fit any first terms.
- **Taylor:** `f`, `f,\ x=a` (the centre; 0 without it), `f,\ x=a,\ n=4`
  (the degree, 0 to 20).
- **`series`** (P5.6) takes the same, and also `x=\infty` and `x=-\infty`, and
  one side of a number: `x=0^+` or `x=0^-` (the claims `from_right` and
  `from_left` of ADR-0018 §3; `taylor` refuses them, `route-taylor-side`,
  because a Taylor series holds on both sides). At infinity the degree `n=4`
  means the terms down to `\frac{1}{x^4}`. A factorial or a binomial
  coefficient with a letter is expanded for large whole numbers only, so its
  point is `\infty` without being named (`n!`), and any other one is refused
  (`route-series-whole`).
- **Sequences** (with the recurrences, P5.7): a letter with an index
  expression, `a_n`, `a_{n+1}`, is the sequence `a` at that index. In a
  recurrence, `a_0` is its value at 0; elsewhere `x_0` stays a letter
  (ADR-0017 §9). `T(n) = 2T(n-1) + 1` is read as a sequence as well when the
  same letter stands before brackets with `n` and with `n - 1`, `\frac{n}{2}`, …
  in an equation; the solution lists this as the assumption `sequence-call`
  (confirmed 2026-12-24).
- **A recurrence** is an equation, or several with commas or in `cases`, one for
  each sequence, whose indices are `n` plus whole numbers that differ by 12 at
  most, or `n` and `\frac{n}{b}`. After it stand first values (`a_0 = 1`, at any
  whole index from -60 to 60), a first index (`n \ge 2`), and `a_n > 0`, which
  chooses the sign when only `a_{n+1}^2` is given. Without a first index it
  begins at the first given value, else at 0, or later when the relation has no
  value there (`a_{n+1} = \frac{a_n}{n}` begins at 1). A sequence inside a sum, a
  limit, a derivative or an integral is refused (`route-recurrence-calculus`).

### 4. The IR
- `Sum(expr, var, lower, upper)` and `Product(expr, var, lower, upper)`:
  always with both bounds, `var` bound in `expr`, with the domain
  `INTEGER`. (The parser's raw `RSum` and `RProduct` are something else:
  written additions and multiplications.) `upper < lower` is the empty
  sum 0 (the empty product 1) only for `upper = lower - 1`; otherwise it
  has no value.
- `n!` is `Apply("factorial", (n,))` and `\binom{n}{k}` is
  `Apply("binomial", (n, k))`, with values for whole `n \ge 0` and whole
  `k \ge 0` only (the upper `n` of a binomial can be any number:
  `\binom{1/2}{2} = -\frac{1}{8}`, for the binomial series).
- New claim kinds (ADR-0018 §3) for the answers below.

### 5. Answers (infinite sums and `taylor` confirmed 2026-12-23)

| Problem | Printed (examples) |
|---|---|
| finite sum, product | `\frac{n(n+1)(2n+1)}{6}`, with the condition on `n` |
| infinite sum with a known value | `\frac{\pi^2}{6}` (the steps show that it converges) |
| infinite sum without one; `convergence` | `\text{converges absolutely}`; `\text{converges conditionally}`; `\text{diverges}`; under `auto` with the value as a decimal in `alt_forms` |
| infinite product | its value (`\frac{1}{2}`); without one, or for `convergence`: `\text{converges}`, `\text{diverges}` |
| an expression with infinite sums in it (`1 + \sum \frac{1}{n^3}`) | its value, else a decimal (`\ldots \approx 2.2021`) |
| power series, `convergence` | `\text{converges for } -1 \le x < 1;\ \text{radius of convergence: } 1` (also `\text{converges for all } x`, `\text{converges only for } x = 0`) |
| power series, `auto` | its sum as a function, `-\ln(1-x)`, with `-1 \le x < 1` in `conditions`; without a known one the answer of `convergence` |
| `taylor` | `e^{x} = \sum_{n=0}^{\infty} \frac{x^{n}}{n!} = 1 + x + \frac{x^{2}}{2} + \frac{x^{3}}{6} + \cdots;\ \text{for all } x` |
| `taylor` with a degree | `T_{3}(x) = 1 + x + \frac{x^{2}}{2} + \frac{x^{3}}{6}` |
| `series` with a simple general term | `\frac{e^{x}}{x^{3}} = \sum_{n=0}^{\infty} \frac{x^{n-3}}{n!} = \frac{1}{x^{3}} + \frac{1}{x^{2}} + \frac{1}{2x} + \frac{1}{6} + \cdots;\ \text{for } x \ne 0` |
| `series` without one, or with a degree | `\frac{1}{\sin x} = \frac{1}{x} + \frac{x}{6} + \frac{7x^{3}}{360} + O(x^{5})` |
| recurrence | `a_{n} = 2^{n+1} - 1` |
| recurrence without a first value | `a_{n} = C \cdot 2^{n} - 1`, `a_{n} = C_{1} \cdot 2^{n} + C_{2} \cdot 3^{n}` |
| several sequences | `a_{n} = 2^{n},\ b_{n} = 2^{n} - 1` |
| a finite sum with a recurrence but no formula (`\sum_{k=0}^{n} \binom{n}{k}^3`) | `(n + 2)^{2}S_{n + 2} = (7n^{2} + 21n + 16)S_{n + 1} + 8(n + 1)^{2}S_{n},\ S_{0} = 1,\ S_{1} = 2` |
| a finite sum with one formula for even and one for odd `n` | `S_{2m} = (-1)^{m}\binom{2m}{m},\ S_{2m + 1} = 0` |
| a sequence that repeats | `a_{n+3} = a_{n},\ a_{0} = 2,\ a_{1} = -1,\ a_{2} = \frac{1}{2}` |
| `generating_function` | `G(x) = \frac{x}{1-x-x^{2}},\ F_{n} = \ldots`, with `\left|x\right| < \ldots` as an interval in `conditions` |

A function without a simple general term (`\tan x`) gets the polynomial of
degree 5 when no degree is given, with a note that says so. A function that
is a polynomial is equal to its series, so the answer has no sum: `x^{2} = 1 +
2(x - 1) + (x - 1)^{2};\ \text{for all } x`. The set after the series is where
it is equal to the function: `\text{for } 0 < x \le 2` for `\ln x` at 1, and
`\text{for } x \ne 0` for `\frac{\sin x}{x}`. "Converges" is
never answered with a value that is not shown to be the sum, and a value
never without a proof of convergence.

**Expansions** (`series`, P5.6; the first two points confirmed 2026-12-24).

- **The full series, else first terms with `O(\ldots)`.** With a general term
  the answer says for which numbers it is the function, as `taylor` does. The
  terms need not be powers of `x - a`: `\ln(1+x) = \ln x + \sum_{n=1}^{\infty}
  \frac{(-1)^{n+1}}{nx^{n}}` for `x \ge 1`, `\tanh x = 1 + \sum_{n=1}^{\infty}
  2(-1)^n e^{-2nx}` for `x > 0`, `x^x = \sum_{n=0}^{\infty} \frac{(x\ln
  x)^n}{n!}` for `x > 0`. Without a simple general term the answer has three to
  six terms and the size of the first one that is left out, with the note
  `expansion-first-terms`; with a degree it always has this form.
- **The right side, the left one in a note.** Where the two sides of a number
  differ, the answer is for `x > a` and says so (`\text{for } x > 0`), and
  `note` has the expansion for `x < a` (`expansion-other-side`), that the
  function has no values there (`expansion-one-side`), or that none was found
  (`expansion-other-side-unknown`). `x=0^-` asks for the left side with steps of
  its own.
- **`O(m)` is as small as it can be:** the first term that is left out has
  exactly the order `m`. `O(x^4)` for an odd function, whose next term is in
  `x^5`, is not accepted.
- **A sum that ends** is an equality without `O`: `\frac{x+1}{x^2} =
  \frac{1}{x} + \frac{1}{x^2}`. A function that is its own expansion
  (`\sqrt{x}` at 0, `x^x` at `\infty`) is answered `f(x) = \sqrt{x}`.
- **An exponential factor stands in front** of a bracket: `n! =
  \sqrt{2\pi n}\left(\frac{n}{e}\right)^{n}\left(1 + \frac{1}{12n} + \cdots +
  O\left(\frac{1}{n^4}\right)\right)`. A degree counts inside the bracket.
- **No expansion** is answered with the reason: `expansion-undefined` (no real
  values: `\ln(-x^2)`), `expansion-zero` (a division by 0 all over the side:
  `\frac{1}{|x|-x}` for `x \to 0^+`), `expansion-oscillates` (`\sin x` and
  `\operatorname{Si}(x)` at infinity; `\sin\frac{1}{x}` at 0 has a series in
  `\frac{1}{x}`, which is the answer), or `expansion-unknown`.
  When every term is larger than the power that was asked for, the first terms
  are given with the note `expansion-degree`.

**Recurrences** (P5.7; the first point confirmed 2026-12-24).

- **Without first values the answer has constants** and is every solution:
  `C` for one, `C_1, C_2, …` for more, with a note. A given value takes one of
  them away. Values that say nothing new are allowed, and values that do not fit
  are named (`recurrence-contradiction`, `recurrence-does-not-fit`).
- **From which index:** `n \ge 1` stands in `conditions` when the sequence does
  not begin at 0. `T(n) = 2T(\frac{n}{2}) + n` is solved for the powers of 2,
  which the note says (`recurrence-powers-only`).
- **Real form:** complex roots of the characteristic equation give
  `\left(\sqrt{2}\right)^{n}\cos\left(\frac{n\pi}{4}\right)`.
- **A sum that has no closed form** stays in the answer:
  `n!\left(1 + \sum_{k=1}^{n} \frac{1}{k!}\right)`.
- **No answer** is given with the reason: `recurrence-stops` names the first
  element without a value (`a_{n+1} = \frac{a_n}{1 + a_n}` with `a_0 =
  -\frac{1}{100}` ends before `a_{100}`), `recurrence-sign` asks for `a_n > 0`, and
  `recurrence-no-formula-elements` gives the first elements (`a_{n+1} = a_n^2 +
  1`). It does not claim that there is no formula.
- **A generating function** (`generating_function`) begins at the first index
  `s \ge 0` of the sequence: `G(x) = \sum_{n \ge s} a_n x^n`. When first values are
  missing, they stay in the answer as letters `a_0`, `a_1`. A formula gets its
  function only, since the elements are known. The interval where the series
  converges stands in `conditions`; with letters in the denominator it is the
  note `generating-near`. A series that converges only for `x = 0` (`a_n = n!`)
  has no such function, which the answer says (`generating-diverges`).

**Finite sums without a formula** (P5.7; the first point confirmed 2026-12-24).

- **The recurrence is the answer**, with as many first values as it needs, and a
  note (`answer-only-a-recurrence`) that no formula was found. It does not claim that
  there is none.
- **The recurrence gives every value.** It is written so that it has a value for
  every `n` from the first one on, and for every whole value of the other letters
  that the conditions allow. Where the factor of the last element can be 0 for some
  value of another letter, the note says that the next element does not follow
  there (`answer-only-a-recurrence-letters`).
- **One formula for even and one for odd `n`** is an answer of its own
  (`answer-even-and-odd`).
- **A simpler sum** is an answer when its terms do not change with `n`:
  `\sum_{k=1}^{n} \frac{(-1)^{k+1}}{k}\binom{n}{k} = \sum_{k=1}^{n} \frac{1}{k}`
  (`answer-simpler-sum`).

**Series with a letter** (P5.4). The variable is the letter in the base of
the `n`-th power: the only one, or `x`, `y`, `z`, `w` or `t` among several
(`\sum \frac{(x-a)^n}{b^n}`). When that does not tell (`(xy)^n`) the answer is
`series-which-letter`. The radius of convergence is named only when the
series is one in powers of `x - a`, not for `\sum (\ln x)^n` or `\sum
\frac{1}{x^n}`. A formula that has no value, or another one, at a number
where the series converges leaves this number out in `conditions`, and the
answer's `note` gives the value there: `\sum_{n \ge 0} \frac{x^n}{n+1} =
-\frac{\ln(1-x)}{x}` for `x \ne 0`, and 1 at `x = 0`. When the formula depends
on the sign of `x` (`\cosh\sqrt{x}` and `\cos\sqrt{-x}` for `\sum
\frac{x^n}{(2n)!}`), the first one is the answer and the note has the other.
With the only letter in an exponent that does not have `n` in it (`\sum
\frac{1}{n^p}`), both tasks answer `\text{converges for } p > 1`. The sum
(`\zeta(p)`) is not looked for.

### 6. Verification
Every certificate is computed by the verifier from the terms, without
SymPy, and never taken from the step's own reasoning.

- **Finite sums, by induction** (`incal.verify.sums`). `\sum_{k=a}^{n} t(k)
  = S(n)` holds for every whole `n \ge a` when it holds for the empty sum
  (or the first term), and `S(n+1) - S(n) = t(n+1)`. Products use
  `P(n+1) = P(n) \cdot t(n+1)`. The step is an equality of ordinary
  expressions, compared exactly at 30 successive `n` and several values of
  the other letters.
  - An equality with several sums (`\sum (a_k + b_k) = \sum a_k + \sum
    b_k`, every rewrite step of a solution) treats each sum as a letter
    that changes by its next terms, is solved for one of them, and is
    checked for arbitrary values of the others. The factor of that sum must
    be shown to be 0 for no `n`.
  - Bounds `\alpha n + \beta` add `\alpha` terms per step; for another
    upper bound (`n^2`) the more general equality with a letter for it is
    proven. A bound may also fall (`\sum_{k=-n}^{n}`): the step then adds
    the terms that are new below, or takes away those that leave above.
  - Without a proof the status is never better than `numeric`, however many
    values agree. `\sum_{k=0}^{n} \binom{n}{k} = 2^n`, whose terms depend on
    `n`, was such a case until P5.7 (see below); terms that are not rational
    (`\ln \frac{k+1}{k}`) go through the same induction with 50 digits.
  - When a condition limits the letter of the induction from above
    (`\prod_{k=0}^{m-1} (n-k)`, `m \le n`), the other letters are taken
    large enough for all 30 steps to be inside the condition.
  - Where numbers in the comparison grow beyond 5,000 bits (`3^{2^k}`), it
    goes on with 50 digits instead of exact fractions.
- **Finite sums, by a recurrence** (P5.7, `incal.verify.telescoping`). The terms of
  `\sum_{k=0}^{n} \binom{n}{k}^2` change with `n`, so there is no induction over the same
  terms. Zeilberger's algorithm (`incal.algebra.zeilberger`) proposes polynomials
  `c_j(n)` and a term `G` with
  `\sum_j c_j(n) F(n+j, k) = G(n, k+1) - G(n, k)`.
  - The verifier **checks this identity**: every term is brought to the same
    factorials, and what is left is a polynomial that has to be 0. How it was found
    does not matter.
  - Added up over `k` it is a recurrence for the sum. The values of `G` at the ends
    are exact limits, because `G` can have a pole where `F` is 0. The recurrence is
    also compared with the sums added up for the first `n`.
  - A formula is the sum when it satisfies the same recurrence and has the same first
    values. The values before the recurrence starts, and after a whole root of
    `c_J(n)`, are compared one by one.
  - With another letter (`\sum_k \binom{n}{k}\binom{m}{k} = \binom{n+m}{n}`) both sides
    are rational functions of it for a given `n`. What is shown for all but finitely
    many values holds for all values for which both sides exist.
  - A written recurrence is accepted only when no denominator in it can be 0, and no
    factorial in it negative, for any allowed value of any whole letter
    (`denominators`).
- **Finite sums, listed in another order** (P5.8, `incal.verify.sum_ranges`). Two sums may
  change places when the bounds say that both orders go through the same pairs:
  `\sum_{i=1}^{n}\sum_{j=i}^{n} = \sum_{j=1}^{n}\sum_{i=1}^{j}`. A sum may be cut at an index
  between its bounds, and `|k-n|` is `n-k` in a sum up to `k = n`: a linear expression
  that is not positive at the first and at the last index is not positive between them.
  The inequalities between the bounds have to follow from the conditions of the problem.
- **Differences over a row** (P5.8, `incal.verify.row_differences`). `\sum_{k=0}^{n}
  (-1)^{n-k}\binom{n}{k}q(k)` is the difference of `q` taken `n` times. Each time the
  degree of a polynomial falls by one, so for `q = (\alpha k+\beta)^n` the sum is
  `n!\,\alpha^n`, and 0 for a smaller degree. There is no recurrence of a fixed order for
  such a sum, because the exponent grows with `n`. The first values, where the exponent
  is not positive, are added up one by one.
- **Sums with the same terms** (P5.7, `incal.verify.same_terms`): `\sum_{k=0}^{n}
  \frac{1}{k!(n-k)!} = \frac{1}{n!}\sum_{k=0}^{n} \binom{n}{k}` holds because the terms are
  the same, and a different first or last index because of the terms in between. No
  value of a sum is needed.
- **Finite sums with numbers as bounds:** computed exactly. A sum with
  2000 terms or more is not added up: its value follows from the same
  equality with a letter `N` for the upper bound, which is proven.
- **Every term must have a value** (`incal.verify.sum_terms`). Two
  expressions count as equal where both have a value, so `\frac{k^2}{k} =
  k`, but `\sum_{k=0}^{n} \frac{k^2}{k}` has the undefined term
  `\frac{0}{0}` and is not `\sum_{k=0}^{n} k`. The verifier looks at the
  first 60 terms from a lower bound without letters on, at the whole
  roots of the denominators, and at the terms at bounds with letters. A
  problem with such a term is answered with its index
  (`sum-undefined-term`), and no rewriting of its terms is accepted. With
  a letter as the lower bound the condition that keeps the sum clear of
  such terms is stated: `m \ge 1` for `\sum_{k=m}^{n} \frac{1}{k(k+1)}`.
  A lower bound that falls (`-n`) passes every whole number up to the upper
  bound, so `\sum_{k=-n}^{n} \frac{1}{k^2}` has an undefined term, and so has
  `\sum_{k=-n}^{n} \frac{1}{k+2}`.
  A root or a logarithm with another letter in it has values for some of
  its values, so it is never the reason.
- **Convergence, by a test.** A claim about convergence is accepted from
  one of these theorems, with each hypothesis a checked fact:

  | Test | Hypotheses the verifier checks |
  |---|---|
  | term test | `\lim a_n` is not 0, or does not exist |
  | geometric, `p`-series | the form of `a_n`; `\lvert r \rvert < 1`, `p > 1` compared exactly |
  | ratio, root | the limit `L`, and `L < 1` or `L > 1`, for `\lvert a_n \rvert` |
  | comparison | `0 \le a_n \le b_n` for every `n \ge N`; `\sum b_n` decided |
  | limit comparison | `\lim a_n/b_n` finite and not 0, `b_n > 0`; `\sum b_n` decided |
  | integral | `f(n) = a_n`, `f` positive and decreasing on `[N, \infty)`; the integral decided |
  | alternating | `a_n = (-1)^n b_n`, `b_n` decreasing for `n \ge N`, `\lim b_n = 0` |
  | Dirichlet | `a_n = b_n w_n`, `b_n` decreasing to 0, and the partial sums of `w_n` bounded: `\sin(\theta n)` by `\frac{1}{\lvert\sin\frac{\theta}{2}\rvert}`, a pattern of signs that repeats by its largest sum |
  | sum of two series | one diverges and the other converges, or both converge |
  | telescoping | the partial sums (by induction) and their limit |

  "Converges conditionally" needs both a proof that `\sum a_n` converges and one
  that `\sum \lvert a_n \rvert` diverges.
- **Limits of sequences are not limits of functions.** When `f(x)` has a
  limit for real `x \to \infty`, `f(n)` has the same one, but not the
  other way round: `\cos(\pi n!)` has the limit 1 over the whole numbers
  and none over the reals. So "does not exist" from the real methods, from
  real witnesses or from an engine never decides a sequence; it needs two
  sequences of whole numbers with different limits (P5.2). The numerical
  check compares the values along `10^{2^k} + j` for `j = 0, 1, 2, 3`,
  because `(-1)^n` is 1 at every even number.
- **How a term grows** (`incal.verify.growth`). Limits of sequences and
  the hypotheses "from some `n` on" rest on exact expansions of the term
  for large `n`: sums of `c \cdot e^{q(n)} n^p (\ln n)^s (\ln\ln n)^t \cdots`
  with a bound for what is left out, and constants kept in closed form
  (roots, `e`, `\pi`, logarithms). A factorial is expanded by Stirling's
  series. Two terms are compared by their leading parts; where these cancel
  more terms are worked out, and a constant that is nearly 0 without being
  shown to be 0 gives no answer instead of a guess.
  - Signs that repeat (`(-1)^n`, `\cos\frac{n\pi}{3}`) split the whole
    numbers into classes `n = Pm + j`, each with its own expansion.
  - `\sin n` and its relatives are sums of waves with such expansions as
    factors, or lie between two bounds (`incal.verify.waves`).
  - `\sin(\ln n)` and `e^{\sin n}` have no limit because their angles come
    close to every angle again and again.
- **A statement for every `n \ge N`** (`0 \le a_n \le b_n`, `b_{n+1} \le
  b_n`) is proven for real `n` on `[N + m, \infty)`, by the signs and
  directions of its parts and of their derivatives, and checked with
  interval arithmetic at the `m` numbers before (`incal.verify.tendency`).
  Where no proof is found, 120 values and the growth of both sides have to
  agree with it, and the status is `numeric`.
- **A second opinion on the verdict** (`incal.verify.convergence`). From
  the same expansions the verifier decides the convergence of the series
  on its own, without the test that the solution uses. A verdict that
  disagrees, or that it cannot confirm, is rejected.
- **Values of infinite sums and products** (P5.3,
  `incal.verify.series_values`). A step between two expressions with
  infinite sums is accepted
  - as proven, when the two series have the same terms, after first terms
    and constants are taken out and the index is moved, and both converge
    (a pair of series with the same terms may also stay undecided); when
    the partial sums are equal for every `N` (by induction); when every
    series is a polynomial times `r^n`, `|r| < 1`, whose value is computed
    exactly; or when a product has a factor 0 or its logarithms are
    negative from some `n` on and their series diverges (its value is 0);
  - as `numeric`, when both sides lie in **proven enclosures** that agree
    to 12 digits at least (usually 25 to 30). Two sides that differ in one
    part only are compared there, so that an integral may stand next to a
    series that is not worked out yet.

  A sum may not be split into divergent ones: `\sum (\frac{1}{n} -
  \frac{1}{n+1})` is not `\sum \frac{1}{n} - \sum \frac{1}{n+1}`. The answer
  is also compared with the problem itself, or with the first state of the
  solution that has an enclosure when a sum depends on the index of a sum
  around it.
- **Enclosures** (`incal.verify.enclosures`, `incal.verify.bounded`). The
  first terms are added with interval arithmetic. For the rest the
  expansion of the term for large `n` gets a bound with a number in it:
  `|a_n - \sum_i c_i m_i(n)| \le K r(n)` for *every* `n \ge N`. The
  monomials `m_i` are summed by the Euler–Maclaurin formula with its error
  term (powers of `n` and `\ln n`), exactly or by a geometric bound (`r^n`,
  `\frac{1}{n!}`), and by repeated summation by parts (`\cos(\theta n)`,
  alternating signs). A product is `e` to the sum of the logarithms of its
  factors. The rest starts at `N = 60, 160, 420, 1200, 3500` until the
  interval is narrow. A series that is not proven to converge has no
  enclosure, and neither an extrapolation nor an acceleration is used: a
  numerical value without such a bound is not a check.
- **Where a series with a letter converges** (P5.4,
  `incal.verify.power_series`). The term is read as `h(x) c_n (r g(x))^n`, with
  `h` and `g` free of `n`. The growth of `c_n` gives the number `\rho` for
  which `\sum c_n w^n` converges when `|w| < \rho` and diverges when `|w| >
  \rho`, and the certificate for series of numbers decides `w = \pm\rho`. So
  the set of `x` is known as an inequality for `g(x)`, together with the zeros
  of `h`, where every term is 0, and the numbers at which a term has no value.
  A claim has to have the same solutions, and its radius `R` has to satisfy
  `|r g(a \pm R)| = \rho`. In addition the series of numbers at each end,
  between the ends and beyond them is decided on its own and has to agree.
  Conditions on the other letters (`b \ne 0`, `a > 0` for `\ln a`) are stated.
- **Exponents that grow faster than `n`** (P5.8, `incal.verify.letter_terms`):
  `\sum \frac{x^{n^2}}{2^n}` and `\sum x^{n!}`. When `\ln|c_n|` is small beside the exponent
  `e(n)`, `|c_n w^{e(n)}| = e^{e(n)(\ln|w| + o(1))}`, so `\rho = 1`. The ends are decided as
  before; signs such as `(-1)^{n!}` are the same from some `n` on, or alternate.
- **One bound for every `x`** (P5.8, `incal.verify.letter_terms`): `\sum
  \frac{\cos(nx)}{n^2}` and `\sum \frac{1}{n^2+x^2}` are not power series. When a number
  `M_n` is at least `|a_n(x)|` for every `x`, and `\sum M_n` converges, the series converges
  for all `x` (the test of Weierstrass).
- **A letter in an exponent** (P5.4, `incal.verify.exponents`), as in
  `\sum \frac{\ln n}{n^p}`. The term is read as a product of powers `b(n)^{u +
  vp}` with a base that is positive from some `n` on, and signs `(-1)^n`. The
  expansion of each `b(n)` gives `|a_n| \sim C(p) e^{L(n)}` with `C(p) > 0`,
  where the coefficients of `L` over the growth functions (`n`, `n\ln n`,
  `\ln n`, `\ln\ln n`, `\ln\ln\ln n`) are linear in `p`. Without signs the
  first coefficient that is not at the border of convergence decides
  (`\frac{1}{n^k (\ln n)^m \cdots}` with exponents 1); with signs the terms
  have to tend to 0. The number `p` where the deciding coefficient is at the
  border is decided as a series of numbers, and so are single numbers on both
  sides of it, which have to agree. A limit `\lim \frac{|a_n|}{b_n} = C(p)` is
  checked by the same expansions, and at single numbers `p`.
- **The sum as a function** (P5.4, `incal.verify.series_functions`). An
  equality with series and the letter `x` has to hold for every `x` of the
  stated set. It is accepted
  - as proven, when the terms are equal, or when every series is a polynomial
    times `w^n`, whose value is a rational function of `w`; each series has to
    converge on the whole set by the certificate above;
  - as `numeric`, when both sides agree at numbers all over the set, also at
    each end that belongs to it and close to the others, with proven
    enclosures of the series as for series of numbers. For a series that
    converges everywhere the numbers lie around its own centre, where the
    first terms are small enough to be added up (`x = 8 \pm \frac{4}{35}` for
    `\sum \frac{(5x-40)^n}{n!}`).

  Before that, every number at which the formula could fail is looked at (a
  zero of a denominator, of an argument of `\ln`, or of a factor in front),
  and left out of the set when the series has another value there. So
  `\frac{x}{1-x}` for `\sum_{n \ge 1} x^n` is refused on `-1 \le x < 1`, and
  `1 + x^2` for `\sum \frac{x^2}{(1+x^2)^n}` at `x = 0`.
- **Convergence of a product** (`conv.factors`, `conv.product`,
  `conv.partial_products`): the limit of the factors, which has to be 1; the
  series of the logarithms of the factors, from the first index on where they
  stay positive; or the limit of the partial products. "Converges" means: to a number that is not 0. When the partial
  products tend to 0 the answer is the value 0, and the step says that such
  a product is also called divergent to 0.
- **Coefficients of a function at a number** (P5.5, `incal.verify.local`).
  The verifier works out `\frac{f^{(k)}(a)}{k!}` on its own, without a
  derivative: `h = e^g` satisfies `h' = g'h`, which gives `n h_n = \sum_k k g_k
  h_{n-k}`, and there are such recurrences for powers, logarithms, sines and
  cosines; the other functions are integrals of these. The coefficients are
  exact constants (`\frac{\sqrt{2}}{2}`, `\ln 2`, `\cos 1`). Where this fails, the
  reason is known: no value at `a`, or no derivative of some order. A solution
  that differentiates is so checked in a second way.
- **Taylor polynomials** (P5.5, `incal.verify.taylor`): the polynomial, the
  formula with `f^{(k)}(a)`, the table of the derivatives and the expansions
  of the parts have to give these coefficients. A derivative is in addition
  compared with the derivative of the line before as a function. When the
  constants get too long for that, fewer coefficients are compared (at least
  up to the second power), and the status is not above that of the comparison
  of the functions. Two polynomials (a line of a long division) are compared
  in all their coefficients, which is a proof; other functions that agree in
  the first ones count as checked numerically, unless the verifier can show
  that they are equal.
- **Taylor series** (P5.5): the general term gives the first 20 coefficients
  (at least; up to 48 when many are 0); the series converges on the set in the
  answer, by the certificate for series with a letter; and its sum, enclosed
  as above, is the value of the function at numbers all over the set and at
  each end that belongs to it. The set may not be too small either: at an end,
  and at numbers outside, where the series still converges, the function has
  no value or another one. Every step from the function to the series is an
  equality and is checked in the same two ways.
- **A set in an answer** (P5.6, `incal.verify.defined`, `incal.verify.pieces`;
  also for `taylor`). `e^{\ln x} = x` holds for `x > 0` only, and values at some
  places cannot show that the function has a value everywhere on a set. So each
  part of the function is asked what it needs (a denominator is not 0, the
  number in a logarithm is positive), and between two neighbours of the zeros
  and poles of these expressions one number decides. And the function and the
  sum of the series have to be equal on every piece between the numbers where
  `|u|`, `\sqrt{u}` or `\ln u` turn (`|x-3| = 3-x` for `x \le 3`), and at these
  numbers. A set that cannot be shown to be right is not claimed.
- **Expansions near a point and at infinity** (P5.6, `incal.verify.expansions`).
  The arithmetic is that of the growth of terms, above, with `x = a \pm
  \frac{1}{n}` or `x = \pm n` for a real `n \to \infty`: exact coefficients,
  monomials with powers, logarithms and exponential functions, and a bound for
  the rest. For a large argument `\Gamma` and the factorial use Stirling's
  series, and `\operatorname{erf}`, `\operatorname{Ei}` and `\operatorname{li}`
  their asymptotic ones.
  - `f = P + O(m)` holds when every term of `f - P` above `m` is 0. In an
    answer the first term left out has the order `m` exactly.
  - A step that puts expansions together has to give its result from the terms
    that are written in it, not only from those that the verifier knows.
  - In addition the error `f - P` is computed from values of the function close
    to the point, with up to 1200 digits, and has to shrink like `m`. This does
    not use expansions at all.
- **Expansions with a general term** that are not series in powers of `x - a`
  (`incal.verify.full_expansion`): the first eight terms agree with the exact
  expansion at the point, or at the other end for `e^{1/x}` at 0; the enclosed sum is the
  value of the function at numbers all over the set; the set reaches the
  point, and is where the series converges, or the part of it on one side.
- **A leading coefficient has to be known not to be 0** (P5.6). `\frac{1}{1+\pi} +
  \frac{\pi}{1+\pi} - 1` is 0 in a form that hides it, and a term with this
  coefficient would decide a series or a limit. The verifier shows such a
  constant to be 0 exactly, by writing it over one denominator; when a constant
  is nearly 0 and neither can be shown, there is no verdict.
- **Recurrences** (`incal.verify.recurrences`): a formula is the solution when
  - it satisfies the recurrence for every whole `n` from the first one on. Sums
    of `c\,n^k\rho^n` are compared exactly, with `\rho` a real or complex
    algebraic number (`exponential_polynomials`): these functions are linearly
    independent, so every coefficient has to be 0. Products of powers with
    exponents such as `2^n` are compared by their exponents (`towers`); factorials
    and sums up to `n` by induction as above. In addition both sides are compared
    at the first eight `n`, so that a formula without a value there is refused;
  - it has the given first values;
  - it has a value at every index (`denominators`): `\frac{1}{n-100}` has none at
    100. A denominator is a polynomial, whose whole roots are found, or one of its
    terms is larger than all others together from some `n` on;
  - the recurrence gives each element from those before it, so that the first
    elements decide the sequence, and with constants the formula reaches all
    first elements: the constants are independent, and there are as many as first
    elements that are left open. `a_n = C \cdot 2^n` is not all of `a_{n+2} =
    5a_{n+1} - 6a_n`.
- **Steps of a recurrence** (`recurrence_steps`): a new sequence such as `b_n =
  \frac{1}{a_n}` is checked on every solution: its first elements are letters,
  the next ones follow from the recurrence, and the new relation has to hold for
  all letters. Roots of the characteristic equation are divided out one after the
  other, so that none is missing and each is counted as often as it occurs. With
  one number changed at a time in all steps of 146 textbook recurrences (5,281
  wrong steps), the only ones that pass still say something true, such as
  `(r-3)^3 = 0` for `(r-3)^2 = 0`, which has the same solutions.
- **Generating functions** (`incal.verify.generating`): the coefficients of `G`
  follow exactly from the recurrence, one after the other, and every step is an
  equation between power series. Two quotients of polynomials are equal when
  their series agree up to a power that follows from their degrees, so the
  first coefficients are a proof (`passed`); the degree of `G` is known from the
  recurrence when its coefficients are constant and its right side is a sum of
  `c\,n^k\rho^n`. For other functions, such as `-\ln(1-x)`, the first
  coefficients agree (`numeric`). The interval is checked against the nearest
  zero of the denominator, or against the growth of the coefficients. The
  formula of the elements is checked like that of a recurrence.

### 7. Reference answers and engines
In a first probe, SymPy (`summation`, `rsolve`, `series`) answered all 12
sums, both recurrences and all five expansions; Maxima (`simplify_sum`,
`solve_rec`, `taylor`) the nine sums, both recurrences and two expansions
put to it; Giac (`sum`, `rsolve`, `taylor`) the two sums, the recurrence
and the expansion put to it. They give the corpus references and, at run
time, values that the checks of §6 then have to confirm. SymPy's
`is_convergent` decided all 12 series of the probe, but took 15 s on one
(`\sum \frac{(2n)!}{(n!)^2 4^n}`), so it runs only under a time limit.

**Convergence is decided without an engine** (measured in P5.2). On 371
textbook series SymPy's `is_convergent` gives no answer to some and a wrong
one to others: it says that `\sum (1 - \cos\frac{1}{n})`, `\sum (e^{1/n^2} -
1)`, `\sum (1 - \tanh n)` and `\sum \frac{\sqrt[n]{n}}{n^2}` diverge. So the
references in `tests/data/series_convergence.toml` use it only where it is
right; the others rest on SymPy's limits, on a bound, or on a theorem of a
textbook (`tools/series_references.py` explains each kind). At run time no
engine is asked: the verdict would add nothing to that of the verifier.

**Finite sums get no values from the engines at run time** (measured in
P5.1). Of 106 textbook sums and products, four that have a closed form are
left without steps. SymPy answers none of the four in a readable form
(hypergeometric functions, or Gamma functions at their poles), Giac none,
and Maxima two: `\sum_{k=0}^{n} \binom{2k}{k}\binom{2n-2k}{n-k} = 4^n` and
`\sum_{k=0}^{n} 2^{-k}\binom{n+k}{k} = 2^n`. Maxima finds them with
Zeilberger's algorithm. The algorithm in our own solver would give the
same values with a proof (a recurrence and its certificate), and would also
prove the binomial sums that are now only compared at 30 values of `n`; so
that is the better next step for this class (P5.7), and an adapter is not
built.

This was built in P5.7: both sums are solved with steps and a proof. Of 168 sums
of binomial coefficients and factorials from textbooks and from tests, 151 are answered
with full steps, 42 of them with a recurrence or with one formula each for even and
odd `n`; 139 are proven, and 12 are compared at the first `n`. The answers are checked
against the terms added up by SymPy (`tests/unit/sums_by_adding.py`), and so are those
of random products of binomial coefficients, factorials, powers and fractions: in about
1,900 of them no value was wrong. One sum had a value although a term of it has none
(`\frac{1}{k+2}` with `k` from `-n`), which is now found. About 40% have no answer. No
engine is asked at run time.

**Infinite sums and products get no values from the engines either**
(measured in P5.3). Of 276 textbook sums SymPy finds a value for 150.
All that it finds and our solver does not are values of special functions,
such as `\zeta(3)`, `\zeta(\frac{3}{2})`, Catalan's constant and
`I_0(2) - 1`: names for the series themselves. These series are answered with the
convergence verdict and a proven decimal. Naming `\zeta(3)` and Catalan's
constant needs functions in the IR, and is left for later. The references
in `tests/data/series_values.toml` come from SymPy's `doit` and from the
partial sums, worked out to 90 digits and extrapolated by two fits that
have to agree; a few come from polylogarithms, from the formula of Euler
and Maclaurin or from two methods for alternating series
(`tools/series_value_references.py`). Where both have a value, they agree.
mpmath's `nsum` alone is not enough: with a method that does not suit the
terms it returns the sum of the first few hundred of them (`\sum
\frac{1}{n^2} \approx 1.6427`) without a warning.

**Series with a letter** (P5.4). The references in
`tests/data/power_series.toml` look at single numbers `x`: the ends, close to
them, between and beyond them. SymPy's `is_convergent` and the fitted size of
the terms decide whether the series converges there, and have to agree when
both decide; the sums come from the terms added up to 40 digits, and at the
ends from SymPy and the extrapolated partial sums
(`tools/power_series_references.py`). No engine is asked at run time. Terms
with logarithms, whose size cannot be fitted, are decided by Cauchy's
condensation test: `\sum a_n` and `\sum 2^k a_{2^k}` converge for the same
series with positive decreasing terms, and the second one has no logarithms.
The engine does not use this test, so it is an independent check.

**Taylor series** (P5.5). The references in `tests/data/taylor.toml` are
coefficients from Cauchy's integral on a circle around the centre (mpmath, 130
digits), compared with SymPy's `series` for the first six, and single numbers
at which the series has to have, or may not have, the value of the function
(`tools/taylor_references.py`). At an end of the interval the terms are fitted
and extrapolated as above. When a series is written as several sums, one end
can belong to the interval although a single sum diverges there (`\ln(1+x+x^2)`
at 1): this is noted in the list. No engine is asked at run time.

**Expansions** (P5.6). The 484 references in `tests/data/expansions.toml` are found
from values of the function alone (`tools/expansion_references.py`). A row names
the functions of the expansion, from the largest on; at as many numbers extremely
close to the point (or far out) their coefficients follow from linear equations,
worked out by mpmath with hundreds of digits. A second set of numbers has to
give the same coefficients, and the coefficient of the next function may not
grow closer to the point, which it would do if a larger one were missing in the
list. So the references do not rest on any program's expansion. No engine
is asked at run time.

**The corpora** (P5.8). 560 problems written by an agent that had not seen incal
measure how it does on problems that nobody chose for it
([series_v1.md](../../engine/tests/corpora/series_v1.md)). Their references are
computed by SymPy and mpmath from the problem alone: finite sums added up term by
term, elements of sequences one after the other, values of a function very close to
the point of its expansion. CI computes them again on every push.

### 8. Defaults (technical, following Stewart's *Calculus*)
- The order in which the tests are tried: the form first (geometric,
  `p`-series, a sum of such series, telescoping), then the term test when
  the limit is not 0. A term that changes its sign: the series of the
  absolute values, then the alternating test, or Dirichlet's test for
  `\frac{\sin n}{n}`; `\lvert\sin n\rvert \le 1` where that is enough.
  `\ln(1+v)` with alternating `v` is `v` minus terms that keep their sign, which are
  looked at on their own (`\sum \ln(1+\frac{(-1)^n}{\sqrt{n}})` diverges). From an angle
  that is close to a whole number of half turns these are taken out
  (`\sin(\pi\sqrt{n^2+1})`).
  Then the root test for `(\cdot)^n`, comparison and limit comparison for
  algebraic terms, the ratio test with factorials or powers, comparison
  for logarithms, and the integral test last. A test is used only when
  each of its hypotheses is confirmed; otherwise the next one is tried.
- What makes the term easier to read comes before the tests: `\cos(n\pi)`
  as `(-1)^n`, bars that only remove signs, `\log_{10} n` with natural
  logarithms, `\sinh` and `\cosh` as powers of `e`, `3^{\ln n} = n^{\ln 3}`,
  a conjugate for a difference of roots, and factorials for a binomial
  coefficient.
- A comparison says from which `n` on it holds. When that is far out
  (more than 100 terms after the start), the step says that it does not
  matter for convergence.
- A sum of at most 6 terms with numbers as bounds is written out; a longer
  one uses the formula. Without a formula the terms are added up (at most
  50,000) and the answer is a decimal, with 15 digits as the other form.
- The methods for finite sums, in this order: constant terms; a difference
  of neighbours that is written as one (`k^2 - (k-1)^2`); geometric
  sums; a polynomial times `q^k` (the sum minus `q` times the sum); sums of
  known terms (the power sums up to `k^{20}` by Faulhaber's
  formula, each shown with its formula); then telescoping, where the
  term is a difference as it stands or by partial fractions, the rules for
  logarithms, a conjugate, Pascal's rule, a product of a sine and a cosine
  as a difference, or the difference that Gosper's algorithm finds. When
  none applies the answer is `sum-no-formula`; it does not claim that there
  is no formula.
- Before these methods an absolute value whose content is 0 inside the sum cuts the
  sum there (`\sum_{k=1}^{2n-1} |k-n|`), and two sums whose inner one has no formula
  change places when the other order has one (`\sum_{i=1}^{n}\sum_{j=i}^{n} \frac{i}{j}`).
- The methods for finite products, in this order: at most 6 factors with
  numbers as bounds are written out; a factor 0 makes the product 0;
  doubling (`\prod (1 + x^{2^k})`, `\prod \cos(2^k x)`: multiply by the
  factor that starts the chain); otherwise the factor is split into
  constants, powers (whose exponents are added up as a sum) and linear
  factors, which telescope or give factorials. When none applies the answer
  is `product-no-formula`. A sum of logarithms may go through the logarithm
  of a product.
- The methods for sums over a row of Pascal's triangle: the index is moved
  so that the row starts at 0; a polynomial in front is written with
  `k(k-1)\cdots`, each of which lowers the row by `k\binom{n}{k} =
  n\binom{n-1}{k-1}`; then the binomial theorem, minus at most 3 missing
  terms at each end; two rows by Vandermonde's identity, also with the
  indices moved. Half a row (`\sum_{k=0}^{n} \binom{2n+1}{k}`) and every
  other term (`\binom{n}{2k}`) follow from the whole row and its symmetry,
  `\sum_{k=0}^{m} (-1)^k \binom{n}{k}` from Pascal's rule, and `\cos(kx)`
  in front from `2\cos\frac{x}{2}`.
- **By a recurrence** (P5.7), after all these: a row that starts at another place is
  moved or split (`\sum_{k=2}^{n}`); the recurrence of the lowest order, up to 4;
  multiplied by its denominators only as far as needed. Then the methods for
  recurrences solve it. Without a formula there, the quotients of the first values are
  compared with a fraction in `n`; when they fit one, `S_{n+1} = r(n)S_n` is solved, and
  its formula is then proven with the recurrence. After that even and odd `n` are tried
  on their own. The formula is
  written with binomial coefficients where nothing else is left of the factorials
  (`\frac{(2n)!}{(n!)^2} = \binom{2n}{n}`). An answer whose sum did not get simpler is not
  given.
- Powers with the exponent `n`, `n-1`, … over a row with alternating signs (`\sum_{k=0}^{n}
  (-1)^{n-k}\binom{n}{k}k^n = n!`) come before the recurrence: the sum is a difference
  taken `n` times.
- **Gosper's algorithm also says no.** When the term's quotient is known exactly and no
  polynomial up to the degree bound (at most 30) solves the equation, no formula
  with factorials exists, and the methods that would look for one are skipped.
- **Limits of the search:** order 4, and 400,000 products of two monomials, which take
  about 2.5 seconds. Beyond that there is no recurrence. These are counts, not times, so
  the answer does not depend on the computer.
- Sines and cosines: products and powers become sums first; then the sum
  is multiplied by `2\sin\frac{d}{2}` for the angle `d` from term to term,
  which makes the terms telescope. The same factor works with a sign
  `(-1)^k` or a power `r^k` in front, and with a polynomial, whose degree
  falls by one each time. The factor must not be 0, which is a condition of
  the answer: `\sin\frac{x}{2} \ne 0`, or `n \ge 2` for the angles
  `\frac{2\pi k}{n}`.
- The methods for the value of an infinite sum, in this order: inner sums
  first; signs such as `\cos(n\pi)`; geometric; a polynomial times `q^n`
  (the series minus `q` times the series); a sum of convergent series
  taken one by one; the partial sums and their limit; the term multiplied
  out; a known series; waves; and `\frac{1}{an+b} = \int_0^1 t^{an+b-1}dt`.
  Known series are `e^x`, `\sin`, `\cos`, `\sinh`, `\cosh`, `(3n)!` and
  `(4n+b)!`; `\ln(1+x)`, `\arctan`, `\operatorname{artanh}`; `\zeta` at even
  numbers with its odd and alternating parts, `\sum
  \frac{(-1)^n}{(2n+1)^{2k+1}}`, `\operatorname{Li}_2(\frac{1}{2})`;
  `\frac{1}{n^2 \pm a^2}` with `\coth`, `\cot` and their relatives;
  `\binom{2n}{n}` above and below the fraction bar; and the Fourier series
  of polynomials. Each step shows the formula, the `x` that is used, and
  why the series converges.
- The methods for the value of an infinite product, in this order: a factor
  0; factors with moving exponents (`\prod e^{1/2^n}`, whose exponents are
  added up); the partial products and their limit; Euler's products for
  `\sin(\pi x)`, `\sinh`, `\cos`, `\cosh` and `1 + \frac{s}{n^4}`, also for a
  quotient of polynomials that splits into them; and factors that tend to
  a number between -1 and 1, or logarithms that add up to `-\infty` (the
  value is 0).
- Values are written without roots below a fraction bar, with one logarithm
  or one angle where two can be joined, and with `e` for `\cosh 1 \pm \sinh
  1`.
- An absolute value is split where its content changes sign, and a sum from
  `-n` to `n` at 0, where odd terms cancel in pairs.
- A sum with at most 3 terms between bounds with letters
  (`\sum_{k=n}^{n+1}`) is written out.
- In a product the letters `i` to `n` of a factor are whole numbers, as in
  a bound: `\prod_{k=1}^{m} \frac{n+1-k}{k} = \binom{n}{m}`.
- Numbers of more than 40 digits are not worked out when they come from a
  power or a factorial with letters next to them, and a product of numbers
  not above 100 digits (the most that the parser reads): the answer is then
  `2^{500} \cdot 500!`, with 15 digits as the other form.
- An input with factorials or binomial coefficients and no sum is worked
  out or simplified (`\frac{(n+1)!}{n!} = n+1`); one that is as simple as
  it can be is answered `factorial-simple`.
- Where a series with a letter converges, in this order: inner sums and
  `\cos(n\pi)` first; a geometric series by its ratio; the root test when
  `c_n` is an `n`-th power, else the ratio test; the limit is solved for `|x -
  a| < R`; each end is a series of numbers with its own steps; then the zeros
  of the factor in front and the numbers without a value. When the base is
  another function (`\ln x`, `\frac{1}{x}`, `x^2 - 1`) the ends are values of
  this function, and the inequality is solved last. When the root has several limits
  (`(3+(-1)^n)^n x^n`) the largest one counts. A series that is not one in powers of a
  function of `x` is compared with one bound for every `x`.
- The sum as a function: the methods for values of series, with `x` as a
  number between 0 and the end; a polynomial times `x^n` by derivatives of the
  geometric series (`\sum n x^{n-1} = \frac{1}{(1-x)^2}`); known series, also
  `(1+x)^{\alpha}` and `\frac{1}{\sqrt{1-4x}}`; and for a formula that needs
  `x > 0` (`\sqrt{x}`) the two signs one by one. The result is written over
  one denominator when it is rational, with factors that are positive near
  the centre (`1 - x`, not `x - 1`).
- For which exponents a series converges, in this order: signs such as
  `\cos(n\pi)`; a term that is not a product of powers of `n`, `\ln n` and
  `\ln\ln n` is compared with one (limit comparison); terms that tend to a
  number other than 0 (divergence test); a factor such as `2^n` or `n!`, which
  decides alone; else the first exponent that is not 1, which has to be
  greater than 1: a `p`-series, or the integral test with `u = \ln x`. When
  the next exponents matter at the border, the series for this `p` is looked
  at first; after a comparison the simpler series is taken, from the first
  index on where all its terms have a value. With signs `(-1)^n` the exponent
  is compared with 0 (alternating series test).
- A Taylor series, in this order: a polynomial is multiplied out; the pattern
  of the derivatives for `e^x` (every centre), and for `\sin x`, `\cos x`,
  `\sinh x`, `\cosh x` and `(1+x)^{\alpha}` about 0; integration term by term for
  `\ln(1 \pm x)`, `\arctan x`, `\arcsin x`, `\operatorname{arsinh} x`,
  `\operatorname{artanh} x`, `\operatorname{erf}(x)` and `\operatorname{Si}(x)`;
  known series put in, after the function is written with them (another
  centre by `t = x - a`, partial fractions, laws of logarithms, addition
  formulas, products of sines and cosines as sums); last, the integral of a
  derivative whose series is known.
- A Taylor polynomial, in this order: the table of the derivatives when they
  are short (14 nodes); the first terms of the series; the table up to 45
  nodes and degree 6; for a quotient of polynomials with rational
  coefficients a long division that begins with the lowest powers, also in
  place of a series with roots in its general term
  (`\frac{1}{1-x-x^2} = 1 + x + 2x^2 + 3x^3 + \cdots`); the known expansions of the parts put into one another
  (`e^{\sin x}`, `\frac{x}{e^x-1}`); the polynomials of the parts of a sum or a
  product, each with its own steps, added or multiplied; a longer table, up to
  degree 10.
- The first four terms that are not 0 are written out. Coefficients are kept
  exact.
- An expansion (`series`), in this order: the Taylor or Laurent series at a
  number, by the methods above (partial fractions, known series, with a power
  of `x - a` in front); a sum that ends, by dividing each term; a series in
  another letter (`t = \frac{1}{x}`, `\sqrt{x}`, `e^{-2x}`, `x\ln x`), after the
  largest term is taken out of the logarithms (`\ln(1+x) = \ln x + \ln(1 +
  \frac{1}{x})`); else the first terms. For these a number `a \ne 0` is moved
  to 0 (`t = x - a`), and the function is written with parts whose expansions
  are known: `x^x = e^{x\ln x}`, `|x| = -x` for `x < 0`, `\arctan x =
  \frac{\pi}{2} - \arctan\frac{1}{x}` for a large `x`, `\tanh x =
  \frac{1-e^{-2x}}{1+e^{-2x}}`, `\arcsin u` near 1 with `\sqrt{1-u}`. In a part
  such as `\frac{1}{\sin x}` or `\sqrt{x^2+x}` the largest term is taken out,
  `x\sqrt{1 + \frac{1}{x}}`, and the known expansion of `(1+u)^r`, `\ln(1+u)`
  or `e^u` is used with the small `u`. At last the parts are multiplied and
  added, and terms smaller than the largest `O(\ldots)` are dropped. A function
  with a Taylor series that is only known by name (`\tan x`) gets its
  polynomial from the derivatives.
- As many terms of each part are written as the answer needs. How many that
  are follows from the first term that is left out.
- `x^0 = 1` in a power series, also at `x = 0` (at the centre). The
  solution says so (`series-center-power`).
- A recurrence, in this order: the formula of a geometric or an arithmetic
  sequence; `a_{n+1} = ra_n + d` by its fixed point; `a_{n+1} - a_n = g(n)` by
  adding the differences; with constant coefficients the characteristic equation,
  and one solution for the right side with unknown coefficients (times `n` when it
  is a solution of the equation without a right side); else, for first order, the
  change of the constant, `a_n = P_n c_n` with the product `P_n` of the
  coefficients. `\frac{a_{n+1}}{a_n} = 2` is first solved for the next element.
- Second order with `n` in the coefficients (P5.8), in this order: `a_n` times a product
  such as `n!` gives coefficients that are numbers (`a_{n+2} = \frac{a_n}{(n+1)(n+2)}`);
  else `b_n = a_{n+1} - r(n)a_n` gives two recurrences of the first order, where `r(n)` is
  a product of factors of the coefficient of `a_n` (the number of derangements,
  `a_{n+2} = (n+1)(a_{n+1}+a_n)`). Both need two first values.
- A recurrence that is not linear is made linear by a new sequence: `\frac{1}{a_n}`,
  `\frac{a_n - x_1}{a_n - x_2}` with the solutions `x_1`, `x_2` of `x = f(x)` (or
  `\frac{1}{a_n - x_1}` when there is one), `\log_b a_n` for products and powers,
  `a_n^2` for square roots, and `a_n = 2\cos\theta_n` or `t_n + \frac{1}{t_n}` for
  `a_{n+1} = a_n^2 - 2` and what a linear change makes of it (`4a_n(1 - a_n)`,
  `2a_n^2 - 1`, Newton's method for `\sqrt{2}`). When the elements repeat after six
  steps or fewer, they are the answer instead of a formula.
- A generating function: the recurrence times `x^n`, added up over all `n`; each
  sum written with `G(x)`; solved for `G(x)`; partial fractions; and the
  coefficients read from the geometric series and what follows from it
  (`\frac{1}{(1-rx)^k}`, and fractions with `\cos\theta` for complex zeros). A formula
  for `a_n` is taken apart into known series, and else its power series is
  summed as in P5.4. When `G(x)` has no simple series (`\frac{1 - \ln(1-x)}{1-2x}`),
  the elements come from the recurrence itself.
- Several sequences: first the one that stands alone, then those that need only
  known ones; two that need each other by putting one into the other. For
  `T(\frac{n}{b})` the sequence `t_m = T(b^m)` is solved.

## Consequences
- Two new IR nodes, two functions and the claim kinds of §5; the parser
  reads `\sum`, `\prod`, `!` and `\binom`. No schema change.
- The verifier gains `incal.verify.sums` (induction, exact values,
  enclosures) and, for convergence, `constants`, `growth`, `waves`,
  `tendency`, `convergence` and `series_tests`; `enclosures`, `bounded` and
  `series_values` for values; `power_series`, `exponents` and
  `series_functions` for series with a letter; `local` and `taylor` for Taylor
  series; `expansions`, `expansion_check` and `full_expansion` for expansions,
  `defined` and `pieces` for the sets in answers; `recurrences`,
  `recurrence_steps`, `exponential_polynomials`, `towers` and `denominators` for
  recurrences; `generating` for generating functions; `telescoping`,
  `telescoping_steps` and `same_terms` for sums by a recurrence; `sum_ranges` and
  `row_differences` for sums in another order and differences over a row, and
  `letter_terms` for the terms of a series with a letter (P5.8). None of them uses SymPy.
- Not decided (P5.2), and answered `series-convergence-unknown`:
  `\sum \frac{(-1)^n}{n + \sin n}` and its relatives (a wave below the
  fraction bar whose series converges only by its signs), `\sum \sin(n^2)`, signs with
  a period such as `(-1)^{n(n+1)(n+2)/6}`, and series such as `\sum \frac{1}{n^3
  \sin^2 n}`, whose convergence is an open problem.
- Rule families `sum.*` (values), `conv.*` (tests), `pow.*` (where a series
  with a letter converges), `exp.*` (the same for a letter in an exponent),
  `function.*` (its sum), `taylor.*`, `series.*` (expansions), `rec.*`,
  `gen.*` (generating functions) and `zeil.*` (sums by a recurrence);
  messages in `sums.ftl`, `series.ftl`, `values.ftl`, `power.ftl`,
  `exponents.ftl`, `functions.ftl`, `taylor.ftl`, `expansions.ftl` and
  `recurrences.ftl`.
- Without a general term (P5.5), so answered with a polynomial:
  `e^x \cos x` and `e^{ax}\cos bx`, products of two series such as `e^x\ln(1+x)`
  (their coefficients are sums), functions with an absolute value, and
  compositions such as `e^{\sin x}`. Answered `taylor-unknown`: a few rational
  functions with long constants, such as `\frac{5-2x}{(4-x^2)^2} + e^x` at
  `\frac{\pi}{4}`. Functions with a letter besides the variable are refused
  (`route-taylor-variables`).
- Expansions (P5.6) that are answered `expansion-unknown`: `\Gamma(x)` at 0 (its
  coefficients need Euler's constant, which has no name in the IR yet), a few
  rational functions at `\pi` or `\frac{\pi}{2}` whose exact coefficients get too
  long, and `\tan x\cot x`. First terms although there is a general one: a series
  of roots whose general term is a quotient of factorials at infinity
  (`\sqrt{x^2+x}`), `|\sin x|` at 0, `\operatorname{arccot} x` at 1, and
  `\ln(x^2+1) - 2\ln(x+1)` at infinity. Constants that the verifier cannot show to
  be 0, such as `\sqrt{3+2\sqrt{2}} - 1 - \sqrt{2}` or `\sin 2 - 2\sin 1\cos 1`,
  leave a problem without an answer when it depends on them.
- The numerical value of a trigonometric function whose argument is a
  multiple of `\frac{\pi}{2}` up to rounding is now exactly 0, or there is none
  (P5.5): `\sec\frac{3\pi}{2}` was `10^{50}`, so that the derivative of `\sec(\pi x)`
  could not be confirmed.
- Series with a letter that are not solved (P5.4), and answered
  `series-letters-unknown`: a letter inside a sine or in a sum when no bound for every `x`
  has a convergent series (`\sum \frac{\cos(nx)}{n}`, `\sum \frac{1}{1+x^n}`, `\sum
  \frac{x^n}{1+x^{2n}}`, `\sum \frac{1}{n^k - 1}`), an
  exponent that is not linear in the letter (`\sum \frac{1}{n^{p^2}}`), letters
  both in a base and in an exponent (`\sum \frac{x^n}{n^p}`), and a first term
  that has a value only for some exponents (`\sum_{n \ge 1} \frac{(\ln
  n)^p}{n^2}`). Without a formula, so answered with the set
  only: `\sum \frac{x^n}{n^2}` (its sum is a new function),
  `\sum \frac{x^{4n+1}}{4n+1}`, `\sum \frac{x^{3n}}{(3n)!}` and Bessel's
  functions. Infinite products with letters are answered `series-not-yet`.
- Without a value (P5.3): `\sum \frac{1}{(3n+1)2^n}` (its value has
  `\sqrt[3]{2}` in it), `\sum \frac{(-1)^n n}{n^2+1}`, `\sum_{n \ge 2} \sum_{k
  \ge 2} \frac{1}{k^n}` (it needs the order of the sums changed) and
  `\prod (1 - \frac{1}{2^n})` have the verdict with a decimal, or
  `series-value-unknown`.
- Recurrences without a formula here (P5.7), and answered with the first
  elements: linear ones of second order whose coefficients have `n` in them and that
  neither substitution of P5.8 makes simpler (`a_{n+2} = (n+1)a_{n+1} + a_n`), such ones of
  higher order, characteristic equations that need the formula of Cardano or Ferrari
  (tribonacci numbers), three or more sequences that all need
  each other, right sides with a factorial or a fraction in second order,
  `T(n) = T(\frac{n}{2}) + T(\frac{n}{4}) + n`, and most that are not linear.
  Complex numbers in a recurrence are refused (`route-recurrence-real`).
- Finite sums of binomial coefficients that are not solved (P5.7), and answered
  `sum-no-formula`: `\sum \binom{n}{k}^6` and `\sum (-1)^k\binom{n}{k}^4` (the search is too
  long), `n` in the exponent of the index without alternating signs (`\sum
  \binom{n}{k}k^n`), `\sum
  \binom{n-2k}{k}` and roots in the terms, sums whose terms do not depend on `n` and
  have no formula (`\sum_{k=0}^{n} \binom{2k}{k}`), and a sum with only a recurrence
  inside a larger expression (`1 + \sum \binom{n}{k}^3`).
- Generating functions (P5.7) that are not found (`generating-no-function`,
  `generating-no-recurrence`): `a_n = \frac{1}{n^2}` and `a_n = H_n^2` (new functions),
  recurrences with `n` in a coefficient when no formula for the elements is found
  (`a_{n+1} = na_n + 1`), those that are not linear (Catalan's convolution),
  several sequences and `T(\frac{n}{2})`.
- Not in these packages: double sums whose inner sum has no closed form,
  sums over other sets (`\sum_{d \mid n}`), upper and lower limits, series
  of matrices, uniform convergence, and lists with dots.
