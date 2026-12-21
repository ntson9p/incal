# Inequalities (incal.solvers.inequality, ADR-0017, P4.6).
# Style (CLAUDE.md): short, present tense, "we"; say why when not obvious.
# Every step keeps the same solutions; the texts say why where it matters,
# above all when the inequality turns around.

ineq-swap-sides = We read the inequality from right to left, so that the unknown is on the left; the inequality sign turns around with it.
    .title = Swap the sides

ineq-divide-positive = We divide both sides by { $c }; it is positive, so the inequality keeps its direction.
    .title = Divide both sides by { $c }

ineq-multiply-positive = We multiply both sides by { $c }; it is positive, so the inequality keeps its direction.
    .title = Multiply both sides by { $c }

ineq-divide-negative = We divide both sides by { $c }; it is negative, so the inequality sign turns around.
    .title = Divide both sides by { $c } and turn the sign around

ineq-multiply-negative = We multiply both sides by { $c }; it is negative, so the inequality sign turns around.
    .title = Multiply both sides by { $c } and turn the sign around

ineq-identity = What is left, \({ $statement }\), is true whatever { $x } is, so every real number is a solution.
    .title = Every real number is a solution

ineq-contradiction = What is left, \({ $statement }\), is false whatever { $x } is, so there is no solution.
    .title = No solution

ineq-interval = We write the solutions in interval notation.
    .title = Write the solutions as intervals

ineq-interval-empty = No number satisfies both bounds at once, so there is no solution.
    .title = No solution

ineq-swap-sides-abs = We read the inequality from right to left, so that the absolute value is on the left; the inequality sign turns around with it.
    .title = Swap the sides

ineq-swap-sides-root = We read the inequality from right to left, so that the root is on the left; the inequality sign turns around with it.
    .title = Swap the sides

ineq-swap-sides-power = We read the inequality from right to left, so that the power is on the left; the inequality sign turns around with it.
    .title = Swap the sides

ineq-swap-sides-log = We read the inequality from right to left, so that the logarithm is on the left; the inequality sign turns around with it.
    .title = Swap the sides

## Chains a < px + q <= b

ineq-simplify-middle = We multiply out and collect like terms in the middle.
    .title = Simplify the middle

ineq-subtract-all = We subtract { $term } from all three parts; the inequalities keep their direction.
    .title = Subtract { $term } from all three parts

ineq-add-all = We add { $term } to all three parts; the inequalities keep their direction.
    .title = Add { $term } to all three parts

ineq-divide-all-positive = We divide all three parts by { $c }; it is positive, so the inequalities keep their direction.
    .title = Divide all three parts by { $c }

ineq-multiply-all-positive = We multiply all three parts by { $c }; it is positive, so the inequalities keep their direction.
    .title = Multiply all three parts by { $c }

ineq-divide-all-negative = We divide all three parts by { $c }; it is negative, so both inequality signs turn around.
    .title = Divide all three parts by { $c } and turn the signs around

ineq-multiply-all-negative = We multiply all three parts by { $c }; it is negative, so both inequality signs turn around.
    .title = Multiply all three parts by { $c } and turn the signs around

## Sign charts

ineq-move-all = We subtract { $term } from both sides, so that we compare the left side with 0.
    .title = Subtract { $term } from both sides

ineq-move-all-add = We add { $term } to both sides, so that we compare the left side with 0.
    .title = Add { $term } to both sides

ineq-common-denominator = We write the left side as one fraction over { $den }. We do not multiply by the denominator: its sign changes from one number to another, and with it the direction of the inequality.
    .title = Write the left side as one fraction

ineq-factor-fraction = We factor the numerator and the denominator, to see where each is 0.
    .title = Factor the numerator and the denominator

ineq-zeros = We find the numbers where { $poly } is 0.
    .title = Find the zeros of { $poly }

ineq-sign-constant = The left side is never 0 and is defined for every { $x }, so its sign is the same everywhere; one test number shows it.
    .title = Find the sign of the left side

ineq-sign-chart-lt = The left side can change sign only where it is 0: at { $zeros }. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is negative.
    .title = Make a sign chart

ineq-sign-chart-le = The left side can change sign only where it is 0: at { $zeros }. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is negative, with the numbers where it is 0.
    .title = Make a sign chart

ineq-sign-chart-gt = The left side can change sign only where it is 0: at { $zeros }. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is positive.
    .title = Make a sign chart

ineq-sign-chart-ge = The left side can change sign only where it is 0: at { $zeros }. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is positive, with the numbers where it is 0.
    .title = Make a sign chart

ineq-sign-chart-ne = The left side is 0 only at { $zeros }, so every other number is a solution.
    .title = Leave out the zeros

ineq-sign-chart-fraction-lt = The left side can change sign only where the numerator or the denominator is 0: it is 0 at { $zeros } and undefined at { $poles }. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is negative.
    .title = Make a sign chart

ineq-sign-chart-fraction-le = The left side can change sign only where the numerator or the denominator is 0: it is 0 at { $zeros } and undefined at { $poles }. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is negative, with the numbers where it is 0 (not those where it is undefined).
    .title = Make a sign chart

ineq-sign-chart-fraction-gt = The left side can change sign only where the numerator or the denominator is 0: it is 0 at { $zeros } and undefined at { $poles }. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is positive.
    .title = Make a sign chart

ineq-sign-chart-fraction-ge = The left side can change sign only where the numerator or the denominator is 0: it is 0 at { $zeros } and undefined at { $poles }. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is positive, with the numbers where it is 0 (not those where it is undefined).
    .title = Make a sign chart

ineq-sign-chart-fraction-ne = The left side is 0 at { $zeros } and undefined at { $poles }, so every other number is a solution.
    .title = Leave out the zeros and the excluded numbers

ineq-sign-chart-poles-lt = The numerator is never 0, so the left side can change sign only where the denominator is 0, at { $poles }, where it is undefined. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is negative.
    .title = Make a sign chart

ineq-sign-chart-poles-le = The numerator is never 0, so the left side can change sign only where the denominator is 0, at { $poles }, where it is undefined. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is negative.
    .title = Make a sign chart

ineq-sign-chart-poles-gt = The numerator is never 0, so the left side can change sign only where the denominator is 0, at { $poles }, where it is undefined. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is positive.
    .title = Make a sign chart

ineq-sign-chart-poles-ge = The numerator is never 0, so the left side can change sign only where the denominator is 0, at { $poles }, where it is undefined. Between these numbers its sign stays the same, so we test one number in each interval and keep the intervals where it is positive.
    .title = Make a sign chart

ineq-sign-chart-poles-ne = The numerator is never 0 and the left side is undefined only at { $poles }, so every other number is a solution.
    .title = Leave out the excluded numbers

ineq-test-positive = In { $cell } we test \({ $x } = { $t }\): the left side is { $value }, which is positive.
    .title = Test \({ $x } = { $t }\)

ineq-test-negative = In { $cell } we test \({ $x } = { $t }\): the left side is { $value }, which is negative.
    .title = Test \({ $x } = { $t }\)

## Several inequalities

ineq-solve-part = We solve { $part } on its own.
    .title = Solve { $part }

ineq-intersect = The solutions are the numbers that satisfy all of these at once, so we take the intersection of the sets.
    .title = Intersect the sets

ineq-unite = The solutions are the numbers that satisfy at least one of these, so we take the union of the sets.
    .title = Join the sets

## Absolute values

ineq-abs-square = Both sides are absolute values, so neither is negative, and squaring numbers that are not negative keeps their order. We square both sides; the square of an absolute value is the square of what is inside it.
    .title = Square both sides

ineq-abs-never = An absolute value is never negative, so this inequality never holds: there is no solution.
    .title = No solution

ineq-abs-zero = An absolute value is never negative, so it is at most 0 only where it is 0, that is where the expression inside it is 0.
    .title = Remove the absolute value

ineq-abs-between = The absolute value of a number is its distance from 0, so it stays below a bound exactly when the number lies between the bound and its opposite, { $negative } and { $bound }.
    .title = Remove the absolute value

ineq-abs-outside = The absolute value of a number is its distance from 0, so it goes beyond a bound exactly when the number lies below { $negative } or above { $bound }.
    .title = Remove the absolute value

ineq-abs-always = An absolute value is never negative, so this inequality holds for every { $x }.
    .title = Every real number is a solution

ineq-abs-not-zero = An absolute value is 0 where the expression inside it is 0 and positive everywhere else, so we keep the numbers where that expression is not 0.
    .title = Remove the absolute value

ineq-abs-ne = The absolute value of a number is { $bound } exactly when the number is { $bound } or { $negative }, so we leave out both.
    .title = Remove the absolute value

## Roots

ineq-root-odd = A root of odd index keeps the order of real numbers, and so does raising to an odd power. We raise both sides to the power { $n }.
    .title = Raise both sides to the power { $n }

ineq-root-never = A root of even index is never negative, so this inequality never holds: there is no solution.
    .title = No solution

ineq-root-less-number = The root is defined only where \({ $radicand } \ge 0\), so we keep that. There both sides are not negative, and raising numbers that are not negative to the power { $n } keeps their order.
    .title = Raise both sides to the power { $n }

ineq-root-defined = A root of even index is never negative, so this inequality holds wherever the root is defined, that is where \({ $radicand } \ge 0\).
    .title = Keep where the root is defined

ineq-root-greater-number = The right side is not negative, and raising numbers that are not negative to the power { $n } keeps their order, so we compare { $radicand } with { $power }. Where that holds, { $radicand } is not negative, so the root is defined.
    .title = Raise both sides to the power { $n }

ineq-root-less = A root of even index is defined only where \({ $radicand } \ge 0\), and it is never negative, so it can be below { $bound } only where { $bound } is positive. There both sides are not negative, and raising them to the power { $n } keeps their order.
    .title = Raise both sides to the power { $n }

ineq-root-less-equal = A root of even index is defined only where \({ $radicand } \ge 0\), and it is never negative, so it can be at most { $bound } only where { $bound } is not negative. There both sides are not negative, and raising them to the power { $n } keeps their order.
    .title = Raise both sides to the power { $n }

ineq-root-greater = A root of even index is never negative. Where { $bound } is negative, the inequality holds wherever the root is defined, that is where \({ $radicand } \ge 0\). Where { $bound } is not negative, both sides are not negative, so we raise them to the power { $n }, which keeps their order.
    .title = Split into two cases

## Powers and logarithms

ineq-exp-never = A power of a positive base is always positive, so this inequality never holds: there is no solution.
    .title = No solution

ineq-exp-always = A power of a positive base is always positive, so { $power } is above { $c } for every { $x }.
    .title = Every real number is a solution

ineq-exp-compare = A power of { $base } grows with its exponent, since the base is above 1, so we compare the exponents.
    .title = Compare the exponents

ineq-exp-compare-decreasing = A power of { $base } shrinks as its exponent grows, since the base is between 0 and 1, so we compare the exponents and turn the inequality sign around.
    .title = Compare the exponents and turn the sign around

ineq-exp-power = We write { $c } as a power of { $base }: \({ $c } = { $written }\). A power of { $base } grows with its exponent, since the base is above 1, so we compare the exponents.
    .title = Compare the exponents

ineq-exp-power-decreasing = We write { $c } as a power of { $base }: \({ $c } = { $written }\). A power of { $base } shrinks as its exponent grows, since the base is between 0 and 1, so we compare the exponents and turn the inequality sign around.
    .title = Compare the exponents and turn the sign around

ineq-exp-log = A power of { $base } grows with its exponent, since the base is above 1, so we take the logarithm to base { $base } of both sides, which keeps the order.
    .title = Take the logarithm of both sides

ineq-exp-log-decreasing = A power of { $base } shrinks as its exponent grows, since the base is between 0 and 1, so we take the logarithm to base { $base } of both sides and turn the inequality sign around.
    .title = Take the logarithm of both sides and turn the sign around

ineq-log-compare = A logarithm to base { $base } grows with its argument, since the base is above 1, so we compare the arguments. A logarithm is defined only for positive numbers, so the smaller argument, { $smaller }, must be positive; the other one is then positive too.
    .title = Compare the arguments

ineq-log-compare-decreasing = A logarithm to base { $base } shrinks as its argument grows, since the base is between 0 and 1, so we compare the arguments and turn the inequality sign around. A logarithm is defined only for positive numbers, so the smaller argument, { $smaller }, must be positive; the other one is then positive too.
    .title = Compare the arguments and turn the sign around

ineq-log-below = A logarithm to base { $base } grows with its argument, since the base is above 1, and it is { $c } where the argument is { $value }, so we compare { $u } with { $value }. The logarithm is defined only where \({ $u } > 0\), so we keep that.
    .title = Remove the logarithm

ineq-log-below-decreasing = A logarithm to base { $base } shrinks as its argument grows, since the base is between 0 and 1, and it is { $c } where the argument is { $value }, so we compare { $u } with { $value } and turn the inequality sign around. The logarithm is defined only where \({ $u } > 0\), so we keep that.
    .title = Remove the logarithm and turn the sign around

ineq-log-above = A logarithm to base { $base } grows with its argument, since the base is above 1, and it is { $c } where the argument is { $value }, so we compare { $u } with { $value }. Where { $u } is above { $value }, it is positive, so the logarithm is defined.
    .title = Remove the logarithm

ineq-log-above-decreasing = A logarithm to base { $base } shrinks as its argument grows, since the base is between 0 and 1, and it is { $c } where the argument is { $value }, so we compare { $u } with { $value } and turn the inequality sign around. Where { $u } is above { $value }, it is positive, so the logarithm is defined.
    .title = Remove the logarithm and turn the sign around
