# Series with a letter: where they converge (incal.solvers.series.power, P5.4).

## The test

pow-ratio = The term has a power with \({ $n }\) in the exponent, so we use the ratio test. We divide the size of each term by the size of the one before; most factors cancel.
    .title = Quotient of neighbouring terms
pow-root = The whole term is a power with \({ $n }\) in the exponent, so we use the root test and take the \({ $n }\)-th root of its size.
    .title = Take the n-th root
pow-limit = { $size } does not depend on \({ $n }\), so it goes in front of the limit. The rest has the limit \({ $part } = { $value }\).
    .title = Find the limit
pow-limit-infinite = { $size } does not depend on \({ $n }\), and the rest grows without bound: \({ $part } = { $value }\). So the limit is infinite, unless { $size } is 0.
    .title = Find the limit

## Every number, or only one

pow-all-ratio = This limit is 0, whatever \({ $x }\) is. It is less than 1, so by the ratio test the series converges for every \({ $x }\), also with absolute values. (One says that the radius of convergence is infinite.)
    .title = Ratio test: the series converges everywhere
pow-all-root = This limit is 0, whatever \({ $x }\) is. It is less than 1, so by the root test the series converges for every \({ $x }\), also with absolute values. (One says that the radius of convergence is infinite.)
    .title = Root test: the series converges everywhere
pow-all-ratio-defined = This limit is 0 for every \({ $x }\) for which the terms have a value. It is less than 1, so by the ratio test the series converges there, also with absolute values.
    .title = Ratio test: the series converges wherever it is defined
pow-all-root-defined = This limit is 0 for every \({ $x }\) for which the terms have a value. It is less than 1, so by the root test the series converges there, also with absolute values.
    .title = Root test: the series converges wherever it is defined
pow-all-bounded-geometric = This is a geometric series with the ratio { $ratio }. { $g } always lies between -1 and 1, so the ratio is less than 1 in size, and the series converges for every \({ $x }\).
    .title = The ratio is always small enough
pow-all-bounded-ratio = { $g } always lies between -1 and 1, so this limit is less than 1 for every \({ $x }\). By the ratio test the series always converges.
    .title = Ratio test: the series converges everywhere
pow-all-bounded-root = { $g } always lies between -1 and 1, so this limit is less than 1 for every \({ $x }\). By the root test the series always converges.
    .title = Root test: the series converges everywhere
pow-center = Where { $base } is not 0, the limit is infinite: the terms grow, and the series diverges. For \({ $where }\) every term from \({ $n } = 1\) on is 0, so the series converges. (One says that the radius of convergence is 0.)
    .title = The series converges at one number only

## The radius of convergence

pow-inside-geometric = This is a geometric series with the ratio { $ratio }. It converges where the ratio is less than 1 in size, and diverges for all other \({ $x }\). So we need \({ $size } < { $most }\). The radius of convergence is \(R = { $R }\).
    .title = Geometric series: solve |q| < 1
pow-inside-ratio = By the ratio test the series converges, also with absolute values, where this limit is less than 1, and diverges where it is greater than 1. So we need \({ $size } < { $most }\). The radius of convergence is \(R = { $R }\).
    .title = Ratio test: find the radius of convergence
pow-inside-root = By the root test the series converges, also with absolute values, where this limit is less than 1, and diverges where it is greater than 1. So we need \({ $size } < { $most }\). The radius of convergence is \(R = { $R }\).
    .title = Root test: find the radius of convergence
pow-below-geometric = This is a geometric series with the ratio { $ratio }. It converges where the ratio is less than 1 in size, and diverges for all other \({ $x }\). Because { $g } is never negative, this means \({ $g } < { $most }\).
    .title = Geometric series: solve |q| < 1
pow-below-ratio = By the ratio test the series converges, also with absolute values, where this limit is less than 1. Because { $g } is never negative, this means \({ $g } < { $most }\). The series diverges where the limit is greater than 1.
    .title = Ratio test: where is the limit less than 1?
pow-below-root = By the root test the series converges, also with absolute values, where this limit is less than 1. Because { $g } is never negative, this means \({ $g } < { $most }\). The series diverges where the limit is greater than 1.
    .title = Root test: where is the limit less than 1?
pow-between-geometric = This is a geometric series with the ratio { $ratio }. It converges where the ratio is less than 1 in size, and diverges for all other \({ $x }\). So { $g } has to lie between \(-{ $most }\) and { $most }.
    .title = Geometric series: solve |q| < 1
pow-between-ratio = By the ratio test the series converges, also with absolute values, where this limit is less than 1: { $g } has to lie between \(-{ $most }\) and { $most }. It diverges where the limit is greater than 1.
    .title = Ratio test: where is the limit less than 1?
pow-between-root = By the root test the series converges, also with absolute values, where this limit is less than 1: { $g } has to lie between \(-{ $most }\) and { $most }. It diverges where the limit is greater than 1.
    .title = Root test: where is the limit less than 1?
pow-bars = This says \({ $size } < { $most }\). A number is less than { $most } in size when it lies between \(-{ $most }\) and { $most }.
    .title = Remove the absolute value
pow-written = We write the interval with inequality signs.
    .title = Write the interval as an inequality
pow-solve = We solve this for \({ $x }\).
    .title = Solve for { $x }

## The ends

pow-end-converges = At \({ $end }\) the limit is 1, so the test says nothing, and we look at the series itself. It is { $series }, and it converges.
    .title = Check the end \({ $end }\)
pow-end-diverges = At \({ $end }\) the limit is 1, so the test says nothing, and we look at the series itself. It is { $series }, and it diverges.
    .title = Check the end \({ $end }\)
pow-end-value-converges = Where \({ $end }\), the limit is 1, so the test says nothing, and we look at the series itself. Up to factors without \({ $n }\) it is { $series }, and it converges.
    .title = Check the case \({ $end }\)
pow-end-value-diverges = Where \({ $end }\), the limit is 1, so the test says nothing, and we look at the series itself. Up to factors without \({ $n }\) it is { $series }, and it diverges.
    .title = Check the case \({ $end }\)
pow-single-zero = At \({ $at }\) the factor { $h } in front is 0. So every term is 0, and the series converges there too.
    .title = Check \({ $at }\)
pow-single-undefined = At \({ $at }\) there is a term without a value, so we leave this number out.
    .title = Leave out \({ $at }\)
conv-tidy = We simplify the term.
    .title = Simplify the term
conv-inner = We work out the sum inside the term.
    .title = Work out the inner sum

## The answer

pow-interval = The series converges inside the interval and diverges outside it, and we have checked both ends. So it converges for \({ $where }\).
    .title = The interval of convergence
pow-interval-geometric = At the ends the ratio is 1 or -1: the terms do not tend to 0, so the series diverges there. So it converges for \({ $where }\).
    .title = The interval of convergence
pow-region = So the series converges for \({ $where }\), and for no other \({ $x }\).
    .title = Where the series converges

## Answers without steps

series-letters-unknown = We found no test that decides for which values of the letters this series converges.
series-which-letter = The term has several letters, and we cannot tell which one is the variable. Call the variable \(x\), or use the letters \(x\), \(y\), \(z\), \(w\), \(t\) for the variable only.
