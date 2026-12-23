# Series with a letter in the exponent: for which numbers they converge
# (incal.solvers.series.exponents, P5.4).

exp-compare = For large \({ $n }\) the term behaves like { $like }: the quotient of the two tends to the positive number { $C }. So by the limit comparison test both series converge for the same \({ $p }\).
    .title = Compare with a simpler term
exp-compare-size = For large \({ $n }\) the size of the term behaves like { $like }: the quotient of the two tends to the positive number { $C }. So both tend to 0 for the same \({ $p }\).
    .title = Compare the size with a simpler term

## The exponent decides

exp-p-series = Up to a factor in front this is the \(p\)-series { $series }. A \(p\)-series converges when its exponent is greater than 1, and diverges otherwise. So we need \({ $need }\), which means \({ $where }\).
    .title = p-series: the exponent has to be greater than 1
exp-p-series-compared = The simpler series is the \(p\)-series { $series }. A \(p\)-series converges when its exponent is greater than 1, and diverges otherwise. So we need \({ $need }\), which means \({ $where }\).
    .title = p-series: the exponent has to be greater than 1
exp-p-series-compared-direct = The simpler series is the \(p\)-series { $series }. A \(p\)-series converges when its exponent is greater than 1, and diverges otherwise. So both series converge for \({ $where }\).
    .title = p-series: the exponent has to be greater than 1
exp-p-series-direct = Up to a factor in front this is the \(p\)-series { $series }. A \(p\)-series converges when its exponent is greater than 1, and diverges otherwise. So the series converges for \({ $where }\).
    .title = p-series: the exponent has to be greater than 1
exp-integral = The terms { $like } are positive and fall (from some \({ $n }\) on), so we use the integral test, with a real number \({ $x }\) in place of \({ $n }\). With \(u = { $u }\) the integral becomes \(\int \frac{ "{" }du{ "}" }{ "{" }u^{ "{" }{ $k }{ "}" }{ "}" }\). Up to infinity it is finite when the exponent is greater than 1, and infinite otherwise. So we need \({ $need }\), which means \({ $where }\).
    .title = Integral test: the exponent has to be greater than 1
exp-integral-direct = The terms { $like } are positive and fall (from some \({ $n }\) on), so we use the integral test, with a real number \({ $x }\) in place of \({ $n }\). With \(u = { $u }\) the integral becomes \(\int \frac{ "{" }du{ "}" }{ "{" }u^{ "{" }{ $k }{ "}" }{ "}" }\). Up to infinity it is finite when the exponent is greater than 1, and infinite otherwise. So the series converges for \({ $where }\).
    .title = Integral test: the exponent has to be greater than 1
exp-end-converges = For \({ $end }\) the exponent is exactly at the border, so we look at this series on its own. It is { $series }, and it converges.
    .title = Check \({ $end }\)
exp-end-diverges = For \({ $end }\) the exponent is exactly at the border, so we look at this series on its own. It is { $series }, and it diverges.
    .title = Check \({ $end }\)
exp-end-later-converges = For \({ $end }\) the exponent is exactly at the border, so we look at this series on its own. The first terms do not change whether a series converges, so we start at \({ $n } = { $first }\), where all terms have a value. It is { $series }, and it converges.
    .title = Check \({ $end }\)
exp-end-later-diverges = For \({ $end }\) the exponent is exactly at the border, so we look at this series on its own. The first terms do not change whether a series converges, so we start at \({ $n } = { $first }\), where all terms have a value. It is { $series }, and it diverges.
    .title = Check \({ $end }\)
exp-power = \(\ln n\) grows more slowly than every power of \(n\), so the power of \(n\) in { $like } decides. Where its exponent \({ $k }\) is greater than 1 the series converges, and where it is less than 1 the series diverges; we have just checked the border. So the series converges for \({ $where }\).
    .title = The power of n decides
exp-power-logarithm = The exponent of \(n\) in { $like } is 1, so the next factor \({ $base }\) decides. Where its exponent \({ $k }\) is greater than 1 the series converges, and where it is less than 1 the series diverges (integral test); we have just checked the border. So the series converges for \({ $where }\).
    .title = The logarithm decides
exp-signs-power = The signs alternate. Where \({ $need }\), the size of the terms falls to 0 (from some \({ $n }\) on), so the series converges by the alternating series test. For all other \({ $p }\) the terms do not tend to 0, so it diverges. This means \({ $where }\).
    .title = Alternating signs: do the terms fall to 0?
exp-signs-power-direct = The signs alternate. Where \({ $where }\), the size of the terms falls to 0 (from some \({ $n }\) on), so the series converges by the alternating series test. For all other \({ $p }\) the terms do not tend to 0, so it diverges.
    .title = Alternating signs: do the terms fall to 0?
exp-signs-rest = The signs alternate, so we ask where the terms fall to 0. The power of \({ $base }\) in { $like } decides: with a positive exponent \({ $k }\) the size falls to 0 (from some \({ $n }\) on) and the series converges, with a negative one it grows and the series diverges. We have just checked the border. So the series converges for \({ $where }\).
    .title = Alternating signs: do the terms fall to 0?

## The same for every number

exp-limit = Every factor of the size of the term tends to a positive number, so for every \({ $p }\) the size tends to { $C }, which is not 0.
    .title = The terms do not tend to 0
exp-no-zero = The size of the terms does not tend to 0, whatever \({ $p }\) is. So by the divergence test the series diverges for every \({ $p }\).
    .title = Divergence test
exp-fixed-converges = Whatever \({ $p }\) is, the exponent of \({ $base }\) below the fraction bar is \({ $k }\), which is greater than 1. The factors with \({ $p }\) grow or fall too slowly to change this. So the series converges for every \({ $p }\).
    .title = The series converges for every { $p }
exp-fixed-diverges = Whatever \({ $p }\) is, the exponent of \({ $base }\) below the fraction bar is \({ $k }\), which is less than 1. The factors with \({ $p }\) grow or fall too slowly to change this. So the series diverges for every \({ $p }\).
    .title = The series diverges for every { $p }
exp-fixed-signs-converges = The signs alternate. Whatever \({ $p }\) is, the exponent of \({ $base }\) below the fraction bar is \({ $k }\), which is positive, and the factors with \({ $p }\) grow or fall too slowly to change this. So the size of the terms falls to 0 (from some \({ $n }\) on), and by the alternating series test the series converges for every \({ $p }\).
    .title = Alternating signs: the series converges for every { $p }
exp-fixed-signs-diverges = Whatever \({ $p }\) is, the exponent of \({ $base }\) below the fraction bar is \({ $k }\), which is negative. So the terms grow and do not tend to 0, and the series diverges for every \({ $p }\).
    .title = The series diverges for every { $p }
exp-fast-converges = The factor { $rest } tends to 0 faster than every power of \({ $n }\), so the factors with \({ $p }\) cannot make up for it. The terms become smaller like those of a geometric series, and the series converges for every \({ $p }\).
    .title = The series converges for every { $p }
exp-fast-diverges = The factor { $rest } grows faster than every power of \({ $n }\), so the factors with \({ $p }\) cannot make up for it. The terms do not tend to 0, and the series diverges for every \({ $p }\).
    .title = The series diverges for every { $p }
