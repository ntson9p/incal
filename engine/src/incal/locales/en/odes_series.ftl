# Solutions of differential equations as series (ADR-0020 §4, P5.13).

# -- the equation
ode-arrange-clear = We multiply the equation by { $factor }. Then the factors of the derivatives are polynomials.
    .title = Clear the fractions
ode-series-shift = The values are given at \({ $x } = { $place }\). So we write the factors with powers of \({ $u }\).
    .title = Write the equation in powers of the distance

# -- the series with unknown coefficients
ode-series-try = We look for { $y } as a power series about \({ $x } = { $place }\). The factor of { $top } is not 0 there, so every solution near this place is such a series. We have to find the numbers { $a }.
    .title = Write the solution as a power series
ode-series-try-elsewhere = At \({ $x } = 0\) the factor of { $top } is 0, and the solutions there are no simple series. So we look for { $y } as a power series about \({ $x } = { $place }\). The factor of { $top } is not 0 there, so every solution near this place is such a series. We have to find the numbers { $a }.
    .title = Write the solution as a power series about another place
ode-series-rates = Inside the interval where a power series converges, we can differentiate it term by term.
    .title = Differentiate the series
ode-series-put = We put the series into the equation. In each sum we shift the index, so that all sums have the same power { $power }.
    .title = Put the series into the equation
ode-series-compare = Two power series are equal only when the factors of every power are equal. So we compare the factors of { $power } for \({ $k } = 0, 1, 2, \ldots\)
    .title = Compare the coefficients
ode-series-compare-from = Two power series are equal only when the factors of every power are equal. So we compare them for each power. The last equation comes from { $power } for \({ $k } \ge { $first }\).
    .title = Compare the coefficients
ode-series-recurrence = We solve for the coefficient with the highest index, { $a }. This gives each coefficient from those before it, for \({ $k } \ge { $first }\).
    .title = Find the rule for the coefficients
ode-series-start = At \({ $x } = { $place }\) only the first term of a power series is left. So the given values are the first coefficients.
    .title = Use the starting values
ode-series-first = We use the rule for one coefficient after the other.
    .title = Work out the first coefficients
ode-series-general = The rule goes { $step } steps at a time. We multiply the factors from the first coefficient on. This gives every coefficient, for \({ $k } \ge 0\).
    .title = Find a formula for all coefficients

# -- the answer
ode-series-answer = We put the coefficients into the series.
    .title = Write down the solution
ode-series-answer-constant = We put the coefficients into the series. The first one, { $free }, can be any number. We call it { $constants }.
    .title = Write down the solution
ode-series-answer-constants = We put the coefficients into the series. The first ones, { $free }, can be any numbers. We call them { $constants }.
    .title = Write down the solution
ode-series-answer-first = We put the coefficients into the series. We know no short formula for all of them, so we write down the first terms.
    .title = Write down the first terms
ode-series-answer-constant-first = We put the coefficients into the series. The first one, { $free }, can be any number. We call it { $constants }. We know no short formula for all coefficients, so we write down the first terms.
    .title = Write down the first terms
ode-series-answer-constants-first = We put the coefficients into the series. The first ones, { $free }, can be any numbers. We call them { $constants }. We know no short formula for all coefficients, so we write down the first terms.
    .title = Write down the first terms
ode-series-everywhere = The quotient of a term and the one before it goes to 0. So by the ratio test the series converge for every { $x }.
    .title = Find where the series converges
ode-series-where = We look at the quotient of a term and the one before it. By the ratio test the series converges for { $where }.
    .title = Find where the series converges
ode-first-terms = These are the first terms of a series. { $order } stands for the terms with { $power } and higher powers.

# -- the method of Frobenius: solutions next to a place where the factor of y'' is 0
ode-frobenius-try = At \({ $x } = { $place }\) the factor of { $top } is 0. So a solution need not be a power series there. We look for solutions with another first power, { $r }, for \({ $x } > 0\). Here \({ $a } \neq 0\), as { $r } is the first power.
    .title = Write the solution as a power times a power series
ode-frobenius-rates = We differentiate the series term by term.
    .title = Differentiate the series
ode-frobenius-put = We put the series into the equation. In each sum we shift the index, so that all sums have the same power { $power }.
    .title = Put the series into the equation
ode-frobenius-compare = The factor of every power must be 0. We compare from the lowest power { $lowest } on. The last equation comes from { $power } for \({ $k } \ge { $first }\).
    .title = Compare the coefficients
ode-frobenius-indicial = As \({ $a } \neq 0\), the first equation says which powers { $r } are possible.
    .title = Write the equation for the first power
ode-frobenius-roots = We solve this equation for { $r }.
    .title = Find the possible first powers
ode-frobenius-root = We solve this equation for { $r }. There is only one root.
    .title = Find the possible first powers
ode-frobenius-recurrence = We put \({ $r } = { $root }\) into the other equations. A multiple of a solution is a solution too, so we choose \({ $a0 } = 1\). The last equation gives each coefficient from those before it, for \({ $k } \ge { $first }\).
    .title = Find the coefficients for this power
ode-frobenius-recurrence-free = We put \({ $r } = { $root }\) into the other equations. A multiple of a solution is a solution too, so we choose \({ $a0 } = 1\). The equation for { $free } holds for every number, so we choose \({ $free } = 0\). The last equation gives each coefficient from those before it, for \({ $k } \ge { $first }\).
    .title = Find the coefficients for this power
ode-frobenius-solution = We put the coefficients into the series. This gives the solution { $solution }.
    .title = Write down one solution
ode-frobenius-first = We put the coefficients into the series. This gives the first terms of the solution { $solution }.
    .title = Write down one solution
ode-frobenius-log-try = For \({ $r } = { $root }\) there is no such series: the equation for { $a } has no solution. In this case there is a solution with a logarithm in it. We look for { $solution } in this form, with a new series { $series }.
    .title = Look for a second solution with a logarithm
ode-frobenius-log-try-double = There is only one possible first power, but we need two solutions. In this case there is a second solution with a logarithm in it. We look for { $solution } in this form, with a new series { $series }.
    .title = Look for a second solution with a logarithm
ode-frobenius-log-put = We put this into the equation. The terms with \(\ln { $x }\) add up to 0, because { $first } is a solution. This leaves an equation for { $series }.
    .title = Put the second solution into the equation
ode-frobenius-log-first = We put in the terms of { $first } and compare the factors of each power, from the lowest one on. A multiple of a solution is a solution too, so we choose \({ $b0 } = 1\). Adding a multiple of { $first } changes only which solution we get, so we choose \({ $free } = 0\).
    .title = Work out the coefficients of the second solution
ode-frobenius-log-first-double = We put in the terms of { $first } and compare the factors of each power, from the lowest one on. Adding a multiple of { $first } changes only which solution we get, so we choose \({ $free } = 0\).
    .title = Work out the coefficients of the second solution
ode-frobenius-answer = { $first } is not a multiple of { $second }. So all solutions are { $first } and { $second } times constants { $constants }, added up.
    .title = Write down all solutions
ode-frobenius-start-log = A second solution has a term with \(\ln { $x }\) in it, so it has no such values at \({ $x } = 0\). So the solution is a multiple of { $first }, and the given value is its factor.
    .title = Use the starting values
ode-frobenius-start-power = A second solution has a negative power of { $x } in it, so it has no value at \({ $x } = 0\). So the solution is a multiple of { $first }, and the given value is its factor.
    .title = Use the starting values
ode-frobenius-answer-both = { $first } is not a multiple of { $second }. So all solutions are { $first } and { $second } times constants { $constants }, added up. There is no root and no logarithm of { $x } in them, so they are solutions for \({ $x } < 0\) too.
    .title = Write down all solutions

# -- the same functions with names
ode-named-airy = These functions have names. With the Airy functions \(\operatorname{ "{" }Ai{ "}" }\) and \(\operatorname{ "{" }Bi{ "}" }\) all solutions of the equation are { $formula } with any numbers { $constants }.
ode-named-bessel = These functions have names. With the Bessel functions of the first kind \(J\) and the second kind \(Y\) all solutions of the equation are { $formula } with any numbers { $constants }.
ode-named-bessel-modified = These functions have names. With the modified Bessel functions \(I\) and \(K\) all solutions of the equation are { $formula } with any numbers { $constants }.
ode-named-legendre = These functions have names. With the Legendre functions \(P\) and \(Q\) all solutions of the equation are { $formula } with any numbers { $constants }.
ode-named-hermite = These functions have names. With the Hermite functions \(H\) all solutions of the equation are { $formula } with any numbers { $constants }.
ode-named-kummer = These functions have names. With the confluent hypergeometric functions \(M\) and \(U\) all solutions of the equation are { $formula } with any numbers { $constants }.

# -- first terms: equations that are not linear, or have other factors than polynomials
ode-terms-solve = We solve for { $top }.
    .title = Write the equation as a rule for the highest derivative
ode-terms-start = We know no formula for the solution. But near \({ $x } = { $place }\) it is a power series, and we can find its first terms. We put \({ $x } = { $place }\) and the given values into the equation. This gives { $top } there.
    .title = Use the equation at the starting place
ode-terms-start-constant = We know no formula for the solutions. But near \({ $x } = { $place }\) they are power series, and we can find the first terms. We call the value at \({ $x } = { $place }\) { $constants }. It can be any number where the equation has a value. The equation gives { $top } there.
    .title = Use the equation at one place
ode-terms-start-constants = We know no formula for the solutions. But near \({ $x } = { $place }\) they are power series, and we can find the first terms. We call the values at \({ $x } = { $place }\) that are not given { $constants }. They can be any numbers where the equation has a value. The equation gives { $top } there.
    .title = Use the equation at one place
ode-terms-try = A power series about \({ $x } = { $place }\) begins like this. We have to find the numbers in front of the powers.
    .title = Write the solution as a power series
ode-terms-put = We put the series into both sides of the equation and keep the powers that we need.
    .title = Put the series into the equation
ode-terms-inside = We multiply the series out and leave out higher powers.
    .title = Work out one part
ode-terms-inside-function = We know that { $known }. We put the series of the inner part in for { $u } and leave out higher powers.
    .title = Work out one part
ode-terms-compare = Two power series are equal only when the factors of every power are equal.
    .title = Compare the coefficients
ode-terms-values = On the right side of each equation there are only numbers from the equations before it. So we find one number after the other.
    .title = Work out the coefficients
ode-terms-answer = We put these numbers into the series.
    .title = Write down the first terms
ode-constants-mean = Here { $meaning }.
