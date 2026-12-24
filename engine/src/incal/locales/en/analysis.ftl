# Function analysis, optimization, applications of integrals and identity
# proofs (ADR-0018). Routing messages first; the steps of each package follow.

route-function-form = Write the function as f(x) = …, y = … or an expression, for example f(x)=x^3-3x.
route-function-calculus = The function must be an expression without derivatives, integrals or limits.
route-function-unknown = The function uses another function that is not defined. Write it out, for example f(x)=x^2+1.
route-analysis-parameters = The function has letters other than its variable. Parameters are not supported in these tasks yet: give the function with numbers, for example x^2+2x.
route-analysis-variables = This task takes a function of one variable, such as f(x)=x^3-3x. Critical points, extrema, maximize and minimize also take several variables (at most 4).
route-analysis-interval-variable = The interval must be one of the variable of the function, for example x^3-3x,\ -2 \le x \le 3.
route-analysis-extra = After the function write an interval such as -2 \le x \le 3 (for maximize and minimize in several variables, constraints such as x+y=10).
route-analysis-whole = Parity and period are properties of the whole function: leave out the interval.
route-region-letters = Write the curves of a region with the letters x and y, for example y=x^2,\ y=x.
route-region-form = Write the region with curves such as y=x^2 and bounds such as x=1 or 0 \le x \le 1, separated by commas.
route-region-mixed = Write all the curves as y = f(x), or all as x = g(y), for example y=x^2,\ y=\sqrt{ "{" }x{ "}" }.
route-region-curves = A region takes one or two curves (three or more are not supported yet); an arc length takes one curve.
route-region-bounds = Give two bounds, as x=a and x=b or as a \le x \le b, or one line x=c that closes the region where the curves meet, for example y=x^2,\ 0 \le x \le 1 or y=x^2,\ x=1. An arc length needs two bounds.
route-axis-task = An axis written \text{ "{" }about { "}" } y=c belongs to a volume of revolution: choose the task volume, and give one axis.
route-axis-form = Write the axis as \text{ "{" }about { "}" } y = c or \text{ "{" }about { "}" } x = c, with a number c.
route-prove-form = Write the identity to prove as an equation, for example \sin^2 x + \cos^2 x = 1.
route-prove-variables = An identity to prove has one variable, such as x.
route-claim-input = \text{ "{" }about { "}" } belongs to a volume of revolution, \equiv to an identity to prove, and one side of a point, such as x=0^+, to a series: choose the task volume, prove or series.

assume-region-axis = The region lies between the curve and the axis.
assume-axis-x = The region turns about the x-axis.

analysis-not-yet = This property is not computed yet.
assume-principal-power = We read a power with a fractional exponent, such as x^(1/3), as the principal power: it is real for a base that is not negative. For the real cube root of a negative number, write \sqrt[3]{ "{" }x{ "}" }.

analysis-unverified = The answer could not be verified, so it is not given.
analysis-no-interval = The function has a real value on no interval, so there is nothing to study.
domain-unsupported = The function uses a part whose domain incal does not know yet.
domain-unsolved = The conditions for the function to be defined could not be solved.
parity-unsupported = The function uses a part whose domain incal does not know yet, so its symmetry cannot be checked.
parity-undecided = incal could not decide whether the function is even, odd or neither.
period-constant = A constant function repeats after every number, so it has no smallest period.
period-unknown = incal finds the period of sums, products and powers of trigonometric functions of kx + c, and shows that a rational function is not periodic. This function is neither.
intercepts-unsolved = The equation f(x) = 0 for the x-intercepts could not be solved.
intercepts-interval-family = The x-intercepts form infinitely many points; give the function without an interval.

## P4.9b: domain

fn-domain-conditions = { $f } is defined where all of these conditions hold: \({ $conditions }\).
    .title = Where the function is defined
fn-domain-all = Every part of { $f } is defined for every real number: no denominator, even root, logarithm or other part needs a condition.
    .title = Defined for every real number
fn-domain-denominator = A denominator cannot be 0, so \({ $condition }\).
    .title = The denominator { $denominator }
fn-domain-root = The radicand of an even root cannot be negative, so \({ $condition }\).
    .title = The radicand { $radicand }
fn-domain-power = We read { $power } as the principal power: it is real for a base that is not negative, so \({ $condition }\).
    .title = The power { $power }
fn-domain-power-positive = We read { $power } as the principal power: with a negative exponent it is 1 over a power, so the base must be positive: \({ $condition }\).
    .title = The power { $power }
fn-domain-negative-power = A negative power is 1 over a power, so the base cannot be 0: \({ $condition }\).
    .title = The power { $power }
fn-domain-variable-power = A power with a variable exponent is defined for a positive base, so \({ $condition }\).
    .title = The power { $power }
fn-domain-log = A logarithm is defined only for a positive argument, so \({ $condition }\).
    .title = The logarithm { $part }
fn-domain-cos = { $part } is a quotient with the cosine of { $argument } in its denominator, so \({ $condition }\).
    .title = The function { $part }
fn-domain-sin = { $part } is a quotient with the sine of { $argument } in its denominator, so \({ $condition }\).
    .title = The function { $part }
fn-domain-arcsin = { $part } is defined only when its argument is between \(-1\) and \(1\): \({ $condition }\).
    .title = The function { $part }
fn-domain-artanh = { $part } is defined only when its argument is strictly between \(-1\) and \(1\): \({ $condition }\).
    .title = The function { $part }
fn-domain-arcosh = { $part } is defined only when its argument is at least 1: \({ $condition }\).
    .title = The function { $part }
fn-domain-part = { $part } needs \({ $condition }\).
    .title = The part { $part }
fn-domain-interval = We study the function only on the interval \({ $interval }\).
    .title = The interval
fn-domain-nonzero = Where the root or power is defined, it is 0 only when what is under it is 0, so \({ $condition }\) becomes \({ $radicand }\).
    .title = A root that is not 0
fn-domain-leave-out = \({ $equation }\) exactly when \({ $solutions }\) for an integer \(k\), so we leave out these points: \({ $excluded }\).
    .title = Leave out the zeros of { $condition }
fn-domain-leave-out-points = \({ $equation }\) exactly when \({ $solutions }\), so we leave out these points: \({ $excluded }\).
    .title = Leave out the zeros of { $condition }

## P4.9b: intercepts

fn-x-intercept-equation = The graph meets the x-axis where \({ $f } = 0\), so we solve \({ $equation }\).
    .title = The x-intercepts
fn-x-intercepts = Each solution \(x = a\) gives a point \((a, 0)\) where the graph meets the x-axis.
    .title = The points on the x-axis
fn-x-intercepts-none = The equation has no real solution, so the graph does not meet the x-axis.
    .title = No x-intercept
fn-x-intercepts-interval = We keep the solutions in the interval \({ $interval }\).
    .title = Solutions in the interval
fn-y-intercept-substitute = The graph meets the y-axis where \(x = 0\), so we compute { $call }.
    .title = The y-intercept
fn-y-intercept = So the graph meets the y-axis at { $point }.
    .title = The point on the y-axis
fn-y-intercept-none = 0 is not in the domain of { $f }, so the graph does not meet the y-axis.
    .title = No y-intercept

## P4.9b: parity

fn-parity-domain-all = { $f } is defined for every real number, so its domain is symmetric about 0.
    .title = The domain
fn-parity-domain = { $f } is defined where \({ $conditions }\).
    .title = The domain
fn-parity-not-symmetric = \(x = { $a }\) is in the domain but \(x = { $minus_a }\) is not, so the domain is not symmetric about 0 and { $f } is neither even nor odd.
    .title = A domain that is not symmetric
fn-parity-symmetric = Replacing \(x\) by \(-x\) in the conditions gives \({ $reflected }\), the same conditions, so the domain is symmetric about 0.
    .title = A symmetric domain
fn-parity-substitute = We replace \(x\) by \(-x\) in the formula of the function.
    .title = Compute \(f(-x)\)
fn-parity-factor = We take out the factor \(-1\).
    .title = Take out \(-1\)
fn-parity-recognize = This is { $call }.
    .title = Compare with \(f(x)\)
fn-parity-even = \(f(-x) = f(x)\) for every \(x\) in the domain, so { $f } is even.
    .title = Even
fn-parity-odd = \(f(-x) = -f(x)\) for every \(x\) in the domain, so { $f } is odd.
    .title = Odd
fn-parity-both = \(f(-x) = f(x)\) and \(f(-x) = -f(x)\) for every \(x\) in the domain (the function is 0), so { $f } is both even and odd.
    .title = Even and odd
fn-parity-neither = \(f(-x) = { $value }\) is neither { $call } nor { $minus_call }. For example, at \(x = { $a }\) we get \({ $fma }\) and \({ $fa }\): these values are neither equal nor opposite. So { $f } is neither even nor odd.
    .title = Neither even nor odd

## P4.9b: period

fn-period-full = The sine, cosine, secant and cosecant of \(kx + c\) repeat every \({ $formula_period }\). Here \(\left|k\right| = { $k }\), so { $part } has period { $period }.
    .title = The period of { $part }
fn-period-half = The tangent and cotangent of \(kx + c\) repeat every \({ $formula_period }\). Here \(\left|k\right| = { $k }\), so { $part } has period { $period }.
    .title = The period of { $part }
fn-period-even = An even power or the absolute value of a sine or cosine of \(kx + c\) repeats every \({ $formula_period }\), because the sign no longer counts. Here \(\left|k\right| = { $k }\), so { $part } has period { $period }.
    .title = The period of { $part }
fn-period-one = The only part that changes with \(x\) is periodic, and the rest are numbers, so the function repeats with it: its period is { $period }.
    .title = The period
fn-period-lcm = The function repeats when all of its parts repeat together. The smallest such number is the least common multiple of { $periods }: { $period }.
    .title = The period
fn-period-smaller = All the parts repeat together after { $lcm }, the least common multiple of their periods, but the function already repeats after { $period }, and after no smaller number.
    .title = The period
fn-period-rational = A rational function that is not constant takes each value only finitely many times, so it is not periodic.
    .title = Not periodic

## P4.9c: critical points, monotonicity, local extrema

fn-domain-members = In \({ $interval }\) only \({ $points }\) of the points \({ $family }\) lie, so we leave out just these.
    .title = The points inside the interval
fn-domain-members-none = None of the points \({ $family }\) lies in \({ $interval }\), so nothing is left out.
    .title = The points inside the interval

fn-domain-of = First we find where { $f } is defined.
    .title = The domain
fn-derivative = We differentiate { $f }.
    .title = The derivative
fn-one-fraction = We write \({ $call }\) as one fraction, so that we can read off where it is 0 and where it is not defined.
    .title = One fraction
fn-substitute-derivative = We write out \({ $call }\).
    .title = Write out the derivative
fn-critical-zeros = A critical point is a point inside the domain where the derivative is 0 or not defined. First we solve \({ $call } = 0\).
    .title = Where the derivative is 0
fn-derivative-undefined = \({ $call }\) is not defined where \({ $equation }\), so we solve that equation.
    .title = Where \({ $call }\) is not defined
fn-critical-points = The critical points are the solutions inside the domain: \({ $points }\).
    .title = The critical points
fn-critical-points-left-out = The critical points are the solutions inside the domain: \({ $points }\). We leave out \({ $left_out }\): it is not inside the domain.
    .title = The critical points
fn-critical-points-none = No point inside the domain makes the derivative 0 or undefined, so there is no critical point.
    .title = No critical point
fn-critical-points-none-left-out = We leave out \({ $left_out }\): it is not inside the domain. So no point inside the domain makes the derivative 0 or undefined, and there is no critical point.
    .title = No critical point
fn-sign-chart = The points \({ $points }\) cut the domain into intervals. On each one \({ $call }\) is defined, continuous and not 0, so it keeps one sign there. We test one point in each interval.
    .title = The sign of \({ $call }\)
fn-sign-chart-one = The point \({ $points }\) cuts the domain into intervals. On each one \({ $call }\) is defined, continuous and not 0, so it keeps one sign there. We test one point in each interval.
    .title = The sign of \({ $call }\)
fn-sign-chart-whole = \({ $call }\) is defined, continuous and never 0 inside the domain, so it keeps one sign on each interval of the domain. We test one point in each.
    .title = The sign of \({ $call }\)
fn-sign-test-positive = \({ $call }\) is positive, so \({ $sign }\) on \({ $interval }\).
    .title = Test \(x = { $point }\)
fn-sign-test-negative = \({ $call }\) is negative, so \({ $sign }\) on \({ $interval }\).
    .title = Test \(x = { $point }\)
fn-sign-test-positive-approx = \({ $approx }\) is positive, so \({ $sign }\) on \({ $interval }\).
    .title = Test \(x = { $point }\)
fn-sign-test-negative-approx = \({ $approx }\) is negative, so \({ $sign }\) on \({ $interval }\).
    .title = Test \(x = { $point }\)
fn-monotonicity = Where the derivative is positive the function is increasing; where it is negative, decreasing.
    .title = Increasing and decreasing
fn-monotonicity-joined = Where the derivative is positive the function is increasing; where it is negative, decreasing. Two neighbouring intervals with the same sign join into one, because the function is continuous at the point between them.
    .title = Increasing and decreasing
fn-extrema = By the first-derivative test, there is a local maximum where the derivative changes from positive to negative and a local minimum where it changes from negative to positive. Where the sign does not change there is neither.
    .title = Local extrema
fn-value-substitute = We substitute \(x = { $point }\) into the function.
    .title = Compute \({ $call }\)

## P4.9c: concavity, inflection points

fn-second-derivative = We differentiate \({ $call }\) once more.
    .title = The second derivative
fn-second-zeros = The concavity can change only where the second derivative is 0 or not defined. First we solve \({ $call } = 0\).
    .title = Where the second derivative is 0
fn-inflection-candidates = Inside the domain, \({ $call }\) is 0 or not defined only at \({ $points }\).
    .title = Where the concavity can change
fn-inflection-candidates-left-out = Inside the domain, \({ $call }\) is 0 or not defined only at \({ $points }\). We leave out \({ $left_out }\): it is not inside the domain.
    .title = Where the concavity can change
fn-inflection-candidates-none = No point inside the domain makes \({ $call }\) 0 or undefined.
    .title = Where the concavity can change
fn-inflection-candidates-none-left-out = We leave out \({ $left_out }\): it is not inside the domain. So no point inside the domain makes \({ $call }\) 0 or undefined.
    .title = Where the concavity can change
fn-concavity = Where \({ $call } > 0\) the graph is concave up; where \({ $call } < 0\), concave down.
    .title = Concavity
fn-concavity-joined = Where \({ $call } > 0\) the graph is concave up; where \({ $call } < 0\), concave down. Two neighbouring intervals with the same sign join into one, because the slope \({ $slope }\) keeps rising (concave up) or falling (concave down) across the point between them.
    .title = Concavity
fn-concavity-apart = Where \({ $call } > 0\) the graph is concave up; where \({ $call } < 0\), concave down. At \({ $points }\) the sign is the same on both sides, but the slope \({ $slope }\) jumps against the concavity there (a corner or a cusp), so the intervals on either side stay apart.
    .title = Concavity
fn-inflection = An inflection point is a point where the function is continuous and the concavity changes, that is, where \({ $call }\) changes sign. Where the sign does not change there is none.
    .title = Inflection points

## P4.9c: asymptotes

fn-vertical-candidates = \({ $f }\) is continuous on its domain, so a vertical asymptote can only be where the domain ends at a point where \({ $f }\) is not defined: \({ $points }\).
    .title = Where a vertical asymptote can be
fn-vertical-candidates-none = \({ $f }\) is continuous on its domain, and the domain has no end where \({ $f }\) is not defined, so there is no place for a vertical asymptote.
    .title = Where a vertical asymptote can be
fn-periodic-shift = Since \({ $formula }\), the graph repeats every \({ $shift }\): the one-sided limits at all these points are those at the points of one stretch of length \({ $shift }\).
    .title = Use the period
fn-limit-left = We approach \({ $point }\) from the left, inside the domain: \({ $statement }\).
    .title = Find \({ $limit }\)
fn-limit-right = We approach \({ $point }\) from the right, inside the domain: \({ $statement }\).
    .title = Find \({ $limit }\)
fn-limit-infinity = A horizontal asymptote comes from a finite limit at infinity: \({ $statement }\).
    .title = Find \({ $limit }\)
fn-slant-slope = A slant asymptote \({ $form }\) needs a finite slope \(m \ne 0\), the limit of \({ $quotient }\): \({ $statement }\).
    .title = The slope of a slant asymptote
fn-slant-intercept = Its intercept \(b\) is the limit of the difference: \({ $statement }\).
    .title = The intercept of a slant asymptote
fn-slant-cancel = The terms \({ $term }\) cancel: \({ $statement }\).
    .title = Cancel the terms in \({ $x }\)
fn-periodic-no-limit = \({ $f }\) is periodic and not constant, so its values keep repeating: it has no limit as \({ $x } \to \infty\) or \({ $x } \to -\infty\).
    .title = No limit at infinity
fn-vertical-asymptotes = Where a one-sided limit is infinite, the graph has a vertical asymptote: \({ $lines }\).
    .title = Vertical asymptotes
fn-vertical-asymptotes-holes = Where a one-sided limit is infinite, the graph has a vertical asymptote: \({ $lines }\). At \({ $holes }\) the one-sided limits are finite, so there is none there.
    .title = Vertical asymptotes
fn-vertical-asymptotes-holes-only = At \({ $holes }\) the one-sided limits are finite, so the graph has no vertical asymptote.
    .title = Vertical asymptotes
fn-vertical-asymptotes-none = The graph has no vertical asymptote.
    .title = Vertical asymptotes
fn-horizontal-asymptotes = A finite limit at infinity gives a horizontal asymptote: \({ $lines }\).
    .title = Horizontal asymptotes
fn-horizontal-asymptotes-none = \({ $f }\) has no finite limit at infinity, so the graph has no horizontal asymptote.
    .title = Horizontal asymptotes
fn-horizontal-bounded = The domain is bounded, so \({ $x }\) cannot tend to \(\infty\) or \(-\infty\): the graph has no horizontal or slant asymptote.
    .title = Horizontal asymptotes
fn-horizontal-periodic = With no limit at infinity, the graph has no horizontal or slant asymptote.
    .title = Horizontal asymptotes
fn-slant-asymptotes = A finite slope \(m \ne 0\) with a finite intercept \(b\) gives a slant asymptote: \({ $lines }\).
    .title = Slant asymptotes
fn-slant-asymptotes-none = No end gives both a finite slope \(m \ne 0\) and a finite intercept \(b\), so the graph has no slant asymptote.
    .title = Slant asymptotes

## P4.9c: range

fn-range-period = Since \({ $formula }\) for every \({ $x }\) in the domain, \({ $f }\) takes on its whole domain exactly the values it takes on one period, \({ $interval }\). We find the range there.
    .title = Use the period
fn-range-constant = \({ $f }\) takes the one value \({ $value }\) at every point of its domain, and the domain is not empty: \({ $answer }\).
    .title = A constant function
fn-range-values = \({ $f }\) is defined at these points of its domain, so it takes these values: \({ $values }\).
    .title = The values at these points
fn-range-limit = The domain is unbounded at this end, so we find the limit there: \({ $statement }\).
    .title = Find \({ $limit }\)
fn-range-images = On each interval of the sign chart, \({ $f }\) is continuous and strictly increasing or decreasing, so it takes exactly the values between its limits at the two ends: \({ $images }\).
    .title = The values on each interval
fn-range = The range is the union of these intervals and the values at the points: \({ $answer }\).
    .title = The range

assume-critical-interior = Critical points and local extrema are points inside the domain: an end of the domain is not one, even where the derivative is not defined there.
analysis-derivative-unsolved = The derivative of the function could not be found and checked.
critical-unsolved = The equation f′(x) = 0 could not be solved.
critical-undefined-unsolved = The points where the derivative is not defined could not be found.
analysis-periodic = The function has infinitely many critical points. Give an interval, for example \sin x,\ 0 \le x \le 2\pi.
analysis-constant = The derivative is 0 on a whole interval: the function is constant there, so every point of it is a critical point.
analysis-sign-undecided = The sign of a derivative could not be decided on an interval.
analysis-second-derivative-unsolved = The second derivative of the function could not be found and checked.
inflection-unsolved = The equation f″(x) = 0 could not be solved.
inflection-undefined-unsolved = The points where the second derivative is not defined could not be found.
inflection-periodic = The second derivative is 0 or not defined at infinitely many points. Give an interval, for example \sin x,\ 0 \le x \le 2\pi.
analysis-linear = The second derivative is 0 on a whole interval: the graph is a straight line there, neither concave up nor concave down.
asymptotes-periodic = The domain leaves out infinitely many points, and the function does not repeat in a way that shows its limits there. Give an interval, for example \tan x + x,\ -2 \le x \le 2.
asymptotes-unsolved = The ends of the domain could not be found.
asymptotes-limit-unsolved = A limit the asymptotes need could not be found.
range-limit-unsolved = A limit the range needs could not be found.
