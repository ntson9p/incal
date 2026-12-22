## Optimization (ADR-0018 §5)

## P4.9d: one variable, by the closed-interval method

opt-candidates = \({ $f }\) is continuous on its domain and has no critical point between these points, so it is increasing or decreasing there: its largest and smallest values can only be at a critical point or at an end that belongs to the domain. Its values there: \({ $values }\).
    .title = The values at the critical points and the ends
opt-maximum = The largest of these values is the maximum: \({ $answer }\).
    .title = The maximum
opt-maximum-limits = The largest of these values, \({ $value }\), is not less than the limits at the ends outside the domain, which \({ $f }\) approaches but does not reach, so it is the maximum: \({ $answer }\).
    .title = The maximum
opt-maximum-unbounded = \({ $f }\) takes values as large as we like, \({ $statement }\), so it has no maximum.
    .title = No maximum
opt-maximum-approached = \({ $f }\) comes as close to \({ $bound }\) as we like, \({ $statement }\), but no value is that large, so it has no maximum.
    .title = No maximum
opt-minimum = The smallest of these values is the minimum: \({ $answer }\).
    .title = The minimum
opt-minimum-limits = The smallest of these values, \({ $value }\), is not greater than the limits at the ends outside the domain, which \({ $f }\) approaches but does not reach, so it is the minimum: \({ $answer }\).
    .title = The minimum
opt-minimum-unbounded = \({ $f }\) takes values as small as we like, \({ $statement }\), so it has no minimum.
    .title = No minimum
opt-minimum-approached = \({ $f }\) comes as close to \({ $bound }\) as we like, \({ $statement }\), but no value is that small, so it has no minimum.
    .title = No minimum
opt-maximum-period = Since \({ $formula }\) for every \({ $x }\) in the domain, \({ $f }\) takes every one of its values on one period, \({ $interval }\), and again one period later. So we look for its largest value there.
    .title = Use the period
opt-minimum-period = Since \({ $formula }\) for every \({ $x }\) in the domain, \({ $f }\) takes every one of its values on one period, \({ $interval }\), and again one period later. So we look for its smallest value there.
    .title = Use the period
opt-periodic = \({ $f }\) repeats every \({ $period }\), so it takes this value again at each of these points plus \({ $period }\) times any integer \({ $k }\): \({ $answer }\).
    .title = Every period

optimize-limit-unsolved = A limit the maximum or minimum needs could not be found.

## P4.9d: several variables, by the partial derivatives

fn-domain-everywhere = \({ $f }\) and its partial derivatives are defined at every point: \({ $where }\). So the critical points are the points where every partial derivative is 0.
    .title = Where the function is defined
fn-partial = We differentiate \({ $f }\) with respect to \({ $var }\), holding \({ $others }\) constant.
    .title = Find \({ $call }\)
fn-second-partial = We differentiate \({ $from }\) with respect to \({ $var }\), holding \({ $others }\) constant.
    .title = Find \({ $call }\)
fn-gradient-written = We write out the partial derivatives: \({ $system }\).
    .title = Write out the equations
fn-gradient-zero = We set every partial derivative to 0 and solve the system \({ $system }\).
    .title = Set the partial derivatives to 0
fn-gradient-nonzero = \({ $factors }\) is never 0, so we divide each equation by it (and by any number in front) without changing the solutions: \({ $system }\).
    .title = Take out a factor that is never 0
fn-critical-points-several = The critical points are the solutions: \({ $points }\).
    .title = The critical points
fn-critical-points-several-none = The system has no solution, so there is no critical point.
    .title = No critical point
fn-value-substitute-point = We substitute \({ $point }\) into the function.
    .title = Compute \({ $call }\)
opt-second-partial-value = At \({ $point }\): \({ $value }\).
    .title = The second partial derivatives at \({ $point }\)
opt-hessian-min = At \({ $point }\), \({ $formula }\) is \({ $numbers } = { $value }\). Since \(D > 0\) and \({ $fxx } > 0\), \({ $f }\) has a local minimum there.
    .title = The second-derivative test at \({ $point }\)
opt-hessian-max = At \({ $point }\), \({ $formula }\) is \({ $numbers } = { $value }\). Since \(D > 0\) and \({ $fxx } < 0\), \({ $f }\) has a local maximum there.
    .title = The second-derivative test at \({ $point }\)
opt-hessian-saddle = At \({ $point }\), \({ $formula }\) is \({ $numbers } = { $value }\). Since \(D < 0\), \({ $point }\) is a saddle point: \({ $f }\) rises in some directions and falls in others.
    .title = The second-derivative test at \({ $point }\)
opt-hessian-undecided = At \({ $point }\), \({ $formula }\) is \({ $numbers } = { $value }\). Since \(D = 0\), the test does not decide.
    .title = The second-derivative test at \({ $point }\)
opt-values = The values of \({ $f }\) there: \({ $values }\).
    .title = The values at the critical points
opt-second-derivative-test = By the second-derivative test: \({ $answer }\).
    .title = Classify the critical points
opt-line = Along the line \({ $line }\), \({ $statement }\).
    .title = Follow a line
opt-line-limit = We let \({ $x }\) grow without bound: \({ $statement }\).
    .title = Find \({ $limit }\)
opt-maximum-line = Since \({ $statement }\), \({ $f }\) takes values as large as we like along this line, so it has no maximum.
    .title = No maximum
opt-minimum-line = Since \({ $statement }\), \({ $f }\) takes values as small as we like along this line, so it has no minimum.
    .title = No minimum
opt-maximum-quadratic = \({ $f }\) is a quadratic polynomial whose second partial derivatives are numbers, with \(D > 0\) and \({ $fxx } < 0\): it is concave, so its one critical point gives its largest value of all: \({ $answer }\).
    .title = The maximum
opt-minimum-quadratic = \({ $f }\) is a quadratic polynomial whose second partial derivatives are numbers, with \(D > 0\) and \({ $fxx } > 0\): it is convex, so its one critical point gives its smallest value of all: \({ $answer }\).
    .title = The minimum
opt-maximum-growth = The terms of the highest degree, \({ $leading }\), are negative away from the origin and outgrow the others, so \({ $f }\) falls without bound far from the origin. A continuous function like this takes a largest value, at a critical point, so the largest value at the critical points is the maximum: \({ $answer }\).
    .title = The maximum
opt-minimum-growth = The terms of the highest degree, \({ $leading }\), are positive away from the origin and outgrow the others, so \({ $f }\) grows without bound far from the origin. A continuous function like this takes a smallest value, at a critical point, so the smallest value at the critical points is the minimum: \({ $answer }\).
    .title = The minimum

optimize-local-only = These are local: the second-derivative test proves them, but not that they are the largest or smallest values of all.
optimize-unclassified = The second-derivative test proves no local maximum or minimum here, and no other reason settles the question.
analysis-domain-several = This function or one of its partial derivatives is not defined everywhere; functions of several variables on a part of the plane are not supported yet.
critical-unsolved-several = The equations where the partial derivatives are 0 could not be solved.
critical-infinite-several = The partial derivatives are 0 at infinitely many points (a curve of critical points); this is not supported yet.
extrema-undecided-several = The second-derivative test does not decide at a critical point (D = 0).
