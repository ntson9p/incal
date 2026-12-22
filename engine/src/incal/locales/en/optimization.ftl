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

## P4.9d-3: under constraints, by Lagrange multipliers

opt-constraint = We write the constraint \({ $source }\) as \({ $equation }\), with \({ $definition }\).
    .title = The constraint
opt-domain-everywhere-one = \({ $f }\), \({ $g }\) and their partial derivatives are defined at every point: \({ $where }\).
    .title = Where the functions are defined
opt-domain-everywhere-two = \({ $f }\), \({ $g }\), \({ $h }\) and their partial derivatives are defined at every point: \({ $where }\).
    .title = Where the functions are defined
opt-regular-constant = \(\nabla { $g } = { $gradient }\) is never the zero vector. So at every point of the constraint where \({ $f }\) takes a largest or smallest value, \(\nabla { $f } = { $lambda } \nabla { $g }\) for some number \({ $lambda }\) (the method of Lagrange multipliers).
    .title = The method applies everywhere
opt-regular-linear = The gradients \(\nabla { $g } = { $gradient }\) and \(\nabla { $h } = { $gradient2 }\) are constant and not parallel. So at every point of the constraints where \({ $f }\) takes a largest or smallest value, \(\nabla { $f } = { $lambda } \nabla { $g } + { $mu } \nabla { $h }\) for some numbers \({ $lambda }\) and \({ $mu }\) (the method of Lagrange multipliers).
    .title = The method applies everywhere
opt-regular = The method of Lagrange multipliers finds the largest and smallest values among the points where \(\nabla { $g } \ne 0\), so we also look for the points of the constraint where \(\nabla { $g } = 0\): the solutions of \({ $system }\).
    .title = Where \(\nabla { $g } = 0\)
opt-written-out = We write out the equations: \({ $system }\).
    .title = Write out the equations
opt-lagrange = We solve \(\nabla { $f } = { $lambda } \nabla { $g }\) together with the constraint: \({ $system }\).
    .title = Solve \(\nabla { $f } = { $lambda } \nabla { $g }\)
opt-lagrange-two = We solve \(\nabla { $f } = { $lambda } \nabla { $g } + { $mu } \nabla { $h }\) together with the constraints: \({ $system }\).
    .title = Solve \(\nabla { $f } = { $lambda } \nabla { $g } + { $mu } \nabla { $h }\)
opt-lagrange-candidates = A largest or smallest value on the constraint can only be at the points \({ $variables }\) of these solutions: \({ $points }\).
    .title = The candidates
opt-lagrange-candidates-singular = A largest or smallest value on the constraint can only be at the points \({ $variables }\) of these solutions, or where \(\nabla { $g } = 0\): \({ $points }\).
    .title = The candidates
opt-lagrange-candidates-none = The system has no solution, and \(\nabla { $g } \ne 0\) at every point of the constraint, so no point is a candidate.
    .title = No candidate
opt-candidate-values = The values of \({ $f }\) at the candidates: \({ $values }\).
    .title = The values at the candidates
opt-restrict = On the constraint, \({ $solved }\), so \({ $statement }\).
    .title = Put in the constraint
opt-curve = On the constraint, \({ $solved }\) wherever \({ $nonzero }\). Along its points \({ $line }\), \({ $statement }\).
    .title = Follow the constraint
opt-curve-everywhere = On the constraint, \({ $solved }\). Along its points \({ $line }\), \({ $statement }\).
    .title = Follow the constraint
opt-maximum-curve = Since \({ $statement }\), \({ $f }\) takes values as large as we like on the constraint, so it has no maximum.
    .title = No maximum
opt-minimum-curve = Since \({ $statement }\), \({ $f }\) takes values as small as we like on the constraint, so it has no minimum.
    .title = No minimum
opt-maximum-bounded = The constraint set \({ $constraint }\) is closed, and it is bounded: the terms of the highest degree of \({ $shifted }\), \({ $leading }\), are of one sign away from the origin and outgrow the others. A continuous function takes a largest value on a closed and bounded set, here at a candidate, so the largest value at the candidates is the maximum: \({ $answer }\).
    .title = The maximum
opt-minimum-bounded = The constraint set \({ $constraint }\) is closed, and it is bounded: the terms of the highest degree of \({ $shifted }\), \({ $leading }\), are of one sign away from the origin and outgrow the others. A continuous function takes a smallest value on a closed and bounded set, here at a candidate, so the smallest value at the candidates is the minimum: \({ $answer }\).
    .title = The minimum
opt-maximum-bounded-quadratic = The constraint set \({ $constraint }\) is closed, and it is bounded: \({ $g }\) is a quadratic polynomial whose matrix of second partial derivatives is definite, so it grows (or falls) without bound far from the origin. A continuous function takes a largest value on a closed and bounded set, here at a candidate, so the largest value at the candidates is the maximum: \({ $answer }\).
    .title = The maximum
opt-minimum-bounded-quadratic = The constraint set \({ $constraint }\) is closed, and it is bounded: \({ $g }\) is a quadratic polynomial whose matrix of second partial derivatives is definite, so it grows (or falls) without bound far from the origin. A continuous function takes a smallest value on a closed and bounded set, here at a candidate, so the smallest value at the candidates is the minimum: \({ $answer }\).
    .title = The minimum
opt-maximum-constraint-growth = The terms of the highest degree of \({ $f }\), \({ $leading }\), are negative away from the origin and outgrow the others, so \({ $f }\) falls without bound far from the origin. So it takes a largest value on the closed set \({ $constraint }\), at a candidate, and the largest value at the candidates is the maximum: \({ $answer }\).
    .title = The maximum
opt-minimum-constraint-growth = The terms of the highest degree of \({ $f }\), \({ $leading }\), are positive away from the origin and outgrow the others, so \({ $f }\) grows without bound far from the origin. So it takes a smallest value on the closed set \({ $constraint }\), at a candidate, and the smallest value at the candidates is the minimum: \({ $answer }\).
    .title = The minimum
opt-maximum-constraint-quadratic = \({ $f }\) is a quadratic polynomial whose matrix of second partial derivatives is negative definite, so it falls without bound far from the origin. So it takes a largest value on the closed set \({ $constraint }\), at a candidate, and the largest value at the candidates is the maximum: \({ $answer }\).
    .title = The maximum
opt-minimum-constraint-quadratic = \({ $f }\) is a quadratic polynomial whose matrix of second partial derivatives is positive definite, so it grows without bound far from the origin. So it takes a smallest value on the closed set \({ $constraint }\), at a candidate, and the smallest value at the candidates is the minimum: \({ $answer }\).
    .title = The minimum
opt-maximum-restricted = The terms of the highest degree of \({ $restricted }\), \({ $leading }\), are negative away from 0 and outgrow the others, so \({ $f }\) falls without bound far out on the constraint. So it takes a largest value there, at a candidate, and the largest value at the candidates is the maximum: \({ $answer }\).
    .title = The maximum
opt-minimum-restricted = The terms of the highest degree of \({ $restricted }\), \({ $leading }\), are positive away from 0 and outgrow the others, so \({ $f }\) grows without bound far out on the constraint. So it takes a smallest value there, at a candidate, and the smallest value at the candidates is the minimum: \({ $answer }\).
    .title = The minimum
opt-maximum-restricted-quadratic = \({ $restricted }\) is a quadratic polynomial whose matrix of second partial derivatives is negative definite, so \({ $f }\) falls without bound far out on the constraint. So it takes a largest value there, at a candidate, and the largest value at the candidates is the maximum: \({ $answer }\).
    .title = The maximum
opt-minimum-restricted-quadratic = \({ $restricted }\) is a quadratic polynomial whose matrix of second partial derivatives is positive definite, so \({ $f }\) grows without bound far out on the constraint. So it takes a smallest value there, at a candidate, and the smallest value at the candidates is the minimum: \({ $answer }\).
    .title = The minimum
opt-maximum-no-candidates = A largest value of \({ $f }\) on the constraint would be at a candidate, and there is none, so \({ $f }\) has no maximum on the constraint.
    .title = No maximum
opt-minimum-no-candidates = A smallest value of \({ $f }\) on the constraint would be at a candidate, and there is none, so \({ $f }\) has no minimum on the constraint.
    .title = No minimum
opt-bordered-max = At \({ $point }\), where \({ $multiplier }\), with \(L = { $lagrangian }\) the second partial derivatives in the bordered Hessian are worked out below. Then \(\det \bar H = { $formula }\) is \({ $numbers } = { $value }\). Since it is positive, \({ $f }\) has a local maximum on the constraint there.
    .title = The bordered Hessian at \({ $point }\)
opt-bordered-min = At \({ $point }\), where \({ $multiplier }\), with \(L = { $lagrangian }\) the second partial derivatives in the bordered Hessian are worked out below. Then \(\det \bar H = { $formula }\) is \({ $numbers } = { $value }\). Since it is negative, \({ $f }\) has a local minimum on the constraint there.
    .title = The bordered Hessian at \({ $point }\)
opt-bordered-undecided = At \({ $point }\), where \({ $multiplier }\), with \(L = { $lagrangian }\) the second partial derivatives in the bordered Hessian are worked out below. Then \(\det \bar H = { $formula }\) is \({ $numbers } = { $value }\). Since it is 0, the test does not decide.
    .title = The bordered Hessian at \({ $point }\)
opt-bordered-test = By the bordered Hessian: \({ $answer }\).
    .title = Classify the candidates

optimize-local-only-constraint = These are local: the bordered Hessian proves them, but not that they are the largest or smallest values on the constraint.
optimize-constraints-count = Give fewer constraints than variables, such as one constraint for a function of two variables.
optimize-constraints-dependent = The gradients of the constraints are parallel (or one is 0), so the method of Lagrange multipliers does not apply.
optimize-constraints-form = Two constraints are supported when both are linear; with a constraint that is not linear, give one constraint.
lagrange-unsolved = The equations of the Lagrange multipliers could not be solved.
lagrange-infinite = The equations of the Lagrange multipliers have infinitely many solutions (a curve of candidates); this is not supported yet.
