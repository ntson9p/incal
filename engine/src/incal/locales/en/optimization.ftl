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
