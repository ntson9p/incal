## Numerical methods for y' = f(x, y): tables of Euler, improved Euler and Runge–Kutta (ADR-0020 §2)

num-euler = Euler's method goes forward in small steps. In each step it follows a straight line with the slope { $f } that the equation gives at the last point. A value with more than { $places } decimal places is rounded.
    .title = Euler's method
num-improved-euler = The improved Euler method (Heun's method) goes forward in small steps. In each step it uses the mean of two slopes, one at the start and one at the end of the step. The slopes come from { $f }. A value with more than { $places } decimal places is rounded.
    .title = The improved Euler method
num-runge-kutta = The Runge–Kutta method goes forward in small steps. In each step it uses a mean of four slopes: one at the start, two in the middle and one at the end of the step. The slopes in the middle count twice. All slopes come from { $f }. A value with more than { $places } decimal places is rounded.
    .title = The Runge–Kutta method
num-ode-count = We go from { $start } to { $end } in steps of the length { $h }. So we need this many steps.
    .title = The number of steps
num-ode-count-left = The place { $end } lies to the left of { $start }, so the length of a step is negative: { $h }. We need this many steps.
    .title = The number of steps
num-ode-length = We go from { $start } to { $end } in { $n } steps. This gives the length of a step.
    .title = The length of a step
num-ode-length-chosen = No step size is given, so we go from { $start } to { $end } in 10 steps. This gives the length of a step. More steps give a better value.
    .title = The length of a step
num-ode-end = We start at { $start } and make { $n } steps of the length { $h }. So we come to this place.
    .title = Where the steps end
num-ode-end-count = The number of steps is not given, so we make 10 steps of the length { $h }. From { $start } we come to this place.
    .title = Where the steps end
num-ode-end-step = No step size is given, so we take { $h }. From { $start } we come with { $n } steps to this place.
    .title = Where the steps end
num-ode-end-both = No step size and no place are given, so we make 10 steps of the length { $h }. From { $start } we come to this place.
    .title = Where the steps end
num-ode-start = We write the starting value with { $places } decimal places.
    .title = The starting value
num-euler-step = We start this step at { $point } and go to { $next }: { $formula }.
    .title = Step { $number }
num-improved-euler-step = We start this step at { $point } and go to { $next } with the mean of the two slopes: { $formula }.
    .title = Step { $number }
num-runge-kutta-step = We start this step at { $point } and go to { $next } with the mean of the four slopes: { $formula }.
    .title = Step { $number }
num-slope-start = This is the slope at the start of the step, at the point { $point }: { $formula }.
    .title = The slope at the start
num-slope-middle = We go to the middle of the step with the slope { $other }. There, at the point { $point }, the slope is { $formula }.
    .title = A slope in the middle
num-slope-again = We go to the middle of the step once more, now with the slope { $other }. At the point { $point } the slope is { $formula }.
    .title = A better slope in the middle
num-slope-end = We go to the end of the step with the slope { $other }. There, at the point { $point }, the slope is { $formula }.
    .title = The slope at the end
num-ode-table = We collect the values in a table.
    .title = Table of the values
num-ode-table-more = The other steps are done in the same way, up to { $last }. The table has all values.
    .title = Table of the values
num-ode-table-every = The other steps are done in the same way, up to { $last }. The table has every { $every }th value and the last one.
    .title = Table of the values
num-ode-value = The steps end at { $end }. So { $last } is the value that we look for.
    .title = The approximate value

answer-ode-table-error = This is the value that the method gives. The solution itself has { $value }, so the error is about { $error }.
answer-ode-table-close = This is the value that the method gives. The solution itself has { $value }, so the error is less than { $error }.
answer-ode-table-unknown = This is the value that the method gives. We could not follow the solution itself up to { $end }: it may end before, or have a jump there. Then the value has no meaning.

ode-table-slope = The method needs the equation in the form y' = f(x, y), but this equation cannot be solved for y' in one way.
ode-table-undefined = The method cannot go on: at one of the points the equation gives no value for y'. Try a smaller step size, or a place nearer to the start.
ode-table-large = The method cannot go on: the values grow beyond all bounds. The step size may be too large for this equation, or the solution may end before the place asked for.
ode-table-unverified = A step of the method could not be checked, so no answer is given.
route-ode-table-form = Write an equation of the first order, its starting value, the step size and the place after commas, for example y'=x+y,\ y(0)=1,\ h=0.1,\ y(0.5). Use n=5 for 5 steps.
route-ode-table-order = This method is for one equation of the first order. Systems and equations of a higher order come later.
route-ode-table-letters = A numerical method needs a number for each letter in the equation and in the starting value.
route-ode-table-start = The method needs a starting value, for example y(0)=1.
route-ode-table-steps = The steps must lead from the starting place exactly to the place asked for, with a whole number of steps from 1 to 1000. For example, h=0.1 leads in 5 steps from 0 to 0.5.
route-ode-table-task = A step size such as h=0.1, or a number of steps such as n=5, belongs to a numerical method. Choose the task euler, improved_euler or runge_kutta.
route-ode-table-twice = The starting value, the step size, the number of steps and the place can be given only once.
