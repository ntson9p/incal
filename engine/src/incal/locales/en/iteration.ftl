## Named numerical methods (ADR-0017 §9)

num-derivative = Newton's method repeats \({"x_{n+1} = x_n - \\frac{f(x_n)}{f'(x_n)}"}\), so we need the derivative of { $f }.
    .title = Find the derivative

num-start = No starting value is given, so we look for a change of sign of { $f } at whole numbers near 0. It changes sign between { $a } and { $b }, so a root lies between them, and we start from { $start }.
    .title = Choose a starting value

num-start-bracket = No interval is given, so we look for a change of sign of { $f } at whole numbers near 0. It changes sign on { $interval }, so a root lies there, and bisection starts from it.
    .title = Choose an interval

num-bracket = Bisection needs \(f\) to change sign on the interval. The values of { $f } at the ends of { $interval } have opposite signs, so a root lies between them.
    .title = Check the interval

num-newton-step = We put { $previous } into Newton's formula \({"x_{n+1} = x_n - \\frac{f(x_n)}{f'(x_n)}"}\).
    .title = Newton step

num-secant-step = We put { $previous } into the secant formula \({"x_{n+1} = x_n - \\frac{f(x_n)(x_n - x_{n-1})}{f(x_n) - f(x_{n-1})}"}\).
    .title = Secant step

num-fixed-point-step = We put { $previous } into \({"x_{n+1} = g(x_n)"}\), with { $g }.
    .title = Fixed-point step

num-bisection-left = We halve { $interval } at its midpoint. The value of \(f\) there has the opposite sign to its value at { $a }, so the root lies in { $kept }.
    .title = Bisection step

num-bisection-right = We halve { $interval } at its midpoint. The value of \(f\) there has the same sign as its value at { $a }, so the root lies in { $kept }.
    .title = Bisection step

num-bisection-root = We halve { $interval } at its midpoint. The value of \(f\) there is 0 to the places shown, so the midpoint is a root, or very close to one.
    .title = Bisection step

num-table = We collect the values in a table.
    .title = Table of values

num-root = The last two values agree to { $places } decimal places. The equation has exactly one solution between { $lo } and { $hi }, so { $answer } to { $places } decimal places.
    .title = Read off the root

num-root-fewer = The values settle, but only { $places } decimal places can be confirmed: the equation has exactly one solution between { $lo } and { $hi }, so { $answer } to { $places } decimal places.
    .title = Read off the root

num-root-exact = At { $value } the left side is exactly 0, so { $answer } is a solution.
    .title = Read off the root

answer-method-root = The method finds one root, the one it reaches from its starting value; the equation may have others.
answer-method-iterate = This is the value after the iterations asked for; it approximates a root, but not necessarily to every place shown.

iteration-no-start = No change of sign was found between whole numbers from -20 to 20. Give a starting value, for example x_0=1.
iteration-bracket-sign = The values at the ends of the interval do not have opposite signs, so bisection cannot start there.
iteration-bracket-domain = The equation is not defined on the whole interval, so bisection cannot start there.
iteration-undefined = An iteration reached a value where the formula is not defined. Try another starting value.
iteration-derivative-zero = The derivative is 0 at one of the values, so Newton's method cannot go on. Try another starting value.
iteration-secant-flat = The secant method would divide by 0 (two values of f are equal). Try other starting values.
iteration-diverges = The values grow without bound: the method does not converge from this starting value.
iteration-no-convergence = The values do not agree to 6 decimal places after 60 iterations: the method does not converge from this starting value.
iteration-no-root = The values settle, but no root of the equation could be confirmed near them (it may be a multiple root).
iteration-derivative = The derivative needed for Newton's method could not be found.
iteration-unsupported = This equation cannot be evaluated numerically yet.

route-method-form = Write the equation, then its starting value after a comma, for example x^3-2x-5=0,\ x_0=2 (for bisection an interval: x^3-2x-5=0,\ 2 \le x \le 3). Add n=4 for 4 iterations.
route-method-unknown = A numerical method solves an equation in one letter, such as x^3-2x-5=0.
route-method-start = Give the starting values the method needs: x_0 for Newton's method and fixed-point iteration, x_0 and x_1 for the secant method, an interval such as 2 \le x \le 3 for bisection.
route-method-iterations = The number of iterations n is a whole number from 1 to 60.
route-method-fixed-point = A fixed-point iteration needs the equation as x = g(x), for example x=\cos x.
iteration-unverified = A step of the method could not be checked, so no answer is given.
route-method-task = A starting value such as x_0=2 belongs to a numerical method: choose the task newton, secant or fixed_point (or bisection, with an interval such as 2 \le x \le 3).
