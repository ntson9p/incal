# Sums, products and series (ADR-0019). Routing messages first; the steps of
# each package follow.

route-sum-task = A sum or a product takes the task "auto", which gives its value, or "convergence", which tells whether an infinite sum converges.
route-sum-form = Write the sum or the product alone, without an equation, a list or a condition, for example \sum_{ "{" }k=1{ "}" }^{ "{" }n{ "}" } k^2.
route-sum-calculus = A sum or a product together with a derivative, an integral or a limit is not supported yet.
route-sum-bounds = The bounds of a sum or a product are whole numbers or letters for whole numbers; the upper bound can also be \infty.
route-sum-order = The upper bound is below the lower bound, so the sum or the product has no terms.
route-convergence-form = Write one infinite sum with its general term, for example \sum_{ "{" }n=1{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }1{ "}" }{ "{" }n^2{ "}" }.
route-taylor-form = Write a function, then the centre and the degree if you need them, for example \cos x,\ x=0,\ n=4.
route-taylor-variables = A series takes a function of one variable, without other letters, for example e^x.
route-taylor-centre = The centre is a number, for example x=1. Only the task "series" also takes x=\infty.
route-taylor-degree = The degree is a whole number from 0 to 20, for example n=4.
route-whole-number = A letter in a factorial or a binomial coefficient is a whole number, but this task needs a variable that takes every real value.
route-sequence-limit = A letter in a factorial or a binomial coefficient is a whole number, so only its limit for n \to \infty makes sense.

series-not-yet = Sums and series are not computed yet.
