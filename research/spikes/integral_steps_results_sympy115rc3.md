SymPy 1.15.0rc3


### basic

| integrand | full steps | integrate() answer | derivative check | rules used |
|---|---|---|---|---|
| `x**5` | yes | yes | symbolic | Power |
| `1/x` | yes | yes | symbolic | Reciprocal |
| `sqrt(x)` | yes | yes | symbolic | Power |
| `x**(-3)` | yes | yes | symbolic | Power |
| `exp(3*x)` | yes | yes | symbolic | Constant, ConstantTimes, U |
| `2**x` | yes | yes | symbolic | Exp |
| `cos(4*x)` | yes | yes | symbolic | ConstantTimes, Cos, U |
| `cos(x)**(-2)` | yes | yes | symbolic | Constant, Rewrite, U |
| `1/(x**2 + 1)` | yes | yes | symbolic | Arctan |
| `1/sqrt(1 - x**2)` | yes | yes | symbolic | Arcsin |
| `(x**2 + 1)**2` | yes | yes | symbolic | Add, Constant, ConstantTimes, Power, Rewrite |
| `(x + 1)/x` | yes | yes | symbolic | Add, Constant, Reciprocal, Rewrite |

### u-substitution

| integrand | full steps | integrate() answer | derivative check | rules used |
|---|---|---|---|---|
| `x*exp(x**2)` | yes | yes | symbolic | Constant, ConstantTimes, U |
| `sin(x)**3*cos(x)` | yes | yes | symbolic | Add, Constant, ConstantTimes, Power, Rewrite, U |
| `2*x/(x**2 + 1)` | yes | yes | symbolic | ConstantTimes, Reciprocal, Rewrite, U |
| `log(x)/x` | yes | yes | symbolic | Power, U |
| `exp(x)/(exp(x) + 1)` | yes | yes | symbolic | Reciprocal, U |
| `x*sqrt(x + 1)` | yes | yes | symbolic | Add, ConstantTimes, Power, Rewrite, U |
| `tan(x)` | yes | yes | symbolic | ConstantTimes, Reciprocal, Rewrite, U |
| `cos(sqrt(x))/sqrt(x)` | yes | yes | symbolic | ConstantTimes, Cos, U |
| `x**2*(x**3 + 1)**10` | yes | yes | symbolic | ConstantTimes, Power, U |
| `1/(x*log(x))` | yes | yes | symbolic | Reciprocal, U |
| `exp(1/x)/x**2` | yes | yes | symbolic | Constant, ConstantTimes, U |
| `sin(2*x)/(cos(x)**2 + 1)` | yes | yes | symbolic | ConstantTimes, Reciprocal, U |

### by parts

| integrand | full steps | integrate() answer | derivative check | rules used |
|---|---|---|---|---|
| `x*exp(x)` | yes | yes | symbolic | Exp, Parts |
| `x*sin(x)` | yes | yes | symbolic | ConstantTimes, Cos, Parts, Sin |
| `log(x)` | yes | yes | symbolic | Constant, Parts |
| `x**2*cos(x)` | yes | yes | symbolic | ConstantTimes, Cos, Parts, Sin |
| `atan(x)` | yes | yes | symbolic | Constant, ConstantTimes, Parts, Reciprocal, Rewrite, U |
| `exp(x)*sin(x)` | yes | yes | symbolic | CyclicParts, Exp, Parts |
| `x*log(x)` | yes | yes | symbolic | Constant, ConstantTimes, Parts, U |
| `asin(x)` | yes | yes | symbolic | Constant, ConstantTimes, Parts, Power, U |
| `x**3*exp(x**2)` | yes | yes | symbolic | ConstantTimes, Exp, Parts, U |
| `log(x)**2` | yes | yes | symbolic | ConstantTimes, Exp, Parts, U |
| `exp(2*x)*cos(3*x)` | yes | yes | symbolic | Constant, ConstantTimes, CyclicParts, Parts, U |
| `x/cos(x)**2` | yes | yes | symbolic | Constant, ConstantTimes, Parts, Reciprocal, Rewrite, U |

### trig integrals

| integrand | full steps | integrate() answer | derivative check | rules used |
|---|---|---|---|---|
| `sin(x)**2` | yes | yes | symbolic | Add, Constant, ConstantTimes, Cos, Rewrite, U |
| `cos(x)**3` | yes | yes | symbolic | Add, Constant, ConstantTimes, Power, Rewrite, U |
| `sin(x)**2*cos(x)**2` | yes | yes | symbolic | Add, Constant, ConstantTimes, Cos, Rewrite, U |
| `tan(x)**2` | yes | yes | symbolic | Add, Constant, ConstantTimes, Rewrite, U |
| `1/cos(x)` | yes | yes | symbolic | Reciprocal, Rewrite, U |
| `sec(x)**3` | yes | yes | symbolic | Add, ConstantTimes, Power, Reciprocal, Rewrite, U |
| `tan(x)**3*sec(x)` | yes | yes | symbolic | Add, Constant, Power, Rewrite, U |
| `sin(3*x)*cos(5*x)` | yes | yes | numeric | Add, ConstantTimes, Rewrite, Sin, U |
| `cot(x)` | yes | yes | symbolic | Reciprocal, Rewrite, U |
| `sin(x)**5` | yes | yes | symbolic | Add, Constant, ConstantTimes, Power, Rewrite, U |
| `1/sin(x)` | yes | yes | symbolic | ConstantTimes, Reciprocal, Rewrite, U |
| `tan(x)**4` | yes | yes | symbolic | Add, Constant, ConstantTimes, Power, Rewrite, U |

### trig substitution

| integrand | full steps | integrate() answer | derivative check | rules used |
|---|---|---|---|---|
| `sqrt(1 - x**2)` | yes | yes | symbolic | Arcsin, Rewrite, SqrtQuadraticDenom, SqrtQuadratic |
| `sqrt(x**2 + 1)` | yes | yes | symbolic | Arcsinh, Rewrite, SqrtQuadraticDenom, SqrtQuadratic |
| `1/(x**2*sqrt(4 - x**2))` | yes | yes | symbolic | Constant, U |
| `x**3/sqrt(x**2 + 4)` | yes | yes | symbolic | SqrtQuadraticDenom |
| `sqrt(x**2 - 1)/x` | yes | yes | symbolic | Add, Arctan, Constant, ConstantTimes, Rewrite, U |
| `(x**2 + 4)**(-3/2)` | yes | yes | symbolic | Derivative, Rewrite |
| `1/sqrt(x**2 + 2*x + 5)` | yes | yes | symbolic | Arcsinh, CompleteSquare, U |
| `sqrt(9 - x**2)/x**2` | yes | yes | symbolic | Add, Arctan, Constant, ConstantTimes, Rewrite, U |

### partial fractions

| integrand | full steps | integrate() answer | derivative check | rules used |
|---|---|---|---|---|
| `1/(x**2 - 1)` | yes | yes | symbolic | Add, ConstantTimes, Piecewise, Reciprocal, Rewrite |
| `(x + 3)/(x**2 - x - 2)` | yes | yes | symbolic | Add, ConstantTimes, Piecewise, Reciprocal, Rewrite, U |
| `1/(x*(x + 1)**2)` | yes | yes | symbolic | Add, ConstantTimes, Power, Reciprocal, Rewrite, U |
| `(x**2 + 1)/(x**3 - x)` | yes | yes | symbolic | Add, ConstantTimes, Reciprocal, Rewrite, U |
| `1/(x**3 + 1)` | yes | yes | symbolic | Add, Arctan, ConstantTimes, Reciprocal, Rewrite, U |
| `(2*x + 3)/(x**2 + 2*x + 5)` | yes | yes | symbolic | Add, Arctan, Reciprocal, Rewrite, U |
| `x**4/(x**2 + 1)` | yes | yes | symbolic | Add, Arctan, Constant, Power, Rewrite |
| `1/(x**4 - 1)` | yes | yes | symbolic | Add, Arctan, ConstantTimes, Reciprocal, Rewrite, U |
| `(3*x**2 + 2)/(x*(x**2 + 1))` | yes | yes | symbolic | Add, ConstantTimes, Reciprocal, Rewrite, U |
| `1/(x**2 + x + 1)` | yes | yes | symbolic | Arctan, U |

### rationalizing / misc

| integrand | full steps | integrate() answer | derivative check | rules used |
|---|---|---|---|---|
| `1/(sqrt(x) + 1)` | yes | yes | symbolic | Add, Constant, ConstantTimes, Reciprocal, Rewrite, U |
| `sqrt(x)/(x + 1)` | yes | yes | symbolic | Add, Arctan, Constant, ConstantTimes, Rewrite, U |
| `1/(exp(-x) + exp(x))` | yes | yes | symbolic | Arctan, U |
| `1/(exp(x) + 1)` | yes | yes | symbolic | Add, ConstantTimes, Piecewise, Reciprocal, Rewrite, U |
| `sqrt(exp(x) + 1)` | yes | yes | symbolic | Add, Constant, ConstantTimes, Reciprocal, Rewrite, U |
| `x/(x**4 + 1)` | yes | yes | symbolic | Arctan, U |
| `exp(sqrt(x))` | yes | yes | symbolic | ConstantTimes, Exp, Parts, U |
| `1/(sin(x) + cos(x))` | yes | yes | symbolic | Add, ConstantTimes, Piecewise, Reciprocal, Rewrite, U |
| `1/(cos(x) + 2)` | yes | yes | symbolic | Arctan, ConstantTimes, U |
| `x*atan(x)` | yes | yes | symbolic | Add, Arctan, Constant, ConstantTimes, Parts, Power, Rewrite |

### non-elementary (answer uses special functions)

| integrand | full steps | integrate() answer | derivative check | rules used |
|---|---|---|---|---|
| `exp(-x**2)` | yes | yes | symbolic | Erf |
| `sin(x)/x` | yes | yes | symbolic | Si |
| `exp(x)/x` | yes | yes | symbolic | Ei |
| `1/log(x)` | yes | yes | symbolic | Li |
| `sin(x**2)` | yes | yes | symbolic | FresnelS |

### Summary

| section | problems | complete step trees |
|---|---|---|
| basic | 12 | 12 |
| u-substitution | 12 | 12 |
| by parts | 12 | 12 |
| trig integrals | 12 | 12 |
| trig substitution | 8 | 8 |
| partial fractions | 10 | 10 |
| rationalizing / misc | 10 | 10 |
| non-elementary (answer uses special functions) | 5 | 5 |
| **total** | 81 | 81 (100%) |

integrate() produced a closed form for 81/81.

Wall time for the whole run: 13.7 s; slowest problem 4.7 s.

Rule usage (number of problems whose tree contains the rule):

U 55, ConstantTimes 47, Rewrite 41, Add 30, Constant 28, Reciprocal 25, Power 17, Parts 14, Arctan 13, Exp 6, Cos 6, Piecewise 4, Sin 3, SqrtQuadraticDenom 3, Arcsin 2, CyclicParts 2, SqrtQuadratic 2, Arcsinh 2, Derivative 1, CompleteSquare 1, Erf 1, Si 1, Ei 1, Li 1, FresnelS 1
