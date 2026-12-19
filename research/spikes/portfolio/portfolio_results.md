SymPy 1.15.0rc3; timeout 30 s per problem per engine.

All numeric references passed an independent mpmath self-check.

## Summary (correct answers, verified independently)

| kind | problems | sympy | rubi | maxima | giac | fricas | portfolio (union) |
|---|---|---|---|---|---|---|---|
| antiderivative | 32 | 30 | 32 | 31 | 31 | 32 | **32** |
| definite | 18 | 12 | n/a | 16 | 11 | 8 | **17** |
| sum | 13 | 13 | n/a | 13 | 12 | 5 | **13** |
| finite_sum | 5 | 4 | n/a | 5 | 4 | 4 | **5** |
| limit | 20 | 20 | n/a | 20 | 20 | 19 | **20** |
| **total** | 88 | 79 | 32 | 85 | 78 | 68 | **87** |

## Wrong answers returned (caught by verification)

- sympy: a10, d02
- rubi: none
- maxima: none
- giac: none
- fricas: d07

| id | engine | answer returned (truncated) | expected |
|---|---|---|---|
| a10 | sympy | `Piecewise((I*acosh(1/x), 1/Abs(x**2) > 1), (-asin(1/x), True))` | `an antiderivative` |
| d02 | sympy | `-pi**2/12 + 2*I*pi*log(2)` | `-pi**2/12` |
| d07 | fricas | `pi()/(3^(1/2))` | `2*sqrt(3)*pi/3` |

## Median time per solved problem (s)

- sympy: 0.03
- rubi: 0.45
- maxima: 0.23
- giac: 0.04
- fricas: 0.09

## Per problem

Legend: ✓ correct · ✗ wrong · – no answer · ⏱ timeout · err engine error · ? output not parsed

| id | problem | sympy | rubi | maxima | giac | fricas |
|---|---|---|---|---|---|---|
| a01 | `∫ 1/(x**4 + 1) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a02 | `∫ sqrt(tan(x)) dx` | – | ✓ | ✓ | ✓ | ✓ |
| a03 | `∫ x**2*exp(x)*sin(x) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a04 | `∫ atan(x)/x**2 dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a05 | `∫ x/sqrt(x**4 + 1) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a06 | `∫ exp(x)/(exp(2*x) + 1) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a07 | `∫ sin(x)**6 dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a08 | `∫ cos(x)**(-5) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a09 | `∫ x**3*sqrt(1 - x**2) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a10 | `∫ 1/(x*sqrt(x**2 - 1)) dx` | **✗ wrong** | ✓ | ✓ | ✓ | ✓ |
| a11 | `∫ log(x)**3 dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a12 | `∫ x*asin(x) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a13 | `∫ (x**2 + 1)**(-3) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a14 | `∫ (x**2 + 1)/(x**4 + 1) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a15 | `∫ sin(log(x)) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a16 | `∫ atan(sqrt(x)) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a17 | `∫ sqrt(1 - x**2)/x**4 dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a18 | `∫ 1/(x**4 - x**2 + 1) dx` | ✓ | ✓ | – | ✓ | ✓ |
| a19 | `∫ tan(x)**5 dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a20 | `∫ 1/cosh(x) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a21 | `∫ x*exp(x)/(x + 1)**2 dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a22 | `∫ 1/(x**5 - x) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a23 | `∫ x**4*exp(-x**2) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a24 | `∫ 1/(sin(x) + 2) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a25 | `∫ sqrt(x**2 + 2*x + 5) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a26 | `∫ 1/(x**3 + 1) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a27 | `∫ x**2*atan(x) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a28 | `∫ sqrt(sqrt(x) + 1) dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a29 | `∫ log(x)/(x + 1)**2 dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a30 | `∫ exp(x)/x dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a31 | `∫ sin(x)/x dx` | ✓ | ✓ | ✓ | ✓ | ✓ |
| a32 | `∫ log(x)/(1 - x) dx` | ✓ | ✓ | ✓ | – | ✓ |
| d01 | `∫ sin(x)/x dx, 0..oo` | ✓ |   | ✓ | ✓ | ✓ |
| d02 | `∫ log(x)/(x + 1) dx, 0..1` | **✗ wrong** |   | ✓ | – | – |
| d03 | `∫ exp(-x**2)*cos(x) dx, 0..oo` | ✓ |   | ✓ | – | ✓ |
| d04 | `∫ log(sin(x)) dx, 0..pi/2` | – |   | ✓ | – | – |
| d05 | `∫ x**3/(exp(x) - 1) dx, 0..oo` | – |   | – | ✓ | – |
| d06 | `∫ 1/(x**4 + 1) dx, 0..oo` | ✓ |   | ✓ | ✓ | ✓ |
| d07 | `∫ 1/(cos(x) + 2) dx, 0..2*pi` | ✓ |   | ✓ | ✓ | **✗ wrong** |
| d08 | `∫ exp(-x**2) dx, -oo..oo` | ✓ |   | ✓ | ✓ | ✓ |
| d09 | `∫ atan(x)/x dx, 0..1` | – |   | ✓ | – | – |
| d10 | `∫ log(x)/(x**2 + 1) dx, 0..oo` | ✓ |   | ✓ | ✓ | – |
| d11 | `∫ x*sin(x)/(cos(x)**2 + 1) dx, 0..pi` | – |   | – | – | – |
| d12 | `∫ x**4*(1 - x)**4/(x**2 + 1) dx, 0..1` | ✓ |   | ✓ | ✓ | ✓ |
| d13 | `∫ exp(-x)*log(x) dx, 0..oo` | ✓ |   | ✓ | ✓ | ✓ |
| d14 | `∫ log(x + 1)/(x**2 + 1) dx, 0..1` | ⏱ |   | ✓ | – | – |
| d15 | `∫ sin(x)**2/x**2 dx, 0..oo` | ✓ |   | ✓ | ✓ | – |
| d16 | `∫ x**(-2) dx, -1..1` | ✓ |   | ✓ | ✓ | – |
| d17 | `∫ sqrt(x)*exp(-x) dx, 0..oo` | ✓ |   | ✓ | ✓ | ✓ |
| d18 | `∫ 1/sqrt(x*(1 - x)) dx, 0..1` | ✓ |   | ✓ | ? | ✓ |
| s01 | `Σ n**(-2), n=1..oo` | ✓ |   | ✓ | ✓ | – |
| s02 | `Σ n**(-4), n=1..oo` | ✓ |   | ✓ | ✓ | – |
| s03 | `Σ (-1)**n/(2*n + 1), n=0..oo` | ✓ |   | ✓ | ✓ | – |
| s04 | `Σ 1/(n*(n + 1)), n=1..oo` | ✓ |   | ✓ | ✓ | ✓ |
| s05 | `Σ n/2**n, n=1..oo` | ✓ |   | ✓ | ✓ | ✓ |
| s06 | `Σ 1/(n**2 + 1), n=1..oo` | ✓ |   | ✓ | ✓ | – |
| s07 | `Σ (-1)**(n + 1)/n, n=1..oo` | ✓ |   | ✓ | ✓ | – |
| s08 | `Σ 1/factorial(n), n=0..oo` | ✓ |   | ✓ | ✓ | – |
| s09 | `Σ 1/(n*(n + 2)), n=1..oo` | ✓ |   | ✓ | ✓ | ✓ |
| s10 | `Σ 1/(4*n**2 - 1), n=1..oo` | ✓ |   | ✓ | ✓ | ✓ |
| s11 | `Σ n**2/3**n, n=1..oo` | ✓ |   | ✓ | ✓ | ✓ |
| s12 | `Σ 1/binomial(2*n, n), n=0..oo` | ✓ |   | ✓ | – | – |
| s13 | `Σ n**(-3), n=1..oo` | ✓ |   | ✓ | ✓ | – |
| f01 | `Σ k**3, k=1..n` | ✓ |   | ✓ | ✓ | ✓ |
| f02 | `Σ 2**k*k, k=1..n` | ✓ |   | ✓ | ✓ | ✓ |
| f03 | `Σ binomial(n, k)**2, k=0..n` | – |   | ✓ | – | – |
| f04 | `Σ 1/(k*(k + 1)), k=1..n` | ✓ |   | ✓ | ✓ | ✓ |
| f05 | `Σ 1/((2*k - 1)*(2*k + 1)), k=1..n` | ✓ |   | ✓ | ✓ | ✓ |
| l01 | `lim (sin(x) - x)/x**3, x→0` | ✓ |   | ✓ | ✓ | ✓ |
| l02 | `lim x*(pi/2 - atan(x)), x→oo` | ✓ |   | ✓ | ✓ | ✓ |
| l03 | `lim x**x, x→0⁺` | ✓ |   | ✓ | ✓ | ✓ |
| l04 | `lim sin(x)**(-2) - 1/x**2, x→0` | ✓ |   | ✓ | ✓ | ✓ |
| l05 | `lim x - sqrt(x**2 + x), x→oo` | ✓ |   | ✓ | ✓ | ✓ |
| l06 | `lim (-x + exp(x) - 1)/x**2, x→0` | ✓ |   | ✓ | ✓ | ✓ |
| l07 | `lim ((x + 1)/(x - 1))**x, x→oo` | ✓ |   | ✓ | ✓ | ✓ |
| l08 | `lim (tan(x) - sin(x))/x**3, x→0` | ✓ |   | ✓ | ✓ | ✓ |
| l09 | `lim x**(1/x), x→oo` | ✓ |   | ✓ | ✓ | ✓ |
| l10 | `lim ((x + 1)**(1/x) - E)/x, x→0` | ✓ |   | ✓ | ✓ | ✓ |
| l11 | `lim factorial(n)**(1/n)/n, n→oo` | ✓ |   | ✓ | ✓ | – |
| l12 | `lim (x**(1/3) - 1)/(sqrt(x) - 1), x→1` | ✓ |   | ✓ | ✓ | ✓ |
| l13 | `lim cos(x)**(x**(-2)), x→0` | ✓ |   | ✓ | ✓ | ✓ |
| l14 | `lim x**2*(1 - cos(1/x)), x→oo` | ✓ |   | ✓ | ✓ | ✓ |
| l15 | `lim gamma(x + 1/2)/(sqrt(x)*gamma(x)), x→oo` | ✓ |   | ✓ | ✓ | ✓ |
| l16 | `lim log(x)**2/sqrt(x), x→oo` | ✓ |   | ✓ | ✓ | ✓ |
| l17 | `lim x*log(x), x→0⁺` | ✓ |   | ✓ | ✓ | ✓ |
| l18 | `lim (1 + 1/x)**x, x→oo` | ✓ |   | ✓ | ✓ | ✓ |
| l19 | `lim (2**x + 3**x)**(1/x), x→oo` | ✓ |   | ✓ | ✓ | ✓ |
| l20 | `lim (sqrt(x + 1) - sqrt(1 - x))/x, x→0` | ✓ |   | ✓ | ✓ | ✓ |

## Number theory: integer factorization time

| number | SymPy `factorint` | PARI/GP `factor` |
|---|---|---|
| 2^128+1 | 3.32 s | 0.03 s |
| 50-digit semiprime | 31.59 s | 0.47 s |
