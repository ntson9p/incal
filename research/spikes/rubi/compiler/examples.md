### rubi-1.1.1.2-1067: $\int \frac{\sqrt{1 + x}}{\sqrt{1 - x}}\,dx$

status: answered; final answer verified: numeric (under the recorded assumptions: numeric); 1.153 s

1. **rubi.1.1.1.2.19** (numeric)
     rule: `Int[(a_. + b_.*x_)^m_*(c_. + d_.*x_)^n_, x_Symbol] := (a + b*x)^(m + 1)*(c + d*x)^n/(b*(m + n + 1)) + n*(b*c + (-a*d))*Int[(a + b*x)^m*(c + d*x)^(n + (-1)), x]/(b*(m + n + 1)) /; FreeQ[{a, b, c, d}, x] && NeQ[b*c + (-a*d), 0] && GtQ[n, 0] && NeQ[m + n + 1, 0] && !(IGtQ[m, 0] && (!IntegerQ[n] || GtQ[m, 0] && LtQ[m + (-n), 0])) && !ILtQ[m + n + 2, 0] && IntLinearQ[a, b, c, d, m, n, x]`
     $$\int \frac{\sqrt{1 + x}}{\sqrt{1 - x}}\,dx = \int \frac{1}{\sqrt{1 - x}\sqrt{1 + x}}\,dx - \sqrt{1 - x}\sqrt{1 + x}$$

2. **rubi.1.1.1.2.8** (numeric)
     rule: `Int[(a_ + b_.*x_)^m_.*(c_ + d_.*x_)^m_., x_Symbol] := Int[(a*c + b*d*x^2)^m, x] /; FreeQ[{a, b, c, d, m}, x] && EqQ[b*c + a*d, 0] && (IntegerQ[m] || GtQ[a, 0] && GtQ[c, 0])`
     $$\int \frac{1}{\sqrt{1 - x}\sqrt{1 + x}}\,dx = \int \frac{1}{\sqrt{1 - x^{2}}}\,dx$$

3. **rubi.1.1.2.1.17** (numeric)
     rule: `Int[1/Sqrt[a_ + b_.*x_^2], x_Symbol] := ArcSin[Rt[-b, 2]*x/Sqrt[a]]/Rt[-b, 2] /; FreeQ[{a, b}, x] && GtQ[a, 0] && NegQ[b]`
     $$\int \frac{1}{\sqrt{1 - x^{2}}}\,dx = \arcsin x$$

**Answer:** $\arcsin x - \sqrt{1 - x}\sqrt{1 + x}$

### rubi-1.1.1.2-0393: $\int \frac{x}{(a + bx)^{\frac{1}{3}}}\,dx$

status: answered; final answer verified: numeric (under the recorded assumptions: numeric); 0.147 s

1. **rubi.1.1.1.2.12** (numeric)
     rule: `Int[(a_. + b_.*x_)^m_.*(c_. + d_.*x_)^n_., x_Symbol] := Int[ExpandIntegrand[(a + b*x)^m*(c + d*x)^n, x], x] /; FreeQ[{a, b, c, d, n}, x] && NeQ[b*c + (-a*d), 0] && IGtQ[m, 0] && (!IntegerQ[n] || EqQ[c, 0] && LeQ[7*m + 4*n + 4, 0] || LtQ[9*m + 5*(n + 1), 0] || GtQ[m + n + 2, 0])`
     $$\int \frac{x}{(a + bx)^{\frac{1}{3}}}\,dx = \int \left(\frac{(a + bx)^{\frac{2}{3}}}{b} - \frac{a}{b(a + bx)^{\frac{1}{3}}}\right)\,dx$$

2. **rubi.9.1.13** (numeric)
     rule: `Int[u_, x_Symbol] := IntSum[u, x] /; SumQ[u]`
     $$\int \left(\frac{(a + bx)^{\frac{2}{3}}}{b} - \frac{a}{b(a + bx)^{\frac{1}{3}}}\right)\,dx = \int \left(-\frac{a}{b(a + bx)^{\frac{1}{3}}}\right)\,dx + \int \frac{(a + bx)^{\frac{2}{3}}}{b}\,dx$$

3. **rubi.9.1.10** (numeric)
     rule: `Int[-u_, x_Symbol] := Identity[-1]*Int[u, x]`
     $$\int \left(-\frac{a}{b(a + bx)^{\frac{1}{3}}}\right)\,dx = -\int \frac{a}{b(a + bx)^{\frac{1}{3}}}\,dx$$

4. **rubi.9.1.12** (numeric)
     rule: `Int[a_*u_, x_Symbol] := a*Int[u, x] /; FreeQ[a, x] && !MatchQ[u, b_*v_ /; FreeQ[b, x]]`
     $$\int \frac{a}{b(a + bx)^{\frac{1}{3}}}\,dx = \frac{a\int \frac{1}{(a + bx)^{\frac{1}{3}}}\,dx}{b}$$

5. **rubi.1.1.1.1.4** (numeric)
     rule: `Int[(a_. + b_.*x_)^m_, x_Symbol] := (a + b*x)^(m + 1)/(b*(m + 1)) /; FreeQ[{a, b, m}, x] && NeQ[m, -1]`
     $$\int \frac{1}{(a + bx)^{\frac{1}{3}}}\,dx = \frac{3(a + bx)^{\frac{2}{3}}}{2b}$$

6. **rubi.9.1.12** (numeric)
     rule: `Int[a_*u_, x_Symbol] := a*Int[u, x] /; FreeQ[a, x] && !MatchQ[u, b_*v_ /; FreeQ[b, x]]`
     $$\int \frac{(a + bx)^{\frac{2}{3}}}{b}\,dx = \frac{\int (a + bx)^{\frac{2}{3}}\,dx}{b}$$

7. **rubi.1.1.1.1.4** (numeric)
     rule: `Int[(a_. + b_.*x_)^m_, x_Symbol] := (a + b*x)^(m + 1)/(b*(m + 1)) /; FreeQ[{a, b, m}, x] && NeQ[m, -1]`
     $$\int (a + bx)^{\frac{2}{3}}\,dx = \frac{3(a + bx)^{\frac{5}{3}}}{5b}$$

**Answer:** $\frac{3(a + bx)^{\frac{5}{3}}}{5b^{2}} - \frac{3a(a + bx)^{\frac{2}{3}}}{2b^{2}}$

### rubi-1.1.1.3-0197: $\int \frac{(c + kx)^{3}}{x^{3}(a + bx)}\,dx$

status: answered; final answer verified: numeric (under the recorded assumptions: numeric); 0.252 s

1. **rubi.1.1.1.3.17** (numeric)
     rule: `Int[(a_. + b_.*x_)^m_.*(c_. + d_.*x_)^n_.*(e_. + f_.*x_)^p_., x_Symbol] := Int[ExpandIntegrand[(a + b*x)^m*(c + d*x)^n*(e + f*x)^p, x], x] /; FreeQ[{a, b, c, d, e, f, p}, x] && IntegersQ[m, n] && (IntegerQ[p] || GtQ[m, 0] && GeQ[n, -1])`
     $$\int \frac{(c + kx)^{3}}{x^{3}(a + bx)}\,dx = \int \left(\frac{\frac{b^{2}c^{3}}{a^{3}} + \frac{3ck^{2}}{a} - \frac{3bkc^{2}}{a^{2}}}{x} + \frac{-\frac{bc^{3}}{a^{2}} + \frac{3kc^{2}}{a}}{x^{2}} + \frac{c^{3}}{ax^{3}} - \frac{b^{3}\left(c^{3} - \frac{a^{3}k^{3}}{b^{3}} - \frac{3akc^{2}}{b} + \frac{3ca^{2}k^{2}}{b^{2}}\right)}{a^{3}(a + bx)}\right)\,dx$$

2. **rubi.9.1.13** (numeric)
     rule: `Int[u_, x_Symbol] := IntSum[u, x] /; SumQ[u]`
     $$\int \left(\frac{\frac{b^{2}c^{3}}{a^{3}} + \frac{3ck^{2}}{a} - \frac{3bkc^{2}}{a^{2}}}{x} + \frac{-\frac{bc^{3}}{a^{2}} + \frac{3kc^{2}}{a}}{x^{2}} + \frac{c^{3}}{ax^{3}} - \frac{b^{3}\left(c^{3} - \frac{a^{3}k^{3}}{b^{3}} - \frac{3akc^{2}}{b} + \frac{3ca^{2}k^{2}}{b^{2}}\right)}{a^{3}(a + bx)}\right)\,dx = \int \left(-\frac{b^{3}\left(c^{3} - \frac{a^{3}k^{3}}{b^{3}} - \frac{3akc^{2}}{b} + \frac{3ca^{2}k^{2}}{b^{2}}\right)}{a^{3}(a + bx)}\right)\,dx + \int \frac{c^{3}}{ax^{3}}\,dx + \int \frac{\frac{b^{2}c^{3}}{a^{3}} + \frac{3ck^{2}}{a} - \frac{3bkc^{2}}{a^{2}}}{x}\,dx + \int \frac{-\frac{bc^{3}}{a^{2}} + \frac{3kc^{2}}{a}}{x^{2}}\,dx$$

3. **rubi.9.1.10** (numeric)
     rule: `Int[-u_, x_Symbol] := Identity[-1]*Int[u, x]`
     $$\int \left(-\frac{b^{3}\left(c^{3} - \frac{a^{3}k^{3}}{b^{3}} - \frac{3akc^{2}}{b} + \frac{3ca^{2}k^{2}}{b^{2}}\right)}{a^{3}(a + bx)}\right)\,dx = -\int \frac{b^{3}\left(c^{3} - \frac{a^{3}k^{3}}{b^{3}} - \frac{3akc^{2}}{b} + \frac{3ca^{2}k^{2}}{b^{2}}\right)}{a^{3}(a + bx)}\,dx$$

4. **rubi.9.1.12** (numeric)
     rule: `Int[a_*u_, x_Symbol] := a*Int[u, x] /; FreeQ[a, x] && !MatchQ[u, b_*v_ /; FreeQ[b, x]]`
     $$\int \frac{b^{3}\left(c^{3} - \frac{a^{3}k^{3}}{b^{3}} - \frac{3akc^{2}}{b} + \frac{3ca^{2}k^{2}}{b^{2}}\right)}{a^{3}(a + bx)}\,dx = \frac{b^{3}\left(\int \frac{1}{a + bx}\,dx\right)\left(c^{3} - \frac{a^{3}k^{3}}{b^{3}} - \frac{3akc^{2}}{b} + \frac{3ca^{2}k^{2}}{b^{2}}\right)}{a^{3}}$$

5. **rubi.1.1.1.1.3** (numeric)
     rule: `Int[1/(a_ + b_.*x_), x_Symbol] := Log[RemoveContent[a + b*x, x]]/b /; FreeQ[{a, b}, x]`
     $$\int \frac{1}{a + bx}\,dx = \frac{\ln \left|a + bx\right|}{b}$$

6. **rubi.9.1.12** (numeric)
     rule: `Int[a_*u_, x_Symbol] := a*Int[u, x] /; FreeQ[a, x] && !MatchQ[u, b_*v_ /; FreeQ[b, x]]`
     $$\int \frac{c^{3}}{ax^{3}}\,dx = \frac{c^{3}\int \frac{1}{x^{3}}\,dx}{a}$$

7. **rubi.1.1.1.1.2** (numeric)
     rule: `Int[x_^m_., x_Symbol] := x^(m + 1)/(m + 1) /; FreeQ[m, x] && NeQ[m, -1]`
     $$\int \frac{1}{x^{3}}\,dx = -\frac{1}{2x^{2}}$$

8. **rubi.9.1.12** (numeric)
     rule: `Int[a_*u_, x_Symbol] := a*Int[u, x] /; FreeQ[a, x] && !MatchQ[u, b_*v_ /; FreeQ[b, x]]`
     $$\int \frac{\frac{b^{2}c^{3}}{a^{3}} + \frac{3ck^{2}}{a} - \frac{3bkc^{2}}{a^{2}}}{x}\,dx = \left(\int \frac{1}{x}\,dx\right)\left(\frac{b^{2}c^{3}}{a^{3}} + \frac{3ck^{2}}{a} - \frac{3bkc^{2}}{a^{2}}\right)$$

9. **rubi.1.1.1.1.1** (numeric)
     rule: `Int[1/x_, x_Symbol] := Log[x]`
     $$\int \frac{1}{x}\,dx = \ln \left|x\right|$$

10. **rubi.9.1.12** (numeric)
     rule: `Int[a_*u_, x_Symbol] := a*Int[u, x] /; FreeQ[a, x] && !MatchQ[u, b_*v_ /; FreeQ[b, x]]`
     $$\int \frac{-\frac{bc^{3}}{a^{2}} + \frac{3kc^{2}}{a}}{x^{2}}\,dx = \left(\int \frac{1}{x^{2}}\,dx\right)\left(-\frac{bc^{3}}{a^{2}} + \frac{3kc^{2}}{a}\right)$$

11. **rubi.1.1.1.1.2** (numeric)
     rule: `Int[x_^m_., x_Symbol] := x^(m + 1)/(m + 1) /; FreeQ[m, x] && NeQ[m, -1]`
     $$\int \frac{1}{x^{2}}\,dx = -\frac{1}{x}$$

**Answer:** $\ln(\left|x\right|)\left(\frac{b^{2}c^{3}}{a^{3}} + \frac{3ck^{2}}{a} - \frac{3bkc^{2}}{a^{2}}\right) - \frac{-\frac{bc^{3}}{a^{2}} + \frac{3kc^{2}}{a}}{x} - \frac{c^{3}}{2ax^{2}} - \frac{b^{2}\ln(\left|a + bx\right|)\left(c^{3} - \frac{a^{3}k^{3}}{b^{3}} - \frac{3akc^{2}}{b} + \frac{3ca^{2}k^{2}}{b^{2}}\right)}{a^{3}}$

### rubi-1.1.1.2-1533: $\int \frac{1}{\sqrt{-2 + bx}\sqrt{2 + bx}}\,dx$

status: answered; final answer verified: failed (under the recorded assumptions: failed); 0.021 s

1. **rubi.1.1.1.2.21** (failed)
     rule: `Int[1/(Sqrt[a_ + b_.*x_]*Sqrt[c_ + d_.*x_]), x_Symbol] := ArcCosh[b*x/a]/b /; FreeQ[{a, b, c, d}, x] && EqQ[a + c, 0] && EqQ[b + (-d), 0] && GtQ[a, 0]`
     $$\int \frac{1}{\sqrt{-2 + bx}\sqrt{2 + bx}}\,dx = \frac{\operatorname{arcosh}\left(\frac{bx}{2}\right)}{b}$$

**Answer:** $\frac{\operatorname{arcosh}\left(\frac{bx}{2}\right)}{b}$

