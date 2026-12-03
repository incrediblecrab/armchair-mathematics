REPORT:

**All eight families are excluded for every integer \(r\ge2\).** At \(i=\lfloor(r+10)/2\rfloor-6\), every gamma polynomial \(G(v)=g_0+g_1v+g_2v^2+g_3v^3\) has degree three and strictly positive discriminant. The proposed intermediate-block failure does not occur.

| Parity of \(r\) | Directly checked | Remaining parameters | Degree of \(g_3\) in \(n\) | Degree of \(\operatorname{disc}(G)\) in \(n\) |
|---|---:|---|---:|---:|
| Even | 72 rows, \(2\le r\le18\) | \(r=20+2n\) | 16 | 64 |
| Odd | 80 rows, \(3\le r\le21\) | \(r=23+2n\) | 19 | 76 |

For each of the 16 parity-specific tails, I computed the parameter polynomials by binomial expansion of the truncated insertion columns, without interpolation. **Every monomial coefficient of both \(g_3(n)\) and \(\operatorname{disc}(G)(n)\) was strictly positive.** Thus neither a degree drop nor a discriminant sign change is possible for \(n\ge0\); exact real-root isolation also found no nonnegative root of either polynomial.

The smallest discriminant among the 152 directly checked rows was \(43{,}610{,}564{,}459{,}486{,}564\), at \((2,3,3,1,4)\), \(i=0\). Its gamma coefficients are \((1,3359,68050,50024)\), and its row coefficients in ascending order are \((1,3365,81501,206298,81501,3365,1)\).

Positive discriminant gives three distinct real gamma zeros. Since the gamma coefficients are nonnegative, none is positive. Each zero \(-w<0\) lifts to two negative row zeros via \(wt^2+(2w+1)t+w=0\), and a zero at \(v=0\) lifts to \(t=0\). This proves real-rootedness for the specified rows, not for the conjecture in general.
