REPORT:

**F20 is ruled out.** For every prime power \(q\) and all \(a,b\ge3\), the projective nested-cap matroid has **five distinct negative dual Chow zeros**. This includes every unbalanced ray, not just the equal-growth diagonal. It supports Conjecture 7.3 for this family only.

I used the Gaussian upward-step multiplicities and Propositions 4.6–4.7 to compute the first three coefficients of \(H^*(x)\) exactly; palindromicity determines the rest. Set \(E=(q-1)^2(q^2-1)(q^3-1)\) and write
\[
E H^*(x)=(1+x)^5G\!\left(\frac{x}{(1+x)^2}\right),
\qquad G(t)=g_0+g_1t+g_2t^2.
\]
The following are exact ordinary-monomial coefficient counts in the three nonnegative variables \(q-2,\ q^{a-3}-1,\ q^{b-3}-1\):

| Polynomial | Nonzero coefficients | Smallest nonzero coefficient | Constant term |
|---|---:|---:|---:|
| \(G(0)\) | 1188 | 1 | 1,629,487,104 |
| \(G(-q)\) | 1116 | 2 | 3,378,827,424 |
| \(-9G(-q/3)\) | 1152 | 12 | 15,494,072,160 |

Thus \(G\) has one root in \((-q,-q/3)\) and one in \((-q/3,0)\). For each such root \(t\), the equation \(x/(1+x)^2=t\) gives two distinct negative reciprocal roots. The fifth root is \(-1\).

The normalized discriminant \((g_1^2-4g_0g_2)/g_1^2\) is **strictly greater than \(1/4\)** throughout the family: all 7502 nonzero shifted coefficients of \(3g_1^2-16g_0g_2\) are positive, including its constant term. The bound is sharp in the limit \(q\to\infty\) with \(a=b=3\). At the smallest parameters \(q=2,\ a=b=3\), the exact polynomial is
\[
77{,}594{,}624(1+x^5)+767{,}839{,}744(x+x^4)+2{,}126{,}304{,}904(x^2+x^3).
\]
