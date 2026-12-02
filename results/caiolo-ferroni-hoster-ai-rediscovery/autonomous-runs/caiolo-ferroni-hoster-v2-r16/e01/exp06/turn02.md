REPORT:

**Neither deleted-point construction yields a counterexample.** The exact discriminant is strictly positive throughout \(q_i\ge2\) for both families. Thus, for every admissible choice of the preceding field orders, the last field order has no negative-discriminant interval.

Write \(H^*(x)=(1+x)^{r-1}C\!\left(x/(1+x)^2\right)\). The certificate is the coefficient expansion of \(D=\operatorname{disc}(C)\) in the shifted variables \(q_i-2\):

| Page dimensions | Rank / flat types | \(C(t)\) at all \(q_i=2\) | Multidegree of \(D\) | Coefficients of \(D\) | \(D\) at all \(q_i=2\) |
|---|---:|---|---|---|---:|
| \((3,4)\) | 6 / 23 | \(496+7760t+9657t^2\) | \((6,12)\) | All 91 positive; minimum 24 | 41,058,112 |
| \((3,3,3)\) | 7 / 53 | \(504+20541t+71658t^2+17388t^3\) | \((12,12,12)\) | All 2,197 positive; minimum 277,428 | 1,052,085,272,083,924,500 |

To compute \(H^*\) from the definitions, set \(A=(\zeta^{\mathrm{rev}})^{\mathrm{sgn}}\) and \(B=\zeta^{\mathrm{sgn}}\). The dual kernel is \(A^{-1}B\), so \(H^*=FA\), where \(F=((B-xA)/(1-x))^{-1}\). I used triangular inversion with the stated lower-flat counts \(Z\): for rank difference \(d\), the entry being inverted is \(Z(-1)^d(1+x+\cdots+x^d)\). All arithmetic was over \(\mathbb Z[q_1-2,\ldots,q_m-2]\).

Every coefficient of \(C(t)\) is also strictly positive throughout \(q_i\ge2\). Since \(C\) is quadratic or cubic, \(D>0\) gives distinct real roots, and positivity makes them all negative. Each such root \(t\) gives two negative reciprocal roots of \(H^*\), since they solve \(x^2+(2-1/t)x+1=0\); rank six has the additional root \(-1\). This excludes both entire families, not just sampled orders, but leaves Conjecture 7.3 open in general.
