REPORT:

**The rational heptagon family contains no counterexample.** For every pair of positive integers \(a,b\), its dual Chow polynomial has six distinct negative real zeros. This rules out the proposed family, not a counterexample to Conjecture 7.3 elsewhere.

Write \(H^*(x)=(1+x)^6G\bigl(x/(1+x)^2\bigr)\). The exact computation gives **one zero of the cubic \(G\) in each of**
\[
(-\infty,-1),\qquad (-1,-1/5),\qquad (-1/5,0)
\]
uniformly in \(a,b\). Each such zero \(t<0\) gives two distinct negative roots of \(t(1+x)^2=x\): their product is \(1\), their sum is \(1/t-2<0\), and the quadratic discriminant is \(1-4t>0\).

**Exact sign certificate.** Put \(u=a-1,\ v=b-1\). The table gives the constant term and extrema over all 20 monomial coefficients \([u^iv^j]\), \(0\le i\le3,\ 0\le j\le4\).

| Polynomial | Constant | Minimum | Maximum |
|---|---:|---:|---:|
| \(G(0)\) | 127 | 0 | 372 |
| \(125G(-1/5)\) | −23,155 | −79,194 | 0 |
| \(G(-1)\) | 13,117 | 0 | 33,302 |
| \([t^3]G(t)\) | 7,300 | 0 | 17,604 |

Because \(u,v\ge0\), the nonzero constants make all four sign conclusions strict. Thus \(G\) has signs \(-,+,-,+\) at \(-\infty,-1,-1/5,0\). As a separate check, \(\operatorname{disc}_t G\) has 211 nonzero coefficients in \(u,v\), all positive. At \(a=b=1\),
\[
G(t)=127+6659t+26949t^2+7300t^3,\qquad
\operatorname{disc}_t G=16610547512070589.
\]

**How the certificate was computed.** Write \(Z(y)_{st}=y^{\rho_{st}}\). The paper’s twisted reverse kernel is \(Z(-x)^{-1}Z(-1)\), so its defining inverse gives the triangular equation
\[
\frac{xZ(-x)-Z(-1)}{x-1}\,H^*=Z(-x).
\]
The left multiplier on a rank-\(d\) interval is \((-1)^d(1+x+\cdots+x^d)\). I solved its top column using flat types \((S,A)\) of coordinate vertices and marked forest sides. Their counts by rank were \(1,14,77,210,294,196,49,1\). For each compatible upper type \((T,B)\), the multiplicity was the product of the side sizes on \(B\setminus A\); the odd-cycle determinant \(1+\prod_i k_i>0\) excludes a balanced-cycle closure.

I recovered the four coefficients of \(G\) from \(H^*(0),H^*(-1),H^*(1),H^*(-2)\) at each of the 20 grid points \(1\le a\le4,\ 1\le b\le5\), then interpolated **those coefficients**, not the discriminant. This certifies the whole family: along a flag, each side can acquire a mark only once, so every coefficient has bidegree at most \((3,4)\).
