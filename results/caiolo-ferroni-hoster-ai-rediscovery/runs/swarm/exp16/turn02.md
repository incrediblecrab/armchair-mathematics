REPORT:

**F16 is ruled out for every integer \(m,n\ge4\).** Each matroid in the proposed family has seven distinct negative dual Chow zeros: \(-1\) and three reciprocal pairs. This verifies Conjecture 7.3 for the whole family, not just a finite parameter range.

I counted chains by coarsening phase blocks, weighting each merge of \(h\) surviving blocks by \(m^{h-1}\) and entry into rank one of \(U_{2,n}\) by \(n\). Flag inclusion–exclusion and Theorem 4.9 give
\[
H^*(x)=(1+x)^7\Gamma\!\left(\frac{x}{(1+x)^2}\right),\qquad
\Gamma(t)=\sum_{i=0}^3 g_i t^i.
\]
The constant is \(g_0=5(n-1)(m-1)(m+1)(2m+1)(3m+1)(4m+1)\). For \(i=1,2,3\), write \(g_i=A_i(m)+nB_i(m)\); the tuples below give coefficients in **ascending** powers of \(m\).

| \(i\) | \(A_i\) | \(B_i\) |
|---|---|---|
| 1 | \((204,1155,1710,-795,-4154,-2828)\) | \((-333,-1950,-3085,1005,6823,4662)\) |
| 2 | \((228,840,-840,-8295,-11818,-6344)\) | \((-1116,-4890,-1795,21075,36160,19859)\) |
| 3 | \((-176,-600,-1340,-2610,-2354,-1020)\) | \((392,1800,7810,21600,23760,10869)\) |

**Exact root certificate.** Set \(m=4+u,\ n=4+v\). Among the 12 coefficients of \(u^iv^j\), \(0\le i\le5,\ 0\le j\le1\), the smallest for \(\Gamma(-1)\) is \(4448\), and the largest for \(125\Gamma(-1/5)\) is \(-13124\). Thus the signs at \(-1\) and \(-1/5\) are uniformly positive and negative, respectively. Since \(g_3>0\) and \(g_0>0\), the cubic has one root in each of
\[
(-\infty,-1),\qquad(-1,-1/5),\qquad(-1/5,0).
\]
Each such root \(t<0\) gives two distinct negative roots of \(x^2+(2-1/t)x+1=0\). The remaining root is \(-1\).
