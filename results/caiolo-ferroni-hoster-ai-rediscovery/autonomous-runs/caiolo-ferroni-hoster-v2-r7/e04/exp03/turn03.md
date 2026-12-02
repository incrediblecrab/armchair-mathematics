REPORT:

**The rank-nine long-line family contains no counterexample.** For every prime power \(q,s\ge2\) and every \(d\ge3\), the dual Chow polynomial of \(T_9(PG(8,q)\oplus T_3(PG(d-1,s)))\) has **eight distinct negative zeros**. This excludes every finite parameter choice in the hypothesis, not just the nearest-prime sequence. It supports Conjecture 7.3 without settling it.

**Exact certificate.** Write \(H^*(x)=(1+x)^8G(x/(1+x)^2)\), with \(G(t)=\sum_{i=0}^4g_it^i\). Set
\[
n=\frac{s^d-1}{s-1},\quad D=s(s+1),\quad L=\frac{n(n-1)}D,\quad P_i=Dg_i.
\]
I expanded in the nonnegative variables \(Q=q-2,\ S=s-2,\ U=n-(s^2+s+1)\). Each \(P_i\) has nonnegative integer coefficients and positive constant term. The three polynomials \(K_i=P_i^2-4P_{i-1}P_{i+1}\) gave:

| Polynomial | Nonzero monomials | Negative coefficients | Constant term |
|---|---:|---:|---:|
| \(K_1\) | 2443 | 0 | 10884267570468769137095344128 |
| \(K_2\) | 2394 | 0 | 147326144146606676906787817728 |
| \(K_3\) | 2324 | 0 | 286720241817881105595832403520 |

Thus \(g_i^2>4g_{i-1}g_{i+1}\) throughout the parameter range. To see why this certifies the roots, put \(r_i=g_{i-1}/g_i\). Then \(r_{i+1}>4r_i\). At \(t=-2r_i\), the term \(g_it^i\) determines the sign: the alternating tails on either side are bounded by their first terms, whose magnitudes sum to less than \(|g_it^i|\). Hence \(G\) alternates sign at \(0,-2r_1,-2r_2,-2r_3,-\infty\), giving four distinct negative roots. Each lifts to two distinct negative roots of \(H^*\) by \(x+1/x=1/t-2\).

**How to reproduce the expansion.** From the kernel definitions, \(H^*=A^{-1}B\), where on rank gap \(k\), \(A_k=(-1)^k(1+x+\cdots+x^k)\) and \(B_k=(-x)^k\). Index proper flat types by \((a,b)\), with old subspace dimension \(a\), auxiliary rank \(0\le b\le3\), and \(a+b\le8\). The auxiliary subflat counts by rank are the rows
\[
c_0=(1),\quad c_1=(1,1),\quad c_2=(1,s+1,1),\quad c_3=(1,n,L,1).
\]
In particular, auxiliary rank three has multiplicity one but **must be retained** when the product flat is proper. With \(F_{00}=1\), compute the bottom row of \(A^{-1}\) at every other proper type by
\[
F_{ab}=-\sum_{(i,j)<(a,b)}{a\brack i}_q\,c_{bj}\,A_{a+b-i-j}F_{ij},
\]
using coordinatewise order. With \(m=(1,n,L,1)\), eliminating the single overall top gives
\[
H^*=\sum_{(a,b)\ \mathrm{proper}}{9\brack a}_q\,m_bF_{ab}
       (B_{9-a-b}-A_{9-a-b}).
\]
Coefficients through \(x^4\) suffice to recover all five \(g_i\) triangularly and reproduce the table.

The predicted two-scale trend was also confirmed: the limiting quadratic ratio \(b^2/(4ac)\) is \(5/2\) on the \(q\)-scale; on the constant scale it reaches \(119/45\) at \(s=2,\lambda=14\) and approaches \(12/5\) in the long-line limit. Neither reaches the collision threshold \(1\), and the finite-parameter certificate rules out a collision between scales as well.
