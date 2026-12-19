REPORT:

No counterexample was found. For **every** \(12\le n\le17\), every \(\lambda\vdash n\) with \(1\le n-\ell(\lambda)\le4\), and every \(\mu\vdash n\) that is neither a hook nor a two-column shape, the exact computation certified \(C_d(\mu,\lambda)\ge0\) coefficientwise **for all integers \(d\ge1\)**. Of the 9,834 pairs, 495 had identically zero Schur numerator; the other 9,339 passed the all-\(d\) certificate. The paper already covers the omitted shapes. All-\(d\) checks also passed for eight corner-rich shapes at \(n=18\) and for the staircase with the excess size added to its first row at each \(19\le n\le30\).

Zero diagonals were not discarded. For example, take \(\mu=(5,4,2,1)\), \(\lambda=(3,2,2,1^5)\), and \(d=1\). The hook product vanishes, but \(C_1(\mu,\lambda)\) has support from degree \(-18\) through \(0\). Its coefficients from degree \(-18\) through \(-9\) are
\[
1,\ 13,\ 87,\ 392,\ 1308,\ 3379,\ 6929,\ 11458,\ 15435,\ 17036,
\]
and the rest follow by symmetry. The extraction was independently cross-checked against Gram–Schmidt from (2.1) at \(q=2,t=3\) for 1,353 pairs through \(n=10\).

**An infinite family was also excluded:** \(\mu=(a,3,2,1)\) for every \(a\ge7\), all eleven allowed first-column remainders \(\eta\), and every \(d\ge1\). To obtain the certificate, put \(z=a-7\). The skew-strip extraction, after removing \(\prod_{j=1}^{a-5}(q^j-t)\) and cancelling before specialization, gave degree at most four in \(U=q^z\), with denominator independent of \(U\). Thus the normalized residual
\[
G_z=\frac{q^{d(a+16)}C_d(\mu,\lambda)}
          {\prod_{j=1}^{a-5}[j+d]_q}
\]
has the exact Newton expansion \(G_z=\sum_{i=0}^4 {z\brack i}_q B_i\), where \(B_i=(\prod_{r=0}^{i-1}(E-q^r)G)_0\) and \(E\) increments \(z\) with \(\eta\) fixed. All **55** auxiliary polynomials \(B_i\) were certified coefficientwise nonnegative for every \(d\). After division by \((1-q)^{11}\), their coefficient formulas are piecewise polynomials of total degree at most ten; the finite initial ranges were checked directly and every required forward difference on the unbounded regions was nonnegative.

Many removable corners produced competing terms, but not a negative final coefficient. This search direction looks unpromising as a source of counterexamples; the evidence favors Wilson’s conjecture without proving it in general.
