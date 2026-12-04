REPORT:

**The factorization holds. No size-13 counterexample exists for any integer \(k\ge1\).** Of the 4,439 dominance pairs at size 13, 101 have a row source, 1,199 non-row pairs reduce by the factorization, and the remaining 3,139 passed the all-\(k\) lattice certificate. Outside dominance the coordinate is zero. This supports Conjecture 1.5 but does not prove it in unrestricted size.

**Why the factorization holds.** Take \(X\) to have exactly \(r\) variables and write \(\lambda=(\alpha,\beta)\) after row \(r\). In horizontal-strip branching for \(P_\lambda(X+Y;q,t)\), the intermediate shape after the \(X\)-variables has at most \(r\) rows and is contained in \(\lambda\). Its unique possible shape of size \(|\alpha|\) is therefore \(\alpha\). Every subsequent strip lies in the tail. Its branching weight uses hook ratios only in rows meeting the strip, outside columns meeting it; deleting the fixed top rows changes none of those arms or legs. Hence
\[
[P_\lambda(X+Y;q,t)]_{\deg_X=|\alpha|}
=P_\alpha(X;q,t)P_\beta(Y;q,t).
\]
The same identity holds at \(q=0\). By dominance triangularity, only Hall–Littlewood indices attaining the same prefix sum contribute to this component. Comparing product-basis coefficients therefore factors the **monic** transition coordinate.

At such a cut, dominance gives \(\gamma_r\ge b=\lambda_r\). In \(r\) variables the first \(b\) full columns contribute \((x_1\cdots x_r)^b\) to both top shapes: each column is forced to contain \(1,\ldots,r\), and it meets every branching strip, so it adds no strip-weight factor. Cancelling this monomial gives the reduced top coordinate. The integral hooks outside the rectangle are exactly those of \(\bar\alpha\) and \(\beta\), leaving
\[
C_k(\lambda,\mu)=C_k(\bar\alpha,\bar\gamma)C_k(\beta,\delta)
\prod_{s\in(b^r)}[k\,\mathrm{arm}_\lambda(s)+\mathrm{leg}_\lambda(s)+1]_t.
\]
Thus a smallest counterexample must have \(\ell(\mu)>\ell(\lambda)\) and strict dominance at every proper prefix through \(\ell(\mu)-1\).

**Exact checks.** Integral horizontal-strip branching and triangular inversion of the Hall–Littlewood monomial matrix gave 10,203 bivariate \(F_{\lambda\mu}(q,t)\) entries through size 13, including the empty pair. The identity held before specialization at all 6,583 eligible cuts, including 2,738 at size 13. For example, \(\lambda=(4,2,2)\), \(\mu=(3,3,1,1)\), \(r=2\) gives two copies of \(((2),(1,1))\) and
\[
C_k=t^{2k}[2]_t^3[3k+3]_t[2k+3]_t[k+2]_t.
\]
At \(k=2\) its support is \([4,24]\), both endpoints are 1, and \([t^{14}]C_2=212\).

**All-\(k\) certificate.** For the 3,139 remaining pairs, all 51,487,980 directly checked small-\(k\) coefficients, 34,699,431 line differences, and 8,383,011 mixed quadrant differences were nonnegative. No negative Newton coefficient needed further investigation. The exterior was included: past all finite corrections, the ordinary binomial-layer sum has total degree at most 12 in \((k,d)\); its vanishing at 13 consecutive exterior degrees for each of 13 distinct sampled \(k\)'s forces it to vanish identically. For \(k>L=\max(0,\deg_t F-13)\), only the last layer can contribute a correction at \(d\ge Qk\), and all 101,045 resulting exterior offsets across the pairs were nonnegative. The 101 row pairs and all smaller coordinates needed by the 1,199 reductions also passed separate exact all-\(k\) checks.
