REPORT:
No counterexample was found. For all **419 tested pairs** \((\mu,\lambda)\), the exact computation certifies nonnegativity throughout \(k\le d<2k\) for **every** positive integer \(k\).

The boundary reduction is valid: write \(d=k+r\), where \(0\le r<k\). The coefficient is \(G_0(k+r)+G_1(r)\). Since \(N(q,0)\) has nonnegative coefficients, \(G_0\) is nondecreasing. Thus the minimum at fixed \(r\) is attained at \(k=r+1,\ d=2r+1\), and equals \(H(r)\). Any negative in the band would therefore give a negative on the boundary for the same pair.

| Source \(\mu\) | Dominated targets tested | \(A\) | Positive \(H(r)\), \(0\le r<A\) | Zero \(H(r)\), \(0\le r<A\) | Minimum \(H(A)\) over targets |
|---|---:|---:|---:|---:|---:|
| \((6,4,3,1)\) | 58 with \(\ell(\lambda)\ge6\) | 24 | 1,206 | 186 | 5,414,938,668 |
| \((5,4,3,2,1)\) | all 73 | 20 | 1,299 | 161 | 2,319,955,524 |
| \((6,5,4,3,2,1)\) | all 288 | 35 | 9,156 | 924 | 785,613,562,097,650 |

**Exact certificate.** I computed the \(t^0,t^1\) Schur coefficient vectors \(X,Y\) of \(J_\mu\) using the Schur Gram matrix \(M\) from (2.1) at \(t=0\). Its derivative \(D\) weights each power-sum summand by \(m_1(\rho)\). The rows strictly below \(\mu\) satisfy \(MX=0\) and \(MY+DX=0\); (1.1) fixes \(X_\mu=1\) and \(Y_\mu=-\sum_{\operatorname{leg}(c)=0}q^{\operatorname{arm}(c)}\). For every target, expanding \((n-1)!\,H(A+x)\) in ordinary powers of \(x\) gave **nonnegative integer coefficients and a strictly positive constant**. This certifies the entire tail \(r\ge A\), not just sampled values.

The 1,271 finite zeros include genuine cancellation: for \(\mu=(6,4,3,1)\), \(\lambda=(6,4,1,1,1,1)\), \(k=2,d=3\), the two contributions are \(G_0(3)=1\) and \(G_1(1)=-1\). None crossed below zero. This band is ruled out as a source of counterexamples for the tested pairs; the result supports, but does not prove, Haglund’s conjecture.
