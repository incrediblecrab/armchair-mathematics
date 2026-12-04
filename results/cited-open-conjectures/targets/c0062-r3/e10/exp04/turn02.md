REPORT:

No counterexample. Across all **67 requested non-control cases**, exact division produced polynomials in \(\mathbb Z[t]\). Of the 78,658 coefficients checked from degree \(0\) through \(U=kQ(\lambda)+n(\mu)\), **60,262 were positive and 18,396 were zero**. Every zero occurred below the support; every support was an interval \([L,U]\) with both endpoint coefficients equal to \(1\).

| Source \(\lambda\) | Target \(\mu=(p,s,1^b)\) | Cases | Observed \(L/k\) |
|---|---|---:|---:|
| \((m+1,m,2^{m-2})\) | \(p=s=m,\ b=2m-3\) | 24 | \(m-1\) |
| \((2m,2m,m,m)\) | \(p=s=2m-r,\ b=2m+2r,\ r=1,2\) | 28 | \(m(m-1)+r(r+1)\) |
| \((2m,2m,m,m)\) | \(p=2m-1,\ s=2,\ b=4m-1\) | 15 | \(3m^2-4m+2\) |

I summed the two horizontal-strip branching weights with residual evaluation \((-u)^{|\nu|}t^{kQ(\nu)}\). For letter degrees \((a,c)\), set \(H=a-p\) and \(D=\max(0,s-c)\). The kernel contributed zero for \(H<D\), \(t^H\) for \(D=0\) and \(H\ge0\), and \(t^H-t^{D-1}\) otherwise. After summation, every remaining binomial denominator divided with zero remainder. All 14 separate \(r=0\) controls matched the equal-prefix product coefficient by coefficient.

For a reproducible interior value, \(\lambda=(6,5,2,2,2)\), \(\mu=(5,5,1^7)\), \(k=5\) gave support \([20,180]\) and normalized coefficient \([t^{100}]=1{,}776{,}564{,}038{,}729\). The signed kernel did not yield a negative coefficient: these families are exhausted at the specified parameters, and the evidence favors Conjecture 1.5 without proving it.
