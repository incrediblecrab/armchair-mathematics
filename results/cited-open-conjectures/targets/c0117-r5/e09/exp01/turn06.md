REPORT: No counterexample. Combining the endpoint test, exact convolution of every residual case for \(3\le m\le21\), and the previously certified regions proves \(D\ge0\) for **every \(m\le21\), every \(n\ge m\), and every degree**. The endpoint argument also proves \(D\ge0\) whenever \(d\ge3m-4\), for arbitrary \(m\ge3\). A counterexample therefore requires **\(m\ge22\) and \(7\le d\le3m-5\)**, in addition to the prior restrictions.

**Exact computation.** After skipping the certified regions, \(m=3,\ldots,12\) had no residuals. For \(m=13,\ldots,21\), the respective residual counts were
\[
157,\ 702,\ 2003,\ 4647,\ 10159,\ 21736,\ 45763,\ 95515,\ 198487.
\]
All **379,169 full coefficients were strictly positive**. I used RSK tableau counts for the short rows and integer coefficient extraction from Gessel’s determinant for the long rows, then subtracted the two convolutions. The largest residual \(n\) grew from \(329\) at \(m=13\) to \(86{,}746\) at \(m=21\). At \(m=21\), the minimum of \(\lfloor10^9D/R\rfloor\) was \(20{,}133{,}934{,}766\), attained at \((n,d)=(193,11)\).

**Why the search is finite.** Write \(S=A(m-1,j)\), \(T=A(m-1,j-1)\), \(C=A(m,j)\), and \(k=d-j\). Appending a rank preserves LIS length precisely for ranks \(1,\ldots,a\), so a long permutation contributes \(aS+(n+1-a)T-C\). At \(j=1,m\) this is respectively \(a-1,n-a\). For \(2\le j<m\), both \(S,T>0\). Since \(k\le a\le n\), a negative endpoint is possible exactly when
\[
k\le K=\left\lfloor\frac{C-T-1}{S}\right\rfloor,\qquad
n\le\max\!\left(K,\ k-1+\left\lfloor\frac{C-kS-1}{T}\right\rfloor\right)
\]
for feasible \(k,n\). These inclusive integer bounds generated the residuals.

Deleting a marked entry outside a chosen LIS gives \((m-j)C\le m^2S\): the standardized result, deleted position, and rank recover the marked permutation. This already certifies \(d\ge m^2+m-1\). The sharper cutoff follows from **\(C-T\le(2m-3)S\)**. Indeed, for each size-\(m\), width-\(j\) shape let \(f\) count its standard tableaux and \(b\) those with largest entry below the first row. Then \(C-T=2\sum fb-\sum b^2\). Young branching gives \(\sum fb\le(m-1)S\): for each predecessor \(\mu\) of width \(j\), the successor dimensions sum to \(m f_\mu\), and the excluded first-row successor contributes at least \(f_\mu\). Also \(\sum b^2\ge S\), by extending each \(\mu\) with a new bottom row. Thus \(K\le2m-4\), so a negative endpoint requires \(d=j+k\le3m-5\). This is sharp **for the endpoint test**, not for \(D\): at \(m\ge4,\ n=2m-4,\ d=3m-5\), the increasing long permutation contributes \(-1\), but the full coefficient is \(2(m-3)>0\).

**Partial rows.** Through \(n=116{,}991\), all 340,912 residuals for \(m=22\) and all 416,243 for \(m=23\) were strictly positive. The only uncomputed residual intervals for those rows start at \(n=116{,}992\); their inclusive upper endpoints are:

| \(m\) | \(d=7\) | \(d=8\) | \(d=9\) |
|---:|---:|---:|---:|
| 22 | 177,424 | 127,511 | none |
| 23 | 364,082 | 263,237 | 162,393 |

The hypothesis succeeds as an all-\(n\) exclusion for fixed short rows. Its limitation is the rapid growth of the low-degree residual intervals, not an observed negative coefficient.
