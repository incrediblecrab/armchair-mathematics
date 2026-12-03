REPORT:

The proposed negative band is ruled out for all six specified solid minors. **All 3,782 monomial coefficients were strictly positive.** This favors Conjecture 8.1 but does not establish it for other minors.

Using \(c_n(t)=\prod_{h=1}^n(h+(n+1-h)t)\) from (8.1), I computed \(D(t)=\det[c_{s+i+j}(t)]_{0\le i,j<r}\). At \(x=1/8,1/2,1\), all 270 nonempty principal minors of the 18 cubic moment matrices \(W\) were strictly positive. That screen alone was inconclusive.

For each \((r,s)\), I then recovered every \(d_k=[t^k]D(t)\) by exact interpolation at \(0,1,\ldots,S\), where \(S=r(s+r-1)\). By homogeneity, \(d_k\) is exactly the coefficient of \(a^{S-k}b^k\) in the original minor.

| \(r\) | \(s\) | \(S\) | Strictly positive coefficients |
|---:|---:|---:|---:|
| 12 | 17 | 336 | 337 of 337 |
| 12 | 21 | 384 | 385 of 385 |
| 16 | 21 | 576 | 577 of 577 |
| 16 | 25 | 640 | 641 of 641 |
| 20 | 25 | 880 | 881 of 881 |
| 20 | 29 | 960 | 961 of 961 |

Every coefficient list was symmetric and strictly increasing from \(d_0\) to \(d_{S/2}\). In each case both endpoints equaled \(\prod_{j=0}^{r-1}j!(s+j)!\), and the interpolated polynomial at \(t=-2\) matched an independently computed exact determinant.
