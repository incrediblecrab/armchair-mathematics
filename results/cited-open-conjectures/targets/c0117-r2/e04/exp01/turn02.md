REPORT:

**Every deficit \(2\le r\le32\) is fully certified.** For every \(2\le m\le n\), at degree \(d=m+n-r\), the difference \(D=[x^d](P_{m-1}P_{n+1}-P_mP_n)\) is strictly positive when \(d>2\) and zero when \(d\le2\). No counterexample was found. This confirms the mixed Newton hypothesis throughout its stated range, not Conjecture 1.3 at arbitrary deficits.

| Exact computation | Positive | Zero | Negative |
|---|---:|---:|---:|
| Mixed Newton coefficients of \(Q=D/(g+1)\), \(m\ge2r+1\) | 22,351 | 0 | 0 |
| Newton coefficients of \(D\) at \(n=2r\), \(2\le m\le2r\) | 44,702 | 0 | 0 |
| Direct values of \(D\), \(2\le m\le n<2r\) | 18,472 | 2,856 | 0 |

For reconstruction, set \(b_j(s)=\sum_{\mu\vdash j}(s!/H_{(s-j,\mu)})^2\), where \(H\) is the hook-length product and only valid shapes with first row \(s-j\ge1\) contribute. RSK then gives the full coefficient difference
\[
D=\sum_{j=0}^r\bigl[b_j(m-1)b_{r-j}(n+1)-b_j(m)b_{r-j}(n)\bigr].
\]
In the stable range each \(b_j(s)\) is polynomial of degree at most \(2j\). Translation cancels the top-degree part of \(D\), and at \(g=n-m=-1\) the two products coincide. Thus \(Q\) has total degree at most \(2r-2\). Exact forward differences on \(h,g\ge0,\ h+g\le2r-2\), with \(h=m-(2r+1)\), give its entire expansion in \(\binom hi\binom gj\). The smallest coefficient was \(4\), at \((r,i,j)=(2,1,1)\). Since every constant coefficient was also positive, this certifies strict positivity for **all** stable lengths and gaps.

For each remaining short \(m\), differences through order \(2r-1\) exhaust the polynomial in \(n-2r\); the highest coefficient was exactly \((2r)!/r!\) in every case. The finite direct checks below \(n=2r\) had 2,600 zeros at \(d<2\), 256 at \(d=2\), and none above. The smallest positive direct difference was \(22-18=4\) at \((m,n,d)=(3,3,4)\). With \(P_0=1\), the separate \(m=1\) inequality holds at every degree by appending the new maximum.
