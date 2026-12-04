REPORT:

No counterexample on the requested grid. I checked every coefficient of all **64,703** normalized transition polynomials with a three-row source \(\lambda\) and a dominated four-row target \(\mu\), including **48,067** polynomials at \(k\ge5\).

| Size | \(k\) | Polynomials | Positive coefficients | Negative coefficients |
|---|---|---:|---:|---:|
| 17–24 | 5 | 14,795 | 8,021,145 | 0 |
| 27 | 2, 5, 9 | 18,615 | 17,145,655 | 0 |
| 30 | 2, 5, 9 | 31,293 | 36,098,044 | 0 |

All 64,703 polynomials had **gapless support** and leading coefficient \(1\) at degree \(k\,n(\lambda')+n(\mu)\); 13,748 had lowest nonzero coefficient greater than \(1\). For an explicit interior value, at \(\lambda=(17,11,2)\), \(\mu=(8,8,7,7)\), and \(k=9\), the support was \([126,1771]\), with
\[
[t^{948}]C_{\lambda\mu}=133186970174534426098625843836394824625265.
\]

I computed the normalized monomial coefficients by four-variable Macdonald horizontal-strip branching with exact polynomial division, then extracted \([x^\mu]\Delta\) in increasing donor order. No degree cutoff was imposed. Before the search, all 519 size-16 pairs at each of \(k=2,3,4\) matched independent vertical-Pieri evaluations at \(t=2\).

The interior-negativity hypothesis fails on this grid. The evidence favors Conjecture 1.5 but does not prove it; the separate dashed-arrow dual was not tested.
