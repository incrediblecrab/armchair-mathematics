REPORT:

**No counterexample among the 12 specified Higgs lifts and duals.** Every dual Chow polynomial \(H^*\) tested has exactly \(r-1\) **simple, strictly negative** zeros. The intermediate lifts therefore support Conjecture 7.3 in these cases; none has a root-count deficit.

The table gives each exact polynomial in gamma coordinates: a row \((g_0,\ldots,g_d)\) means \(H^*(x)=\sum_{j=0}^d g_jx^j(1+x)^{r-1-2j}\). For the two-block graphs, matching links are \(ii'\) and star links are \(1i'\), for \(1\le i\le p\); \(k=p\). The missing-edge pair deletes \(12\) and \(1'2'\) and uses matching links \(11',22'\).

| Graph and matroid | Rank \(r\) | \((g_0,\ldots,g_d)\), ascending |
|---|---:|---|
| \(K_7\), dual \(k=1\) | 14 | 34365, 320298678, 59408212107, 1643781624528, 10809889051534, 17901261937205, 5442637346886 |
| \(K_7\), dual \(k=2\) | 13 | 81625, 405928822, 49961130846, 941163171792, 4007347809208, 3682126106415, 349596863218 |
| \(K_7\), dual \(k=3\) | 12 | 128795, 328342592, 25855277835, 316247927358, 806287338895, 339866293831 |
| \(K_7\), dual \(k=4\) | 11 | 133971, 167654754, 8095575240, 60540265291, 82405964345, 10539369413 |
| \(K_5\) pair, matching \(p=2\), dual | 11 | 59400, 57596693, 2546635038, 18097618171, 23773500927, 2959034398 |
| \(K_5\) pair, star \(p=2\), dual | 11 | 48709, 45227543, 1973926235, 13933036144, 18225247518, 2261894412 |
| \(K_5\) pair, matching \(p=3\), dual | 11 | 258186, 265253116, 11912624948, 85191485406, 112195494673, 13972851696 |
| \(K_5\) pair, star \(p=3\), dual | 11 | 206625, 199973428, 8797266831, 62138747702, 81109302894, 10030723255 |
| \(K_5\) pair, matching \(p=4\), dual | 11 | 648380, 715670524, 32977973913, 239444092263, 318761476342, 40033377861 |
| \(K_5\) pair, star \(p=4\), dual | 11 | 499993, 520378292, 23465966872, 168084186455, 221505831474, 27590699335 |
| Missing-edge pair, \(k=2\), dual | 9 | 17274, 4187209, 64504186, 137757808, 24301255 |
| Missing-edge pair, \(k=2\), lift | 11 | 37863, 46921095, 2262038815, 16941241540, 23129347897, 2969708403 |

**Exact certificate.** I used Laman sparsity for \(\ell\), component counts for \(g\), and the strict rank-increase test to identify flats of the lift or its dual. On that lattice I computed \(H^*=(B^{-1}Z)_{\hat0\hat1}\), with \(B_j=(-1)^j(1+\cdots+x^j)\) and \(Z_j=(-x)^j\), retaining labeled incidence multiplicities. For every row, \(G(t)=\sum_jg_jt^j\) had squarefree degree \(d\) and Sturm variations \((d,0)\) at \((-\infty,0)\). Each of its \(d\) negative roots \(t\) gives two distinct negative reciprocal roots of \(tx^2+(2t-1)x+t=0\). The only remaining root is a single \(-1\) in ranks 12 and 14.

**Rank-11 comparison.** All eight new quintics pass both the attachment cuts and the theta/rigidity cuts. At the attachment cuts \(t=-1/b\), \(b=(1,2,9,48)\), the minima across the eight rows of the signed integers \(s\,b^5G(-1/b)\), with \(s=(+,-,+,-)\), are respectively **3,959,064,363; 6,474,216,072; 176,366,622,057; 27,191,033,684,163**. Exact root isolation gives all common integer denominators for the third cut as \(8\) through \(37\), and for the fourth as \(42\) through \(882\). Thus the old cographic denominator \(7\) misses two rows and \(35\) misses all eight. That is a failure of those particular separators, not of real-rootedness.
