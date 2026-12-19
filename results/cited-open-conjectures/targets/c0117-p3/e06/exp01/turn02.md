REPORT:

**No counterexample exists in degrees \(4\) through \(12\).** For every \(1\le m\le n\) and every \(4\le d\le12\), the exact certificates give
\[
[x^d]P_{m-1}(x)P_{n+1}(x)\ \ge\ [x^d]P_m(x)P_n(x).
\]
There is no upper cutoff on \(n\). Together with the known lower-degree cases, any counterexample must have **\(d\ge13\)**. This does not settle the conjecture in all degrees.

The column-tail hypothesis worked. Here \(t\) is the first index satisfying both moment inequalities, and \(T_k\) is the sharp threshold after checking every earlier column determinant.

| LIS length \(k\) | First witness \(t\) | Sharp \(T_k\) |
|---:|---:|---:|
| 2 | 10 | 4 |
| 3 | 44 | 6 |
| 4 | 120 | 8 |
| 5 | 258 | 10 |
| 6 | 478 | 12 |
| 7 | 801 | 14 |
| 8 | 1248 | 16 |
| 9 | 1841 | 18 |
| 10 | 2603 | 19 |
| 11 | 3556 | 21 |

The witnesses use exact bounded-LIS counts \(A_t=\sum_{i\le k}P_{t,i}\) from the RSK hook-length determinant. With \(H_t=A_tA_{t+2}-A_{t+1}^2\) and \(R=k^2(k-1)^2\), each witness satisfies \(H_t>(k^4+(k-1)^4)R^t\) and \(H_{t+1}\ge R H_t\). Since the moment ratios \(H_{t+1}/H_t\) are nondecreasing, the bound persists. Checking the earlier determinants of \(P_{t,k}\) itself sharpened the thresholds to \(2k\) for \(2\le k\le9\), and \(2k-1\) for \(k=10,11\).

For each \(d\), once \(m-1\ge\max_{k<d}T_k\), every degree split is convex along the fixed sum \(s=m+n\). Their sum is symmetric under \(t\leftrightarrow s-t\), so its step from \(m-1\) to \(m\) is nonincreasing, as required. Even at \(d=12\), this covers every \(m\ge22\).

For smaller \(m\), the insertion and rectangular-tableau certificate gave largest tail cutoffs in \(n\) of **28, 85, 71, 139, 246, 401, 604, 471, 661**, respectively for \(d=4,\ldots,12\). Below the individual cutoffs, exact convolution over **all** degree splits gave **27,553 positive differences, 2 equalities, and 0 negatives**; 8,087 of those comparisons had \(n>300\).
