REPORT:

**No counterexample exists for any prime \(p\le17\).** The collinear-triple hypothesis holds for every prime: a nonplanar counterexample must contain such a triple. Exhaustive extension of the resulting seeds gave zero completions for \(p=11,13,17\). This favors Conjecture 6.2.7 but does not settle it for larger primes.

**Why the seed search is exhaustive.** Suppose \(p\) is odd and a counterexample has no collinear triple. Each direction accounts for at most \((p-1)/2\) disjoint pairs. Covering all \(\binom p2\) pairs with at most \(p\) directions forces exactly \(p\) directions, each missing exactly one point. Let \(U\) be spanned by two determined directions, and let \(k\) count the determined directions in \(U\). Nonplanarity gives \(2\le k<p\). At most \(k\) points are missed by any of these \(k\) matchings combined, so some point sees all \(k\) directions. Its translate of \(U\) contains exactly \(n=k+1\) points. From every point in that slice, the other \(k\) points give distinct directions, hence the same set of \(k\) directions.

Choose a missing direction as vertical and interpolate the slice as \((x_i,f(x_i))\), with \(\deg f<n\). The sum of slopes from each point must be constant. For the monomial \(X^m\), writing \(S_r=\sum_j x_j^r\), the exact identity is
\[
\sum_{j\ne i}\frac{x_j^m-x_i^m}{x_j-x_i}
=(n-m)x_i^{m-1}+\sum_{r=1}^{m-1}S_r x_i^{m-1-r}.
\]
It follows by expanding the divided difference and subtracting the diagonal term \(m x_i^{m-1}\). The symbolic computation verified the recurrence for general \(m\) and independently expanded every \(m=1,\ldots,16\). If \(d=\deg f\ge2\), the slope-sum polynomial has degree \(d-1\) and leading coefficient \((n-d)\operatorname{lc}(f)\ne0\) in \(\mathbb F_p\). It cannot be constant at all \(n\) distinct abscissae. Thus the slice is collinear, contradicting \(n\ge3\).

**Exact search counts.** Every remaining counterexample can be affinely normalized to contain \(\{0,e_1,te_1,e_2,e_3\}\). The table uses the least \(t\) in each orbit under permutations of the triple. Extra points were added in increasing lexicographic order, retaining a branch exactly when its differences, normalized by their first nonzero coordinate, gave at most \(p\) directions. Accepted counts start at size **6**; omitted later sizes have count zero.

| \(p\) | \(t\) | Extensions tested | Accepted branches by increasing size | Size-\(p\) completions |
|---:|---:|---:|:---|---:|
| 11 | 2 | 6,276 | 100, 1 | 0 |
| 11 | 3 | 7,321 | 110 | 0 |
| 13 | 2 | 2,426,440 | 2192, 1650, 248, 56 | 0 |
| 13 | 3 | 2,418,234 | 2192, 1551, 74, 11, 1 | 0 |
| 13 | 4 | 2,419,311 | 2192, 1501, 34, 11, 1 | 0 |
| 17 | 2 | 1,073,152,026 | 4908, 1086057, 500988, 68921, 4566, 773, 8, 1 | 0 |
| 17 | 3 | 1,107,618,605 | 4908, 1135092, 451328, 41418, 948, 148 | 0 |
| 17 | 4 | 1,095,932,185 | 4908, 1135260, 452723, 46074, 720, 139, 16, 2 | 0 |

The largest retained sets had **7, 10, and 13 points** for \(p=11,13,17\), respectively. For \(p=5,7\), the five-point seed already determines eight directions; for \(p=2,3\), no \(p\)-point set spans affine dimension three.
