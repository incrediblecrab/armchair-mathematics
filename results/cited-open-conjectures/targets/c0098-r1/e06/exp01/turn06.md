REPORT:

Every nonplanar set of 23 points in \(\mathbb F_{23}^3\) determines at least 24 directions. **No counterexample exists at \(p=23\).** Exact section capacities eliminated every direction-budget allocation before the overlap screen or three-dimensional backtracking was needed. This confirms the conjecture at this prime, not for all primes.

Choose a richest line with \(k\) points. Let \(n_i\) be the off-axis population of occupied plane \(i\) through that line, and \(d_i\) the number of globally determined nonaxial directions in its vector plane. Nonplanarity gives at least two occupied planes. Each \(d_i\ge k\), and a violation requires \(\sum_i d_i\le22\), since the planes share only the axial direction. From a point in plane \(j\ne i\), the \(n_i\) off-axis points in plane \(i\) give distinct directions outside **both** vector planes. Thus
\[
n_i\le 22-d_i-\max_{j\ne i}d_j.
\]

The exact capacity \(C_k(d)\) is the maximum off-axis population of a section using at most \(d\) nonaxial directions, with no line containing more than \(k\) points. The last column maximizes the summed upper bounds over sorted budgets; it is not a claim of attainability.

| Richest line \(k\) | Exact \(C_k(k),\ldots,C_k(7)\) | Off-axis points required | Largest summed bound |
|---:|:---|---:|---:|
| 2 | 1, 2, 2, 4, 4, 6 | 21 | 20 |
| 3 | 2, 2, 4, 4, 6 | 20 | 19 |
| 4 | 1, 2, 3, 5 | 19 | 17 |
| 5 | 2, 2, 4 | 18 | 15 |
| 6 | 1, 2 | 17 | 13 |
| 7 | 2 | 16 | 12 |
| 8 | — | 15 | 12 |
| 9 | — | 14 | 8 |
| 10 | — | 13 | 4 |
| 11 | — | 12 | 0 |

To compute the capacities, normalize the axis to \(y=0\) and one off-axis point to \((0,1)\). For every axial affine-orbit representative \(A\), enumerate every \(d\)-element slope set \(B\supseteq -A\). An off-axis candidate \((x,y)\) must satisfy \((x-A)/y\subseteq B\). Exact subset search then checks every off-axis pair slope and rejects any addition creating a \((k+1)\)-point line. For \(k=3,4,5\), a separate enumeration normalizing \(B\) instead reproduced every per-axis capacity profile through budget 7. No capacity was extrapolated for \(d>7\).

Of **1,684** sorted budgets, **1,206** survived the cross-plane bound and **zero** survived the capacity bound. Even using the maximum over axial orbits independently in each section sufficed: enforcing a common orbit was unnecessary. The \(k=2\) row covers sets with no collinear triple, and \(k>11\) is impossible because two occupied planes already require \(2k>22\) nonaxial directions.
