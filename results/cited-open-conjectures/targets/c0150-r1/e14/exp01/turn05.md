REPORT:

**No counterexample exists within the tested family.** For \(n\ge24\), two distinct centroid inventories with branches of at most seven vertices have different stable principal specializations, regardless of branch multiplicities. Together with the supplied exhaustion through order 23 and the fact that the pole order at \(q=1\) recovers \(n\), this distinguishes all nonisomorphic trees **within** the family. It does not exclude collisions with trees outside it.

For the 85 rooted branch types, imposing equal mass and then \(C_1=\cdots=C_k=0\) gave exact rational nullities
\[
84,\ 83,\ 82,\ 81,\ 78,\ 74,\ 66,\ 56,\ 41,\ 29,\ 13,\ 1,\ 0
\qquad(k=0,\ldots,12).
\]
Thus every nonzero inventory difference has a first discrepancy by \(k=12\). The cyclotomic sieve tested 423 pairs \((k,r)\), including \(k=r=12\) after cancelling the denominator factor. Only 44 pairs admitted a nonzero first discrepancy over \(\mathbb Q\):

| First discrepancy \(k\) | Exceptional tree orders \(n=k+r\) |
|---:|:---|
| 6 | 24 |
| 7 | 25, 27, 31, 37 |
| 8 | 24, 26, 28, 29, 30, 32, 34, 36, 38, 44, 50 |
| 9 | 24, 25, 27, 29, 31, 33, 39 |
| 10 | 24, 25, 26, 28, 30, 31, 32, 34, 36, 38, 40, 46, 52 |
| 11 | 25, 26, 27, 29, 31, 33, 35, 41 |

**Zero mass-feasible integer differences survived.** For each exceptional pair, Hermite normal form produced independent integer-valued linear forms whose simultaneous vanishing forces \(C_k=0\). After previously verified forms vanished, each remaining form had a representation \(\ell(d)=\sum_U |U|a_Ud_U\) satisfying
\[
|\ell(d)|\le(n-1)(\max_U a_U-\min_U a_U)<1.
\]
The bound uses the equal positive and negative masses of \(d\), each at most \(n-1\). Numerical optimization proposed the representatives; integer arithmetic verified every identity and strict inequality. This forced all 217 forms across the 44 cases to vanish, contradicting a first discrepancy in every case. There was therefore no difference for which common branches needed to be restored. The size-seven collision hypothesis is ruled out; Conjecture 2.11 in general remains open.
