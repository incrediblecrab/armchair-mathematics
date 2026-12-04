REPORT:

No counterexample exists at order 21 or 22. For each order, every unlabeled tree had a distinct pair of stable principal specialization residues \((S_T(3),S_T(9))\) modulo \(998244353\), where \(S_T=\operatorname{ps}(X_T)\).

| Order | One centroid | Two centroids | Total trees | Distinct at \(q=3\) | Unordered pairs tied at \(q=3\) | Still tied at \(q=9\) |
|---:|---:|---:|---:|---:|---:|---:|
| 21 | 2,144,505 | 0 | 2,144,505 | 2,142,219 | 2,287 | 0 |
| 22 | 3,926,353 | 1,697,403 | 5,623,756 | 5,607,850 | 15,946 | 0 |

The computation used the root-color recurrence \(F_T=z\prod_U(S_U-F_U)\), with \(S_T=L(F_T)\) and \(L(z^j)=(1-q^j)^{-1}\). At order 22, the two-centroid records were unordered pairs of rooted 11-vertex halves, scored by \(S_A S_B-L(F_A F_B)\) and **pooled before comparison**. Of the 15,946 first-residue ties, 6,650 were between the two centroid classes; all split at \(q=9\).

Every denominator was invertible at both evaluations, so a differing residue certifies inequality of the exact rational functions. No pair required a \(D_nS_T\) comparison. Combined with the reported checks through order 20 and the fact that pole order at \(q=1\) distinguishes different tree orders, this raises the minimum possible counterexample order to **23**. It supports Conjecture 2.11 without proving it in general.
