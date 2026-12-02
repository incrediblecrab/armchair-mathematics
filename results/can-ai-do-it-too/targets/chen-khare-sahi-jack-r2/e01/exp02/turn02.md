REPORT:

**No counterexample: the separating-direction LP is exactly infeasible in all eight cases.** At \((\sigma,\tau)=(1/2,1)\), every tested Schur target gradient is a positive rational combination of zonal cover gradients. Thus any direction nonnegative on all source covers is also nonnegative on the target; it cannot give the required score \(-1\).

| Schur target \(\lambda\succ\mu\) | Ranks \(n\) | Source covers through degree \(d\), per rank | Positive terms in the certificates, respectively |
|---|---:|---:|---:|
| \(321\succ222\) | 6, 12 | 25 | 5, 5 |
| \(3221\succ2222\) | 8, 16 | 70 | 7, 7 |
| \(432\succ333\) | 9, 18 | 111 | 8, 8 |
| \(4332\succ3333\) | 12, 24 | 388 | 11, 9 |

For an explicit certificate, take \(n=12\) and write \(G^t_{\lambda,\mu}\) for the elementary-coordinate gradient of the normalized \(t\)-Jack difference at \(e_j=\binom{12}{j}\). Then
\[
G^1_{321,222}
=\frac{11}{195}G^{1/2}_{211,1111}
+\frac{64}{2145}G^{1/2}_{2111,11111}
+\frac{139}{1320}G^{1/2}_{221,2111}
+\frac{31}{198}G^{1/2}_{3111,2211}
+\frac{31}{66}G^{1/2}_{321,222}.
\]
The computation used Gram–Schmidt with the paper’s power-sum norms \(z_\rho t^{-\ell(\rho)}\), normalized each polynomial separately at \(\mathbf1_n\), and converted gradients by Newton’s identities. Each of the eight conic identities was checked in every coordinate over \(\mathbb Q\).

Doubling the rank did not change any verdict. **The first-derivative test is ruled out for this grid.** These are gradient identities, not polynomial decompositions: they are consistent with Conjecture 4 but do not establish semiring membership for the targets.
