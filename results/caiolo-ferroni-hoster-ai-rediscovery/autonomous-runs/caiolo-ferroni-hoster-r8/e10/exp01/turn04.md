REPORT:
**No counterexample.** All **152** rank-14 point deletions selected by the \(H^*\)-gap criterion had 13 distinct negative zeros. In every case, deleting the point **widened** the minimum adjacent root-magnitude ratio relative to the same masked quadric before deletion. The hypothesis is ruled out for the proposed cases.

Mask bits \(1,2,4\) retain the zero, nonzero-square, and nonsquare norm classes inside \(H=w^\perp\), respectively. Outside \(H\), only isotropic points are retained, so mask \(1\) is the unmasked quadric. The selections below held for both determinant classes and all three normal classes.

| \(q\) | Masks narrowing the \(H^*\) gap before deletion | Deletion cases | Certified interval for the smallest post-deletion ratio |
|---|---|---:|---|
| 3 | \(2,3,4,5,6,7\) | 108 | \([1.279178865376,\ 1.279178865377]\) |
| 5 | \(6,7\) | 44 | \([1.181138473237,\ 1.181138473238]\) |

**Exact certificate.** Ambient subspace incidences were counted before filtering. A subspace \(U\) survived precisely when its post-deletion point count exceeded that of every hyperplane of \(U\). Solving \(BH^*=R\) on those flats and writing \(H^*(x)=(1+x)^{13}\Gamma(x/(1+x)^2)\) gave the same Sturm tuple in every case:
\[
(\deg\Gamma,\deg\operatorname{sqf}\Gamma,V(-\infty),V(0))=(6,6,6,0),\qquad \Gamma(0)>0.
\]
Thus all six \(\Gamma\)-roots are distinct and negative. Each lifts to two distinct negative reciprocal \(H^*\)-roots, and the thirteenth root is \(-1\). Including masks selected by the \(\Gamma\)-gap criterion added 40 cases at \(q=5\); all 40 had the same certificate, even though 12 deletions narrowed the \(H^*\) gap.

The closest case is reproducible in \(\mathbb F_5^{14}\): take \(Q(y)=\sum_{i=1}^{14}y_i^2\), \(w=e_1\), mask \(7\), and delete \([e_2+2e_3]\), an isotropic point inside \(H\). As a separate check, direct ungrouped flat enumeration at rank 6 over \(\mathbb F_3\) matched the pointed recurrence for all five deletion orbits with \(Q(y)=\sum_i y_i^2\), \(w=(0,0,0,1,1,1)\), and mask \(7\). Deleting \([w]\) gave \(\Gamma(z)=4723920+17192817z+8314776z^2\), distinct from the result for an outside deletion, \(4723920+17211042z+8336916z^2\). The orbit distinction matters, but it produced no violation of Conjecture 7.3.
