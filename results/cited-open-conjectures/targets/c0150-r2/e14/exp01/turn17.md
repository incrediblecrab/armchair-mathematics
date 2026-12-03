REPORT:

**The 32-vertex collision hypothesis is false.** The exhaustive search distinguished all **109,972,410,221** isomorphism classes of 32-vertex trees. No counterexample to Conjecture 2.11 was found.

| Centroid class | Trees enumerated | Pairs tied at \(q=3\) within comparison groups | Still tied at \(q=9\) |
|---|---:|---:|---:|
| One centroid | 82,270,184,950 | 92,627,390 | 0 |
| Two centroids | 27,702,225,271 | 62,943,028 | 0 |

The evaluations were exact modulo \(998244353\), with \((D_{32}(3),D_{32}(9))=(351839196,497497185)\). Thus every one of the **155,570,418** first-point ties in the table has a certificate of inequality. No pair required a weight-496 equality test.

The counts are **within comparison groups**, not global residue-collision counts. This loses no possible equality. At a primitive 16th root, \(S_T=\operatorname{ps}(X_T)\) has a double pole precisely when an edge splits \(T\) into two 16-vertex halves, so the two centroid classes cannot collide. Within each class, grouping used quantities determined by \(S_T\): for \(1\le r\le5\), let \(C_r=\sum_A S_{T[A]}\) over \(r\)-vertex sets with connected complement. At a primitive \((32-r)\)th root, edge inclusion–exclusion gives \((1-q^{32-r})S_T=(-1)^{31-r}C_r\) after cancellation. Since \(\deg(D_r C_r)\le\binom r2<\varphi(32-r)\), equality of \(S_T\) forces equality of each \(C_r\).

One reproducible **false positive** has centroid-limb tuples `(2,2,2,12,920,228992,15529728)` and `(2,880,3907200,224852352)`. Read each integer in binary, with `1` opening a vertex and `0` closing it; attach the limb roots to one centroid. Both trees give \(S_T(3)=2923514\) modulo the prime. Independent integer inclusion–exclusion found that both vanish through weight 13, but **\([q^{14}]S_T\) is 6 versus 0**.

Together with the reported smaller-order searches, this puts the first possible counterexample at **33 vertices or more**. It supports the conjecture without proving it in general.
