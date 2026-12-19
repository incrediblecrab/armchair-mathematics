REPORT:

**The signed three-plane quotient \(B_n/P_3=C_n/P_3\) gives no counterexample, in any rank.** The exhaustive search over \(3\le n\le19\) covered **52,712,631** intervals with maximal endpoints. Exactly **8,024** had zero defect at the bottom and positive defect somewhere above it. Every one had **exactly one** positive-defect upward reflection neighbor that was itself maximal. A rank reduction makes the search conclusive for this family, but not for other parabolics.

**Exact check.** For each top \(B\), I computed the quotient degree \(D_B(C)\) at every \(C\le B\). By Lemma 6.1, the full defect throughout that coset is \(D_B(C)-D_B(B)\). I counted a neighbor as maximal only when the reflection carried the lift to the new lift **without re-sorting**. An independent full-group computation in ranks 4–6 used Coxeter lengths, reduced-word subwords for Bruhat ideals, and all \(n^2\) left reflections.

**The rank-five seed is rejected.** For \(A=(1,2,-3)\), \(B=(-4,-2,-1)\), the maximal lifts are \(x=(-3,2,1,-4,-5)\) and \(w=(-1,-2,-4,-3,-5)\), with \(d_w(x)=\ell(w)=24\). The complete list of upward maximal neighbors below \(w\) is:

| Left value swap | Maximal neighbor | \(d_w\) | \(q_w\) |
|---|---|---:|---:|
| \((2,3)\) | \((-2,3,1,-4,-5)\) | 24 | 0 |
| \((2,4)\) | \((-3,4,1,-2,-5)\) | 25 | 1 |

The swap \((2,5)\) also gives degree 25, but its image is not maximal. It is the swap \((2,4)\) that detects the defect.

**Why rank 13 suffices.** Suppose \(A,B,C\) witnessed a failure, with \(C\) of positive defect. Retain their at most nine absolute labels. For each positive letter \(i\) of \(A\), also retain the nearest unused absolute label above \(i\), if any; for each negative letter \(-i\), retain the nearest unused label below \(i\). This gives a set \(K\) of at most 12 labels. Compression to \(K\) creates no new upward maximal neighbors at \(A\): on the minimal lift, a swap with an unused label must leave the unused tail positive and increasing, so only the nearest unused label in the upward direction can work. Reflections supported on used labels are unaffected. The same test applies to maximal lifts by right multiplication by \(w_0(J)\).

For any retained \(U\le B\), restoring an omitted absolute label \(j\) increases its defect by \(E_j(U)-E_j(B)\), where \(E_j(U)\) counts the single-entry replacements by \(j\) or \(-j\) that stay below \(B\). This difference is nonnegative: any replacement allowed at position \(i\) of \(B\) is also allowed at position \(i\) of \(U\), since the other two entries are componentwise smaller and the same letter is inserted. These increments are independent across omitted labels. Thus compression preserves zero defect at \(A\) and its tested neighbors; if it loses the positive defect at \(C\), restoring **one** label with positive increment recovers it. A failure would therefore occur by rank 13. Those ranks alone had **3,525,665** intervals, **1,540** requiring detection, and **zero failures**.
