I know of no pre-paper counterexample. The four-parent construction at \(\Delta=3,n=90\) has an exact Wiener-index penalty of at least **12** relative to the complete tree. That favors the complete tree on mean distance, but it does not settle the spectral ordering.

1. **Cubic leaf deletions: enumerate by rooted symmetry, compare by edge cuts.** Otter’s *The Number of Trees* (1948) gives the classical unordered-rooted-tree enumeration framework: encode each parent by the sorted multiset of its child codes, retaining the deletion count. The relevant extremal comparison is Fischermann et al., *Wiener index versus maximum degree in trees* (2002). Here the penalty follows directly from Wiener’s edge formula \(W=\sum_e s_e(n-s_e)\), with \(s_e\) the descendant-side size. At each depth the sum of the sizes is fixed, so the change in \(W\) is the decrease in the sum of squared deletion counts relative to consecutive deletion. At depth 4, replacing deficits \((2,2)\) by \((1,1,1,1)\) costs \(8-4=4\). At depth 3, the complete tree has deficit \((4)\), while the rival can concentrate its deficits no more than \((2,2)\), costing at least \(16-8=8\). No other depth offsets this. The bound **12 is attained** when the four parents share a depth-2 ancestor.

2. **Quartic subtree exchanges: factor the Rayleigh comparison.** Let \(A,B\) be attached to \(p,q\), respectively, before the swap; let \(R\) be the remaining vertices and \(w_A=\sum_{a\in A}y_a\), likewise for \(B\). Directly from tree paths,
   \[
   y^\top[D(T)-D(C)]y
   =2(w_A-w_B)\sum_{v\in R}y_v\,[d(q,v)-d(p,v)].
   \]
   Even the distances *between* \(A\) and \(B\) are unchanged. Thus the proposed integer Rayleigh pruning needs only two subtree weights and one sum over \(R\). A negative product ranks a candidate; it does not certify a win.

3. **Degree-five expansions: use orbit quotients and an exact determinant sign.** Permutations fixing the seed act transitively on the descendants attached to a given seed vertex at a given depth. The Perron vector is therefore constant on each nonempty such cell. Form the integer quotient \(Q\) using **sums**, not averages, of distances from one representative to each target cell. This preserves the Perron root with at most \(13(16+1)=221\) coordinates.

   For a positive rational separator \(p/b\), an exact counterexample certificate is
   \[
   \det(pI-bQ_T)>0>\det(pI-bQ_C),\qquad b>0.
   \]
   The reason is another edge-cut identity: whenever \(\sum_v x_v=0\), one has \(x^\top D x=-2\sum_e(\sum_{v\in S_e}x_v)^2\le0\), where \(S_e\) is one side of edge \(e\). Hence \(D\) has only one positive eigenvalue, and its orbit quotient inherits that eigenvalue and no other positive one. This makes a **single rational separator** sufficient even when power-ratio intervals are close. I have no seed and parameter exhibiting those signs.
