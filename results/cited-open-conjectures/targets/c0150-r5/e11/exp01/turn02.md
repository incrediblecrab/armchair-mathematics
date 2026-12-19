REPORT:
**No 26-vertex counterexample exists.** Evaluating \(S_T=\operatorname{ps}(X_T)\) at \(q=3\) modulo \(2^{61}-1\) gave **279,793,450 distinct residues for 279,793,450 nonisomorphic trees**. One global sort pooled all 201,837,109 unique-centroid trees with all 77,956,341 bicentroid trees, separating all 39,142,187,191,554,525 unordered pairs, including pairs of different centroid types.

The evaluation used \(F_T(z)=z\prod_U(S_U-F_U(z))\) and \(S_T=L(F_T)\), where \(L(z^j)=(1-q^j)^{-1}\). For two rooted halves \(A,B\) joined by an edge, the value was \(S_A S_B-L(F_A F_B)\), subtracting precisely the colorings whose endpoint colors agree. Every denominator is nonzero at the evaluation point because \(1<3^j<2^{61}-1\) for \(1\le j\le26\). Thus unequal residues certify unequal stable specializations. There were no ties requiring coefficient comparison through weight 325.

SHA-256 of the globally sorted residues encoded as little-endian `uint64`: `73a5e0869e60444c61330a3cb9ad8df7f1a36478d829e752eea00cedd1cae072`.

Together with the earlier checks and separation of different orders by pole order at \(q=1\), this rules out every counterexample through order 26. Any counterexample must consist of two trees of the same order **at least 27**. The evidence supports Conjecture 2.11 but does not prove it.
