REPORT:

**No order-24 counterexample exists.** All 39,299,897 nonisomorphic trees on 24 vertices gave distinct residues for \(S_T=\operatorname{ps}(X_T)\) at \(q=3\) modulo \(2^{61}-1\). Pooling the 27,940,136 unique-centroid trees with the 11,359,761 central-edge trees separated all **772,240,932,455,356 unordered pairs**, including pairs from different centroid classes.

The computation used the root-color recurrence \(F_T(z)=z\prod_U(S_U-F_U(z))\), with \(S_T=L(F_T)\) and \(L(z^j)=(1-q^j)^{-1}\). For two rooted halves \(A,B\) joined by an edge, the value was \(S_AS_B-L(F_AF_B)\), subtracting exactly the colorings whose endpoint colors agree. Every denominator is invertible because \(1<3^j<2^{61}-1\) for \(1\le j\le24\). Thus unequal residues certify unequal stable specializations; no pair required a degree-276 polynomial comparison.

SHA-256 of the sorted residues encoded as little-endian uint64: `e17b7c535ccd2a26b75017ea251abf8c5e25114763973d49bbef434bee4a2300`.

Together with the reported checks through order 23 and the fact that the pole order at \(q=1\) determines the vertex count, this raises the minimum possible counterexample order to **25**. The evidence supports Conjecture 2.11 but does not prove it.
