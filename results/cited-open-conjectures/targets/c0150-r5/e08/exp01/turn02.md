REPORT:

There is no order-23 counterexample to Conjecture 2.11. At \(q=3\) modulo \(2^{61}-1\), the 14,828,074 nonisomorphic trees produced **14,828,074 distinct residues**. This separates all 109,935,881,860,701 unordered pairs, including pairs with different centroid branch sizes.

The enumeration counted each tree once by its unique centroid and its sorted multiset of rooted branches of sizes at most 11. For each rooted tree, the computation used \(F_T(z)=z\prod_U(S_U-F_U(z))\) and \(S_T=L(F_T)\), where \(L(z^j)=(1-q^j)^{-1}\). Every denominator is invertible at the chosen evaluation, so equal stable specializations would necessarily give equal residues. No pair required a polynomial comparison.

SHA-256 of the sorted residues encoded as little-endian `uint64`: `b76cf6a7786a759012fab01b4d49c3d242ce22d165467c855643888f38aed6cd`.

Together with the reported checks through order 22, this raises the minimum possible counterexample order to 24. It does not settle the conjecture for larger trees.
