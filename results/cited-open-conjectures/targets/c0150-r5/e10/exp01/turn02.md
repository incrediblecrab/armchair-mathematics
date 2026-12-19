REPORT:

**No order-25 counterexample exists.** All 104,636,890 unlabeled trees on 25 vertices gave distinct values of \(S_T=\operatorname{ps}(X_T)\) at \(q=3\) modulo \(2^{61}-1\). This separates all **5,474,439,322,117,605 unordered pairs**, including pairs with different centroid branch profiles. No modular tie required an exact polynomial comparison.

The enumeration used each tree’s unique centroid: its rooted branches form an unordered multiset of total size 24, with each branch of size at most 12. For each tree, the computation used \(F_T(z)=z\prod_U(S_U-F_U(z))\) and \(S_T=L(F_T)\), where \(L(z^j)=(1-q^j)^{-1}\). Every denominator is nonzero at the chosen evaluation since \(1<3^j<2^{61}-1\) for \(1\le j\le25\). Thus unequal residues certify unequal stable specializations. The SHA-256 of the globally sorted residues, encoded as little-endian `uint64`, was `9e011c05b4ca3a5dc5765728352493fe102f58b3855eb29e805a524c37f48683`.

Together with the supplied results through order 24 and the fact that pole order at \(q=1\) distinguishes vertex counts, **any counterexample must have at least 26 vertices in each tree**. This supports Conjecture 2.11 without proving it.
