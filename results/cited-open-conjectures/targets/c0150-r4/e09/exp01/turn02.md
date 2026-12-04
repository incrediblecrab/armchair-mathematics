REPORT:
**There is no order-25 counterexample.** All 104,636,890 nonisomorphic trees on 25 vertices gave distinct values of \(P_T=\operatorname{ps}(X_T)\) at \(q=3\) modulo \(p=2^{61}-1\). There were **zero tied pairs**, so no \(q=9\) retest or integer difference polynomial was needed.

The enumeration used each tree’s unique centroid: its rooted branches form an unordered multiset of sizes at most 12 totaling 24, and each such multiset determines one tree. The computation used \(F_T(z)=z\prod_U(P_U-F_U(z))\) and \(P_T=L(F_T)\), with \(L(z^k)=(1-q^k)^{-1}\). The subtraction forbids the parent’s color at each child. Since \(D_{25}(3)=\prod_{j=1}^{25}(1-3^j)\equiv1572883457524604440\not\equiv0\pmod p\), unequal residues certify unequal stable principal specializations.

SHA-256 of the sorted residues encoded as little-endian unsigned 64-bit integers: `9e011c05b4ca3a5dc5765728352493fe102f58b3855eb29e805a524c37f48683`. This extends the reported exhaustive evidence through order 25; it does not prove Conjecture 2.11 in general.
