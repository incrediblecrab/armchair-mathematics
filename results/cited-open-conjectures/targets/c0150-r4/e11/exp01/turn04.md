REPORT:

**No two nonisomorphic 27-vertex trees have the same stable principal specialization.** The exhaustive enumeration produced **751,065,460 trees** and **751,065,460 distinct residues** \(P_T(3)\bmod (2^{61}-1)\). Sorting by residue across all branch profiles left **zero tied pairs**, so no second evaluation or degree-351 comparison was needed.

Each tree was counted once by the unordered multiset of rooted branches at its unique centroid. The branch sizes total 26 and are at most 13. The residues were computed using \(F_T(z)=z\prod_U(P_U-F_U(z))\) and \(P_T=L(F_T)\), where \(L(z^k)=(1-q^k)^{-1}\). The common denominator satisfies \(D_{27}(3)\equiv 298246657270781163\not\equiv0\pmod{2^{61}-1}\), so distinct residues certify unequal stable specializations, not merely unequal truncations.

SHA-256 of the sorted residues encoded as little-endian unsigned 64-bit integers: `9bbb433d095d216f923fb889dd59ab13201b0b7b49517c3f9465c98cdec9a4a8`.

This rules out the order-27 counterexample hypothesis and extends the reported verification through 27 vertices. It does not settle Conjecture 2.11 in general.
