**The alternating-group test can be ruled out for every \(3\le b\le12\).** A cycle-index calculation gives a uniform lower bound of \(2034/7007>89/325\) for those ten actions. I do not have a certified counterexample from either Lie-type family, so the general question remains unresolved here.

**\(A_{3b}\) on three-block partitions — the classical symmetric-group cycle index.** Put \(n=3b\). A cycle of length \(k>b\) cannot lie in a single block. To traverse two blocks it must have even length and \(k\le2b\); to traverse three it must have \(3\mid k\). Thus every element containing a cycle of any of the following lengths is a derangement:
\[
K_b=\{k:\lfloor n/2\rfloor\le k<n,\quad 3\nmid k,\quad k\text{ odd or }k>2b\}.
\]
The advantage of this cutoff is that the masses for **distinct** selected lengths add exactly. The only two distinct lengths in the range that could fit together are \(r,r+1\) for \(n=2r+1\), and their even member is at most \(2b\), hence excluded.

This gives a short reproducible calculation using the cycle index, as in Pólya’s enumeration theory. For each \(k\in K_b\), add \(1/k\), with just two corrections: for \(k=n-1\), add \((1+(-1)^n)/k\) because parity is forced; for \(2k=n-1\), add \(1/k-1/k^2\) because the type \((k,k,1)\) was counted twice. The minimum of these sums for \(b=3,\ldots,12\) occurs at \(b=5\) and is
\[
\frac6{49}+\frac1{11}+\frac1{13}=\frac{2034}{7007}>\frac{89}{325}.
\]
This is the exact mass of a **subset** of the derangements, not an estimate of the full proportion.

**\(F_4(2)\) — ATLAS tables and class fusion.** The relevant classical source is Conway, Curtis, Norton, Parker and Wilson’s *Atlas of Finite Groups* (1985). For a verified class fusion \(f\) from \(H=\mathrm{Sp}_8(2)\) into \(G=F_4(2)\), there is no need to decompose an induced character: the derangements are exactly the classes outside \(\operatorname{im}f\). Two independent checks are \([G:H]=2^8(2^{12}-1)/(2^4-1)=69{,}888\) and \(13\nmid |H|\), so every class of order divisible by \(13\) must be missing. I do not know from memory whether this fusion is stored. A candidate fusion giving a small sum is not a certificate unless it is verified for the embedding or all possible fusions give that sum.

**\(\Omega_{2m+1}(3)\) — Wall’s orthogonal conjugacy classes and the spinor norm.** G. E. Wall’s *On the conjugacy classes in the unitary, symplectic and orthogonal groups* (1963) is the relevant source. One can use full orthogonal-group classes by retaining exactly those with determinant \(1\) and trivial spinor norm: each retained class lies wholly in \(\Omega\), and splitting there does not change its total contribution. For each of the two eigenspaces \(\ker(g\mp I)\), only the rank and, in rank one, the square class of the restricted quadratic form are needed. Over \(\mathbf F_3\), rank zero supplies neither nonzero norm, rank one supplies exactly its diagonal coefficient, and rank at least two supplies both. This gives an exact class test without enumerating vectors. The two orbit degrees are \(3^m(3^m-1)/2\) and \(3^m(3^m+1)/2\); their missing-class masses must still be computed separately.
