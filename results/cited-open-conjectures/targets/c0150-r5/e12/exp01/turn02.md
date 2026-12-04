REPORT:

**No order-27 counterexample exists.** All 751,065,460 nonisomorphic trees on 27 vertices gave distinct values of \(\operatorname{ps}(X_T)\) at \(q=3\) modulo \(2^{61}-1\). This separates all 282,049,662,226,973,070 unordered pairs. No pair required a \(q=2\) retest or an exact polynomial comparison.

The enumeration covered every unordered multiset of rooted branches totaling 26 vertices, with each branch of size at most 13. Each multiset reconstructs exactly one tree at its unique centroid. Residues were compared globally, not just within branch profiles. The evaluation is exact: the root-color recurrence sums each \(z^j\) as \((1-q^j)^{-1}\), and none of these denominators vanish at \(q=3\) modulo \(2^{61}-1\) for \(1\le j\le27\). Unequal residues therefore certify unequal stable principal specializations.

SHA-256 of the globally sorted residues, encoded as little-endian `uint64`: `9bbb433d095d216f923fb889dd59ab13201b0b7b49517c3f9465c98cdec9a4a8`.

Combined with the earlier checks and the fact that the pole order at \(q=1\) distinguishes vertex counts, this establishes **separation through order 27**. Any counterexample must have at least 28 vertices in each tree; the unrestricted conjecture remains open.
