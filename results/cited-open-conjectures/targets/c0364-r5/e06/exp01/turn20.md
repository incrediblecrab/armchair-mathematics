REPORT:
**No counterexample found.** The four-hive dominance hypothesis holds throughout the rank-eight regions exhausted below. Any remaining strict-Horn rank-eight counterexample must have **12–17 positive partition gaps**, normalized \(|\nu|\ge 33\), and flag statistic \(s\ge 8\). The evidence favors the conjecture but does not settle it.

Here gaps are the 21 adjacent differences across the three partitions padded to length eight, and \(s=21-\sum_B\binom{|B|}{2}\), summed over equal-part blocks in all three partitions. Of \(2^{21}\) ordered gap patterns, exactly **1,286,665** admit a boundary satisfying all 8,499 coefficient-one Horn inequalities strictly.

- **Dimension two:** Exactly **55,686** strict patterns have two-dimensional fibers. On every one, an integral relative-interior hive forces at least three other integral hives. Thus a base-three plane has no interior lattice point, and Ehrhart reciprocity gives \(F(M)=\binom{M+2}{2}\) for every \(M\).
- **Dimension at least three:** Four-hive coverage was established, without a partition-size bound, for all such strict patterns with at most 11 or at least 18 positive gaps, and for **all 535,772** strict patterns with \(3\le s\le7\). At \(s=8\), only two symmetry orbits, comprising 18 ordered patterns, remain unchecked. A failed coverage check is not a candidate counterexample.
- **Bounded cross-check:** With \(\lambda_8=\mu_8=0\) and inputs unordered, the exhaustive scan through \(|\nu|=32\) found **2,285,897** strict triples, of which **4,218** had unit coefficient three.

An explicit dominance witness is
\[
g=\big((4,4,2,2,2),\ (4,4,4,2,2),\ (6,6,5,5,3,3,1,1)\big).
\]
Its exact LR tableau count is **4**. Every strict lattice boundary with this same gap pattern dominates \(g\): the residual satisfies the LR-cone inequalities, so an integral residual hive translates all four witnesses.

One control shows why the fiber dimension must be checked rather than inferred from \(s\). For \(\lambda=\mu=(3,3,2,2,1,1)\) and \(\nu=(4,4,4,4,2,2,2,2)\), the minimum Horn slack is **1** and \(s=1\), yet the fiber is a **plane**, not a segment. Exhaustive tableau counts gave \(F(1),\ldots,F(5)=3,6,10,15,21\). This is a triangular-stretching example, not a counterexample.
