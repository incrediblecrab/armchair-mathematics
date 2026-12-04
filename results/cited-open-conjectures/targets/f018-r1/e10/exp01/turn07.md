REPORT:

No \(A_6\) counterexample was found in the \(p_{24}\) direction of the seed \((02,24,04,46,06,68)\). The proposed mechanism does occur: **715,361 triples had different unique dominant allocations at their two endpoints.** Nevertheless, all **1,146,396** positive-endpoint triples tested satisfied \(M^2>LR\). The search checked every such triple for ten power vectors and sampled rows for twelve larger vectors. It tested endpoints two steps apart without assuming a nonzero midpoint.

**An infinite family rules out a uniform gap, even with a persistent switch.** Take
\[
13^{3N}\,35\,57^{4N}\,17^3\,37\,18,\qquad N\ge1.
\]
At Laurent center \((-2N-2,-2N,2N-3,1-2N,-2N,-2N-3)\), the unique dominant \(04\)-allocation on \((35,17,37,18)\) changes from \((0,2,0,1)\) on the left to \((1,2,0,0)\) on the right for every \(N\). At \(N=1\) the exact triple is \((155740,433120,147300)\). For the entire family,
\[
M^2>LR,\qquad \lim_{N\to\infty}N\left(\frac{M^2}{LR}-1\right)=6.
\]
This is not an extrapolation: after removing a common positive factorial multiplier from the three coefficients, the determinant is a degree-33 polynomial whose forward differences at \(N=1\) are nonnegative, with positive constant term.

**A separate all-row certificate** excludes every monomial \(13^A\,35\,57^C\,17^2\,37\,18\), for independent \(A,C\ge0\), in this direction. At each \(04\)-load \(z=0,\ldots,5\), I summed the crossing allocations and expressed the normalized determinant in the binomial basis of the seven category counts for the \(13\) and \(57\) copies, shifted to be nonnegative. The exact degree-bounded expansion had **622,610 positive coefficients, 7,063,930 zero, and none negative**. This covers all row offsets, not just sampled centers. Independently, for arbitrary powers of all six factors, the \(04\)-loads \(0\) and \(1\) pass by pairwise synchronization of the conditional binomial counts; those coefficient formulas also matched direct Ptolemy expansions.

The dominant-allocation switch looks unpromising **on its own**: it can persist arbitrarily close to equality without reversing the inequality. Interior loads for unrestricted crossing powers remain unresolved; the computation does not settle \(A_6\).
