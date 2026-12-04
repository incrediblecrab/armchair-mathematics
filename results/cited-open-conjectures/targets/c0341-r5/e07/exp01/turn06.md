REPORT:

**No counterexample exists in the tested ten-face family.** Every admissible length vector, including those with zeros, gives an expansion with a **(7:3)-coloring**. This rules out the proposed incompatible-overlap obstruction, not Conjecture 1 for graphs with more faces.

The exact search covered 98,583 abstract dual supports. Counts are length assignments on one representative per support, not counts of nonisomorphic expanded graphs.

| Dual weighted degree | Admissible assignments | No valid doubled-matching peel | Direct overlap certificates covering those assignments | Uncovered |
|---:|---:|---:|---:|---:|
| 7 | 3,271,208 | 464,941 | 453,528 pair assignments | 0 |
| 9 | 101,511,978 | 564,444 | 561,935 triple assignments | 0 |

**Why the search covers zero lengths and parallel edges:** A primal path of length \(L_e\) contributes \(L_e\) parallel copies of its dual edge. Thus zero lengths delete edges, and parallel dual lengths add. The resulting abstract dual determines the primal cycle matroid. Whitney twists preserve \((a:b)\)-colorability: a palette permutation can interchange the two terminal \(b\)-sets. The search generated supports from all 233 simple ten-vertex plane triangulations, retaining disconnected supports too. Deletion pruning was exact because the degree and odd-cut constraints put \(L/g\) in the perfect-matching polytope, so every positive edge belongs to a supported perfect matching.

**Why a peel certifies a coloring:** Subtracting twice a dual perfect matching was allowed only when the residual lengths stayed nonnegative and satisfied the smaller odd-cut bounds, including the five-vertex shores. To reverse it, add one of two fresh colors at each branch vertex. Require opposite fresh colors across odd residual lengths, reversing that rule on matching edges. These requirements are consistent: each face has odd residual length and exactly one matching edge. The endpoint-overlap tests then extend the coloring along every restored path. The degree-5 base is triangle-free planar and hence 3-colorable.

Every assignment that could not be peeled passed the direct integer overlap test. No rational-LP fallback was needed: the stronger discrete coloring already certifies \(\chi_f\le 7/3\) throughout this family.
