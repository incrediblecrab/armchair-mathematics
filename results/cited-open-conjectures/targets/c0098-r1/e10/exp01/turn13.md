REPORT: No counterexample was found. At \(p=37\), **no budget survived both the external-direction layer bound and the common-axis fiber-profile test**. Together with the supplied reductions for sets with no collinear triple and for two occupied sections, this excludes a counterexample at \(p=37\). It does not prove the conjecture for all primes.

For \(r\ge4\), the exact counts were:

| Richest-line size \(k\) | Budgets passing individual layer rectangles | Budgets passing the layer sum | Fiber-profile tuples passing the sum | Budgets surviving the common-axis test |
|---:|---:|---:|---:|---:|
| 3 | 2,832 | 2,804 | 3,751,017,754 | 0 |
| 4 | 832 | 810 | 64,534,914 | 0 |
| 5 | 237 | 228 | 350,748 | 0 |
| 6 | 16 | 12 | 56 | 0 |

These counts come from regenerating the budgets from the inequalities, not from assuming that the earlier 4,001-budget list was reproduced. Equal-budget sections are counted up to permutation.

**Summing layers made a strict difference:** it rejected 63 budgets that passed every individual rectangle. For example, \(k=6\), \(D=(6,7,7,7)\) leaves at most \(36-\sum D=9\) external directions. The minimum layer sum over rectangle-feasible profiles was **10**, attained at conjugate fiber profiles \((1),(6,4),(6,4),(6,4)\). The positive layer bounds are \((4,4,2)\): each rectangle fits separately, since \(\max(4,8,6)=8\), but their layer sum does not.

The per-budget first failures were recorded in the sandbox ledgers. Requiring exact local profiles on one affine orbit of the axis through slope budgets \(d=8,9,10\) left respectively **242, 110, and 46** budgets. All final 46 failed on population alone: none could supply more than 28 off-axis points, versus 34, 33, or 32 required for \(k=3,4,5\). The separate three-section check also left zero; its last six budgets, all at \(k=7\), supplied at most 27 of the required 30 points. No spatial lift remained to certify.

As a check against the paper’s direction definition, take \(H=\{h\in\mathbb F_{37}^{\times}:h^{12}=1\}\) and \(S=\{0\}\cup\bigcup_{i=1}^{3}He_i\). It has 37 distinct points and frame determinant \(1\). Normalizing every pair difference gives exactly \(\{e_1,e_2,e_3\}\cup\{e_i-he_j:i<j,\ h\in H\}\), of size **39**, not the at most 37 needed for a counterexample. The layer hypothesis is useful as an exclusion test; the evidence favors the conjecture.
