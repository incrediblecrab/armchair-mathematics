REPORT:

**The fourteen-pair hypothesis is ruled out.** Every ternary \([14,7]\) linear code contains a word of digit sum 14 or 15. Consequently, every 29-term sequence in \(C_3^7\) containing fourteen disjoint equal pairs has \(F(15,0)\ge 1\). This closes the proposed family at \(k=5=\lceil D(C_3^7)/3\rceil\), not the conjecture.

The integral complete weight-enumerator MacWilliams constraints were **feasible**: the verified primal and dual enumerators each had 2,187 words, with both forbidden digit sums absent from the primal. Exhaustive code extension, rather than enumerator feasibility, decided the question:

| Dimension \(d\) at length \(7+d\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Avoiding classes up to coordinate permutation | 1 | 21 | 374 | 3,705 | 4,413 | 637 | 22 | **0** |

The search is exhaustive because shortening at a nonzero coordinate of an avoiding code lowers both length and dimension by one and preserves avoidance. Conversely, for a systematic parent \([I_d\mid B]\), every extension has words \((x,t,xB+tv)\) for some \(v\in\mathbb F_3^7\). The search checked the two new cosets \(t=1,2\), without identifying independent coordinate sign changes. The 22 final parents yielded 4,335 extension tests after permutation reductions; **none passed**.

To recover an indexed subsequence, translate the singleton to zero. The fourteen pair labels form a check matrix whose kernel has dimension at least seven, so it contains a word of one of the two forced digit sums. Take the indicated number of copies from each pair and include the singleton exactly when the digit sum is 14. The resulting 15 indexed terms sum to zero. The bound \(F(15,0)\ge1\) is sharp: two copies of each standard basis vector and fifteen zeros have exactly one 15-term zero-sum, namely all fifteen zeros.
