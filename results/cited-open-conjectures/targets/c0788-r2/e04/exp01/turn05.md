REPORT:
**There is no 21-point counterexample in \(C_{10}^2\). The exhaustive computation gives \(g(C_{10}^2)=21\).** This settles the proposed search at \(n=10\), not the conjecture for all \(n\).

Let \(N\) count ten-element subsets whose two coordinate sums vanish modulo 10. The 18 projection scores sum to \(180N\), so a set with \(N=0\) must have a lowest-scoring direction with score at most zero. No symmetry of the point set was assumed.

| Exact sieve stage | Profile classes remaining |
|---|---:|
| All 13,383,370 labeled row profiles, up to affine height relabeling | 335,269 |
| Lowest-direction candidates: 9,534 negative scores and one zero | 9,535 |
| After lower-bounding the sum of the 17 compatible partner scores | 3,029 |
| After testing for an occupancy forcing every horizontal sum | 214 |
| After branching on horizontal parity counts in each row | **0** |

The last step tested all 214 survivors **plus one redundant profile**. Across those 215 profiles, all **1,424,338** parity assignments admitted an occupancy selecting ten points with height sum zero modulo 10 and horizontal sum even. For each occupancy, if \(c\) is a height-and-parity fibre size and \(k\) its selected count, then \(\sum k(c-k)\ge4\). Within each fibre the horizontal residues modulo 5 are distinct. Exact enumeration of restricted sumsets in \(C_5\) verified that this width guarantees all five horizontal residues in the combined sumset. Thus residue zero modulo 5 is attainable with the prescribed even parity: the horizontal sum is zero modulo 10.

The matching lower-bound witness is \(C_{10}\times\{0,1\}\), of size 20. A ten-subset of height sum zero must be an entire row, whose horizontal sum is \(45\equiv5\pmod{10}\). As an independent count at the threshold, adjoining \((0,2)\) gave exactly **45** zero sums among all **352,716** ten-subsets, with projection-score total \(8,100=180\cdot45\).
