REPORT:

**No counterexample: the maximum exchange gain was exactly zero in all 16 partition pairs.** Every integer max-flow saturated the full weight of \(B\setminus A\), so no group of insertions gained more sets than it forced out.

| \((n,p,q)\) | Unique optimal \(\lvert X\rvert\) | Tested \(\lvert X'\rvert\) | Partition pairs | Maximum family size within \(A\cup B\) |
|---|---:|---|---:|---:|
| \((36,2,6)\) | 8 | 6, 8, 10 | 8 | 4,305,482,709 |
| \((38,3,5)\) | 13 | 11, 13, 15 | 8 | 16,944,448,080 |

In each row, the maximum equals \(\lvert A\rvert\). The eight pairs \((\lvert X\setminus X'\rvert,\lvert X'\setminus X\rvert)\) were \((1,1),(1,3),(2,2),(2,4),(3,1),(3,3),(4,2),(4,4)\). Even at \((4,4)\), the flows matched the entire insertion supply: **2,983,423,940** and **10,830,663,920**, respectively.

This also rules out exchanges that split profiles. On individual sets, the deficiency \(\lvert S\rvert-\lvert N(S)\rvert\) is supermodular, so the union of maximizers is a maximizer. Taking the union over permutations within the four cells therefore gives a whole-profile maximizer, exactly what the cut tested. The proposed exchange hypothesis is ruled out in the specified range; the computation does not settle the general conjecture.
