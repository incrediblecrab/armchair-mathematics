REPORT:

**No counterexample among the 240 tested templates.** Every two-out-of-three prefix/suffix family was strictly smaller than the best disjoint product. The closest case was \((29,2,2)\), still about 9.8% below the product benchmark.

| \((n,p,q)\) | Best product split \((a,b)\) | Templates | Best prefix lengths | Best suffix lengths | Best vote size | Product size \(M\) | Shortfall |
|---|---|---:|---|---|---:|---:|---:|
| \((29,2,2)\) | \((14,14)\) | 100 | \(6,10,14\) | \(10,14,18\) | 75,663,248 | 83,877,152 | 8,213,904 |
| \((36,2,5)\) | \((8,27)\) | 40 | \(4,8,12\) | \(19,23,27\) | 4,597,357,270 | 5,518,006,944 | 920,649,674 |
| \((37,4,4)\) | \((18,18)\) | 100 | \(14,18,22\) | \(14,18,22\) | 6,555,059,180 | 7,939,008,032 | 1,383,948,852 |

Swapping the prefix and suffix triples gives the only other maximizing template for \(n=29\). Each \(M\) is the maximum over **all** admissible splits in (1.3), including the factor of two for the free coordinate. The vote sizes are exact sums over ranks: a rise of \(h\) ones across \(d\) coordinates contributes \(\binom dh\). Direct enumeration of interval counts independently reproduced every rank count for each displayed winner.

The families are valid: any two members share a passing prefix test, forcing at least \(p\) common ones, and a passing suffix test, forcing at least \(q\) common zeros. The shortfalls therefore rule out the specified templates, not other choices of lengths or a counterexample to the conjecture elsewhere.
