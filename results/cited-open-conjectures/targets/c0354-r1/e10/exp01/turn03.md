REPORT:

No counterexample. At both dimensions the exact maximum over the proposed two-section templates, allowing arbitrary subfamilies, equals the best product size.

| \(n\) | Exact maximum cardinality | All maximizing cut indices \((i_0,i_1)\) | Upper bound for every other cut pair |
|---:|---:|---|---:|
| 62 | 2,470,802,868,028,531 | (8,9), (9,9), (9,10), (10,10), (10,11) | 2,449,945,215,741,911 |
| 61 | 1,054,698,583,487,138 | (8,9), (9,9), (9,10) | 1,052,381,171,025,166 |

At \(n=62\), raw section sizes ruled out 285 of 400 cut pairs; the remaining 115 required 62 distinct flows after reverse-complement symmetry. At \(n=61\), raw sizes ruled out 259 of 361 pairs; the remaining 102 required 55 flows. Each flow was checked in both directions: the packing used only conflicting profile pairs and respected every profile’s binomial weight, while the retained profiles had at least 12 common ones and 12 common omissions across every section pair. This bounds partial orbits too: averaging a mask-level cover over cell permutations gives a fractional profile cover of the same weight, and the bipartite cover optimum is integral.

The cut pair \((9,9)\) gives an explicit witness at both dimensions. Require at least 21 ones in \([30]\). At \(n=62\), allow at most 10 ones in \(\{31,\ldots,62\}\); at \(n=61\), allow at most 9 in \(\{31,\ldots,60\}\) and leave 61 free. The first block guarantees \(2\cdot21-30=12\) common ones; the second guarantees \(32-2\cdot10=12\) or \(30-2\cdot9=12\) common omissions. Thus the hypothesis is exhausted at these parameters: independent cuts and partial-orbit retention yield zero gain. The unrestricted conjecture is not settled by this test.
