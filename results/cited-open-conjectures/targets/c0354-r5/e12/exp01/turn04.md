REPORT:

No counterexample exists in the three target cases. The exact maxima are **4092, 5720, and 7540** sets, respectively. These searches included top anchors and did not rely on the earlier anchor theorem.

| \((n,p,q)\) | Product sizes, splits \(i=0,\ldots,5\) | Largest certified upper bound on an escape leaf |
|---|---|---:|
| \((15,2,2)\) | 3172, 3860, **4092**, **4092**, 3860, 3172 | 4092 |
| \((16,2,3)\) | 4760, 5620, **5720**, 5394, 4632, 3172 | 5720 |
| \((17,3,3)\) | 4760, 6744, **7540**, **7540**, 6744, 4760 | 7531 |

Direct enumeration verified that at every outsider rank the proposed gate dominated every outsider in prefix counts, so shifting forces that gate. An independent replay rebuilt the conflict graph from minimum intersections of literal set representatives, including self-pairs, and checked all **1,841,205** weighted clique charges in the three searches. Only \((15,2,2)\) needed branching beyond the gates: the two remaining bounds, 4095 and 4103, both closed by branching on type ID 1727. The escape-leaf bounds are upper bounds, not claims that escaping families attain them.

**The gates also close the entire zero-anchor case at slack 11.** For \(2\le p\le q\) and \(p+q\le356\), the root cover closed 30,146 of 31,329 parameter pairs. Shared gate branching and weighted covers left nine branch–parameter pairs, all at \((p,q)=(2,2)\), already settled by the independent search above. Turn 3’s `replay_shared(emit=...)` regenerates the clique IDs and integer charges for all 131,947 closed rectangles.

For \(N=p+q\ge357\), the raw zero-anchor weight is \(R(N)=\sum_{r=0}^4 a_r\binom Nr\), with \(a=(2048,1124,464,134,24)\). The product maximum \(M\) satisfies \(3M\ge\binom{N+6}{5}\) by Vandermonde. The forward differences of orders \(0\) through \(5\) of \(\binom{N+6}{5}-3R(N)\) at 357 are \((62754462,144105762,3186043,39597,291,1)\), all positive. Hence \(R(N)<M\) throughout that tail.

Together with the supplied anchor bound and the paper’s \(\min(p,q)=1\) result, this rules out a counterexample at **every parameter pair with \(n-p-q=11\)**. Escaping all six splits cannot beat the product there; this does not settle the conjecture at larger slack.
