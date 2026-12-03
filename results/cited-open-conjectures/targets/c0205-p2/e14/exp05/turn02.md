REPORT:
The single-switch family is **excluded**. Of 15,382,580 labeled completions, 15,312,500 were strongly 4-connected. In every one of them, **all 16 heavy arcs were individually dispensable**. The other 74 arcs were critical by degree, so no completion was minimally strongly 4-connected.

The counts were identical for each \(\delta\in\{0,1,2,3,4\}\): among \(1{,}754^2=3{,}076{,}516\) internal-mask pairs, 14,016 failed strong 4-connectivity and 3,062,500 passed. The test combined labeled partitions of the two halves into cuts \((L,S,R)\) with both shores nonempty and \(|S|\le3\), without imposing symmetry. An empty \(L\to R\) crossing certified connectivity failure; a crossing consisting of one heavy arc would have certified that arc’s criticality. No strongly 4-connected completion had such a crossing.

As a direct check, take \(\delta=0\) and use offsets \((\{1,2\},\{0\},\{0\},\{1,2,3\})\) in row-major order on both halves, ordered \((P_1,P_2)\) and \((Q_2,Q_1)\), before applying the switch. This graph passed all 1,351 vertex-deletion checks and had ten vertices of each degree pair \((4,5)\) and \((5,4)\). Testing all 90 arc deletions confirmed exactly 74 critical arcs.

This rules out the proposed switch, not a counterexample elsewhere for \(k\ge3\).
