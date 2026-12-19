REPORT:
No counterexample. In the specified order-16 switch family, the maximum was **46 critical arcs out of 56** at all three switch counts. Reducing the number of heavy arcs from 13 to 11 did not reduce the minimum of ten dispensable arcs.

| Switches | Heavy arcs | Maximum critical heavy arcs among strongly 3-connected repairs | Pairings attaining maximum |
|---:|---:|---:|---:|
| 5, core only | 13 | 3 | 4 |
| 6, core only | 12 | 2 | 4 |
| 7, matching released, stated filters applied | 11 | 1 | 3,146 |

At seven switches, the exclusion also holds **without assuming witnesses have an all-high side**. Of 24,954 eligible heavy supports, 134 allowed a separate sole-crossing cut for every heavy arc after local repair constraints. **None** admitted a single retained reverse triple compatible with witnesses for all eleven arcs.

One seven-switch maximizer has outgoing masks `[40968,10304,16560,36928,26112,18692,9218,2820,36872,1424,833,4258,32792,67,39,4105]`. It has eight vertices of each degree pair \((3,4)\) and \((4,3)\), and passed all 137 vertex-deletion tests. Repeating all 137 tests after each of its 56 individual arc deletions found exactly one critical heavy arc: \(11\to12\), the sole arc from \(L\) to \(R\) for partition masks \((L,S,R)=(28406,257,36872)\). Deleting \(4\to13\), for example, preserved strong connectivity in all 137 tests.

This switch hypothesis is exhausted under its stated filters. It does not settle the general \(k=3\) question or challenge the \(k=2\) theorem.
