REPORT:
**No counterexample exists in the proposed \(k=4,n=14\) family.** Of 1,693,440 labeled assignments, 10,500 passed the degree filter. Every one remained strongly connected under all 470 deletions of at most three vertices, and none had a \((4,4)\) vertex. All 10,500 failed minimality in the same way: **each of the 13 heavy arcs was individually dispensable**.

For each graph and each of the seven heavy-arc representatives \(u\to v\), the exact reachability test found that \(u\) could still reach \(v\) after deleting the arc and any set of at most three other vertices. Such a path replaces the deleted arc in any surviving route. Arc reversal through the partner involution covers the six remaining heavy arcs. The other 50 arcs were all critical: each leaves a vertex of outdegree four or enters a vertex of indegree four.

For a reproducible example, take diagonal index 0 and light path \(0,1,2,3\). Label \(p_i=i,\ q_i=7+i\); the out-neighbor masks, with bit \(j\) denoting head \(j\), are `(356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)`. After deleting \(7\to1\), four internally vertex-disjoint bypasses remain: \(7\to0\to2\to1\), \(7\to9\to1\), \(7\to12\to6\to1\), and \(7\to13\to5\to3\to1\). No three other vertices can block all four.

This rules out the specified construction, not the general \(k\ge3\) analogue; it does not challenge the \(k=2\) theorem.
