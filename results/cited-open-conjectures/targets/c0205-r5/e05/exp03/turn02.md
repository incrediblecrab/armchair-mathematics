REPORT:
**All 120 forward bijections admit a strongly 4-connected completion, but none admits even one critical heavy arc.** The near-tournament hypothesis is ruled out; it gives no counterexample to the higher-\(k\) analogue.

The exact cut enumeration found 1,212 ordered partitions \((P,S,Q)\) with nonempty shores, \(|S|=3\), and no internal arc from \(P\) to \(Q\). Across the 120 bijections, 72,720 cut occurrences also had no forward crossing. For each, the number of heavy crossings is at least
\[
\sum_{y\in P\cap Y}d_H^+(y)-\sum_{x\in X\setminus Q}d_H^-(x),
\]
because the second sum bounds how many heavy arcs from \(P\) can land outside \(Q\). **The minimum computed bound was 2.** Thus no heavy arc can be the unique crossing of a cut. This also covers smaller separators: any disconnection after deleting fewer than three vertices persists when the separator is enlarged to three while preserving a vertex on each shore.

As a direct check, one completion had outgoing row masks, with \(X=0,\ldots,7\), \(Y=8,\ldots,15\), and bit \(j\) denoting head \(j\):
`[270, 60, 120, 240, 736, 1217, 2179, 16391, 12992, 15392, 14608, 53272, 57356, 51206, 34561, 1795]`.
It passed all **697** vertex-deletion checks: \(1,16,120,560\) at sizes \(0,1,2,3\). Deleting any one of its 13 heavy arcs still passed all 697; deleting any one of the other 59 arcs failed at least one. The obstruction is minimality, not connectivity.
