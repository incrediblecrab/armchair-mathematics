REPORT:

**No counterexample exists in the specified affine direction family for \(5\le k\le96\), for any prime \(p\ge11\).** For \(11\le p\le4096\), the exclusion holds for every \(k\ge5\). Whenever \(k\le s+2\) in these ranges, the graph contains an induced \(P_k\). When \(k>s+2\), \(s\le k-3\) cops suffice: one cop can move onto each allowed line through the robber, covering every reply. No graph required a game solve.

At \(k=6\), the standard staircase rejected **1,754 of 1,772** parameter triples in the finite search. Exact path search rejected the remaining 18, all at \(p\in\{11,13,17,19\}\). For example, at \((p,g,s)=(11,8,7)\), every standard staircase fails, but these vertices in order induce a \(P_6\):
\[
(0,0),\ (1,0),\ (1,3),\ (4,8),\ (10,8),\ (2,10).
\]
Their consecutive slopes are \(0,\infty,9,0,8\). The nonconsecutive slopes are exactly \(\{2,3,5,7,10\}\), disjoint from the allowed set \(\{\infty,0,1,4,6,8,9\}\).

In the \(k\le64\) sweep, only 82 of 4,853,114 prime–primitive-root pairs remained after testing staircases with step directions among \(\{\infty,0,1,g\}\); DFS found verified paths for all 82. The overlapping extension through \(p=35{,}339\) needed no DFS. Beyond \(4(k-2)^2\), at most \((s-2)(k-2)<p-1\) nonzero staircase multipliers cause a chord, so one always works.

This family is unpromising as a counterexample source: even where every tested staircase failed, the obstruction was still an explicit induced path. The computation does not settle the remaining larger parameters or the general conjecture.
