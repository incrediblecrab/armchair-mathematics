REPORT:
**No counterexample occurs in this family.** Of the 15,660 labeled assignments, 15,370 were simple. All 15,370 had minimum indegree and outdegree at least 3 and no \((3,3)\) vertex. Exactly 7,760 passed all 172 vertex-deletion connectivity tests; **none** had every heavy arc critical.

For each heavy arc \(u\to v\), the test removed the arc and checked whether \(u\) could still reach \(v\) after each of the 120 vertex-pair deletions avoiding its endpoints. Every strongly 3-connected survivor had at least **10 dispensable arcs**, with equality in 44 assignments. In 26 assignments all three repair arcs were critical, so the repair itself was not always the obstruction.

One assignment attaining 10 twists \(0\to2\) and \(1\to0\) and adds \(9\to0,\ 17\to6,\ 8\to15\), numbering the second sheet by adding 9. It has 63 arcs, of which 53 are critical. For an explicit failure of minimality, deleting \(1\to5\) leaves three internally vertex-disjoint bypasses: \(1\to8\to0\to5\), \(1\to4\to6\to7\to5\), and \(1\to9\to2\to5\). No two other vertices can block all three. This exhausts the specified construction without settling the general \(k\ge3\) question.
