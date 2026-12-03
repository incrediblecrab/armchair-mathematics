REPORT:

**No qualifying \(H\) exists on 8, 9, or 10 vertices**, for any of the four root-neighborhood overlaps. The splice hypothesis is ruled out at these orders. Any counterexample from this construction needs \(|H|\ge 11\), so its double would have at least 20 vertices.

| \(|H|\) | Degree profiles surviving the witness count, by overlap \(0,1,2,3\) | Surviving connectivity |
|---:|---:|---:|
| 8 | 14, 26, 22, 8 | 0 |
| 9 | 28, 44, 34, 12 | 0 |
| 10 | 44, 62, 46, 16 | 0 |

The decisive computation tested whether two heavy arcs with a common head could both have sole-crossing witnesses with \(z\) on the tail shore. For each witness pair, I kept **every arc allowed by both cuts in the same digraph**. Across 14,400, 92,416, and 565,504 cut pairs at the three orders, respectively, every such graph either had head indegree below four or admitted a separating set of at most two vertices. Removing more arcs cannot repair either failure. Reversal gives the common-tail obstruction.

To see why this rules out every profile, let \(A\) and \(B\) be the nonroot vertices of outdegree three and indegree three, respectively. They are disjoint. Let \(t\) count the remaining nonroot vertices, \(q=|A_H(A,B)|\), and \(q_z\) count arcs from \(A\) to \(z\) or from \(z\) to \(B\). Each heavy arc must use either its head’s witness slot or its tail’s, and the computation shows that no slot can be used twice. Root contacts block \(6-q_z\) slots. Thus the heavy count is at most \(|A|+|B|+2t-6+q_z\). Counting arcs by degree then gives
\[
q\le \min(|A|,|B|)-2t-3.
\]
At all three orders this forces \(t=0\), \(q\le1\), and both classes to have at least three vertices. **Delete \(z\) and, if the sole \(A\to B\) arc exists, its tail.** Both classes still have surviving vertices, but no path goes from \(A\) to \(B\). This contradicts strong 3-connectivity.

The order-10 conclusion comes from this cut obstruction, not from treating the SAT timeouts as negative results. No counterexample was found; the general \(k=3\) question remains unresolved.
