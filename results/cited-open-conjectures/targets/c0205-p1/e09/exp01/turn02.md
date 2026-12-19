REPORT:

The cyclic-cover hypothesis is ruled out for both \(t=3\) and \(t=4\). The maximum number of simultaneously critical heavy-arc representatives was **0 of 3**. In every strongly 3-connected completion, deleting **any one** of its \(3t\) heavy arcs preserves strong 3-connectivity.

| \(t\) | Degree-valid completions | Strongly 3-connected | Critical arcs per strong completion | Removable arcs per strong completion |
|---:|---:|---:|---:|---:|
| 3 | 18,252 | 18,252 | 33 | 9 |
| 4 | 1,127,844 | 968,256 | 44 | 12 |

These are labelled counts over all \((r,s,d)\) and all internal shift choices. For each two-vertex deletion \(S\), the computation tested partitions \(X,S,Y\) with nonempty \(X,Y\). No arc from \(X\) to \(Y\) certifies failure of strong connectivity; exactly the tested arc from \(X\) to \(Y\) certifies its criticality in a strong completion. **All** separator pairs were eligible for each fixed representative, without a rotation restriction. Smaller deletions are covered by padding \(S\) while retaining a vertex on each side.

Rotation extends the three negative witness results to all heavy arcs. Every other arc is critical by its tail’s outdegree three or its head’s indegree three. Thus none of the **986,508** strong completions is minimal. This excludes the specified family, not a counterexample elsewhere, and leaves the proposed \(k=3\) extension unresolved.
