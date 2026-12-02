REPORT:

**No counterexample.** The rematching hypothesis is exhausted for the specified seed: every strongly 3-connected construction without a \((3,3)\) vertex has at least **15 removable arcs**. This bound is attained and is independent of the three port bijections.

| Incidences deleted per block | Matrices tested | Expanding port pairs | Degree-admissible ported matchings | Sharp minimum removable arcs in 27 vertices |
|---:|---:|---:|---:|---:|
| 0 | 1 | 7,056 | 1,361,772 | 21 |
| 1 | 40 | 87,168 | 4,287,684 | 18 |
| 2 | 780 | 405,649 | 2,167,404 | 15 |

The local test is **exact** here, not just a pruning rule. Suppose deleting a set \(S\) of at most two vertices leaves a partition \(L,R\) with both sides nonempty and no arc from \(L\) to \(R\). Write \(s_i\) for the number deleted in block \(i\). If \(L\) meets block \(i\), its internal out-neighbors outside \(L\) lie in \(S\), so local expansion requires at least \(3-s_i\) outgoing ports in \(L\). If \(R\) meets block \(i+1\), reverse expansion likewise requires at least \(3-s_{i+1}\) incoming ports in \(R\). Since \(s_i+s_{i+1}\le2\), these counts sum to more than three: every port bijection would send an arc from \(L\) to \(R\). Thus the block after one meeting \(L\) cannot meet \(R\), and must itself meet \(L\). Going around the cycle contradicts \(R\ne\varnothing\). Conversely, a failed local test gives a set in one block with at most two external neighbors in the tested direction, directly witnessing failure of strong 3-connectivity.

This argument still applies after deleting an unmatched internal incidence. Thus **every incidence whose deletion preserves both local tests is a globally removable arc unless the matching discards it**. Even the best matchings left 7, 6, and 5 such incidences per block, respectively. Each interblock arc is critical: delete it and the other two outgoing port vertices of its block.

**Sharp near miss.** Using zero-based indices, delete incidences \((0,0),(1,6)\), choose \(O=(0,2,4)\), \(I=(0,4,6)\), and match rows to columns by \((1,7,3,8,0,2,4,6,5)\). Link each \(O\) to the next \(I\) in the listed order. The resulting 96-arc digraph has no \((3,3)\) vertex and passes all 379 vertex-deletion checks, but only 9 of its 24 heavy arcs are critical. Numbering vertices by row within consecutive blocks, deleting \(2\to5\) leaves three internally disjoint bypasses: \(2\to6\to5\), \(2\to8\to5\), and \(2\to15\to14\to9\to22\to7\to5\). For **all 216** independent link choices, direct reachability also passed all 379 checks both before and after deleting \(2\to5\).

This excludes the specified cyclic-block family, not a counterexample elsewhere for \(k\ge3\); it does not challenge the \(k=2\) theorem.
