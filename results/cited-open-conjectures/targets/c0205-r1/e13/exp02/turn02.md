REPORT:

**None of the 12 placements supports all 21 heavy arcs jointly.** The same arc fails in every placement: \(a\to b\) in the tree whose gateway tail has heavy degree 1. In any strongly 3-connected realization of those placements, that arc is removable. Thus the proposed family gives no counterexample.

With gateway tail degrees ordered \(1,2,3\), the exact counts of heavy arcs admitting a separator **individually**, before imposing connectivity, were:

| Gateway head degrees | Cycle shift \(+1\) | Cycle shift \(+2\) |
|---|---:|---:|
| 123 | 14 | 14 |
| 132 | 15 | 15 |
| 213 | 15 | 13 |
| 231 | 13 | 15 |
| 312 | 15 | 13 |
| 321 | 13 | 12 |

For each placement, the two adjacency matrices had feasible degree margins. The search enumerated every nonempty pure side \(L\subseteq Y\cup Z\) or \(R\subseteq X\cup Z\), requiring its boundary after arc deletion to have size two and exclude the opposite endpoint. Requiring all 21 witnesses on the same matrices was infeasible; requiring just the specified \(a\to b\) witness was already infeasible. No candidate therefore reached the 232 connectivity checks. This rules out the 12 placements, not the general \(k=3\) analogue.
