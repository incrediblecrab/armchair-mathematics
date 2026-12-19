REPORT:
No counterexample. Replacing all arcs incident to one vertex **did not reduce the minimum joint count on any of the 23 eligible cores**. The search was exhaustive for each core, not for all digraphs of either order.

| Order | Best of 32 seeds (ID; joints) | Removed vertex \(z\), zero-based | Neighborhood pairs tested | Pairs with every arc critical | Minimum joints on each listed core |
|---|---|---|---:|---:|---:|
| 15 | 25; 9 | 2, 3, 7, 8, 10, 11, 12, 14 | 2,197 | 377 | 9 |
| 17 | 2; 10 | 0–7, 9–13, 15, 16 | 96,902 | 442 | 10 |

The clearest obstruction was at \(n=17,\ z=6\). Among 11,025 neighborhood pairs preserving strong 3-connectivity and making every arc incident to \(z\) critical, the minimum was **6 joints**. Only 60 pairs also made every old arc critical, and their minimum was **10**, exactly the seed count. At \(n=15\), no pair improved on 9 even before checking old arcs.

The computation enumerated both inclusion-minimal source/sink hitting-set families and tested each old arc on \(H-e\). For one minimizing extension of every listed core, it also directly checked all 121 or 154 intact vertex deletions of size at most two and found a failing deletion for every arc. The nine unlisted cores each contained a \((2,2)\) vertex, necessarily a joint in every strongly 3-connected extension.

**Verdict:** this one-vertex replacement strategy is unpromising on the selected seeds. The results are consistent with the \(k=3\) analogue but do not establish it.
