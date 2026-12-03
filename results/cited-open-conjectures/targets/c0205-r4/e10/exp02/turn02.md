REPORT:
**The proposed \((k,n)=(3,18)\) family contains no counterexample.** All **3,735,552** orientation assignments are strongly 3-connected and have no \((3,3)\) vertex, but in every one the nine singly directed arcs can be deleted **simultaneously** without losing strong 3-connectivity.

Exhaustive two-switch enumeration, deduplicated by exact isomorphism, found 94 simple cubic graphs on 12 vertices: 9, 4, 24, and 57 of edge connectivity 0, 1, 2, and 3, respectively. Each of the 57 eligible bases gave exactly 128 distinct line-graph perfect matchings via the even-indegree orientations, for **7,296 base/matching cases**.

For each case, I removed all nine matching edges and tested the remaining bidirected graph after each of the 153 vertex-pair deletions. **All 1,116,288 tests left a single component of size 16.** Bidirectionality makes that component strongly connected. This also covers smaller deletions: any unreachable ordered pair would remain unreachable after padding the deletion to size two while preserving both endpoints.

Thus **zero matchings survived the criticality test**; no direction-specific bridge search was needed. This excludes the support family, not the general \(k\ge3\) analogue.
