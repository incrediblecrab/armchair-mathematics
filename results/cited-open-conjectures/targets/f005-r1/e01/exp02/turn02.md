REPORT:

**No.** The seed is a pure normal 3-dimensional complex on 10 vertices with \(\operatorname{fd}=1\) and diameter \(7>10-4=6\). The proposed gluing has no seam shortcut and gives a counterexample for every \(n\ge10\).

**Exact seed certificate.** The following are all 14 tetrahedral facets on vertices \(0,\ldots,9\), grouped by their computed dual-graph distance from `0127`. Adjacency means sharing exactly three vertices.

| Distance | Facets |
|---:|---|
| 0 | `0127` |
| 1 | `0257`, `1237` |
| 2 | `0258`, `1367` |
| 3 | `0568`, `1368` |
| 4 | `0368`, `1568` |
| 5 | `0348`, `1569` |
| 6 | `0349`, `1459` |
| 7 | `3459` |

All-pairs distances give diameter 7. Enumerating all subsets of the facets gives face counts \((1,10,37,40,14)\) by cardinality \(0,\ldots,4\). For **all 102 faces**, including the empty face, the facets containing that face induce a connected dual subgraph. For each of the **101 nonempty faces** \(\sigma\), the maximal cliques of the link graph were exactly the sets \(F\setminus\sigma\) for facets \(F\supseteq\sigma\). Thus every nonempty link is flag. The complex itself is not flag: `013` is absent, while its edges `01`, `03`, `13` occur in `0127`, `0348`, `1237`, respectively.

**Chain certificate.** In each successive copy identify the old exit `3459` with the new entry `0127` by \(3\mapsto2,\ 4\mapsto0,\ 5\mapsto7,\ 9\mapsto1\), keeping all other vertices fresh. The only exit triangles used by old neighbors are `349` and `459`; their images are `012` and `017`. Neither is among the new entry triangles used by neighbors, `027` and `127`. Hence no dual edge bypasses the common facet. Deleting it in the two-copy computation gave components of sizes 13 and 13. Entry and exit are disjoint within each copy, so nonconsecutive copies do not meet.

For a tail of length \(s\), append the consecutive four-vertex windows of \((3,5,9,x_1,\ldots,x_s)\) in the last copy’s labels, with all \(x_i\) fresh. Only the exit contains `359`, and each later attachment triangle contains the newest vertex, so each step adds exactly one dual edge. At a block seam, the connected stars of a shared face meet at the common facet; at a tail attachment they are joined by the new dual edge. Shared vertex links are unions of flag links along a simplex, with no edge between the exclusive vertices of opposite pieces. Thus normality and local flagness persist, and no attachment fills the original missing triangle `013`.

All 42 cases \(1\le t\le7,\ 0\le s\le5\) passed the exact face, link, and distance checks. For arbitrary \(t\ge1\), the mandatory seams force seven steps per block from first entry to last exit. No pair can require more than the sum of the block diameters and the tail length. Therefore
\[
n=6t+4+s,\qquad \operatorname{diam}=7t+s.
\]
Taking \((t,s)\) to be the quotient and remainder of \(n-4\) by 6 gives diameter **\(n-4+\lfloor(n-4)/6\rfloor\)** for every \(n\ge10\). The diameter-to-Hirsch ratio tends to \(7/6\); this refutes the proposed Hirsch bound, not the paper’s upper bound \(2(n-4)\).
