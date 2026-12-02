REPORT:

**The concentrated-indegree hypothesis is excluded.** At \((k,n)=(3,14)\) with \((x,y,h,t)=(6,8,11,3)\), if the unique heavy arc \(u\to v\) entering the indegree-six vertex is critical, **at most one of the other ten heavy arcs can be critical in the same digraph**. This bound is attained. Minimality requires all eleven, so this profile gives no counterexample.

The search covered every possible witness size. In a sole-crossing cut \(L,S,R\) for \(u\to v\), all five vertices of \(X\setminus\{v\}\) send to \(v\), so none can lie in \(L\). Thus \(L\subseteq Y\). Every vertex of \(Y\) has outdegree four: if \(L=\{u\}\), then \(u\) has at most the three successors in \(S\cup\{v\}\); if \(|L|=2\), the nonroot vertex has at most three successors in \(L\cup S\). Hence \(3\le |L|\le8\).

| \(|L|\) | Rooted-cut orbits | No strongly 3-connected completion | Best: 0 other critical | Best: 1 other critical |
|---:|---:|---:|---:|---:|
| 3 | 222 | 162 | 37 | 23 |
| 4 | 232 | 190 | 38 | 4 |
| 5 | 219 | 209 | 10 | 0 |
| 6 | 171 | 171 | 0 | 0 |
| 7 | 82 | 82 | 0 | 0 |
| 8 | 18 | 18 | 0 | 0 |
| **Total** | **944** | **832** | **85** | **27** |

These orbits cover 179,568 labelled rooted cuts for the fixed matching; 36,285 extend to a strongly 3-connected adjacency. Turn 5’s bitmaps identify the individual orbits. The upper bounds required the claimed critical arcs to have sole-crossing witnesses **in one adjacency**, not in separate completions. Of the 944 cases, 451 failed the degree-margin flow test and 342 failed connectivity even in the union of possible arcs. All 151 remaining SAT upper-bound refutations were independently checked by reverse unit propagation: 725,429 additions, no failures.

**Example attaining the bound, not a counterexample.** Use \(X=\{0,\ldots,5\}\), \(Y=\{6,\ldots,13\}\), and put \(i\to j\) exactly when bit \(j\) of row \(i\) is set. The rows in vertex order are `[74,137,266,37,42,14,3600,13568,13440,2136,2640,8229,549,4496]`. All 106 deletions of zero, one, or two vertices preserve strong connectivity. Exactly 41 of 50 arcs are critical, including exactly two heavy arcs:

| Sole crossing | \(L\) | \(S\) |
|---|---|---|
| \(9\to3\) | \(\{6,9,10\}\) | \(\{4,11\}\) |
| \(13\to4\) | \(\{7,8,13\}\) | \(\{10,12\}\) |

For example, deleting \(6\to4\) leaves three internally disjoint bypasses: \(6\to9\to4\), \(6\to10\to4\), and \(6\to11\to13\to4\). Thus a \(Y\)-only witness does occur, but in this profile it cannot coexist with the criticality needed for minimality. The general \(k\ge3\) question is not settled by this exclusion.
