REPORT:

**The hypothesis is ruled out.** No minimally 6-extendable graph on 24 vertices with minimum degree at least 14 has exactly two unmatchable 12-sets that are complementary. This does not settle Conjecture 1.1 for graphs with other patterns of unmatchable sets.

In the initial search, all 24 inclusion-minimal cores of the \(5+7/5+7\) seed had minimum degree **13**, with 156–158 edges. Each core passed the matching-count test on all 2,704,154 mixed 12-sets and had a verified deletion witness for every edge. The exhaustive exclusion below does not depend on that sample.

Fix a present edge \(xy\) between the two smaller cliques; the degree floor guarantees one exists. If it is indispensable, deleting it destroys every perfect matching on some mixed 12-set \(S\). By Tutte’s theorem, after removing a barrier of size \(t\), the remaining vertices can be partitioned into \(t+2\) odd shores, with \(xy\) the only edge between shores. Indeed, restoring \(xy\) must join two odd components, and even components can be absorbed into an odd shore.

I enumerated these partitions for \(0\le t\le5\), up to permutations within each seed clique. For each partition I deleted **only** the required inter-shore edges other than \(xy\), rejected degree-floor violations, and counted perfect matchings on every mixed 12-set of the resulting maximal graph.

| Seed | Degree-feasible partitions for \(xy\) | Number of unmatchable mixed sets, by partition |
|---|---:|---|
| \(3+9/3+9\) | 2 | 10, 10 |
| \(3+9/5+7\) | 3 | 240, 50, 8 |
| \(5+7/5+7\) | 4 | 0, 8, 8, 0 |

Every positive entry excludes all further subgraphs in that branch: deleting edges cannot restore a matching.

The two zero entries are equivalent by swapping halves. Label the four consecutive cliques \(0\!:\!4,\ 5\!:\!11,\ 12\!:\!16,\ 17\!:\!23\), with \(xy=(0,12)\). The representative branch requires deleting \((5,12),(0,13),(5,13),(0,14),(5,14)\). Vertex 0 has now used its entire allowance of two deletions, so every \((0,d)\), \(17\le d\le23\), must remain. For \((0,17)\), exhaustive witness enumeration gave **one** compatible additional deletion mask: \(\{(1,17),(2,17),(3,17),(4,17)\}\). By symmetry the same requirement holds for each \(d\). Vertex 1 would therefore lose seven edges, but can lose at most two.

**Why the three seeds suffice:** If an unmatchable half had a nonempty Tutte barrier, replacing one barrier vertex by a vertex of the opposite half would yield a mixed unmatchable 12-set: deleting the modified barrier leaves exactly the same odd components. Thus each bad half already splits into two odd unions of components with no edges between them. Every vertex has at least two neighbors inside its half by the degree floor, so neither union is a singleton. The only possible splits are \(3+9\) and \(5+7\), exactly those exhausted above.
