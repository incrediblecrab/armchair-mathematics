REPORT:

The exhaustive search found **no universal-free \(K_4\vee P_6\)-saturated graph on 14 vertices with at most 54 edges**. Together with the universal-vertex case and the 55-edge construction, this gives \(\operatorname{sat}(14,K_4\vee P_6)=55\). It confirms the conjecture at this parameter triple, not in general.

The rooted-witness identity gives \(e(G)\ge 28+4\delta\), excluding \(\delta\ge7\). The common-\(4\)-clique condition and absence of universal vertices give \(\delta\ge5\). For each remaining degree, the search enumerated \(G[N(v)]\) and the neighborhoods into \(N(v)\) of all nonneighbors of \(v\), up to relabeling:

| \(\delta\) | Cut-profile orbits | Passed root-degree bound | Passed neighborhood feasibility | Root templates | Feasible completions |
|---:|---:|---:|---:|---:|---:|
| 5 | 12 | 6 | 4 | 1,850 | 0 |
| 6 | 657 | 196 | 1 | 0 | 0 |

In every profile reaching the root search, the edge cap forced some nonneighbor \(u\) of \(v\) to have degree at most 7. Neither endpoint could therefore be a degree-9 center in \(G+vu\): the added edge had to be a consecutive path edge. The search enumerated its possible center cliques and ordered path extensions, merging templates that forced the same undecided edges. **None extended to a graph satisfying the necessary degree, edge-count, and common-clique conditions.**

For the upper bound, take \(K_4\vee T\), where \(T\) has a root with three children, each with two leaf children. The exact containment test found no target and returned a center clique and ordered six-vertex path for **all 36 missing-edge additions**. This graph has \(6+40+9=55\) edges. For the remaining lower-bound case, deleting a universal vertex leaves a \(K_3\vee P_6\)-saturated graph on 13 vertices, requiring 42 edges by Theorem 1.2; restoring the vertex gives at least \(42+13=55\).
