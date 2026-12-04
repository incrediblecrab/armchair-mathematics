REPORT:

No counterexample. Every legal extension of the 107 connected tight cores in the specified census, including nonmaximal cores, has **\(\chi_f=8/3\)**. The matching-plus-isolates hypothesis is ruled out for these core orders.

| Core order | Cores | Legal nonempty extensions | Infeasible |
|---:|---:|---:|---:|
| 8 | 1 | 3 | 0 |
| 16 | 6 | 20 | 0 |
| 24 | 16 | 131 | 0 |
| 32 | 84 | 1,228 | 0 |
| **Total** | **107** | **1,382** | **0** |

Counts fix one labeling per core, ignore the names of new vertices, and omit leaves and unattached vertices. Planarity, triangle-freeness, and the degree bound were checked on each whole extension.

**One rational distribution per core sufficed for all its extensions simultaneously.** Across the census, the only legal single-component placements were 70 isolated new vertices attached to two core vertices and 287 new edges with one core neighbor at each end. With core marginals \(3/8\), write \(t=\Pr(u,v\in I)\) for the two attachment sites. The isolated vertex needs \(1/4+t\ge3/8\); the new edge needs \(1-t\ge6/8\). The distributions were supported on maximum core sets, and normalization, every core marginal, and every applicable inequality were verified by exact integer arithmetic after clearing denominators.

Thus every extension attains marginal \(3/8\) at every vertex. No larger common marginal is possible: its restriction to the tight core would have expected size greater than the core’s independence number. This settles the tested family, not the general fractional conjecture.
