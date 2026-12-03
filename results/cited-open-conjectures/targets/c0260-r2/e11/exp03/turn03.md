REPORT: No counterexample. Every one of the **490 base-edge orbits** admitted all three stub signatures \(A,S,C\). For each orbit, I constructed two colorings of the full cubic triple: one with three strong hub edges and one with two ordinary hub edges. All **980 colorings** passed a direct line-graph distance check.

| Base order | Distinct bases | Root edges before symmetry | Edge orbits | Orbits with \(A,S,C\) | Triple order |
|---:|---:|---:|---:|---:|---:|
| 18 | 2 | 54 | 15 | 15 | 58 |
| 20 | 6 | 180 | 102 | 102 | 64 |
| 22 | 20 | 660 | 373 | 373 | 70 |

The base counts match the published snark census of Brinkmann et al. for girth at least five and cyclic edge-connectivity at least four. Thus the **identical-three-lobe hypothesis is dead at all three target orders**. The absence of a perfect matching did not force even one of the two tested hub patterns to fail.

**Rebuildable order-70 certificate.** Decode the graph6 string `UgAQpW?_?O?@?@?G?A??Q?@W?Ap@??_?C?a??C?W` with vertices numbered from 0. Subdivide edge \((0,1)\) with vertex 22 and add stub \((22,23)\). In lexicographic order of edges, smaller endpoint first, a clean-strong coloring is `40304132103210001452510431210100102`, with ordinary colors 0 and 1. Take three copies and identify their vertices 23 into one hub. In the three copies, respectively, replace `012345` by `012534`, `013524`, and `014523`. The hub colors are \(2,3,4\); the exact minimum distances between distinct edges of each color, in color order, are **\((2,2,3,3,3,3)\)**.

This excludes the proposed family, not a counterexample elsewhere to the \((1^2,2^4)\) conjecture. The separate \((1,2^7)\) question is reported in the supplied paper as settled affirmatively by [9].
