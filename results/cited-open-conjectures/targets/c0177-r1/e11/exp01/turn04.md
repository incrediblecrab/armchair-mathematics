REPORT:
**No counterexample exists in either tested family.** Every assembly over \(K_5\) and every assembly over the octahedron \(K_6-\{01,23,45\}\) admits a \((1,1,2,3)\)-packing colouring. This rules out the proposed construction on both quotients, not a counterexample elsewhere.

| Quotient | Vertices | Assignments after local Petersen symmetries | Orbits under quotient relabelling | Colourable orbits |
|---|---:|---:|---:|---:|
| \(K_5\) | 50 | 759,375 | 6,533 | 6,533 |
| Octahedron | 60 | 11,390,625 | 239,920 | 239,920 |

The 75 unordered pairs of vertex-disjoint Petersen edges split into two automorphism orbits of sizes 15 and 60. With ports assigned to four ordered neighbours, these give 3 and 12 local states, respectively. All mixtures were included. For every assembly representative, the full colouring CNF used BFS distances in the **assembled graph**, with no bound on the number of radius-3 vertices. Every SAT witness was independently checked for same-colour conflicts along walks of lengths up to its radius. The witnesses used 2–6 radius-3 vertices over \(K_5\) and 2–8 over the octahedron; these are observed counts, not minima.

**Reproducible mixed \(K_5\) witness.** Number the Petersen vertices \(0,\ldots,9\) by the lexicographic order of the two-element subsets of \(\{0,1,2,3,4\}\), joining disjoint subsets. In quotient blocks 0 and 1 use port tuple \((0,7,1,6)\); in blocks 2, 3 and 4 use \((0,7,1,5)\). For each tuple \((a,b,c,d)\), delete \(ab\) and \(cd\), then assign the four ports in tuple order to the other blocks in increasing order. With \(A,B,C,D\) of radii \(1,1,2,3\), a checked colouring in block and vertex order is `ACCBAAADBB CDACBABABA BBCABBDBAA DCACBABABA BCDCBBBAAA`.
