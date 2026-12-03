REPORT: The hypothesis is ruled out at \(k=2\). Every admissible subdivision of a finite tree of triangular-face gluings of \(K_4\) and octahedral pieces admits a \((5:2)\)-coloring. Thus \(\chi_f\le 5/2\) throughout this family. This does not decide the conjecture for other planar graphs.

Of the **253,780,622 ordered pairs** of bare octahedral disks with matching ordered boundary metrics, none had disjoint masks; every pair shared at least two boundary-coloring orbits. The recursive test also reached an exact fixed point:

| Composition round | \(K_4\) cases | Octahedron cases | Inclusion-minimal masks across 20 ordered metrics |
|---|---:|---:|---:|
| Empty-interior triangles as children | 272 | 68,742 | 23 |
| First-round minimal masks as children | 477 | 268,857 | 23, unchanged |

The fixed point has a short description. Write the metric in edge order \(ab,ac,bc\), and write \(12\) for the color set \(\{1,2\}\). Up to permuting boundary vertices, only two metrics lose any feasible boundary orbit:

- At \((1,1,1)\), the unique minimal mask omits exactly the orbit of \((12,13,14)\).
- At \((1,2,2)\), there are two minimal masks. One omits exactly the orbit of \((12,13,45)\); the other omits exactly the orbit of \((12,13,23)\). **No realized disk excludes both.**

For the computation, a tightened edge of label \(d\) required walks of both lengths \(2d\) and \(7-2d\) between its endpoint colors in the disjointness graph of the ten 2-subsets of \([5]\). Matching these labels prevents a separator excursion from shortening either parity: a shorter route joined to the complementary boundary path would give an odd closed walk of length less than seven. For each piece, the enumeration imposed **all** child masks on the same coloring before projecting onto the parent face. Projection is monotone, so replacing each child mask by a contained realized minimum suffices for induction. The unchanged, nonempty antichains therefore certify arbitrary finite depth, not just the two rounds enumerated.
