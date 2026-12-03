REPORT:

Every projected \(H\) mask contained an existing minimal mask for the same ordered triangle metric. **Zero containment failures occurred**, so adding \(H\) leaves the library at 23 minimal masks over 20 ordered metrics. At \(k=2\), no finite tree of these \(K_4\), octahedral, and \(H\) pieces is a counterexample.

| Unfilled face of \(H\) | Patch/mask pairs covered | Projections tested after reduction | Containment failures |
|---|---:|---:|---:|
| \((1,u,z)\) | 566,846,756 | 3,009,035 | 0 |
| \((1,z,0)\) | 571,016,120 | 3,089,153 | 0 |

These faces represent both face orbits. The computation imposed the child masks simultaneously on the other eleven faces and matched the two patches using the 107 color orbits of the **ordered** separator \((1,u,4,v)\) under permutations of the five colors. On the side opposite the unfilled face, it sufficed to test inclusion-minimal seam masks: enlarging a seam mask can only enlarge the outer projection. The smallest projection contained two boundary orbits for each face representative.

Thus an \(H\) child can always supply every boundary coloring promised by some old mask, up to color relabeling. Induction preserves \((5:2)\)-colorability at every finite gluing depth. This closes the proposed counterexample route, not Conjecture 1 in general.
