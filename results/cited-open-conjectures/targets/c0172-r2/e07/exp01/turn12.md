REPORT:

**No counterexample exists in the proposed family.** The computation certifies Conjecture 1.4 for every finite tree of these pentagonal junctions, including trees with marked sleeves between junctions, arbitrary dihedral placements, and independently guarded central triangles. It does not settle the conjecture for other near-triangulations.

The original 72 frontier sets did not close: four guarded pairs guaranteed no finished boundary word. For one such pair, unrestricted enumeration of its 33-vertex realization found **16** finished boundary words. The missing information was *which* boundary vertices already saw three colors.

I retained that information as a five-bit mask \(D\). Each profile promises a coloring in which every vertex in \(D\) already sees three colors. For a proper three-color boundary word, a stronger profile also promises that each remaining vertex either sees three colors or sees the unused fourth color. At a junction, both child promises were combined with the actual junction-neighbor colors **before** testing \(x\) and \(y\). No shared-path word or edge inequality was imposed.

The enriched frontier grew from 72 to **107** inclusion-minimal sets, then stabilized. The final closure audit was:

| Construction | Images tested | Images containing a frontier member |
|---|---:|---:|
| Marked cap | 32 | 32 |
| Marked sleeve | 2,739,200 | 2,739,200 |
| Junction, unguarded | 11,449 | 11,449 |
| Junction, guarded | 11,449 | 11,449 |

Every frontier member contains **5–22 finished boundary words**, each guaranteeing that all five boundary vertices see at least three open-neighbor colors. Closure therefore gives a coloring by induction at **every finite depth**, not just the depths searched.

For reproduction, take the inclusion-minimal dihedral images of the enriched cap and one-sleeve transfers from the supplied 72 sets, then close under both junction transfers. The resulting 18 dihedral representatives have SHA-256 `c930190d077f430e0e14bb45eee3e3d66d2b47e8a151777d21db63b3f515134e` when sorted lexicographically and serialized as 51 little-endian `uint64` values per row, with profile bit \(D+32s\) for strong flag \(s\).
