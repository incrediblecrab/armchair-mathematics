REPORT:

**No counterexample. Every cyclic word in the tested tile alphabet admits the conjectured 4-coloring**, including arbitrary mixtures, powers, and notch depths. The hypothesis is dead for this family; the computation does not settle Conjecture 1.4 for other near-triangulations.

The alphabet comprised the bare wheel triangle, 6 rooted slit hexagonal bipyramids, 75 rooted slit flipped double-pentagon tiles, and the notched sectors. For the double pentagons, each side of a 5-cycle was triangulated by an apex or a fan, sharing only rim edges; one legal edge flip preceded the slit. A slit deleted one edge and used any vertex of the resulting outer quadrilateral as hub, with its two boundary neighbors as ordered seams. A notched sector started at a wheel triangle; each layer added a new rung, either diagonal between consecutive rungs, and any subset of the two longitudinal edges. All eight layer choices were allowed independently.

**Exact certificate for arbitrary lengths:** Fixing the hub color by symmetry, I enumerated tile records using distinct colors on *open neighborhoods*, without requiring properness. The 64 interface states tracked the seam color and incoming neighbor-color mask. A closed transition accepted when every seam saw three colors and the accumulated hub mask contained a triple. The arbitrary-depth notch computation closed on 29 suffix states after checking all 232 one-layer extensions. The joint alphabet reduced to 10 inclusion-minimal transfer relations.

| Word length | Accepting diagonal-state counts for the remaining minimal products | Products not covered by a shorter checked relation |
|---|---|---:|
| 3 | 12, 18 | 2 |
| 4 | 18, 18 | 1 |
| 5 | 18, 18, 36 | 0 |

Every count is positive. Since appending a tile preserves relation inclusion, any longer failing word would yield a shorter failing word. Thus closure at length 5 rules out failure at **all** lengths at least 3, not just the enumerated lengths.

For lengths 1 and 2, I used the actual simple quotient and recomputed \(\min(\deg(v),3)\) after identifications. All 82 one-tile wheel/bipyramid/double-pentagon cases, all 232 nonempty notch first-layer/suffix cases, and all 6,105 unordered two-tile representative pairs accepted. The bare five-rim wheel control had exactly **120** valid labeled maps.
