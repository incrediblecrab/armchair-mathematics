REPORT:

**No counterexample.** Every connected five-terminal cap on at most 15 vertices was tested in all 12 cyclic terminal orders. In **1,035,899** cases the all-distinct pentagon extended to five colours. Every one also admitted a directly checked four-colouring using four colours on the pentagon itself.

| Cap vertices | Cap types | Cap/order tests | All-distinct five extends | No four-colouring |
|---:|---:|---:|---:|---:|
| 5 | 1 | 12 | 1 | 0 |
| 7 | 6 | 72 | 25 | 0 |
| 9 | 52 | 624 | 394 | 2 |
| 11 | 536 | 6,432 | 5,387 | 0 |
| 13 | 6,374 | 76,488 | 68,468 | 48 |
| 15 | 86,577 | 1,038,924 | 961,624 | 660 |
| **Total** | **93,546** | **1,122,552** | **1,035,899** | **710** |

The census suppressed the five degree-two terminals to obtain a cubic multigraph kernel, then enumerated simple subdivisions up to kernel automorphism; the five-cycle was handled separately. Every such cap is obtainable by deleting an induced three-vertex path: attach the path’s five spare incidences bijectively to the terminals.

**All 710 four-colour failures were impossible with any palette.** The unrestricted test imposed transitive colour equality, inequality on edges, and exactly one equal pair in each cubic neighbourhood. Of the failures, 708 came from 59 already-impossible open caps. The other two are rebuildable: take \(K_4\) on \(0,1,2,3\), leave edge \(01\) intact, and subdivide \(02,03,12,13,23\) once with vertices \(4,5,6,7,8\), respectively. Join these terminals to a pentagon in order \((4,5,6,7,8)\) or \((4,5,8,6,7)\). Neither graph admits a proper 2-homogeneous colouring.

**Adding arbitrarily many ordinary rungs cannot rescue the hypothesis for these seeds.** A rung attaches two adjacent new vertices to two distinct current terminals, one to each, and makes the new vertices the replacement terminals. With four colours, each terminal is summarized exactly by its own colour and the one additional colour forbidden to its future neighbour. Across the 10,376 five-terminal states up to colour permutation, a two-rung lookahead invariant satisfied all 1,000 continuation inclusions. Every one of the 93,487 open-four-feasible seeds met the required initial sets for every positive rung length and closing order. The check also succeeded with independently decorated final spokes from the tested two-terminal network family; it did **not** certify arbitrary decorations on interior rung edges.

The hypothesis is ruled out for the finite census and its ordinary-rung extensions, not for arbitrary larger caps. The evidence supports the four-colour bound in these families; it does not settle Question 4.1.
