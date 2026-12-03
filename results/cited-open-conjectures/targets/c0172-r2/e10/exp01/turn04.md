REPORT:
**No counterexample exists within three permitted edits of the right shore, with the left shore and its marking fixed.** All **552,665,088** right-shore marking cases on **7,380** legal, distinct shores admit a valid four-coloring. This rules out the hypothesis for the specified edit radius, not for near-triangulations in general.

The published markings reproduced 32 normalized left seam words and 56 right seam words, with intersection exactly `{01201232}`. After deduplication fixing the ordered seam and rejection of unintended shared edges, the exact counts were:

| Minimum edits | Legal right shores | Marking cases certified |
|---:|---:|---:|
| 0 | 1 | 2,048 |
| 1 | 29 | 188,416 |
| 2 | 503 | 11,112,448 |
| 3 | 6,847 | 541,362,176 |

For each uncovered marking, SAT searched over all 32 left words without imposing properness. Each witness certified every marking contained in its rainbow faces that touched every deficient off-seam vertex: coloring each guard with the missing fourth color then satisfies the guard and its three corners. The fixed left marks already touch every seam vertex. The uncovered-marking search exhausted every shore; one core coloring sufficed for all markings on 6,931 shores, and at most nine were used on any shore.

One edit shows why losing the singleton is not enough. Flip right edge `46` to `57` and mark every right face. The old word gives vertices `5` and `7` the same color, so the guard on `567` cannot see three colors. But seam `01203132`, left colors `03` on `8,9`, and right colors `10232` on `8,9,a,b,c` extend by the missing-fourth-color rule. The resulting coloring was checked directly on every open neighborhood.
