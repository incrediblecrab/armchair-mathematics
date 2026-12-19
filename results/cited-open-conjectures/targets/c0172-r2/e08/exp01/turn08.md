REPORT: No counterexample. Every eligible pair tested had a common seam word. The disjoint-word hypothesis is **ruled out when both cores are triangulated polygons of orders 10–14**, and the evidence is negative for sampled disks with interior vertices. This does not prove Conjecture 1.4.

| Seam vertices | Sampled shores | Eligible ordered frontier pairs | Pairs with exactly one common word | Disjoint |
|---:|---:|---:|---:|---:|
| 6 | 1,500 | 3,817,472 | 158,800 | 0 |
| 7 | 1,500 | 3,233,579 | 121,415 | 0 |
| 8 | 1,500 | 2,689,343 | 72,828 | 0 |

Both path orientations were tested, excluding shared nonpath edges, unions with at most 14 core vertices, and markings that did not jointly touch the seam. The exact shore test required only rainbow marked faces and the open-neighborhood bound at untouched off-seam vertices. The frontier reduction preserves any disjoint pair: adding every mark that avoids the untouched off-seam vertices can only shrink the language and increase seam coverage. A common word, conversely, gives a coloring of the joined graph by assigning each guard its triangle’s missing color.

**Exhaustive polygon result.** For each seam length, the calculation covers all 289,886 triangulations of labeled polygons of orders 10–14 with the seam fixed, and all 992,465,408 corresponding marked shores. Removing polygon pockets lying entirely on one side of the seam/complement split leaves a strip of mixed triangles. Across 5,990 reduced strips, all 7,410 inclusion-minimal languages contained the proper boundary traces of an explicit planar auxiliary disk. The certificate lifts: a seam-side pocket can be triangulated in the auxiliary disk; for a complementary pocket, proxy-mark its incident strip triangle and color each successive pocket vertex with the fourth color missing from the preceding triangle. Gluing the two auxiliary disks and applying the Four Color Theorem then supplies a common word. Properness is used only to certify existence, not to reject any coloring.

A separate sample had 11,797 distinct labeled shores, 9,165 with adjacent degree-three boundary vertices off the seam. Only 260 frontier entries lacked the auxiliary-disk certificate. Direct intersection on all 4,193,792 eligible ordered frontier pairs involving such an entry again found no disjoint pair.

**Independently checked near miss.** The following two shores have 32 and 56 seam words, but only `01201232` in common. Each token is a bounded triangular face in local hexadecimal vertex labels. Identify `0` through `7` in order, keep all other vertices separate, and add one guard in every face except those listed.

| Shore | Bounded faces | Leave unmarked |
|---|---|---|
| Left | `019 089 126 167 179 236 345 356 789` | `089 789` |
| Right | `01c 123 13b 1bc 347 37b 456 467 78b 89b 9ab` | `01c 1bc` |

On the resulting 31-vertex graph, unrestricted four-color CNF independently recovered that unique seam word up to color renaming. A witness is `01201232` on the seam, `23` on left `8,9`, `01232` on right `8,9,a,b,c`, and color `2` on every guard. Every open neighborhood sees at least three colors. Exact counting gives **4,419,521,347,584 labeled valid colorings**: a unique seam word was not an obstruction.
