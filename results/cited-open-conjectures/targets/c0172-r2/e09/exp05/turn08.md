REPORT:

**No counterexample found.** Simultaneous three-arm cuts are ruled out for every tested marking of the 15-vertex octahedral seed and the 19-vertex sleeved junction. The 25-vertex three-capped junction also passed for every balanced-sleeve cut; the search with independently shaped sleeves was partial.

| Core family | Labeled joint cut choices | Cut–marking pairs certified | Unresolved pairs |
|---|---:|---:|---:|
| 15 vertices, three octahedral attachments | 2,197 | 221,184,000 | 0 |
| 19 vertices, two independent sleeves and exterior | 21,911,761 | 83,843,470,065,664 | 0 |
| 25 vertices, three balanced sleeves | 91,125 | 592,026,882,015,232 | 0 |
| 25 vertices, three independent sleeves | 102,568,953,241 | 748,363,358,788,026,757,238 | 19,358,429,962,992,750,474 |

The octahedral arms were simple dual paths of lengths 1–4, one into each attachment. Sleeve arms had lengths 1–6, with the exterior arm crossing just once in the 19-vertex disk. Independent sleeves ranged over all 121 vectors \(k_i\in\{0,\ldots,4\}\) with \(\sum k_i=5\); balanced means \((1,1,1,1,1)\). The last two rows overlap.

The check used the **jointly cut graph**, verified the merged outer facial walk, and allowed guards only on surviving bounded triangles. A core coloring certified a marking when every marked triangle was rainbow and every vertex seeing fewer than \(\min(\deg(v),3)\) colors in its post-cut open neighborhood touched a mark. Giving each guard its triangle’s missing color then satisfies the guard and all three corners. No properness condition was imposed.

The clearest near miss was the 19-vertex family: restricted seam conditions left **7,049,183,232** pairs unresolved, but three additional joint witness families, all using seam word `012`, certified every one. The coordinated-cut hypothesis therefore looks unpromising on these seeds. The unresolved spherical pairs are not certified failures, and the computation does not settle Conjecture 1.4 in general.
