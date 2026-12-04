REPORT:

**No counterexample exists in either tested family.** The edge-interface search reached a fixed point in both cases, so the result covers arbitrary finite tree depth. It supports Conjecture 1.4 for these families, not for near-triangulations in general.

**Pentagonal wheel trees with ears.** The closure produced 36 distinct branch tables, including the bare edge and the ear. The first four wheel slots produced 34 distinct tables; **all 34 × 36 = 1,224** pairings with a fifth slot accepted. The ear’s extra neighbor does repair the proposed conflict: the bare wheel has 120 valid labeled colorings, all with exactly two monochromatic rim edges, whereas the wheel with ears on all five edges has 332,640. An explicit coloring of the latter is hub `0`, cyclic rim `0,1,0,1,2`, and ear tips `1,2,0,1,2`, with tip \(i\) on rim edge \(i,i+1\) modulo five. Every hub or rim vertex sees three colors, and every tip sees two.

**Double-fan chord trees on the octahedron.** Using triangles and paths with two universal poles, adjacent or nonadjacent, and allowing recursive attachments on the other outer-face edges, the exact branch-table counts stabilized at **2 → 45 → 183 → 200 → 200**. The path transfers repeated, covering all path lengths. All 200 tables admit unequal endpoint colors; 24 require them. Thus one octahedral coloring certifies acceptance of **all \(200^3=8{,}000{,}000\)** ordered outer-face triples: color the outer triangle `0,1,2` and its three opposite vertices `3,3,3`. Every core vertex already sees three colors, and each branch can independently rename its colors to match its attachment edge.

Both closures kept the 27 color-renaming row types grouped by realizing branch; no acceptance relied on pooling rows from different trees.
