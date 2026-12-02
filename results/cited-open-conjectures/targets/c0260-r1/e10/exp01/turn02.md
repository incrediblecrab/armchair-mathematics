REPORT:

No counterexample: **every simple ring made from the specified Petersen and Blanuša fragments is \((1^{2},2^{4})\)-packing edge-colorable, regardless of length.** The incompatible-ports hypothesis is ruled out for this family, not just through 70 vertices.

All **444** cut-and-split cases tested by SAT admitted the same boundary rule: every stub has ordinary color 0; the only induced colors allowed at input roots are 2 and 3, and the only ones allowed at output roots are 4 and 5. Each coloring was independently checked by shortest paths in the fragment’s line graph. The 444 cases cover 148 cut orbits and, by symmetry, all **17,712** labeled cut-and-port orderings.

To color any ring, retain each fragment’s internal coloring and give every join color 0. The joins form a matching because the terminal roots are distinct, and no internal edge at a root has color 0. A new distance-two conflict between internal edges could arise only across a join, but its output and input roots have disjoint induced palettes. This applies to the closing join as well. Thus every product of fragment relations admits a closure; enumerating the full relations is unnecessary.
