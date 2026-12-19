REPORT:

**All 72 splices are impossible.** For every choice of a length-12 left window and a length-13 right window from the logged seed, every colouring of the 156 crossing edges produces a red ordered \(\mathrm{MC}_4\) or a blue ordered \(\mathrm{AP}_8\). The splice hypothesis is dead; it yields no counterexample.

The final computation used all 12,650 monotone-cycle clauses and encoded the blue path in traversal order \(1,8,2,7,3,6,4,5\), **without degree or edge-count assumptions**. All 72 UNSAT proofs were independently checked by reverse unit propagation: 192 clause additions in total, between 1 and 6 per join, including the final contradictions. The last pair left open by the earlier runs, with 1-based window starts \((1,3)\), required three additions.

This excludes exactly the specified window family. It is consistent with the conjectured value \(R_{\mathrm{ord}}(\mathrm{MC}_4,\mathrm{AP}_8)=25\), but does not establish it for unrestricted 25-vertex colourings.
