REPORT:

**All 15 rank-size profiles were UNSAT.** Any colouring of \(K_{23}^{<}\) avoiding both a red \(\mathrm{MC}_5\) and a blue \(\mathrm{AP}_6\) must contain a red increasing path on **at least six vertices**. The five-rank hypothesis is ruled out; no counterexample was found.

The SAT search allowed every interleaving, with no fixed prefix. The profiles are exhaustive: equal-rank vertices form a blue clique, so each rank has at most five vertices. With 23 vertices in five ranks, the deficit from capacity is exactly two: one rank has size three, or two ranks have size four.

For six profiles, the red cycle constraints (including the closing edge) and the two-rank blue path constraints already gave a contradiction. The other nine required additional blue path clauses in the paper’s order \(1,6,2,5,3,4\). All 15 contradictions were independently checked by reverse unit propagation, with **87,636 proof additions checked** in total. This is consistent with the conjectured value \(23\), but does not establish it: colourings with six or more ranks remain untested.
