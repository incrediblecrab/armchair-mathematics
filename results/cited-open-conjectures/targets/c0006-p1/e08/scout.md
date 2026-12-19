**At \((3,18)\), exactly 0 of the \(17^2=289\) rotation pairs survive the pre-marking test.** This rules out the proposed orders, not the graph under other orders. I have no certified counterexample to Conjecture 4.13.

To see this, write the final 17 vertices as \(q_1<\cdots<q_{17}\). They form a blue clique: their types are 1 and 3, which are nonconsecutive on the pentagon. If \(q_{17}\) has type 1, choose an earlier vertex \(v\) of type 4; if it has type 3, choose an earlier vertex \(v\) of type 0. In either case \(vq_{17}\) is blue. On the ordered set \(v<q_1<\cdots<q_{17}\), the traversal
\[
v,q_{17},q_1,q_{16},q_2,q_{15},\ldots,q_8,q_9
\]
is therefore a blue \(\mathrm{AP}_{18}\). Marking and apex insertion preserve every edge and relative order in this certificate. The useful next change is to **interleave the types**, not rotate the two blocks. For varying multiplicities, a classical precedent is Häggkvist’s 29-vertex triangle-free 4-chromatic graph: it blows up the Mycielski graph of \(C_5\) with weights 3 on each original vertex, 2 on each twin, and 4 on the apex.

**At \((5,7)\), hypergraph transversals give an exact repair test.** After a deletion, let \(F\) be the set of red edges flipped to blue. For each surviving red \(\mathrm{MC}_5\) with edge set \(C\), require \(F\cap C\ne\varnothing\). For each seven-subset, let \(S\) be the initially red edges among its six prescribed \(\mathrm{AP}_7\) edges; require \(S\nsubseteq F\). These constraints are jointly necessary and sufficient. In classical Davis–Logemann–Loveland SAT search, singleton \(S\)'s give precisely the initial locks; subsumption lets one discard any \(S\) containing another. I do not have a survivor count for the 406 deletions without the ordered Table 15 mask.

**At \((3,14)\), longest-path dynamic programming gives an exact SAT encoding rather than a relaxation.** Let \(L_t(i,j)\) and \(R_t(i,j)\) denote blue alternating paths with extremes \(i<j\), starting at \(i\) and \(j\), respectively. A blue \(ij\) forces both length-2 states. For \(i<h<j\) and blue \(ij\), impose
\[
R_{t-1}(h,j)\Rightarrow L_t(i,j),\qquad
L_{t-1}(i,h)\Rightarrow R_t(i,j).
\]
These are exact extension rules: removing the first vertex of any such path leaves the opposite orientation. With red triangles forbidden, negate every \(L_{14}(i,j)\), **not** the reflected states. Forward implications suffice: they force every real path, and an avoiding colouring satisfies them by assigning states their actual path values. Thus a checked UNSAT certificate on 32 vertices would refute the conjecture without relying on any smaller Ramsey bounds.
