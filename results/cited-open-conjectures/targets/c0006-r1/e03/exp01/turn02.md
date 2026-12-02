REPORT:
**The 23-vertex avoider does not exist.** The exact computation establishes \(R_{\mathrm{ord}}(\mathrm{MC}_8,\mathrm{AP}_4)=23=\lceil(8-\tfrac12)(4-1)\rceil\). This confirms Conjecture 4.13 at \((8,4)\), not in general.

At \(N=23\), all 253 edge colours were free. The 8,855 blue clauses forbade exactly the traversals \(a,d,b,c\) for \(a<b<c<d\). The red clauses forced a flag for every increasing red 8-vertex path and forbade a red edge between its endpoints. The resulting 1,069-variable, 13,887-clause formula was **UNSAT**. An independent reverse-unit-propagation check starting from that formula, with no seed assumptions, verified 16,130 clause additions through the empty clause. Checked proof-prefix SHA-256: `54a00074e662645f7e98ddf521f252724c12875b72746f22b0f7a5318d22ea76`.

At \(N=22\), exhaustive enumeration of the supplied block colouring found **0 red cycles among 319,770 increasing 8-tuples** and **0 blue paths among 7,315 increasing quadruples**. Thus 22 admits an avoider and 23 forces a target.
