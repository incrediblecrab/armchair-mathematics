REPORT:
No counterexample occurs in the specified family. All **42,338 matching classes** admit eight equally likely independent sets in which every vertex appears exactly three times. Thus every tested gluing satisfies \(\chi_f(G)\le 8/3\) and, by averaging, \(\alpha(G)\ge\lceil 3n/8\rceil\).

The 21 polyhedral parents and three rings give 23 distinct parents, since the \(L=8\) ring is already in the census. Their 138 edge-deletion orbits give 9,591 unordered patch pairs, including repeats. All 76,728 cyclic-order matchings were covered, or 42,338 classes modulo edge stabilizers and side exchange. The initial terminal-mask laws certified 40,046 classes. Just 34 additional joint witnesses supplied laws that covered the remaining 2,292. This tests coupling directly: each witness pairs eight rows with disjoint matched terminal masks. No floating-point feasibility decision is involved.

For one reproducible certificate, take graph6 parents `IqMAHGQAW` and ``Gr`HOk``, delete vertices 0 and 1 from each, and match ports \((5,2,3,6)\) to \((4,2,3,5)\) in order. In increasing surviving vertex order, the eight-bit vertex masks are respectively `(21,11,224,7,56,200,196,19)` and `(42,84,56,196,196,11)`. Each mask has three bits, and adjacent masks are disjoint. Choosing a uniform bit gives the eight joint terminal-mask pairs
\[
(7,0),(5,2),(3,12),(12,3),(10,5),(8,3),(0,12),(0,8),
\]
each with probability \(1/8\).

The incompatible-selection-law hypothesis is ruled out for these parents and matchings. This supports the fractional extension on the tested family; it does not prove the general conjecture or settle its historical attribution.
