REPORT:

**No counterexample exists in this family.** Of the 5,223,264,610,305 degree-admissible contact assignments modulo permutations of the three new vertices, **zero** preserve a sole-crossing cut for every old arc. Among strongly 4-connected completions, the exact maximum is **46 of 49 old arcs critical**. At least three old arcs are always removable.

The exclusion uses the paper’s cut definition directly. I enumerated all 1,464 old partitions \((U,Q,W)\) having exactly one crossing \(U\to W\) and \(|Q|\le3\): 118 have \(|Q|=2\), and 1,346 have \(|Q|=3\). A partition extends to a witness exactly when at most \(3-|Q|\) new vertices \(z\) have both an arc from \(U\) to \(z\) and an arc from \(z\) to \(W\). Those vertices must be deleted; every other new vertex can be placed on a shore because the new vertices are independent. Requiring an extended witness for each old arc was UNSAT even **without** requiring strong 4-connectivity. For \(7\to0\), the only actual old blockers were \(\{1,2,3\}\) and \(\{1,2,13\}\): deleting \(\{1,2,5\}\) leaves the bypass \(7\to3\to4\to12\to13\to0\).

A completion attaining 46 critical old arcs has outgoing row masks, with bit \(j\) denoting head \(j\):
`[49414, 49669, 49249, 65648, 69728, 73808, 65588, 32783, 36354, 19840, 35712, 12298, 8344, 5129, 14384, 1920, 14408]`.
It passed **834/834** vertex-deletion checks and had **60/77** critical arcs. Its removable old arcs are exactly \(2\to5,\ 8\to11,\ 9\to11\). For example, four bypasses for \(2\to5\) have disjoint interior sequences \((6)\), \((14)\), \((15,7,3)\), and \((0,8,11,12,4)\).

Optimizing over all 77 arcs rather than just the old ones, the best verified completion had **66 critical arcs**; the certified upper bound was **73**. The hypothesis is therefore ruled out for this seed and contact rule, not for \(k=4\) in general.
