REPORT:
No counterexample. At \(s=15\), the two short factor orbits survive the translation test, but adding the specified quarter-turn is impossible **even for an unsigned biplane**. The translation-only case and Payne’s conjecture remain open.

For each of the row and column seeds, 189 of 397 completions had pairwise intersections of size two among their translates. Of the 5,589 labelled row–column pairs with equal cell-edge unions, all passed the intersection test and 4,941 satisfied every rectangle XOR equation with independent flag signs. Exactly three of those pairs had quarter-turn-invariant support.

The obstruction comes from the required nine-factor orbit alone. Its seed, indexed by \(\{R_0,C_0\}\), contains the forced cycle \(u,R_0,(0,0),C_0,u\). On the remaining 12 vertices the quarter-turn has three edge orbits of size two and 15 of size four. Enumerating all orbit unions of degree two gave 143 seeds; only six had all nine translates meeting pairwise in exactly two edges.

**Exact rejection certificate:** for *each* of those six seeds, the 16 pencil blocks and nine translated factors contained exactly 18 distinct pairs of quotient points lying in at least three blocks. A biplane requires exactly two. Independently, the rectangle systems had coefficient/augmented ranks \((245,246)\), \((249,250)\), and \((254,255)\), each occurring twice. No choice of signs or remaining factors can repair these violations.
