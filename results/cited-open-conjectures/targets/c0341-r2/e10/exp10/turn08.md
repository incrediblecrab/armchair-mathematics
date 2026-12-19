REPORT:

**No counterexample.** Across all 28 branch-face pairs and all 4,301,037,532 labeled inclusion-minimal repairs of the double cover of \(A(4,3)\), the exact maximum of \((5W-11M-C)/W\) was **\(-1/29\)**. This maximum was attained by 799,554,570 repairs. The per-repair optima took 15 distinct values, from \(-1/11\) to \(-1/29\), allowing asymmetric weights and repairs.

There is also an independent coloring certificate for the whole family. An exact sphere-dual orientation test found that **every repaired graph maps to \(C_{11}\)**. Pulling back the eleven rotations of the independent set \(\{0,2,4,6,8\}\) gives an \((11:5)\)-coloring directly from the definition. Every minimal repair has odd girth exactly 13: it hits every seed 11-cycle, and minimality leaves an 11-cycle hit exactly once.

**Reproducible closest case.** Start with \(C_{38}\) on \(0,\ldots,37\), adding chords \((9,37),(0,10),(17,36),(18,37),(25,35),(26,36)\). Label the two copies by \(v\) and \(v+38\); swap sheets only across \((8,9)\). Replace each of the following lifted edges by a three-edge path:
\[
(25,26),(26,27),(63,64),(73,74),(0,10),(9,10),(25,35),(38,48),(47,48).
\]
Give seed weight one to \(\{38\}\cup\{48,\ldots,75\}\) and zero elsewhere. Exact independent-set enumeration gives \(W=29,\ M=13,\ C=3\). Giving both new vertices of each repair its cheaper endpoint weight produces a simple planar graph with 94 vertices, odd girth 13, total weight 35, and maximum independent-set weight 16. The required strict inequality misses by one: **\(5\cdot35=175<176=11\cdot16\)**.

This rules out the proposed construction, not counterexamples to the conjecture outside this family.
