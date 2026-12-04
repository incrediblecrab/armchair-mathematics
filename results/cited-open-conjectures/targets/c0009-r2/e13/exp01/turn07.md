REPORT:
**Neither blow-up admits an avoiding order.** For both profiles \((5,5,5,5,2,k,8-k,2)\), \(k\in\{3,4\}\), of `GhI[aS`, the blue graph has exactly 195 edges and 0 triangles among all 4,960 triples. But every vertex order contains a red \(P_{14}^{\mathrm{alt}}\) in at least one of its two reflective orientations.

The exact search covered all **651** orders of the \(\{1,X\}\) projection up to reversal and all \(\binom83+\binom84=126\) ways to label the eight \(X\)'s. The other classes could interleave freely, including both copies of 4 and both copies of 7. All 651 splits were UNSAT with both red ranks capped at 13; none timed out. A joint SAT encoding covering every split had 14,322 variables and 403,314 clauses. An independent unit-propagation checker verified the contradiction after 23,792 RUP additions.

This rules out the proposed lift hypothesis, not Conjecture 4.7. Neither graph supplies the 32-vertex counterexample needed at \((14,3)\).
