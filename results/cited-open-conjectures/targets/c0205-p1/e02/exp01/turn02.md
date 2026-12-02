REPORT:

**The specified \(k=3,\ n=11\) hub pattern is ruled out.** For every one of the 100 attachment choices, the exact maximum was **0 of 11** individually critical heavy arcs among strongly 3-connected completions satisfying the necessary heavy-arc tree condition. Minimality requires all 11.

The 100 choices reduce to 18 orbits under relabeling and arc reversal. Every orbit admitted a degree-valid completion passing all 67 vertex-deletion checks. In each orbit, however, requiring even one present heavy arc to be the unique crossing \(X\to Y\) after deleting two vertices was unsatisfiable. The search covered 25,387 distinct potential crossing masks. Neither side of a heavy-arc witness can be a singleton: the tail has four out-neighbors and the head has four in-neighbors.

One checked completion has decimal out-neighborhood masks `(44, 88, 1034, 21, 7, 1304, 1665, 1824, 610, 464, 135)` in vertex order \(a_0,\ldots,a_4,b_0,\ldots,b_4,z=0,\ldots,10\), with bit \(j\) denoting vertex \(j\). Its \((d^-,d^+)\) pairs are \((4,3)\) on \(A\), \((3,4)\) on \(B\), and \((4,4)\) at \(z\). It fails on minimality, not degrees or connectivity. For example, after removing \(10\to2\), the replacement paths \(10\to0\to2\), \(10\to1\to4\to2\), and \(10\to7\to5\to3\to2\) have pairwise disjoint interiors, so no two nonterminal deletions can destroy all three.

This excludes the prescribed attachments only. It gives no counterexample and does not settle the higher-\(k\) question.
