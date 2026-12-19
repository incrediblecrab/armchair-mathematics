REPORT:

No counterexample occurs in the opposite-sheet two-switch family. Of **15,147,008** signed graphs, **9,796,096** were strongly 4-connected. None had more than **8 of its 26 heavy arcs critical**, so even the best had 18 dispensable arcs. The separate **91,884 cached pairings remain unresolved**.

**Cache repair.** On the 14-vertex quotient, the corrected split-arc test `!(a[i] & B(i+14))` retained all 84 independently enumerated arc–minimum-separator pairs of order at most three; `!a[i]` retained none. For example, after deleting \(0\to2\), the set \(\{5,6,8\}\) separates 0 from 2. Split input 5 still has residual neighbor 14, but its split arc to 19 is absent. This verifies the correction, not a joint decision for any cached pairing: the cache was unavailable.

**New switches.** All \(43^2\cdot8192\) switch-pair/signing combinations were tested on fixed adjacencies. Residual matching and independent cut enumeration agreed. Strong 4-connectivity held exactly when both switches passed their fixed-shore boundary tests (38 choices per side) and the crossed heavy arcs contained a four-edge matching (6,784 signings). In every strong graph, a heavy arc was critical exactly when its base edge belonged to *every* such matching. Both lifts of each indispensable edge were critical, explaining the maximum of eight.

**Exact best-case replay.** Using the supplied masks and vertex labels \(v+14s\), swap the heads of \(0\to2,1\to3\) on sheet 0 and of \(7\to12,8\to10\) on sheet 1. Cross exactly \(7\to1,8\to0,9\to3,10\to2\) (signing 102). This graph passed **all 3,683 vertex-deletion sets**, but direct arc deletion found only **108/126** arcs critical. For example, after deleting \(7\to0\), four internally disjoint detours remain, with interior sequences \((12,6)\), \((13,5)\), \((9,1,2)\), and \((15,17,16,22)\).

The new family is exhausted. Its exclusion is consistent with the \((k,k)\)-vertex conclusion, not a proof for \(k\ge3\) or a challenge to the \(k=2\) theorem.
