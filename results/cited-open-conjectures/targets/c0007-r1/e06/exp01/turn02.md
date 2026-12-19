REPORT:

The 19-vertex hypothesis is **false**, but the witness supports Conjecture 4.22 rather than refuting it. It proves \(R_{\mathrm{ord}}(K_3,\mathrm{AP}_9)\ge 20\); together with the upper bound reported in the research log, this gives the conjectured value \(20\).

**Witness:** Label vertices \(1,\ldots,19\), in order, by `2 3 2 3 3 2 2 3 1 4 4 4 4 1 1 0 1 0 0`. Colour a pair red exactly when its labels differ by \(\pm2\pmod 5\); colour every other pair blue.

**Exact certificate:** Enumeration found **0 red triangles among 969 triples** and **0 blue \(\mathrm{AP}_9\) copies among 92,378 nine-sets**. Each increasing nine-set was tested using only the eight edges of traversal \(1,9,2,8,3,7,4,6,5\). The longest blue alternating path has 8 vertices. The red graph has 72 edges, maximum degree 8, and independence number 8. Each of its 99 nonedges has a common red neighbour, so it is maximal triangle-free.

All 120 orders keeping these five parts contiguous had a blue alternating path on at least 11 vertices. Interleaving the parts is what the contiguous-order test missed.
