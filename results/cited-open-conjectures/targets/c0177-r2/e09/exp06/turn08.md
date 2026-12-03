REPORT:

**No counterexample.** The proposed 60-vertex starter extends exactly 12 of its 24 triangle-hub labellings. Its intact graph has a colouring with class minimum distances \((2,2,3,4)\). The odd-cycle hub obstruction is ruled out for the tested arm families, not for general connected subcubic graphs.

| Hub and arm pool | Ordered arm choices | Extendible hub labellings per choice |
|---|---:|---:|
| Triangle, 475 initial arm constructions | \(475^3\) | Exactly 12 of 24 |
| Pentagon, three-pentagon arms with link multiplicities \(2,2,3\) | \(1728^5\) | All 80 of 80 |
| Triangle, full closure of 23 arm tables | 12,167 | 12–24; 2,227 attain 12 |
| Pentagon, full closure of 23 arm tables | 6,436,343 | 20–80; 32 attain 20 |

The computation used jointly attainable capped root distances. Across distinct arms, the only possible conflict is colour \(B=3\) on two roots attached at adjacent hub vertices. Arbitrary finite chains from the seven opened-edge hosts gave 2,815 two-port states. Mixing the resulting triangle-family tables with the three-pentagon tables and iterating rooted triangle and pentagon joins stabilized at 23 tables.

**Why the minima stay positive:** all 23 tables support keeping \(A=2\) at distance at least two from the root, or keeping \(B\) at distance at least three. Each also supports either independent colour at the root with \(B\) at distance at least two. Thus on *any* odd cycle with these arms, put a single \(A\) or \(B\) on the hub and alternate \(0,1\) elsewhere. At each low-coloured hub vertex choose the opposite low colour at its attached root. All \(4n\) such labellings extend on a hub of length \(n\), explaining the sharp bounds 12 and 20.

An intact 70-vertex graph attains 20. At each vertex of a pentagon attach a separate arm by its root 10. In each arm take the Petersen graph with outer cycle \(0,1,2,3,4\), inner star in step-two order on \(5,\ldots,9\), and spokes \(i(i+5)\). Delete edge \(0\!-\!1\), add triangle \(10,11,12\), and add \(0\!-\!11,1\!-\!12\). Exact SAT rejects all 60 hub labellings using both \(A\) and \(B\), but accepts the other 20. One certificate, in hub order followed by each arm in vertex order \(0,\ldots,12\), is

`01012 1103000211120 1101000321302 1102000311102 0012111300021 0201211300310`

Its intact class minimum distances are exactly \((2,2,3,4)\).
