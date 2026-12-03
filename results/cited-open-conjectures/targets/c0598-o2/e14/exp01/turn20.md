REPORT:

**All 330 signatures are excluded**, including all 210 with \(\deg(r)<11\). From the designated state \((v,x,i;r)\), three cops confined to the patch can force capture even when any safe step outside counts as permanent evasion. No local candidate or finite counterexample survived.

The one-round patch test left 126 signatures. For the joint test, fix \(b_0\in B\). A winning robber strategy would have to supply winning replies \(b_1\in B\), \(j_0\in J\), and \(y_0\in Y\) to the cop moves \((v,x,b_0)\), \((v,i,b_0)\), and \((x,i,b_0)\), respectively. If \(b_1y_0\) is an edge, the move \((x,i,b_1)\) requires a distinct reply \(y_1\in Y\). Enumerating the undetermined edges among these named vertices left **14 induced-\(P_6\)-free seeds**.

For each seed, all branches had to use one shared set of neighborhood masks on the named vertices. Each selected mask consumed degree at every named vertex it touched. The test favored the robber: duplicate masks cost no extra degree, and individually compatible transitions between masks were allowed even if they could not all coexist. Every winning joint extension would therefore pass. Four seeds failed after one further round; the other ten failed after two. An independent exhaustive search without SAT checked all 14 exclusions in **2,997 search-tree nodes**, with no timeout.

There was consequently no order-27 survivor requiring an unrestricted three-cop fixed-point check. Combined with the supplied reductions, a smallest \(k=6\) counterexample would need **maximum degree at least 12 and order at least 28**. This supports the conjecture in the tested range; it does not settle it.
