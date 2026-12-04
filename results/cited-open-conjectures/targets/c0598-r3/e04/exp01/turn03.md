REPORT:
No counterexample found. In the unrestricted order-22 adjacency search, the first 154 reported connected survivors all had an induced \(P_5\), no induced \(P_6\), and a nonempty switching-guard relation \(U\). Yet on **every one**, the full three-mobile-cop trap was empty: **0 of 2,024** initial placements admitted indefinite evasion. The search output was truncated, so this is not an order-22 exclusion.

**Switching is stronger than parking, but even the best choice of \(C_5\) can fail.** On the doubled Petersen graph, all five permanently parked pairs failed on each of its 384 induced five-cycles, whereas switching succeeded on all 384. The following 22-vertex graph gives the opposite limit: switching fails on *every* induced five-cycle, despite \(c(G)=2\).

To rebuild it, label the two-subsets of \(\{0,1,2,3,4\}\) lexicographically by \(0,\ldots,9\), and join disjoint subsets. Make \(10,\ldots,14\) a clique; join \(10\) to \(0,\ldots,9\); add \(i(i+5)\) for \(10\le i\le14\); and add the path \(11-20-21-12\). Add no other edges.

Exhausting chordless paths gave \(P_1,\ldots,P_6\) vertex-set counts **\((22,43,142,146,86,0)\)**. The domination number was 5. All 12 induced \(C_5\)s lie among vertices \(0,\ldots,9\), and each gave \(|U|=68\). There is an explicit reason: no cycle guard can reach the four-cycle \(11-20-21-12-11\) while guarding. Fix those four vertices and map every other vertex to \(11\). This maps legal moves to legal moves, so the robber can stay opposite the image of the free cop forever. In contrast, the full two-mobile-cop trap shrank from **3,493 to 1,592 to 0** states.

Thus switching is useful for **rejecting** candidates that defeat parked guards. Surviving it—even on every anchor, with no dominating triple—is not a four-cop certificate. The results are consistent with the conjecture, not a proof of it.
