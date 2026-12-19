REPORT:
**The outside-vertex hypothesis holds in the stated vertex-minimal setting.** If \(Q\) is an inclusion-minimal dominating biclique and \(H\) is an all-deep component of \(G-Q\), then a vertex outside \(H\cup Q\) forces a three-cop win. Thus a vertex-minimal \(P_6\)-free counterexample would have to satisfy \(H=G-Q\). No counterexample to Sivaraman’s conjecture was found.

Label the four contacts \(0,1,2,3\) in cyclic order, the outside vertex \(4\), and the private neighbor of contact \(i\) by \(5+i\). **Open on \((0,1,2)\).** This guards all of \(Q\), not necessarily all of \(H\). If the robber starts in another outside singleton, keep \(0,1\) occupied: every exit goes through \(Q\), so the third cop can approach. For starts in \(H\), the exact enumeration gave:

| Private-edge mask | Labeled seeds | Least extra vertices for four depth witnesses | Safe opening types in \(H\) | Settled in 1 move / 2 moves / requiring a named support |
|---:|---:|---:|---:|---:|
| 0 | 1 | 2 | 5 | 4 / 0 / 1 |
| 2 | 2 | 2 | 5 | 4 / 0 / 1 |
| 45 | 1 | 0 | 6 | 6 / 0 / 0 |
| 47 | 2 | 1 | 6 | 6 / 0 / 0 |
| 63 | 1 | 1 | 7 | 4 / 2 / 1 |

The private-edge bit order is \(01,02,03,12,13,23\), using contact indices. The other **57 of 64** masks already induce a \(P_6\). The witness minima concern just the four induced paths, allowing overlap; the game certificate covers **every** admissible depth realization, not only minimum ones.

In each of the three support cases the robber is anticomplete to all nine seed vertices. Name that robber \(9\) and any neighbor in \(Q\) as \(10\); one exists by domination. For masks \(0,2,63\), respectively, there are **12, 8, 4** possible support mask-and-shore choices. All 24 lose: 20 in one cop move and four in two, counting moves until no safe robber reply remains. Capture then occurs no later than the next cop turn.

The certificate is valid for completions because it restricts cops to named vertices but **overestimates** robber replies. It admits every individually \(P_6\)-compatible neighborhood mask, allows a move between hidden types unless their adjacency forces an induced \(P_6\) with four named vertices, and counts reaching any unguarded vertex of \(Q\) as an immediate robber win. The second cop move can depend on the reply. For example, on seed \(63\) against opening mask \(480\), move to \((0,1,5)\); the only safe reply masks are \(324\) and \(452\). Answer them with \((0,2,5)\) and \((1,3,6)\), respectively. Neither leaves a safe reply. This eliminates the outside-vertex case, not the remaining case \(H=G-Q\).
