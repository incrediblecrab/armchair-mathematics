REPORT:

No finite counterexample was found. The computation certifies that **three cops capture by their fourth turn** in the sparse-attachment cases below. It also shows that a strategy requiring the cops to *stay* on the biclique and hole cannot work in general. That is different from merely requiring them to *start* there.

Let \(B\) be a dominating biclique with an opposite-side pair missing the induced hole \(H\). I enumerated inclusion-minimal covers of \(H\) by biclique vertices, allowing shared connectors and arbitrary same-side edges. After symmetry reduction and induced-\(P_6\) rejection, the numbers of core orbits for hole lengths \(4,5,6\) were **146, 208, 930**, respectively.

| Hole | Additional assumptions | Exact three-cop result |
|---|---|---|
| \(C_4\) | Every member of \(B\) sees at most one hole vertex | All 9 core orbits win: 5 by turn 2, 4 by turn 4. |
| \(C_5\) | \(B\) is inclusion-minimal dominating and each member sees at most two hole vertices | Of 9 core orbits, 4 admit no required anchor-private neighbors. Of the 30 witness configurations on the rest, 5 win by turn 2 and 25 by turn 4. |
| \(C_6\) | Same as \(C_5\) | Of 5 core orbits, 3 admit no required anchor-private neighbors. Of the 15 witness configurations on the rest, 2 win by turn 2 and 13 by turn 4. |

These bounds allow arbitrarily many unnamed vertices. The cops started in \(B\cup H\); the robber retained every exterior neighborhood type and move not excluded by the induced-path and domination tests. The fixed point deletes a safe state when some legal cop move leaves no surviving robber reply, including a pass. Independently generating the path tests from all 360 unoriented orderings of six labeled vertices reproduced the table.

**Explicit obstruction to confinement:** Take a \(C_4\) and two disjoint cliques \(B=\{b_0,\ldots,b_3\}\), \(R=\{r_0,\ldots,r_3\}\). Add precisely the matching \(b_i r_i\) between the cliques. Join \(b_3\) to the entire hole; add no other edges. Use biclique sides \(\{b_0,b_3\}\) and \(\{b_1,b_2\}\). The opposite pair \(b_0,b_1\) misses the hole, and each \(r_i\) is private to \(b_i\).

All **924** six-vertex subsets were checked; **zero** induce \(P_6\). Three cops confined to \(B\cup H\) leave 396 surviving states at the fixed point, at least one for every initial placement: they threaten at most three vertices of the robber clique at once. In the paper’s unrestricted game, however, **\(c(G)=2\)**. One cop leaves 52 surviving states, at least three per placement, while \(b_3,r_0\) dominate the graph. The unrestricted three-cop fixed point is empty for all 364 initial multisets.

Thus the sparse cases support the hypothesis. Confinement is ruled out, but the remaining abstract survivors do not certify a robber strategy on any finite graph or refute the conjecture.
