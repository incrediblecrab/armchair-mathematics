REPORT:

No certified counterexample. The minimum-degree-sum anchor reduces the possibilities for a 25-vertex avoider to \(s\in\{27,28\}\) at 89 blue edges and \(s\in\{26,27,28\}\) at 90. The supplied bounds remain \(25\le R_{\mathrm{ord}}(K_5,\mathrm{AP}_6)\le26\); the conjecture predicts 26.

| Minimum anchor sum \(s\) | Profiles passing the six local catalogue tests, up to anchor permutation | 89 blue edges | 90 blue edges |
|---|---:|---|---|
| 26 | 4 | All excluded | 3 excluded; 1 unresolved |
| 27 | 29 | All 29 unresolved | All 29 unresolved |
| 28 | 177 | All 177 unresolved | All 177 unresolved |
| 29 | 728 | All excluded | All excluded |

The \(s=29\) exclusions used necessary degree and neighbourhood conditions, without assuming a 12-vertex core. At \(s=28\), the same approach narrowed the search to 17 global degree histograms at budget 89 and 83 at budget 90, but did not exclude them.

The **last \(s=26\) profile at budget 90** has four singleton classes of size four and five double vertices with anchor supports \(13,13,02,03,12\), using anchors \(0,1,2,3\). Its remaining rooted 12-vertex graph has red mask `0x55295ebbc15c780` (zero-based pairs \(i<j\) in lexicographic order, bit zero first). The remaining ordered root pairs are \((1,5),(1,9),(8,5)\).

In this branch every blue edge must be the **unique blue edge of some five-set**: otherwise recolouring it red preserves avoidance and gives an excluded 89-edge colouring with minimum anchor sum at most 26. With that restriction, the final search rejected respectively **19,220, 17,291, and 17,818** colourings for lack of any AP₆-free vertex order. None of the three searches was exhaustive.

The anchor hypothesis is promising for exclusions, especially at the extreme sums. The unresolved \(s=27,28\) profiles prevent a downward refutation even if the final \(s=26\) branch is eliminated.
