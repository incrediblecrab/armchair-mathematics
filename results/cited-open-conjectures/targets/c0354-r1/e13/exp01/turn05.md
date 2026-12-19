REPORT:

**No counterexample: the \(10+10\) product is optimal at \((n,p,q)=(21,2,2)\).** The unrestricted maximum is exactly \(297{,}992\) sets, so \(w(21,2,2)=37{,}249/262{,}144\). The proposed exchange cannot give a positive gain.

The two runner-ups together offer \(165{,}648\) outsiders and displace only \(150{,}360\) distinct anchor sets. The apparent gain of \(15{,}288\) ignores **752 conflicting pairs** among the 114 outsider orbits. Branching on those conflicts exhausted the whole-orbit search in 32 nodes without a positive gain.

The **unrestricted certificate** also rules out partial-orbit exchanges. Using the shifted-profile reduction from the research log, the computation covered all \(470{,}680\) self-compatible profiles by \(278{,}503\) weighted groups. It checked all \(752{,}185\) within-group pairs against the middle-walk conflict criterion and verified that every profile received its full weight. A feasible shifted family can use at most one profile per group. The total cover cost was **\(297{,}992\), with zero residual weight**.

To reproduce the cover, use IDs \(9z+3u+v\). Sort anchors by increasing conflicting-outsider weight, then count, then ID. Sort outsiders runner-up-first, then by increasing total conflicting weight, then ID. For each anchor, greedily append positive-residual outsiders conflicting with every current group member; subtract the minimum residual from every member and repeat until the anchor is exhausted. The SHA-256 of the little-endian 32-bit records `(cost, length, anchor ID, outsider IDs...)` was `168b882fe8440d05e0e5e79486700c4ba9dd1381d5284a420b7bddb7523bfb7c`.

The matching product requires at least six of \([1,10]\), leaves point 11 free, and allows at most four of \([12,21]\), giving \(2\cdot386^2=297{,}992\). Both pairwise minima are exactly two: \([1,6]\cup[12,15]\) and \([5,11]\cup[16,19]\) intersect in \(\{5,6\}\) and jointly omit exactly \(\{20,21\}\). This settles the tested parameter, not the general conjecture.
