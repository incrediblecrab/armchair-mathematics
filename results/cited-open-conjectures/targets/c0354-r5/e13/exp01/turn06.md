REPORT:

**The exact maximum at \((16,2,2)\) for a family containing the prescribed rank-7/rank-9 pair at distance 12 is \(8546\)**, with no block-symmetry assumption. That is **103 below** the best product size \(8649=93^2\). Every such pair is equivalent by coordinate permutation, so this hypothesis is ruled out. The computation does not settle families without such a pair.

**Attaining family.** Take \(S=[7]\), \(T=\{1,2,8,9,10,11,12,13,14\}\), and \(X=\{1,2,3,4,8,9,10,11\}\). Start with the balanced product
\[
\mathcal P_X=\{A:|A\cap X|\ge5,\ |A\setminus X|\le3\}.
\]
Keep every member meeting \(S\) in at least two points, then adjoin \(S\). This retains \(T\). Every product member already omits at least two points outside \(S\): five points lie outside both \(X\) and \(S\), and at most three can be selected. A deleted member must take all four points of \(X\setminus S\), exactly one of the four in \(X\cap S\), and at most three of those five outside points. Thus exactly \(4\sum_{j=0}^3\binom5j=104\) members are deleted. The resulting \((2,2)\)-family has size \(8649-104+1=8546\).

**Upper certificate.** Shifting the seed-compatible envelope and then shifting the family inside it left 12,971 eligible types. For a shifted family outside the standard balanced product, the integer conflict-clique covers gave the following bounds, in first-outsider rank order:
\[
\begin{array}{c|rrrrrrrrrrrrrr}
\text{rank}&2&14&3&13&4&12&5&11&6&10&7{,+}9&7{,-}9&9&8\\ \hline
\text{bound}&6470&6470&8015&8015&8492&8492&8477&8477&8504&8503&8464&8546&8546&8546
\end{array}
\]
Here \(7,+9\) and \(7,-9\) distinguish whether a rank-9 outsider is also present. The turn-5 replay checked all **98,726** integer charges, with explicit literal conflicts for all 136,642 within-clique pairs and 21,598 gate deletions.

The remaining case matters because shifting need not preserve the seeds. If a shift lands inside a balanced product, its 3,255 boundary slots each have at most one occupied orientation. Adjacent surviving slots in the turn-3 conflict graph must have the same orientation. Exact flows of value **104** from a root to all 63 other target-orbit representatives certify that deleting at most 103 slots leaves the graph connected: one of the 1,225 equivalent roots survives. Thus reversing a shift preserves containment in *some* balanced product for families of size at least \(8649-103\). But none of the \(\binom{16}{8}=12{,}870\) balanced splits contains both seeds: distance 12 requires distance six on each block, forcing both members to have rank eight. This closes the no-outsider case.

The whole-cell optimum was only **7517**; it would have understated the seeded maximum by **1029**. Conversely, averaged literal conflict-clique inequalities alone admit fractional objective **16927**. Neither relaxation establishes the exclusion; the shifted covers and reverse-shift check do.
