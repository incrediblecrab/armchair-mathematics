REPORT:

**The proposed 1,430-weight fractional cover is impossible.** The 11-gon fan at \(v_0\) gives a zero row in the proposed orbit system. This rules out the cover, not Kalai’s conjecture.

Take \(F=\{v_0v_j:2\le j\le9\}\). Among all 4,862 triangulations, which form 442 rotation orbits of size 11, exactly 1,430 are chord-disjoint from \(F\). They are precisely those containing \(v_1v_{10}\): without a chord incident to \(v_0\), the triangle at \(v_0\) forces that ear. Thus a pairwise chord-disjoint block containing \(F\) has at most one other member. For the 1,430 possible partners, the pair covers 4, 5, 6, or 7 ears in respectively 128, 672, 560, or 70 cases. **No block containing a fan covers all 11 ears.**

Each ear star has 1,430 members, and a block meets it at most once. At total weight 1,430, covering that star forces every positive-weight block to meet it. Applying this to all 11 stars forces every positive-weight block to cover all ears, leaving the entire fan orbit uncovered.

There is also an exact lower bound even if overcoverage is allowed. Assign each triangulation score \(2(\text{number of ears})+7\mathbf1_{\rm fan}\). A fan-free block scores at most 22 by ear disjointness; enumeration of every fan and its possible partners gave maximum block score 22 there as well. The total score is \(2\cdot11\cdot1430+7\cdot11=31{,}537\), so every fractional cover weighs at least \(31{,}537/22=1{,}433.5\). No intersecting family larger than an ear star is exhibited.
