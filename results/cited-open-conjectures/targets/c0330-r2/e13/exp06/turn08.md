REPORT:

**Neither overlapping-template family yields a counterexample at \((s,k,n)=(4,7,18)\).** Theorem 2.1 gives \(\operatorname{sat}(14,P_7)=13\), so the conjectured value is \(6+56+13=75\). Both families are ruled out at **74 edges or fewer**. This does not establish the unrestricted lower bound.

**Two glued \(K_3\vee P_7\) copies.** Across 767,552 choices of path positions and up to three additional edges on the 16 seed vertices, every seed retained a missing cross-wing pair whose common neighbors in the seed were exactly \(b,c\). The minimum numbers of such pairs with zero, one, two, and three additions were respectively \(16,9,4,1\). To repair even one such pair, Proposition 2.5 requires a common \(K_4\). Of the 512 relevant link patterns at \(x,y\), only one supplies it: all nine links are present. This makes \(b,c\) universal. Even one universal vertex forces at least \(17+\operatorname{sat}(17,K_3\vee P_7)=17+58=75\) edges, so no choice of the remaining links can succeed.

**Two punctured \(K_4\vee P_7\) copies, with \(x\) changing from center to path endpoint.** All possible shared-vertex counts \(r\) were covered. The counts below are search assignments, not counts of nonisomorphic graphs.

| \(r\) | Exact obstruction at the 74-edge cap |
|---|---|
| 4 | All 1,020 budget-feasible placements retain a missing private cross pair with at most three common neighbors. |
| 5, 6 | Respectively 2,629 and 35,006 core choices failed the common-\(K_4\) repair test even with both defects temporarily filled. |
| 7 | Of 19,320 defect assignments on the surviving cores, 943 full link assignments passed the necessary outsider tests. Every one had a universal vertex. |
| 8 | No assignment with an outsider having at most three core neighbors passed even with the core made complete. All 5,794 surviving assignments with larger links had a universal vertex. |
| 9, 10, 11 | The maximum intact edge overlaps were \(27,31,35\), allowing at most \(23,27,31\) edges incident to outsiders. An outsider with at most three core neighbors forced at least \(26,29,32\), respectively, by common-\(K_4\) incidence and rank bounds. With all links larger, no outsider degree and path-repair pattern survived. |
