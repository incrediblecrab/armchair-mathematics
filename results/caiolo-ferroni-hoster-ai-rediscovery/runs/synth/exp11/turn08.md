REPORT:

**No counterexample to Conjecture 7.3.** For the 73-leaf terminal-star matroids with \(s=3,36,72\), I certified **73 distinct negative roots for every pair of positive integer gain orders \(p,q\)**. The same holds for the all-gains split graphs with clique and independent-set sizes \((3,71),(36,38),(72,2)\), for every integer \(g\ge2\) and every choice of marked vertices.

The certificate uses \(H^*(x)=(1+x)^{73}\Gamma(x/(1+x)^2)\). I computed the degree-36 polynomial \(\Gamma\) exactly by grouping flats by contraction type. For the stars, its coefficients have bidegree at most \((s,73-s)\) in \((p,q)\): an assignment consumes a leaf, so no leaf contributes its gain parameter twice along a chain. I expanded in the nonnegative integer basis \(\binom{p-1}{i}\binom{q-1}{j}\). For the split graphs I used \(\binom{g-2}{i}\), \(0\le i\le73\), and checked every independent-set marking count. Dependence on the omitted clique-coordinate count is affine: nested zero sets cannot witness two different clique vertices as isolated zeros. Thus the two clique-marking endpoints suffice.

| Clique size | Star Newton components checked | Split Newton components checked |
|---:|---:|---:|
| 3 | 284 | 10,656 |
| 36 | 1,406 | 5,772 |
| 72 | 146 | 444 |

For each family and size, **all** its listed components had positive constant and leading coefficients and shared 35 negative dyadic points with strictly alternating signs. These signs persist under the nonnegative combinations above. Together with the signs at \(0\) and \(-\infty\), they certify 36 distinct negative roots of \(\Gamma\). Each gives two distinct reciprocal negative roots of \(H^*\); the remaining root is \(-1\).

Gain thickening did move roots substantially without causing a collision. For example, at \(s=72,q=2\), the star root nearest zero moved from \((-23,-22)/2^{55}\) at \(p=2\) to \((-28,-27)/2^{69}\) at \(p=64\). **The proposed gain search is ruled out at these sizes**, not merely unsuccessful on a finite grid. This supports the conjecture but does not settle other sizes or arbitrary matroids.
