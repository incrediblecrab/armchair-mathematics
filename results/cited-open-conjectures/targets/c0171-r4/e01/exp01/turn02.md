REPORT:

**No counterexample occurs for any connected cyclic cap on at most 9 vertices.** I tested all 2,187,803 rooted isomorphism classes using rational intervals for the edge weights and exact radical comparisons for competing minima. With a tail of \(e+1\) edges, the minimum \(R-\mathrm{rad}\) was:

| Cap order | Exact minimum | Approximate |
|---|---:|---:|
| 3 | \(\frac{\sqrt2+\sqrt6-3}{2}\) | 0.431852 |
| 4 | \(\frac1{\sqrt3}+\frac{\sqrt2+\sqrt6}{2}-\frac{13}{6}\) | 0.342535 |
| 5 through 9, each | \(\frac1{\sqrt3}+\frac1{\sqrt2}+\frac5{\sqrt6}-3\) | 0.325699 |

**Smallest minimizer:** Take a 4-cycle, add a leaf at one vertex, and root the cap at the opposite vertex \(x\). Then \(e=3\), so attach a four-edge path at \(x\). Its new leaf is distance 7 from the original leaf, while \(x\) has eccentricity 4; hence \(\mathrm{rad}=4\). The four cycle edges and the first tail edge each contribute \(1/\sqrt6\). The two leaf edges contribute \(1/\sqrt3\) and \(1/\sqrt2\), and the two remaining edges contribute \(1/2\) each. This gives the positive minimum in the last row.

Longer tails cannot improve it: for length \(L\ge e+1\), the radius is \(\lceil(L+e)/2\rceil\), attained on the tail, while each added edge increases \(R\) by \(1/2\). The gap therefore alternates between its tested value and that value plus \(1/2\). This rules out the proposed construction throughout the tested cap range, not the possibility of a counterexample elsewhere.
