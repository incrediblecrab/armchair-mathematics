REPORT:

**H2 is ruled out.** For every simple rank-three \(N\) in the stated class, \(H^*_{N^*}\) has six simple negative zeros when \(n=10\) and seven when \(n=11\). The same two rational numbers separate the three gamma roots at both sizes. This settles the tested class, not Conjecture 7.3 in general.

Writing gamma coefficients in ascending order, the exact uniform vectors and single-line corrections are:

| Vector | \(n=10\) | \(n=11\) |
|---|---|---|
| \(G_U\) | \((84,7223,37050,11804)\) | \((120,22127,232200,254720)\) |
| \(Q_3-G_U\) | \((-1,-114,-720,-272)\) | \((-1,-240,-3072,-3968)\) |
| \(Q_4-G_U\) | \((-4,-441,-2598,-905)\) | \((-4,-942,-11478,-13970)\) |
| \(Q_5-G_U\) | \((-10,-1050,-5826,-1949)\) | \((-10,-2289,-26574,-31028)\) |
| \(Q_6-G_U\) | \((-20,-1961,-10439,-3384)\) | \((-20,-4390,-48876,-55449)\) |
| \(Q_7-G_U\) | \((-35,-3147,-16320,-5224)\) | \((-35,-7241,-78205,-86860)\) |
| \(Q_8-G_U\) | — | \((-56,-10749,-113604,-124810)\) |

I computed these by counting flags grouped by on-line and off-line occupancy and applying Theorem 4.9. Independently, constructing the dual flats as complements of unions of circuits of \(N\) and applying Propositions 4.6–4.7 reproduced every vector. The corrections add: a complement whose rank or flat test changes has at least three points on one line and at most one off it. Two nested complements cannot satisfy this condition for different lines, since distinct lines meet in at most one point. Thus each subset chain contributing to a flag count changes for at most one line.

**Exact root certificate.** All 255 integer profiles at \(n=10\) and 568 at \(n=11\) satisfying the pair budget and containing a line of size at least four had positive cubic discriminant. More strongly, the following are sharp minima over the entire *real* simplex \(b_h\ge0,\ \sum_h\binom h2 b_h\le\binom n2\). Each column is affine in the profile, so checking the vertices suffices.

| \(n\) | \(G(0)\) | \([t^3]G\) | \(8G(-1/2)\) | \(-1000G(-1/10)\) |
|---|---:|---:|---:|---:|
| 10 | 9 | \(4268/7\) | \(11912/7\) | \(131368/7\) |
| 11 | 10 | \(19115/2\) | \(9139/2\) | \(144955/14\) |

Hence \(G\) has signs \(-,+,-,+\) at \(-\infty,-1/2,-1/10,0\): exactly one root lies in each intervening interval. Each gamma root \(-\lambda\) lifts to two distinct negative reciprocal zeros through \(\lambda(1+x)^2+x=0\). For \(n=11\), the remaining zero is \(-1\).

The smallest **realizable** discriminant at each size occurs with one \((n-3)\)-point line and one four-point line meeting it in one point, all other lines being pairs. The minima are \(2482007345433785\) and \(566245719246832064\), respectively. To certify minimality, I filtered profiles by the necessary condition that the other lines consume disjoint pairs outside each fixed line; direct flat computations on the displayed construction attained the minimum among the surviving profiles at both sizes.
