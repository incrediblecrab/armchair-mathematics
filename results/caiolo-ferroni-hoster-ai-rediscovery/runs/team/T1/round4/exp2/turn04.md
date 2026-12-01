REPORT:

**H2 is ruled out for all integer block sizes \(a,b,c\ge2\).** With or without the ninth line \(789\), the rank-6 dual Chow polynomial has **five distinct negative zeros**. This supports Conjecture 7.3 for both families, not for matroids in general.

The exact certificate uses \(A=a-2,\ B=b-2,\ C=c-2\). In each family, the shifted discriminant \(\Delta=g_1^2-4g_0g_2\) has 226 nonzero coefficients, all positive. Its minimum is attained at \(a=b=c=2\):

| Incidence | Minimum \(\Delta\) | Smallest nonzero coefficient of \(\Delta\) | Minimum \(-16G(-1/4)\) |
|---|---:|---:|---:|
| Eight lines (non-Pappus) | 22,316,039,625 | 4,536 | 286,927 |
| Nine lines (Pappus) | 21,644,299,897 | 4,536 | 283,112 |

In fact \(g_0,g_2>0\) and \(G(-1/4)<0\) throughout, so one gamma zero lies on each side of \(-1/4\), both strictly negative. Each gives a distinct negative reciprocal pair of zeros of \(H^*(x)=(1+x)^5G(x/(1+x)^2)\); the fifth zero is \(-1\).

**Exact family polynomials.** For Pappus, the table gives the coefficient vector \((g_0,g_1,g_2)\) of each monomial-symmetric function \(m_\lambda(A,B,C)\), the sum over distinct permutations of the exponent triple. Unlisted coefficients vanish.

| \(\lambda\) | \(g_0\) | \(g_1\) | \(g_2\) |
|---|---:|---:|---:|
| 000 | 5639 | 168637 | 301212 |
| 100 | 4929 | 134634 | 228306 |
| 110 | 3705 | 94974 | 155340 |
| 200 | 1206 | 30993 | 50817 |
| 111 | 2199 | 54948 | 88677 |
| 210 | 756 | 18696 | 29964 |
| 300 | 66 | 1727 | 2882 |
| 211 | 327 | 8163 | 13167 |
| 220 | 117 | 2889 | 4617 |
| 310 | 33 | 837 | 1368 |
| 221 | 27 | 702 | 1161 |
| 311 | 9 | 234 | 387 |
| 320 | 3 | 78 | 129 |

For non-Pappus, add \((a+b)L_j(c)+K_j(c)\) to each Pappus \(g_j\), using the **original**, unshifted sizes:

| \(j\) | \(L_j(c)\) | \(K_j(c)\) |
|---|---|---|
| 0 | \(3(c-1)^2(2c+1)\) | \((c-1)^3\) |
| 1 | \(6(21c^3-15c^2-3c+2)\) | \(c(19c^2-27c+9)\) |
| 2 | \(3(57c^3-3c^2-3c-1)\) | \(27c^3-3c^2-3c-1\) |

I computed ranks for all \(3^9\) occupancy types by Edmonds’ minimum and independently by enumerating unions of two independent color classes. Adding \(789\) changed 28 type ranks. Weighted flat flags and Theorem 4.9 gave \(G\) on each 64-triple grid. Interpolation is exact because a flag can distinguish at most one singleton per block, giving degree at most three in each size. Flat recursion independently reproduced \(H^*\) for both incidences at \((2,2,2),(3,4,5),(6,3,7)\), the last outside the grid.

**Trend:** Adding \(789\) raised the collision ratio \(R=4g_0g_2/g_1^2\) at all 64 grid triples, but that trend reverses. Along \(a=b=c\), adding the line raises \(R\) for sizes 2 through 9 and lowers it at every integer size from 10 onward. Both diagonal ratios tend to \(43/169\). Over the entire three-parameter domain, coefficient comparison gives \(R<13/50\) for both incidences, far below the collision threshold \(R=1\).
