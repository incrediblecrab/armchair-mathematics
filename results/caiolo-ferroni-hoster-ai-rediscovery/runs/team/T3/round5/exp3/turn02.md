REPORT:

**H3 is excluded on the full integer quadrant.** For both \(s=2\) and \(s=3\), and every \(u,v\ge 2s\), the dual Chow polynomial has exactly \(4s-1\) distinct negative zeros. The three overlapping Ingleton violations do not produce a counterexample, even when the block sizes are arbitrarily unbalanced.

Write \(d=4s-1\), \(k=\lfloor d/2\rfloor\), and \(H^*(x)=(1+x)^dG(x/(1+x)^2)\). I computed \(H^*\) by (4.6–4.7), counting subflats by block profile. On all 25 requested grid points per dilation, the square-free degree of \(G\) and its Sturm variations were:

| \(s\) | Flat-profile orbits | Square-free degree | \(V(-\infty)\) | \(V(0)\) |
|---:|---:|---:|---:|---:|
| 2 | 119 | 3 | 3 | 0 |
| 3 | 528 | 5 | 5 | 0 |

**Certificate beyond the grid.** Expand \(G=\sum_{i,j}C_{ij}(t)\binom{u-2s}{i}\binom{v-2s}{j}\). Along a descending flag, each block changes from full to partial at most once. Only that step contributes a size-dependent binomial, of degree at most \(2s-1\). Thus the bidegree is bounded by \((3(2s-1),2(2s-1))\), and exact forward differences on that rectangle recover the polynomial identically.

The table gives the minimum over **all nonzero** \(C_{ij}\), not just grid evaluations. At a separator \(t=-a/b\) in lowest terms, the reported minimum is for \(b^k C_{ij}(-a/b)\) multiplied by the indicated sign.

| \(s\) | Nonzero \(C_{ij}\) | Minima: constant, leading coefficient | Separators \(t\): sign and signed minimum |
|---:|---:|---|---|
| 2 | 35 | \(60,\ 54360\) | \(-1/9:\;-,59220\); \(-1/2:\;+,36120\) |
| 3 | 77 | \(756,\ 1231711488\) | \(-1/66:\;-,1930825440936\); \(-1/11:\;+,3883643064\); \(-1/3:\;-,571192776\); \(-1:\;+,667467864\) |

The binomial weights are nonnegative and the \((0,0)\) weight is 1. Hence \(G\) has strictly alternating signs from \(0\) through the listed separators to \(-\infty\), giving one root in each of \(k\) disjoint negative intervals. Each root \(-\lambda\) lifts to two distinct negative roots of \(\lambda(1+x)^2+x=0\); the remaining root of \(H^*\) is \(-1\).

For reference, the exact corner polynomials are given by \(H^*(x)=\sum_i g_i x^i(1+x)^{d-2i}\), with coefficients in ascending \(i\):

| \((s,u,v)\) | \((g_0,\ldots,g_k)\) |
|---|---|
| \((2,4,4)\) | \((49623,7280822,66419079,65290793)\) |
| \((3,6,6)\) | \((34519764,86464743004,6742334688410,81770274832330,206924231786320,86644527335734)\) |

This proves Conjecture 7.3 for the specified H3 family, not for matroids in general.
