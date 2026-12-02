REPORT:

**No counterexample occurs in either proposed family.** For \(r=5,9\) and every pair of integers \(m,n\ge 0\), the dual Chow polynomial has \(r-1\) distinct negative zeros. The second clique does distinguish the planes at lower orders, but the two cubic-growth terms are **identical**: \(D_{21}=D_{12}\). Varying the ratio \(n/m\) rescales the limiting polynomial without moving its roots.

The exact Newton coefficients of \(G_{m,n}(t)=\sum_{i,j}\binom mi\binom njD_{ij}(t)\), in ascending powers of \(t\), are:

| \((i,j)\) | Rank 5 | Rank 9 |
|---|---|---|
| \((0,0)\) | (72, 654, 267) | (60480, 6644040, 69912902, 114907806, 16520040) |
| \((1,0)\) | (60, 635, 282) | (50400, 6934510, 80875051, 142039993, 21442860) |
| \((0,1)\) | (60, 616, 269) | (50400, 6420894, 72154907, 123565020, 18294000) |
| \((2,0)\) | (12, 133, 61) | (10080, 1569998, 19356993, 35263287, 5472420) |
| \((1,1)\) | (27, 306, 141) | (22680, 3400884, 41114750, 73836494, 11326080) |
| \((0,2)\) | (12, 126, 56) | (10080, 1373470, 15956396, 27958438, 4213680) |
| \((2,1)\), \((1,2)\) | (3, 33, 15) | (2520, 390676, 4789980, 8680021, 1340400) |

**Exact root certificate.** In rank 5 every row has signs \(+,-,+\) at \(-\infty,-1,0\); the pencil discriminant is \(909(1+\lambda)^2\). In rank 9 every row has signs \(+,-,+,-,+\) at \(-\infty,-1,-1/3,-1/12,0\). Specifically, the componentwise minima over all eight rank-9 rows \(D\) of
\[
\bigl([t^4]D,\;-D(-1),\;3^4D(-1/3),\;-12^4D(-1/12),\;D(0)\bigr)
\]
are \((1340400,2937797,8066025,35896140,2520)\). Thus there is no exceptional positive \(\lambda\). More strongly, the binomial weights are nonnegative and the \((0,0)\) weight is always one, so the **actual** \(G_{m,n}\) has a root in each separator interval. These exhaust its degree. Each root \(t<0\) gives two distinct negative reciprocal roots of \(H^*\) through \(x^2+(2-1/t)x+1=0\).

The rows were computed by counting flags from the stated rank formula: a core flat was paired with a partition of the second clique agreeing on the separator triangle. Flag inclusion–exclusion and Theorem 4.9 gave \(G\). The Newton expansion is exhaustive because a flag records at most two labeled points before their carrier plane enters. To record two from each, all four would have to appear before either plane enters: once one plane is present, any point of the other forces both. But the four points already span both planes.

As an independent polynomial check, with \(V_{st}=(-x)^{\rho_{st}}\) and \(W_{st}=(-1)^{\rho_{st}}\), the defining kernel inversion gives \(\frac{xV-W}{x-1}H^*=V\). Solving this triangular system agreed with the flag calculation at \(x=0,\ldots,r\) for all eight base evaluations and for \((m,n)=(2,2),(3,2),(2,3)\). This rules out the proposed mechanism in both ranks, not a counterexample elsewhere.
