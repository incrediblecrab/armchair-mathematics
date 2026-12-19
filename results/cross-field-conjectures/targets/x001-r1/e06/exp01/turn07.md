REPORT:

No counterexample exists in the ten prescribed axial tests. For both \(k=4,8\) and every tested Alice latitude, the exact maximum of \(A^2+B^2/2\) over \(\beta_C(M)\le1\) is **1**. In the first quadrant, only the pole point \((1,0)\) and the equatorial CHSH point \((0,\sqrt2)\) attain it. Every witness with \(ab\ne0\) has support strictly below 1.

| Alice \(t\) | Frontier edges, \(k=4\) | Frontier edges, \(k=8\) | Smallest \(1-A^2-B^2/2\) among mixed vertices, either \(k\) |
|---|---:|---:|---:|
| \(1/8\) | 8 | 8 | \(8704/17850625\) |
| \(1/4\) | 6 | 14 | \(2368/1221025\) |
| \(1/2\) | 5 | 9 | \(784/105625\) |
| \(3/4\) | 7 | 7 | \(39744/2640625\) |
| \(7/8\) | 7 | 7 | \(1028608/53949025\) |

These are polygon certificates, not sampled tilts. Feasible Bell matrices were checked by \(\beta_C=\max_s\|M^Ts\|_1\), reducing to 10 and 272 Alice sign orbits, respectively. Supporting lines were certified by local sign models with exact equalities and nonnegative weights in \(\mathbb Q(2\cos(\pi/8))\). The extra octagon vertices at \(t=1/4,1/2\) are genuine, but none improves the closest mixed score. The table gives gaps **at vertices**; points along an edge can approach an equality endpoint arbitrarily closely.

**The closest mixed vertex has a simple reconstruction for all ten tests.** For each azimuth \(j\), put \(\tfrac12\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)\) on Alice’s pole and latitude setting \(j\), and Bob’s pole and \(t_B=1/8\) setting at the opposite azimuth. Average these \(k\) matrices. Each summand has classical bound 1, and all-positive signs attain 1 for the average, so \(\beta_C=1\) exactly. Direct substitution gives
\[
A=1-\frac{2t^2}{65(1+t^2)},\qquad B=\frac{16t}{65(1+t^2)},\qquad
1-A^2-\frac{B^2}{2}=\frac{4t^2(33+64t^2)}{4225(1+t^2)^2}>0.
\]
Thus the nearest mixed vertex approaches equality from **below**, not above. The proposed ring search is ruled out for axial witnesses on these grids; this does not settle Eq. (20) for nonaxial witnesses or general settings.
