REPORT:
No counterexample. At all 30 tested pairs, the fixed-size curvature ratio was **strictly greater than the certified upper bound** for the Poissonized ratio, and both ratios exceeded 1. Conditioning on size \(n\) thus **strengthened** log-concavity throughout these bands, including on both sides of every \(L_k=1\) crossing.

In each band, \(L_k\) increased while the fixed-size ratio \(R_k=P_{n,k}^2/(P_{n,k-1}P_{n,k+1})\) decreased. The last two columns give exact scaled floors at the minimizing width; \(R_k^{\rm Pois}=G_k^2/(G_{k-1}G_{k+1})\) includes the infinite tail.

| \(n\) | Tested \(k\) | \(L_k<1<L_{k+1}\) at \(k\) | Minimizer | \(\lfloor10^{15}R_k\rfloor\) | \(\lfloor10^{15}R_k^{\rm Pois}\rfloor\) |
|---:|:---:|---:|---:|---:|---:|
| 211 | 38–45 | 41 | 45 | 1063690932214684 | 1057140979556682 |
| 257 | 41–50 | 46 | 50 | 1056507436036958 | 1051296102022980 |
| 307 | 44–55 | 50 | 55 | 1050763706305702 | 1046511397547418 |

The counts were reconstructed as \((a!)^2[z^a](F_j-F_{j-1})\) by radial Toda and CRT using 185 primes with product greater than \(614!\). For each \(G_j\), the sum through \(M=2n\) and the stated positive-tail bound gave rational endpoints; all comparisons used exact arithmetic. Even the weakest fixed-size ratio, at \((307,55)\), exceeded \(1.05076\). The size-preference crossings are real, but the proposed curvature-loss mechanism is ruled out at these points.
