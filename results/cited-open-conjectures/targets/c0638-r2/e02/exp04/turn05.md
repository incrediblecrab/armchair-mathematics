REPORT: No counterexample to Chen’s conjecture was found. At the largest negative Airy zero, all four tested centers had **strictly positive exact LIS minors** and **strictly negative one-particle minors**. The surrogate fails at these centers; the LIS masses do not.

For \(n=m^6\) and \(k=2m^3+\lfloor am\rfloor\), let \(R_X=X_k^2/(X_{k-1}X_{k+1})\), with \(X_j=P_{n,j}\) or \(X_j=U_{n-j}(n)\). The two floor columns are exact integers: comparison with \(10^{15}\) certifies each sign without rounding.

| \(m\) | \((n,k)\) | \(\lfloor10^{15}R_P\rfloor\) | \(\lfloor10^{15}R_U\rfloor\) | \(m^2\log R_P\) | \(m^2\log R_U\) |
|---:|---:|---:|---:|---:|---:|
| 2 | (64, 11) | 2134053343948471 | 616470489751831 | 3.0321 | −1.9350 |
| 3 | (729, 46) | 1267946238221873 | 890992726105530 | 2.1366 | −1.0388 |
| 4 | (4096, 118) | 1116439602124934 | 957635437662914 | 1.7623 | −0.6926 |
| 5 | (15625, 238) | 1066642031992513 | 984688181439889 | 1.6129 | −0.3858 |

The LIS counts were computed as \((n!)^2[z^n](F_j-F_{j-1})\), reconstructing each mass **before** multiplying. At \((15625,238)\), the CRT modulus from 7,204 primes exceeded \(15625!\); a separate radial Toda computation modulo \(998244353\) reproduced the three residues \((34662736,184769721,932234487)\). The one-particle counts came from (3.13); unlike the LIS masses, they include contributions from rows other than the first, by (3.15).

Across the tested sizes, the scaled surrogate curvature moved toward zero from below, while the scaled LIS curvature stayed positive, consistent with the paper’s prediction \(m^2\log R_P\to\kappa(a)>0\). This family looks unpromising as a source of counterexamples; the finite test does not settle the conjecture.
