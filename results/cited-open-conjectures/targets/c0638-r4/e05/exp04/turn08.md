REPORT:

No counterexample. At all **89 tested indices**, the actual LIS gap \(D_j=P_{n,j}^2-P_{n,j-1}P_{n,j+1}\) is strictly positive. The two-site bound \(G_j\) certified 71 indices; exact reconstruction of the mass triples certified the other 18.

Each band had exactly one sign switch. Let \(s\) be its last index with \(G_s<0\), and write \(q(x)=\lfloor10^{24}x\rfloor\). The last two columns compare the bound and the actual gap **with the same denominator**.

| \(n=m^6+1\) | \(G_j<0\) | \(G_j>0\) | \(q(G_s/A_s^2)\) | \(q(D_s/A_s^2)\) |
|---:|:---|:---|---:|---:|
| 730 | 45–48 | 49–63 | −146188189912945179026674 | 136740698759158774110620 |
| 4097 | 116–121 | 122–144 | −42593760837476360444761 | 75264285628651520099394 |
| 15626 | 235–242 | 243–275 | −25211962530157518803694 | 46556589558103290561095 |

The first certified index was **\(2m^3-m-2\)** for each of \(m=3,4,5\). This is an observed pattern, not a general threshold. On each inconclusive interval, the reconstructed \(D_j/P_{n,j}^2\) decreased strictly toward the switch. Its smallest value among all 18 occurred at \((15626,242)\), where \(\lfloor10^{24}D_j/P_{n,j}^2\rfloor=49673348436461665622116\): the actual margin still exceeded **4.96%**.

For reproduction, the occupation calculation used the logged Bessel-kernel coefficients and \(G_j=\max(0,A_j-B_j)^2-A_{j-1}A_{j+1}\). The actual masses were obtained by differencing consecutive integer cumulatives \(C_j=(n!)^2[z^n]F_j(z)\) from (2.5), reconstructed modulo primes whose product exceeded \(n!\). Thus the sign switches locate **failure of the bound**, not failure of Chen’s inequality. The certificate is promising for locating its own cutoff; these three bands favor the conjecture without settling it.
