REPORT:

No counterexample was found. All 24 tested centers reached the local barrier \(q_{j,k}\le 3/8\), so none can be negative in its row’s first failing iterate. Here \(a=L^jP_n\) and \(q_{j,k}=a_{k-1}a_{k+1}/a_k^2\). All 128 center ratios tested were strictly between zero and one and decreased strictly with depth at each center.

The table gives the **first barrier depth** \(j\) and the exact integer \(\lfloor 10^{12}q_{j,k}\rfloor\) there. Paired values follow the listed order of \(k\).

| \(n\) | Left \(k\) | \(j\) | Left floors | Right \(k\) | \(j\) | Right floors |
|---:|:---|---:|:---|:---|---:|:---|
| 1314 | 66, 67 | 3 | 313390671841, 354553699285 | 78, 79 | 5 | 185672280129, 199801424311 |
| 1324 | 62, 63 | 3 | 162815401246, 193762838642 | 82, 83 | 5 | 236390987249, 248618712216 |
| 4096 | 112, 113 | 3 | 247955233799, 272189022341 | 144, 145 | 6 | 176826613404, 184123348939 |
| 4112 | 112, 113 | 3 | 242914724640, 266836988213 | 144, 145 | 6 | 175300216628, 182636823729 |
| 4128 | 112, 113 | 3 | 237959731339, 261570300632 | 144, 145 | 6 | 173765615239, 181142260070 |
| 4144 | 112, 113 | 3 | 233089549096, 256388523846 | 144, 145 | 6 | 172222787345, 179639630029 |

Counts were reconstructed as the adjacent Gessel differences \(u_k(n)-u_{k-1}(n)\), using 517 primes for the two smaller rows and 1,940 for the four matched rows. Each prime exceeded twice the largest \(n\) in its batch, and each CRT product exceeded that \(n!\). Integer \(L\) was applied **after** lifting. All 136 matched-stencil counts also agreed with a separate coefficient computation modulo 65537.

Changing the lattice phase across the four matched rows lowered \(q_{j,k}\) at every common tested depth but never changed the crossing depth. Once a center crosses, it stays protected while the row remains nonnegative: \(q_{j+1,k}\le(q_{j,k}/(1-q_{j,k}))^2\le9/25<3/8\). Thus these flank sites are ruled out as locations of a first failure. The evidence favors Conjecture 1.2, but it does not certify any of the six whole rows or settle the matched family for \(p\ge3\).
