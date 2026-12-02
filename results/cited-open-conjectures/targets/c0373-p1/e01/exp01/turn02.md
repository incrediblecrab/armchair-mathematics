REPORT:

Every row \(51\le n\le150\) is **infinitely log-concave**. The proposed late failure is ruled out throughout this range; none of the 100 rows was merely checked to depth 12.

I computed the exact integer counts \(n!\Pr(\mathrm{LIS}\le k)\) using Bornemann’s recurrence (35), differenced them in \(k\) to obtain \(P_{n,k}\), and iterated \(L\) with zero padding. All iterates were nonnegative up to the first depth at which \(a_k^2\ge3a_{k-1}a_{k+1}\) held at every index:

| Rows | First certifying depth |
|---|---:|
| \(51\le n\le85\) | 4 |
| \(86\le n\le150\) | 5 |

This certifies every later depth: writing \(b=L(a)\), the bound gives \(\tfrac23a_k^2\le b_k\le a_k^2\), hence \(b_k^2\ge4a_{k-1}^2a_{k+1}^2\ge4b_{k-1}b_{k+1}\). Thus the factor-3 bound is preserved.

The trend was away from failure. At \((n,k)=(150,90)\), the exact values of \(\lfloor10^6q_k\rfloor\) at depths 0 through 5 were \(961306,924471,854970,731238,534887,286184\), respectively—the largest observed at each depth among rows still being tested. The result supports Conjecture 1.2 but does not settle it outside the tested range.
