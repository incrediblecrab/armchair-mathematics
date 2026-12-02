REPORT:
**The shallow-failure hypothesis is ruled out in the specified window.** For \(129\le n\le400\), exactly 5,477 integer pairs \((n,k)\) satisfy \(|k-2\sqrt n|\le4n^{1/6}\). At every pair, orders \(2,3,4\) were strictly positive: **16,431 positive entries, no zeros, no negatives**.

I computed the exact-LIS counts by differencing consecutive Gessel cumulative series and multiplying the degree-\(n\) coefficient by \((n!)^2\). CRT reconstruction used 112 primes with product greater than \(400!\), so it uniquely recovered the counts before applying \(L\). Four extra coefficients on each side supplied the neighbors needed through order four.

For a preceding triple \((u,v,w)\), the table gives the minimum of \(\left\lfloor10^9(v^2-uw)/v^2\right\rfloor\). The listed pair attains that minimum for all three orders in its row.

| \(n\) range | Attaining \((n,k)\) | Order 2 | Order 3 | Order 4 |
|---|---:|---:|---:|---:|
| 129–200 | (189, 37) | 146,915,026 | 270,321,697 | 466,387,629 |
| 201–300 | (285, 44) | 127,341,261 | 236,732,431 | 416,288,670 |
| 301–400 | (385, 50) | 115,187,971 | 215,496,649 | 383,459,672 |

The minimum relative margin decreased across the three \(n\)-ranges at each order, but even the smallest difference exceeded \(11.5\%\) of \(v^2\). This finite result is consistent with Conjecture 1.2; it does not establish infinite log-concavity.
