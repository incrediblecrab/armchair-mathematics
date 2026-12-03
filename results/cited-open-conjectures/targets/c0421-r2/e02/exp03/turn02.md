REPORT:

No counterexample. Each of the three higher-genus families hit nonresidues missed by the other two at **every** tested prime. But their 29 rows beat the shifted-row control at only three of six primes: **82 distinct hits versus 76** in total. The full scan left **10,144 of 17,451 nonresidues** unhit. The families give complementary zeros, but the comparison shows no consistent coverage advantage.

| \(p\) | \(n=(p-1)/2\) | Hits for \(d=11,19,31\) | Union | Shifted union | Full-scan zero incidences | Full-scan survivors | Survivor \((c,\prod_{r=0}^n Q_r(c)\bmod p)\) |
|---:|---:|:---:|---:|---:|---:|---:|:---:|
| 5189 | 2594 | 1, 3, 6 | 10 | 7 | 1431 | 1484 | (3, 972) |
| 5387 | 2693 | 5, 3, 9 | 17 | 14 | 1438 | 1584 | (2, 2946) |
| 5881 | 2940 | 2, 4, 10 | 16 | 18 | 1591 | 1704 | (11, 2437) |
| 5903 | 2951 | 4, 5, 5 | 14 | 8 | 1594 | 1701 | (5, 4238) |
| 6151 | 3075 | 1, 4, 5 | 10 | 13 | 1687 | 1801 | (13, 3612) |
| 6397 | 3198 | 5, 3, 7 | 15 | 16 | 1706 | 1870 | (6, 1982) |

These are the first six primes above 5000 having multiplicative order \(d-1\) modulo all three \(d\). At each prime the three family hit sets were pairwise disjoint. For example, at \(p=5189\), exclusive hits \((d,c,r)\) were \((11,3011,943)\), \((19,40,819)\), and \((31,135,1004)\): each listed \(Q_r(c)\) vanished, and no selected row of either other family vanished at that \(c\).

The scan used Bonnet’s recurrence on every nonresidue. For each survivor certificate in the table, \(c^n\equiv-1\pmod p\), and the nonzero product was independently checked by multiplying out \(F(T)^n=(1-2T+T^2/c)^n\) and using \(Q_r(c)=c^{\lfloor r/2\rfloor}[T^r]F(T)^n\) modulo \(p\). At every prime, even the number of zero incidences **before** removing overlaps was less than \(n\), so there were too few zeros across all rows to cover the nonresidues. This supports Conjecture 1.7 at the six tested primes, not a proof in general.
