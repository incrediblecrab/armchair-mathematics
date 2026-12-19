REPORT:

No counterexample. All 25 tested centers had a collision ratio below 1, but none fell below the threshold for violating Chen’s inequality. Even at the closest center, \((n,k)=(76,13)\), the exact counts satisfy \(P_{76,13}^2>\tfrac74 P_{76,12}P_{76,14}\).

I enumerated partitions through the largest required neighbor width, accumulating \(I_j=\sum f^\lambda\) and \(P_{n,j}=\sum(f^\lambda)^2\) by the hook-length formula. Write \(Q=H_k^2/(H_{k-1}H_{k+1})\) and \(T=(I_{k-1}I_{k+1}/I_k^2)^2\). Then \(R=Q/T=P_{n,k}^2/(P_{n,k-1}P_{n,k+1})\); a counterexample requires \(R<1\). Rankings used integer cross-products, and the displayed floors are exact.

| \(n\) | Tested \(k\) | \(k\) minimizing \(Q\) | \(\lfloor10^{12}\min Q\rfloor\) | \(k\) minimizing \(R\) | \(\lfloor10^{12}\min R\rfloor\) |
|---:|:---:|---:|---:|---:|---:|
| 67 | 7–12 | 8 | 853139565069 | 12 | 1854810377202 |
| 70 | 7–12 | 8 | 858532132862 | 12 | 1928961567289 |
| 73 | 7–12 | 9 | 861292752485 | 12 | 2007998941302 |
| 76 | 7–13 | 9 | 864706809436 | 13 | 1772414855434 |

The strongest collision dip was at \((67,8)\), but there \(\lfloor10^{12}T\rfloor=120089785100\), so \(Q\) was more than seven times its crossing threshold. In every row, \(R\) decreased through the tested widths and was smallest at the largest width, not at the strongest dip. The collision effect is real but insufficient throughout this window; the evidence favors Chen’s inequality here without settling it in general.
