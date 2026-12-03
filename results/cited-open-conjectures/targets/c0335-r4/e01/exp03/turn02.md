REPORT:

**No counterexample.** Every one of the 33 eligible cores had strictly larger distance spectral radius than the complete tree at each height \(h=1,2,4,8,16\). That certifies all 165 expanded comparisons; all 33 unexpanded controls had the same ordering. The amplification hypothesis fails on the specified range, not necessarily at untested parameters.

Each entry below is an **exact integer separator** \(r\): for every eligible core \(S\) of order \(m\), the expanded complete tree \(C_h\) and competitor \(S_h\) satisfy \(\rho(C_h)<r<\rho(S_h)\).

| Core order \(m\) | Eligible cores | \(h=0\) | \(h=1\) | \(h=2\) | \(h=4\) | \(h=8\) | \(h=16\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 1 | 34 | 111 | 319 | 2111 | 61882 | 30464481 |
| 14 | 2 | 43 | 136 | 385 | 2500 | 72169 | 35189826 |
| 16 | 4 | 53 | 165 | 458 | 2918 | 82918 | 40032840 |
| 18 | 9 | 63 | 193 | 529 | 3329 | 93566 | 44851083 |
| 20 | 17 | 75 | 224 | 606 | 3761 | 104529 | 49749003 |

**Certificate.** For each integer distance quotient \(Q\) specified in the hypothesis, the computation used \(x=Q^k\mathbf1\), with \(k=32\) and \(96\) if refinement was needed. Lifting \(x\) to a vector constant on each cell gives the exact bounds \(\min_i (Qx)_i/x_i\le\rho(D)\le\max_i (Qx)_i/x_i\). Each separator lies strictly above the complete tree’s upper bound and below every competitor’s lower bound. Enumeration was exhaustive: deleting the leaves gives a subcubic tree on \((m-2)/2\) vertices, and adding \(3-\deg(v)\) leaves at each skeleton vertex uniquely recovers the core. The two-level exclusion was checked at every internal root.

**Trend.** For all 33 cores, the relative gap shrank at every successive positive height, but the **absolute gap grew**. The closest competitor at every height, by either measure, had \(m=20\) and skeleton edges `01, 05, 08, 12, 14, 23, 56, 57` on vertices `0` through `8`. At \(h=16\), with \(1{,}441{,}790\) vertices, its relative gap was between 969 and 970 parts per million, yet its absolute excess was between \(48{,}225.494856\) and \(48{,}225.494857\). The narrowing percentage did not signal a reversal.
