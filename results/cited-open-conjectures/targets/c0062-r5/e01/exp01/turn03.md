REPORT:

**No counterexample exists for the three proposed shapes, at any integer \(k\ge1\).** All 27 strictly dominated targets have normalized coefficients in \(\mathbb Z_{\ge0}[t]\). This rules out the large-\(k\) hypothesis for these shapes, but does not settle Conjecture 1.5 in general.

| \(\lambda\) | Strict targets | Quotients tested at \(K,2K,4K\) | Negative coefficients |
|---|---:|---:|---:|
| \((3,2,1)\) | 5 | 15 | 0 |
| \((4,2,1)\) | 9 | 27 | 0 |
| \((4,3,1)\) | 13 | 39 | 0 |

I computed each numerator \(A=\langle J_\lambda,Q'_\mu\rangle\) from the HHL filling formula and Kostka–Foulkes basis change. Exact division and the independent binomial sum agreed on all **28,762** coefficient positions in the table. For example, for \(\lambda=(4,3,1)\), \(\mu=(3,2,2,1)\), the numerator has \([q^4t^5]A=-24\). At \(k=18\) that term is separated from the other \(q\)-degrees, yet the normalized coefficient at \(d=4\cdot18+5=77\) is **\(+24{,}260\)**.

The all-\(k\) conclusion uses a separate exact check. For each pair, set \(D=\deg_t A\). Direct division covered \(1\le k\le D\), totaling 494 quotients. For \(k>D\), write \(d=jk+s\), \(0\le s<k\). In the binomial sum for \([t^d]\), the contributing terms are exactly those with \(a<j\), or \(a=j\) and \(b\le s\). For each fixed \(s<D\), the sum is polynomial in \(k-D-1\); for \(s\ge D\), it is polynomial in the two nonnegative variables \(s-D\) and \(k-s-1\). All **28,864 Newton coefficients** of these polynomials were nonnegative, certifying nonnegativity throughout the ranges, not just at sampled points. The polynomial after the last numerator term contributes was identically zero, certifying termination. The diagonal is already a product of \(t\)-integers, and targets outside dominance vanish by triangularity.
