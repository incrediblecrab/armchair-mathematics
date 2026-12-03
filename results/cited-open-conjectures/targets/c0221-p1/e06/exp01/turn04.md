REPORT:
No counterexample. The classical and formal-\(q\) ranks agree in all **1,222 nonempty highest-weight blocks** tested for \(n=4\), \(m=2,3,4\), sorted mixed residues, and three-row shapes with \(2m\le\lambda_1<3m\), \(\lambda_2\ge2\), and \(\lambda_3\ge1\). This rules out the proposed rank jump throughout the specified range, not just at the screened value of \(q\).

| \(m\) | Blocks | Tableau columns | Blocks with nonzero classical kernel | Of those, with active size-\(2m\) deletion | Sum of classical nullities |
|---:|---:|---:|---:|---:|---:|
| 2 | 35 | 820 | 0 | 0 | 0 |
| 3 | 246 | 9,328 | 5 | 4 | 12 |
| 4 | 941 | 55,445 | 28 | 17 | 83 |

**Exact rank check.** I stacked the coefficients of \(t^m\) and \(t^{2m}\) after substituting \(X_j+tY\) in each semistandard bideterminant and straightening with \(Y\) as the fifth column. Higher deletions vanish because the \(t\)-degree is at most \(\lambda_1\). Full column rank at \(q=0\) settles 1,189 blocks by specialization. In the remaining 33, the screen at \(q=7\bmod 1009\) matched the exact classical rank; formal equality was checked separately.

Specifically, set \(F(b)=\prod_j\prod_{i=0}^{b_j-1}(1+q(r_j+mi))\). Dividing source column \(b\) by \(F(b)\) and multiplying residual row \(a\) by \(F(a)\) makes the size-\(m\) matrix constant. On its exact rational kernel, each size-\(2m\) row becomes \(\sum_h v_h/(1+hq)\), with \(h=r_j+m(a_j+1)\). A row with \(t\) distinct nonzero summands has degree at most \(t-1\) after clearing denominators. If the compressed rank at zero was \(s\), this gave a degree bound \(b\) on every \((s+1)\)-minor. Only 11 blocks needed positive-degree interpolation: exact ranks at \(q=0,\ldots,b\) never exceeded \(s\), and the largest \(b\) was 12. Thus the next minors vanish identically.

For a reproducible case where both deletion sizes act, take **\(m=4,\ \lambda=(11,2,1),\ r=(0,2,2,2)\)**. There are 44 source tableaux, 44 size-4 output rows, and 8 size-8 output rows. The stacked rank is **41 over both \(\mathbb Q\) at zero and \(\mathbb Q(q)\)**: all three classical highest-weight dimensions survive. The evidence supports Conjecture 1.1 in these blocks; it does not settle the conjecture outside them.
