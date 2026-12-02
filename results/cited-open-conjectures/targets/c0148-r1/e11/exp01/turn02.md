REPORT:

**No counterexample in the tested range.** For \(\mu=(2m+2,m+1)\), \(k=-m\), and \(4\le m\le8\), exact extraction covered all 5,599 dominated targets \(\lambda\) of length at least four. Across their normalized Schur coefficients \(C_\lambda(q)\), 1,493,334 scalar coefficients were positive and none were negative.

| \(m\) | \(\mu\) | Targets tested | \(C_\lambda\equiv0\) | Positive scalar coefficients |
|---:|:---|---:|---:|---:|
| 4 | \((10,5)\) | 146 | 11 | 11,509 |
| 5 | \((12,6)\) | 341 | 18 | 42,210 |
| 6 | \((14,7)\) | 730 | 28 | 131,148 |
| 7 | \((16,8)\) | 1,489 | 42 | 367,437 |
| 8 | \((18,9)\) | 2,893 | 61 | 941,030 |

The computation used the stated triangular recurrence with \(K_{ij}\) canceled before specialization. Writing \(r=m+1\), the normalized cell product simplifies to \(([r]_q!)^3[r+1]_q\), so the extracted polynomial was \(C_\lambda=q^{mr}([r]_q!)^3[r+1]_q A_r\). Polynomial division was exact; the sign test used every coefficient, not sampled values of \(q\).

All 5,439 nonzero polynomials were palindromic and positive at every degree between their endpoints. For example, at \(\mu=(10,5)\), \(k=-4\), \(\lambda=(8,5,1,1)\), the support was \(38\) through \(82\), the first three coefficients were \(1,15,118\), and \(C_\lambda(1)=414{,}720{,}000\). The negative-coefficient hypothesis is ruled out for these five parameters and targets; the result supports Wilson’s conjecture but does not prove it in general.
