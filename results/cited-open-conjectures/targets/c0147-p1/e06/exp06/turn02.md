REPORT:

No counterexample occurred in the 23 specified cases. Across degrees \(0\) through \(D=\sum_{c\in\mu}(\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)-1)\), the normalized Schur coefficients had **20,842 positive entries, 6,830 zeros, and no negatives**. Every polynomial had interval support \([d,D-d]\) and was weakly increasing through the midpoint.

| Family | Parameters tested | First nonzero degree \(d\) | Coefficient at \(d\) |
|---|---|---:|---:|
| \((3m-1,4,2,1)\to(3^{m+2})\) | \(5\le m\le10\), both \(k=m,m+1\) | \((3m^2-5m+4)/2\) | \(1\) |
| \((4k-1,3k-1,2k+1,k)\to(4^k,3^k,2^k,1^{k-1})\) | \(2\le k\le12\) | \(6\) for \(k=2\); \(5k^2-10k+7\) otherwise | \(2\) for \(k=3\); \(1\) otherwise |

For the three-column seed \((14,4,2,1)\to(3^7)\) at \(k=5\), all coefficients below degree \(27\) vanished; the next four were \(1,21,230,1749\), and the last nonzero degree was \(210\). For the four-column seed \((7,5,5,2)\to(4,4,3,3,2,2,1)\) at \(k=2\), the support was \([6,97]\), beginning with \(1,21,221,1565\).

I extracted the plethystic Schur weights by dual Jacobi–Trudi, eliminated in the monic \(P\)-basis on \([\mu,\beta]\) using the horizontal-strip formula, and multiplied by \(H_k(\mu)\). All 23 midpoint-reflected polynomials agreed at \(q=2\) with a separate, untruncated exact rational evaluation. These parameter ranges are ruled out as sources of a counterexample; the support formulas above describe the tested ranges, not a proof for larger parameters or for Haglund’s conjecture.
