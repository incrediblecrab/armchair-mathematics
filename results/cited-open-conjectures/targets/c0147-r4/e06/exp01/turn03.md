REPORT:

No counterexample exists at \(|\mu|=14\) for \(k=2\) or \(k=3\). For each \(k\), the exact search covered all 135 partitions \(\mu\), all 7,775 dominated pairs \(\lambda\le\mu\) including the diagonal, and every degree. Coefficients outside dominance vanish by triangularity.

| \(k\) | Nonzero Schur polynomials | Identically zero | Positive coefficients | Zero coefficients | Negative coefficients |
|---:|---:|---:|---:|---:|---:|
| 2 | 3,193 | 4,582 | 218,892 | 358,976 | 0 |
| 3 | 5,691 | 2,084 | 534,572 | 258,154 | 0 |

Counts use the normalized degree range \(0\le d\le L_\mu-14\), where \(L_\mu=\sum_{c\in\mu}(\operatorname{arm}(c)+k(\operatorname{leg}(c)+1))\). Every nonzero polynomial was positive throughout a single interval of degrees, with no internal zeros.

Reverse elimination of the inverse Schur Gram matrix from (2.1), followed by multiplication by the cell product (1.1), gave the numerator evaluations. Interpolation used 256 points for \(k=2\) and 512 for \(k=3\), exceeding the respective numerator degree bounds 210 and 315. Signed reconstruction used the primes \(998244353,469762049,1004535809,167772161\). Their product exceeds twice the coefficient bound \(14!\,28^{14}\): in 14 variables, (2.5) has at most \(28^{14}\) signed fillings, and Schur extraction by the alternant uses at most \(14!\) monomials. Every numerator divided exactly by \((1-q)^{14}\), and every quotient passed reciprocity.

As a reproducible check, the largest coefficient at \(k=3\) occurred for \(\mu=\lambda=(1^{14})\): it was \([q^{150}]\prod_{j=1}^{14}(1+q+\cdots+q^{3j-1})=5{,}916{,}362{,}769{,}087{,}504\). The proposed counterexample range is exhausted; the results support Haglund’s conjecture but do not settle it in general.
