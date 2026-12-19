REPORT:

**No counterexample exists for \(|\mu|\le 12\).** The new exact computation certifies every positive integer \(k\) for sizes 1–8 and 12. Together with the supplied certificates for sizes 9–11, this establishes the hypothesis for all 271 nonempty partitions through size 12. The empty partition gives \(1\). The unrestricted conjecture remains open.

| Newly checked sizes | Dominance-allowed \((\mu,\lambda)\) | Coefficients checked directly | Negative | Newton differences checked | Negative |
|---|---:|---:|---:|---:|---:|
| 1–8 | 471 | 379,918 | 0 | 617,376 | 0 |
| 12 | 2,618 | 19,531,288 | 0 | 21,228,270 | 0 |

The Schur numerators were reconstructed by Gram–Schmidt from (2.1), followed by multiplication by the cell product (1.1). At size 12 the CRT modulus \(13000027\cdot13001029\cdot13002019\) exceeds \(2^{13}(12!)^2\), so signed reconstruction is unique. The largest absolute numerator coefficient was \(377{,}400\). The remaining 3,311 size-12 pairs vanish by triangularity.

For \(B=\sum_{c\in\mu}\operatorname{arm}(c)\), exact division certified \(1\le k\le B\). For \(k>B\), writing \(d=jk+r\), the computation checked every forward difference through total order \(n-1\): in \(k-B-1\) for each fixed \(r\le B\), and in \((k-r-1,r-B-1)\) for \(r>B\). All were nonnegative. Since the coefficient on each region has degree at most \(n-1\), its Newton expansion certifies **every** larger \(k\), not just the sampled values.

As a reproducible size-12 check, at \(\mu=(5,4,2,1)\), \(\lambda=(3,3,2,2,1,1)\), \(k=3\), the normalized Schur coefficient starts \(q^3+16q^4+130q^5+713q^6+2974q^7\), has degree \(71\), and takes the value \(3{,}998{,}465{,}856\) at \(q=1\).
