REPORT:

**No counterexample.** Of the 2,424 primes \(2048<p\le 50000\) with \(p\equiv3\pmod4\), exactly 162 divided \(N_{-1}\), 145 divided \(N_{-4}\), and 20 divided both. Every one of those 20 primes had a surviving nonresidue \(c=-k^2\bmod p\) by \(k=6\). In 14 cases, \(c=-9\) already survived.

For each retained prime, the table gives the first surviving \(k\) and the exact nonzero certificate \(W=\prod_{r=0}^{(p-1)/2}Q_r(-k^2)\bmod p\).

| First \(k\) | \((p,W)\) |
|---:|---|
| 3 | (2203, 1486), (2371, 2071), (2383, 1136), (2803, 2462), (2887, 55), (3251, 2437), (3803, 2197), (3863, 5), (4451, 2757), (5227, 3393), (7127, 2944), (10663, 1026), (26891, 10484), (39839, 20981) |
| 4 | (2063, 1668), (4127, 3571), (8543, 1791), (10399, 8998), (17351, 11638) |
| 6 | (3167, 237) |

The longest run was at \(p=3167\): for \(k=1,\ldots,5\), the first zero ranks were \(518,643,1169,543,1237\), respectively. But \(c=-36\equiv3131\) survived all ranks through \(1583\). The products can be reproduced from \(Q_0=Q_1=1\) and
\[
nQ_n(c)=(2n-1)b_nQ_{n-1}(c)-(n-1)Q_{n-2}(c),\qquad
b_n=\begin{cases}c&n\text{ even},\\1&n\text{ odd}.\end{cases}
\]
Thus the two-seed search is exhausted for \(R=1024\) in the stated interval. The results support Conjecture 1.7 for all 20 retained primes, but do not settle it in general.
