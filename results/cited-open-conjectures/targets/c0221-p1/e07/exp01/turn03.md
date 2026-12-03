REPORT:

The overlap hypothesis is **ruled out in all four specified blocks** of \(G(5,3)\) with ordered residues \((1,3,4)\). The classical and formal nullities are exactly **\(4,4,1,1\)**. Both degree-23 computations include all 30 source monomials with last-column total 19.

| Multidegree | Last-column total-4 unknowns | Reduced rank over \(\mathbb Q\) at \(q=0\) | Rank at \(q=7\bmod 1009\) | Reduced rank over \(\mathbb Q(q)\) |
|---|---:|---:|---:|---:|
| \((6,6,6)\) | 507 | 503 | 503 | 503 |
| \((8,6,4)\) | 438 | 434 | 434 | 434 |
| \((9,8,6)\) | 1,078 | 1,077 | 1,077 | 1,077 |
| \((11,7,5)\) | 944 | 943 | 943 | 943 |

**Formal-rank certificate.** For column totals \(r_j+5b_j\), multiply each divided-power coefficient by \(\prod_j\prod_{i=0}^{b_j-1}(1+q(r_j+5i))\). This makes every order-5 recurrence independent of \(q\). Imposing all of them, including overlaps, leaves dimensions \(30,30,33,33\). On these kernels, an order-\(5k\) recurrence with residual column totals \(h_j\) weights its \(j\)th term by \(\prod_{i=1}^{k-1}(1+q(h_j+5i))^{-1}\).

In each degree-18 block, the triples of order-10 contributions span only 26 rows before weighting, and the weighted rows already have rank 26 at zero. Thus their formal rank is exactly 26. In each degree-23 block, compression at fixed residual totals leaves 59 order-10 rows and 26 order-15 rows. Clearing denominators gives row degrees at most 2 and 4, respectively. Every \(33\)-minor therefore has degree at most \(26\cdot4+7\cdot2=118\). Exact rational elimination gave rank 32 at **every integer \(q=0,\ldots,118\)**, so every \(33\)-minor vanishes identically; rank 32 at zero supplies the matching lower bound.

Thus the modular ties are not merely inconclusive screens: the exact computation proves there is no formal rank gain in these blocks. It does not settle Conjecture 1.1 elsewhere.
