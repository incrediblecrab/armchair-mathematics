REPORT:
**The strip hypothesis is true for \(\mu=(11,9,4)\), \(\lambda=(3^8)\).** All 67,440 Newton coefficients were strictly positive. This closes the gap \(129\le k<K\): combined with the earlier exact check through \(k=128\), this Schur coefficient is nonnegative for every positive integer \(k\). It is not a counterexample and does not settle Haglund’s conjecture for other pairs.

| Region, for each \(j=1,\ldots,20\) | Newton basis | Coefficients checked | Minimum |
|---|---|---:|---:|
| Fixed \(h=0,\ldots,127\) | \(\binom{k-129}{r}\), \(0\le r\le23\) | 61,440 | 15,512 |
| \(128\le h<k\) | \(\binom{h-128}{r}\binom{k-1-h}{s}\), \(r+s\le23\) | 6,000 | 15,512 |

The certificate used the exactly reconstructed 3,158-term \(F=[s_{(3^8)}]J_{(11,9,4)}\). At \(d=jk+h\), each active monomial \(f_{ai}q^at^i\) contributes \(f_{ai}\binom{(j-i)k+h-a+23}{23}\) to \([q^d]N_k\). The active set is constant on each listed region, so the degree is at most 23. Thus the forward differences from \(k=129,\ldots,152\) give the **entire** Newton expansions, not just a finite sign check. The ordered certificate has SHA-256 `3b0273b261fb12b2f618b7813d0ec9e6fac43ed3e7849a7a2eebc4b0ae95504b`.

For \(k\ge129\), the midpoint lies below \(21k\), so no higher strip is needed. On \(j=0\), \(F(q,0)\) has nonnegative coefficients and leading term \(q^{25}\). Together with reciprocity, this gives the exact support: \([q^d]N_k>0\) precisely for \(25\le d\le 41k+48\).
