REPORT:

**No counterexample: all 6,033,031 nonisomorphic pairs with the same contraction were separated.** This exhausts the specified endpoint assignments at orders 28, 32, and 36. It rules out the hypothesis in these three batches, not at larger orders or for Conjecture 2.11 in general.

| Leaves of \(S\) | Order of \(T\) | Hosts \(S\) | Assignments | Unrooted tree codes | Within-host pairs | Ties at \(q=3\) | Ties at \(q=9\) | Ties at both |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 28 | 4 | 2,916 | 439 | 29,229 | 0 | 0 | 0 |
| 9 | 32 | 6 | 13,122 | 1,976 | 445,573 | 7 | 5 | 0 |
| 10 | 36 | 11 | 72,171 | 9,541 | 5,558,229 | 117 | 84 | 0 |

**Exact separation certificate.** Modulo \(65537\), I evaluated \(P_T=\operatorname{ps}(X_T)\) by the root-color recurrence \(F_T(z)=z\prod_U(P_U-F_U(z))\) over child branches \(U\), with \(P_T=\mathcal L(F_T)\) and \(\mathcal L(z^k)=(1-q^k)^{-1}\). This sums over every nonnegative root color, not a finite palette. All required denominators were invertible. Within each host, I sorted the residue pairs \((P_T(3),P_T(9))\) lexicographically. Multiplying adjacent gaps in the first coordinate that differs (zero for a duplicate) gave **23457, 248, 28252** modulo \(65537\), respectively, over the hosts in each row. Each nonzero product certifies that no pair tied at both points.

The proposed cancellation did occur: for every code at both points, the all-even forest contribution equaled \((-1)^{|S|}P_S(q^2)\). It was the remaining contribution, from forests with an odd component, that distinguished every nonisomorphic pair.
