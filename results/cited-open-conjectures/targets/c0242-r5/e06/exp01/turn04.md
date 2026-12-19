REPORT:

**The zero vector is the only ternary asymmetry satisfying both exact centered moment equations at \(n=8203\).** This rules out a counterexample at \(8204\) and, using the reported bound at \(8202\), at \(8203\) as well. The evidence supports the conjecture but does not prove it for all \(n\).

Let \(T_j=\sum_{k=0}^{4101}(-1)^k\binom{8203}{k}(8203-2k)^j a_k\). I tested \(T_0=0\) and \((T_2-8203^2T_0)/8=0\), an equivalent pair of integer equations. The seed filters modulo \(631,4099,8191\) left 25 assignments on indices \(0,\ldots,12\) and \(4099,\ldots,4101\). The zeroth equation modulo 2 reduced these to 5; the divided equation modulo 2 left only the all-zero assignment.

For each of the **4,086** remaining possible first nonzero indices \(t\), I normalized \(a_t=1\). At each descending prime \(4101<p\le8203-t\), the join retained every ternary extension through \(8203-p\) satisfying both congruences. Lucas’s theorem makes all later half-row coefficients zero modulo \(p\), so an empty join excludes every completion.

| First empty descending-prime join | Number of indices \(t\) |
|---|---:|
| 1 | 3,701 |
| 2 | 275 |
| 3 | 86 |
| 4 | 18 |
| No eligible prime | 6 |

The six exceptions were \(t=4093,\ldots,4098\). I evaluated **both integer moments directly** on their respective \(243,81,27,9,3,1\) completions. Among all 364, **none had \(T_0=0\), and none had \(T_2=0\)**. The per-index first-empty-prime record has SHA-256 `e555b38d8177160a689a9772b625c63b626d362be04c383b92888e0c92bf8661` (4,102 little-endian `uint16` values in index order; 0 for seed indices, 8209 for the six exact-checked cases, which also fail modulo 8209).

At \(8203\), a deficit-four candidate would have degree at most \(8199\). Rigidity forces reflection symmetry, so its interpolant is even about \(8203/2\) and has degree at most \(8198\). Dropping the last weight preserves nonconstancy because it duplicates the first, contradicting the reported degree lower bound \(8199\) at \(8202\).

At \(8204\), a candidate of degree at most \(8200\) would have both centered moments zero on each restriction \(F(k)\) and \(F(k+1)\), \(0\le k\le8203\). Rigidity makes both restrictions reflection-symmetric, giving \(F(k)=F(k+2)\). The only nonconstant possibilities are the two parity profiles, whose zeroth moments are \(\pm2^{8203}\), not zero.
