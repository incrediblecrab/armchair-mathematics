REPORT:

**The proposed family is excluded.** Every \(P\cdot a^2b^2c^2\) of the specified form in \(C_9^5\) has \(F(45,0)\ge 1\). This rules out the hypothesis for all lifts and all \(a,b,c\); it does not settle the conjecture.

Each core block supplies two triples of equal terms. Filtering the resulting 20 ternary labels for a 15-sum or two disjoint 3-sums left no cores of tagged rank at most 4, one affine class of rank 5, and 35 of rank 6. A 15-sum gives a 45-sum directly; two disjoint 3-sums give two disjoint 9-sums, sufficient by the tagged Davenport sieve.

| Surviving cores | Exact result |
|---|---|
| Rank 5 | The core alone hits 45 for all \(10\cdot243=2{,}430\) short-block and normalized fifth-coordinate assignments, regardless of the other lift coordinates. |
| Rank 6 | The core-only certificate succeeds for 340 of 350 marked classes. The remaining ten are the ten markings of one residue configuration, affinely equivalent to \(\{\pm e_1,\ldots,\pm e_5\}\). |
| Exceptional class | For every marking and every \(s=a+b+c\bmod 3\), the paired-extra certificate succeeds: **2,430 cases tested, zero open**, with 27–81 oriented witnesses per case. |

The certificate writes each block usage as \(b_i+3y_i\) and pairs the digit word \(b\) with \(-b\bmod3\). Exact-length DP computes the attainable sums \(\sum_i y_i(g_i\bmod3)\) under the block capacities. In the exceptional class, the two words use respectively one and two copies of each extra label. Their required carries have a fixed sum, and the DP verified that whenever the first carry is unavailable, the second is available. Thus either \(-(a+b+c)\in A_{42}\) or \(-2(a+b+c)\in A_{39}\) for every lift.

The core hole is genuine: for the literal lifts \(\{\pm e_i\}\), a core zero sum must use equal counts from each opposite pair and therefore has even length. It is the six extras that prevent this hole from becoming a counterexample.
