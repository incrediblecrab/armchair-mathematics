REPORT:

**No counterexample exists in the tested family.** The stable principal specialization distinguished all **96,794** trees with degrees in \(\{1,3\}\) at even orders 22 through 42. Of **1,725,869,809** unordered same-order pairs, only three tied at the first evaluation, all at order 42. The second evaluation separated all three.

| Core order \(m\) | Tree order \(2m+2\) | Unlabeled cores | Pairs tied at \(q=3\bmod 998244353\) | Pairs still tied at \(q=7\bmod 167772161\) |
|---:|---:|---:|---:|---:|
| 10 | 22 | 37 | 0 | 0 |
| 11 | 24 | 66 | 0 | 0 |
| 12 | 26 | 135 | 0 | 0 |
| 13 | 28 | 265 | 0 | 0 |
| 14 | 30 | 552 | 0 | 0 |
| 15 | 32 | 1,132 | 0 | 0 |
| 16 | 34 | 2,410 | 0 | 0 |
| 17 | 36 | 5,098 | 0 | 0 |
| 18 | 38 | 11,020 | 0 | 0 |
| 19 | 40 | 23,846 | 0 | 0 |
| 20 | 42 | 52,233 | 3 | 0 |

I enumerated each subcubic core by its unique centroid or unordered pair of centroid halves. The counts agreed at every order with an independent tree-dissymmetry count. Deleting the added leaves recovers the core, so distinct cores give nonisomorphic trees.

The evaluation used the rooted coloring recursion with the factor \(((1-q)^{-1}-z)^{3-\deg_C(v)}\) for the leaves added at each core vertex. Every denominator \(1-q^k\), \(1\le k\le42\), was invertible at both evaluations. For the three first-stage ties, the product of squared second-stage differences was **\(60{,}999{,}792\bmod 167{,}772{,}161\)**. Thus each pair differed at a defined evaluation of \(S_T\); none required comparison of \(D_nS_T\).

The shared primitive-root residues did not produce an equality of stable specializations. This rules out the collision hypothesis for \(10\le m\le20\), not for larger cores or unrestricted trees.
