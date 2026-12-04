REPORT:

No counterexample exists for either proposed content, \(\mu=(6,5,2,1)\) or \((6,5,3)\), **at any rank or scale**. Reconstructing the actual row gaps gave the following exhaustive counts:

| Content \(\mu\) | Clipped profiles with \(H(1)=3\) | \(H(M)=2M+1\) | \(H(M)=\binom{M+2}{2}\) |
|---|---:|---:|---:|
| \((6,5,2,1)\) | 55,466 | 0 | 55,466 |
| \((6,5,3)\) | 47,539 | 727 | 46,812 |

Both contents have size 14. Deleting an empty skew row preserves tableaux at every scale: the rows above and below it occupy disjoint columns. Thus the 8,192 positive compositions of 14 exhaust the possible nonempty row lengths. For each content I tested all 2,494,307 resulting gap profiles after clipping \(g_i\) to \(d_{i+1}\), beyond which adjacent rows are already disjoint.

The all-scale conclusion did not rely on extrapolating doubled counts. At every maximal gap retaining three ballot arrays, an exactly verified positive integer dependence forced their common tight inequalities to be equalities throughout the real fiber. A modular rank bound confined the fiber to the affine span of the three arrays; supporting inequalities then cut out precisely their segment or triangle. Every smaller gap retaining the same three arrays therefore has the same fiber. With exactly three lattice points, the segment has lattice length two and the triangle is unimodular.

For the 28 requested permutations of \((4,4,1,1,1,1,1,1)\), the two contents gave **156 and 108** base-three profiles respectively, all triangular. Allowing *every* content for those same row lengths gave 28,970 base-three profiles, again all triangular.

One directly checkable example is \(\lambda=(4,4,3,3,3,2,1,0)\), \(\mu=(6,5,3)\), \(\nu=(8,8,4,4,4,3,2,1)\). At scale \(M\), the ballot and column conditions force the first five rows to be constant with letters \(1,2,1,2,3\), respectively. The last three rows are pairwise disjoint and have only \(M\) ones and \(2M\) threes left to place. Every weak composition of \(M\) into three parts specifies the one-counts in those rows and gives exactly one valid tableau. Hence \(H(M)=\binom{M+2}{2}\).

The proposed outside-witness search is exhausted on these margins. The evidence favors KTT but does not decide the unrestricted conjecture.
