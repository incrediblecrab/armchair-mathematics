REPORT:

**No transitive action of \(G=\mathrm{PSU}_4(3)\) is a counterexample.** The exact minimum is \(\boxed{9559/23328}\), attained by all four conjugacy classes of \(A_7\) stabilizers. Each degree-1296 action has \(D=1{,}338{,}260\) derangements, giving \(325D-89|G|=144{,}267{,}620>0\).

| Maximal stabilizer | Distinct embedding classes | Degree in each class | \(D\) in each class |
|---|---:|---:|---:|
| Singular 1-space stabilizer in the orthogonal model | 1 | 112 | 1,647,540 |
| \(\mathrm{PSp}_4(3)\) | 2 | 126 | 1,623,600 |
| \(\mathrm{PSL}_3(4)\) | 2 | 162 | 1,398,320 |
| Totally singular 2-space stabilizer | 1 | 280 | 1,586,304 |
| \(\mathrm{PSU}_3(3)\) | 1 | 540 | 1,529,304 |
| Orthogonal frame stabilizer | 2 | 567 | 1,829,120 |
| \(A_7\) | 4 | 1,296 | 1,338,260 |
| Involution centralizer | 1 | 2,835 | 2,110,464 |
| \(M_{10}\) | 2 | 4,536 | 1,923,200 |

**Minimum certificate.** Take \(G=P\Omega^-_6(3)\cong\mathrm{PSU}_4(3)\) on the sum-zero subspace of \(\mathbb F_3^7\) with the dot product, and \(H=A_7\) acting by even coordinate permutations. Equivalently, act on the \(G\)-orbit of the unordered set of seven projective points \(\{\langle e_i-\mathbf1\rangle:1\le i\le7\}\). That orbit has size 1296. Its missed conjugacy classes, grouped by element order, are:

| Element order | Sizes of missed classes |
|---:|---|
| 3 | 560; 3,360 |
| 4 | 34,020 |
| 6 | 45,360; 90,720 |
| 8 | 408,240 |
| 9 | 120,960 each, four distinct classes |
| 12 | 272,160 |

These eleven sizes sum to \(1{,}338{,}260\). The other three \(A_7\) embeddings have the same missed-size multiset, though not all miss the same classes.

The calculation enumerated all 20 ambient conjugacy classes, whose sizes sum to \(3{,}265{,}920\), and counted fixed **right cosets** for each class representative in each action. All 16 actions were primitive. Distinct embeddings were checked separately: \(H_j\) fixed a coset of \(H_i\) exactly when \(i=j\). For completeness, the maximal-subgroup search covered normalizers of elementary abelian subgroups and of possible nonabelian simple minimal normal subgroups, using exhaustive order-\((5,2)\) and order-\((7,2)\) generator-pair searches for the latter.

Finally, if \(K\le H\), a fixed coset on \(G/K\) projects to a fixed coset on \(G/H\). Passing to a nonmaximal stabilizer therefore cannot lower the minimum. This rules out the hypothesis for this group, not for finite simple groups in general.
