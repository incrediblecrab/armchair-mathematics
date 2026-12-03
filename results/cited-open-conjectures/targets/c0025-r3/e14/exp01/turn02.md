REPORT:

**No counterexample among the 87 actions tested.** For \(\mathrm{PSU}_n(2)\), \(4\le n\le18\), all 79 actions on nondegenerate \(k\)-spaces and all eight actions on unordered orthogonal decompositions into equal halves give \(\delta>89/325\). The unique overall minimum was \(67/160\), on nondegenerate lines in dimension four, exceeding the bound by \(1507/10400\).

Both proposed \(\mathrm{PSU}_6(2)\) actions have derangement proportion **greater than \(1/2\)**. The group order is \(9,196,830,720\).

| Action | Degree | Derangements | Exact \(\delta\) |
|---|---:|---:|---:|
| Nondegenerate 2-spaces | 59,136 | 4,925,275,200 | \(570055/1064448\) |
| Unordered orthogonal \(3+3\) decompositions | 98,560 | 5,364,226,944 | \(57487/98560\) |

**Rank-six certificate.** The following are the missing determinant-one \(U_6(2)\)-classes, grouped as \((c,m)=(\text{centralizer order},\text{number of classes})\). Each row gives the displayed proportion by summing \(3m/c\): \(SU_6(2)\) has index three, and its central scalars fix every object.

- **2-spaces:** \((63,3),(81,1),(96,3),(99,6),(144,3),(576,3),(4608,3)\).
- **Unordered \(3+3\):** \((63,3),(90,3),(99,6),(135,3),(216,3),(270,3),(576,3),(6912,3)\).

For the dimension sweep, label each unitary class by its Jordan partitions on eigenvalue orbits under \(\alpha\mapsto\alpha^{-2}\). A part \(r\) on an orbit of length \(d\) contributes a nondegenerate summand of dimension \(dr\); a class fixes a nondegenerate \(k\)-space exactly when a subset of these dimensions sums to \(k\). In the unordered action, a class can also fix a decomposition by **swapping** its halves: this is possible exactly when every Jordan **length** \(r\) is even. In characteristic two, the swapping representative \(\left(\begin{smallmatrix}0&h\\I&0\end{smallmatrix}\right)\) doubles the Jordan lengths and takes square roots of the eigenvalues. In dimension six, this extra case reduces \(\delta\) by exactly \(457/4096\). Direct fusion from the smaller unitary groups independently reproduced both rank-six rows, and the unrestricted determinant-one mass was exactly one in every dimension tested.

The two proposed actions were the closest cases in their respective searches: \((6,2)\) minimized \(\delta\) among tested spaces with \(k\ge2\), and \(3+3\) minimized it among unordered decompositions. For each \(2\le k\le6\), the unique tested space minimum occurred at \(n=3k\). This rules out the hypothesis through dimension 18 and supports, but does not prove, the paper’s inequality.
