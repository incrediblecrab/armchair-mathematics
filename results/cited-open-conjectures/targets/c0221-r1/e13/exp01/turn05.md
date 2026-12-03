REPORT:
No classical harmonic multiplicity is lost in the specified \(G(3,5)\) sector. The classical and formal-\(q\) ranks agree in **all 42 blocks**: the 21 three-part partitions of 16, each split by the \((35)\) sign, with residues \((0,0,1,2,1)\) and \((12)\) odd. This rules out the proposed counterexample, not counterexamples elsewhere.

In 34 blocks the classical transpose matrix had full target rank modulo 65537, which certifies full rank over both \(\mathbb Q\) and \(\mathbb Q(q)\). The other eight had the following exact results. The harmonic multiplicity is the target dimension minus the common rank.

| Highest weight | \((35)\) | Target | Classical = formal rank | Harmonic multiplicity | Order-3 rank | Residual minor degree bound \(D\) |
|---|:---:|---:|---:|---:|---:|---:|
| \((14,1,1)\) | + | 51 | 45 | 6 | 33 | 46 |
| \((14,1,1)\) | − | 54 | 45 | 9 | 33 | 50 |
| \((13,2,1)\) | + | 122 | 118 | 4 | 94 | 90 |
| \((13,2,1)\) | − | 115 | 107 | 8 | 84 | 93 |
| \((12,3,1)\) | + | 190 | 189 | 1 | 165 | 93 |
| \((12,3,1)\) | − | 178 | 174 | 4 | 148 | 102 |
| \((11,4,1)\) | − | 215 | 214 | 1 | 195 | 62 |
| \((12,2,2)\) | − | 68 | 67 | 1 | 62 | 14 |

**Matrix construction.** For order \(3k\), \(1\le k\le4\), the source column totals were \(b_j=\rho_j+3u_j\), with \(\sum u_j=4-k\). A sixth column of degree \(3k\) encoded all slots of that order. In the semistandard flag-minor basis of shape \(\lambda\), the transpose substitutes column \(j\) for the sixth column with coefficient \(1+qb_j\), sums over \(j\), and projects to the prescribed swap signs. All eight non-full blocks had matching ranks at \(q=0,1,7\) modulo 65537.

**Formal upper-rank certificate.** Rescale each content basis by \(F(b)=\prod_j\prod_{a=0}^{u_j-1}(1+q(\rho_j+3a))\). The normalized coefficient for raising column \(j\) is then \(1/\prod_{a=1}^{k-1}(1+q(b_j+3a))\), so the entire order-3 matrix is constant. After eliminating that matrix and clearing denominators separately in each residual source column, let \(s\) be the exact residual rank at zero. Every \((s+1)\)-minor has degree at most the sum of the \(s+1\) largest column degrees, giving the bounds \(D\) above. Exact integer elimination found residual rank at most \(s\) at **every** \(q=0,1,\ldots,D\). Thus every such minor vanishes identically; the rank at zero supplies the matching lower bound. Unlike the three modular samples, this certifies equality for formal \(q\).
