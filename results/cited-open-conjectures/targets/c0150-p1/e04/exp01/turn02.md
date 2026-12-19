REPORT:
No counterexample exists at orders 21–24. All **61,896,232** unlabeled trees tested had distinct stable-specialization residues within their order. Together with the prior checks through 20, this verifies Conjecture 2.11 for trees with **at most 24 vertices**. The unrestricted conjecture remains open.

| Vertices | Unique centroid | Balanced edge | Distinct residues | Minimum sorted gap |
|---:|---:|---:|---:|---:|
| 21 | 2,144,505 | 0 | 2,144,505 | 218,678 |
| 22 | 3,926,353 | 1,697,403 | 5,623,756 | 9,721 |
| 23 | 14,828,074 | 0 | 14,828,074 | 17,154 |
| 24 | 27,940,136 | 11,359,761 | 39,299,897 | 10 |

Each row matched the unlabeled-tree count. At even orders, both centroid classes were sorted **together**, ruling out ties between classes as well as within them.

The residues evaluate \(F(T)=\operatorname{ps}(X_T)\) at \(q=2\) modulo \(2^{61}-1\), using \(P_T(z)=z\prod_U(F(U)-P_U(z))\), \(F(T)=L(P_T)\), and \(L(z^k)=(1-q^k)^{-1}\). Every denominator through \(k=24\) was invertible, so unequal residues certify unequal rational functions. There were no ties requiring exact polynomial comparison. Trees of different orders cannot collide: in edge inclusion–exclusion, only the empty edge subset gives a pole of order \(|V(T)|\) at \(q=1\).
