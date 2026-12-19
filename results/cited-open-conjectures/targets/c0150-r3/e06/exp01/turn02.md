REPORT:

No counterexample exists at orders 20, 21, or 22. The exhaustive search covered **8,591,326 unlabeled trees** and pooled all tree shapes within each order. Of 18,451,480,322,730 same-order pairs, 18,564 tied at the first modular evaluation; **none tied at the second**.

| Order | Trees | Buckets of size 2 / 3 / 4 at first evaluation | Tied pairs | Product of squared differences at second evaluation |
|---:|---:|---:|---:|---:|
| 20 | 823,065 | 331 / 0 / 0 | 331 | 112,823,148 |
| 21 | 2,144,505 | 2,284 / 1 / 0 | 2,287 | 47,132,027 |
| 22 | 5,623,756 | 15,829 / 37 / 1 | 15,946 | 118,483,623 |

The evaluations used the stable coloring recurrence \(F_v(z)=z\prod_b(S_b-F_b(z))\), \(S_v=L(F_v)\), with \(L(z^k)=(1-q^k)^{-1}\). At \((q,p)=(3,998244353)\) and \((7,167772161)\), the residues of \(D_{22}=\prod_{k=1}^{22}(1-q^k)\) were respectively \(377149755\) and \(143698057\), so every denominator was invertible. The last column is taken modulo \(167772161\) over **all** first-stage tied pairs. Each product is nonzero, certifying that every such pair has distinct stable principal specializations—not merely different truncations.

Together with the reported checks through order 19 and the fact that the pole order at \(q=1\) distinguishes vertex counts, this verifies Conjecture 2.11 through **22 vertices**. The unrestricted conjecture remains open.
