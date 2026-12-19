REPORT:

All **33,162** unresolved collinear triples have a one-dimensional LR polytope with integral endpoints exactly two primitive lattice steps apart. Thus every one has \(c^{M\nu}_{M\lambda,M\mu}=2M+1\) for all \(M\ge1\). There is no fractional vertex or counterexample in this search.

| Outer parts, \(\lvert\nu\rvert\le26\) | Collinear triples | Distinct tight-inequality patterns | Certified segments |
|---|---:|---:|---:|
| 5 | 20,534 | 1,122 | 20,534 |
| 6 | 12,628 | 1,351 | 12,628 |

**Exact certificate.** Write the three enumerated tableaux in row-count coordinates as \(p-u,p,p+u\). After eliminating the row and content equalities, let \(A\) contain the distinct nonzero primitive inequality normals tight at \(p\), oriented so feasible directions satisfy \(Ah\le0\). For every pattern, integer arithmetic verified a strictly positive multiplier vector \(y\) with \(y^\top A=0\). Thus every feasible direction satisfies \(Ah=0\), including directions feasible on only one side. Exact elimination gave nullity one in every case. For each triple, an LR inequality cut off the line at \(p-u\) and another at \(p+u\); the coordinates of \(u\) had gcd one. The lattice points after stretching are therefore exactly \(Mp+ju\), for integers \(-M\le j\le M\).

**Rebuildable example.** Take \((\lambda,\mu,\nu)=((4,2),(4,2,2,2),(6,4,2,2,2))\). At stretch \(M\), the bottom three skew rows form a \(3\times 2M\) rectangle. Column strictness and the lattice word force all \(2M\) fours into row 5 and all \(2M\) threes into row 4. Row 1 consists of \(2M\) ones. If row 2 has \(x\) ones, its remaining \(2M-x\) entries are twos, and row 3 has \(2M-x\) ones and \(x\) twos. Every integer \(0\le x\le2M\) satisfies the lattice word, giving exactly \(2M+1\) tableaux.

The higher-dimensional explanation is ruled out for this bounded set. The result supports the conjecture but does not settle it outside the search.
