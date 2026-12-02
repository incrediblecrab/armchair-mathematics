REPORT:

**No counterexample: all \(3^{10}=59{,}049\) pentagon splits are \((1^2,2^4)\)-packing edge-colorable.** The enumeration found 306 symmetry orbits. A coloring was constructed for every representative and checked on the full cubic graph: each ordinary class had disjoint endpoints, and the endpoints of each induced class spanned exactly its own edges.

| Odd cycles among the old edges | Split orbits | Labeled splits |
|---:|---:|---:|
| 0 | 243 | 46,369 |
| 2 | 62 | 12,640 |
| 4 | 1 | 40 |

After skipping the all-even cases, only **63** orbits remained, so unrestricted SAT tested all of them. All 63 returned verified colorings; they represented 59 abstractly nonisomorphic graphs. The old-edge conflict scores were 80 for 54 orbits, 78 for eight, and 76 for one. Even the maximum score did not obstruct coloring.

**Rebuildable maximum-score witness.** Label each original vertex \((i,a)\), with \(i=0,\ldots,4\) modulo five and \(a\in\{0,1\}\). Order its ports as previous-column 0, previous-column 1, next-column 0, next-column 1. Assign these ports to halves `0011` when \(a=0\) and `0101` when \(a=1\), then join the two halves. Order the old edges \((i,a)(i+1,b)\) lexicographically by \((i,a,b)\), followed by the ten split edges in \((i,a)\) order. A coloring in that order is `1435 5413 2311 4312 2111 | 0000000000`. Its old cycles have lengths 5 and 15. The exact minimum line distances within colors `0` through `5` are **2, 2, 3, 3, 3, 3**, respectively.

This exhausts the proposed family, not the general subcubic conjecture.
