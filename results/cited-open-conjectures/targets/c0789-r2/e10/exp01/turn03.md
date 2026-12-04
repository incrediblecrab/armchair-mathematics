REPORT:

No counterexample exists in the proposed symmetry class at \(s=15\). In fact, a solution on \(K_{16}\) fixing \(\infty\) and acting transitively on the other 15 vertices would have **induced permutation group of order at most 60**, below the proposed threshold of 105.

The first filter comes from the factors themselves. If a nonidentity element \(h\) fixes \(f\) finite vertices, it fixes exactly \(f(f-1)\) oriented factors, indexed by the ordered predecessor and successor of \(\infty\). At a moved vertex \(v\), these factors must have distinct images: agreement at \(v\) would force agreement at \(h(v)\), whereas noninverse factors agree exactly once and inverse factors never agree. The images must be moved vertices other than \(v\). Thus \(f(f-1)\le 14-f\), so **\(f\le3\)**.

By transitivity, \(5\mid |G|\). Fix an order-five subgroup \(X\); the bound forces its cycle type to be \(5^3\). I exhausted every possible second order-five subgroup \(Y\), reducing the 126,126 partitions into three five-sets to 67 orbits under the normalizer of \(X\), then testing \(6\cdot24^2\) cycle choices per representative. With \(X\) fixed, the exact counts were:

| Outcome | Number of \(Y\) |
|---|---:|
| \(Y=X\) | 1 |
| Some nonidentity element of \(\langle X,Y\rangle\) fixes more than three vertices | 435,877,705 |
| Generated group has order 60 and orbit count \(d=6\) or \(8\) | 250 or 750, respectively |
| Generated group has order 360 and \(d=4\) | 3,750 |
| Generated group has order 2,520 and contains a Klein four subgroup with \(d=40\) | 9,000 |

Every even \(d\) is an exact obstruction: on the rational fixed subspace perpendicular to the all-ones vector, the quotient support equation forces the squared determinant to be \(14^{d-1}\), not a rational square when \(d\) is even. Thus **no distinct \(Y\) survives**.

Consequently \(X\) is normal. Its three five-point orbits are blocks, and a block stabilizer acts faithfully on its block because no nonidentity element fixes five vertices. It embeds in the normalizer of a five-cycle on that block, of order 20. Hence \(|G|\le3\cdot20=60\). No seed development or lift remains to test in the requested class; unrestricted \(s=15\) is not decided.
