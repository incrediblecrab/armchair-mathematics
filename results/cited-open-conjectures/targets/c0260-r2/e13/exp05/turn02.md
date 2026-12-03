REPORT:

All **243 of 243** balanced splits of \(K_5\) admit a \((1^2,2^4)\)-packing edge-coloring with the lifted edge \(01\) colored ordinary \(0\). Every cyclic sequence of these tiles is therefore colorable, at **every ring length**. The proposed ring obstruction is ruled out; no counterexample was found.

Two coloring words certify the finite result. At each vertex \(v\), sort its neighbors as \(n_0,n_1,n_2,n_3\). For \(t_v\in\{0,1,2\}\), attach \(n_0,n_{1+t_v}\) to one half of \(v\), the other two neighbors to the other half, and join the halves. Read each word on the ten lifted edges in lexicographic order, then on the five split edges in vertex order. Colors \(0,1\) are ordinary; \(2,3,4,5\) are strong.

| Coloring word | Newly covered splits |
|---|---:|
| `023435245111000` | 207 |
| `011225435131000` | 36 |

Coverage allows the 12 vertex permutations preserving the unordered pair \(\{0,1\}\), acting on the word’s edge positions. For each of the 243 parameter tuples, a witness was independently checked by shortest paths in the intact line graph: equal ordinary colors had distance at least two, and equal strong colors had distance at least three.

**Why the certificates compose:** The strong-color sets at opposite ends of \(01\) are disjoint, since edges incident at opposite ends see each other through \(01\). Each set has size at most two. Permute strong colors within each tile so the port at \(0\) uses only \(\{2,3\}\) and the port at \(1\) only \(\{4,5\}\). Delete each marked edge and join port \(1\) to the next port \(0\) with color \(0\). These joins form a matching and replace the old \(0\)-incidence at every port. The only new strong conflicts could occur across a join, where the palettes are disjoint.

As a direct check, the ring containing all 243 tiles in lexicographic parameter order had 2,430 vertices, 3,645 edges, and verified color-class sizes \((972,999,467,428,436,343)\). The exclusion is exact for this family, not a proof of the general subcubic conjecture.
