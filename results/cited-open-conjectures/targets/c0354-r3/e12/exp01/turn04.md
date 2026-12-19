REPORT:
No counterexample exists among whole-cell families on blocks of sizes \(5,6,25\) at \((n,p,q)=(36,2,6)\). Their exact maximum is **4,305,482,709**, equal to the best product. The shared-coordinate hypothesis is ruled out in this model; the unrestricted conjecture remains unresolved.

The minimum-cut relaxation showed why the idea looked promising: when every insertion contained one specified right trace bit, 830 selected cells outweighed their combined benchmark neighbors by **569,036,891**, counting each neighbor once. But the selection contained **70,137 conflicting pairs** after trace shifting. Requiring those insertions also to violate the benchmark’s left threshold reduced the relaxed gain to zero.

For the exhaustive bound, shifting only the six trace coordinates preserves size, both family properties, and whole-cell symmetry. Of 9,984 cells, 3,736 passed the shifted diagonal test. Exact pair minima, integer-weighted conflict-clique covers, and one binary branch gave these upper bounds for every shifted family not contained in the benchmark:

| Case | Cardinality upper bound |
|---|---:|
| Some cell has \(b\ge13\) | 4,101,653,669 |
| All \(b\le12\); some cell violates the left threshold | 4,289,831,994 |
| All \(b\le12\); only the right threshold is violated | 4,191,633,284 |

No merge-based prune was needed. To attain the maximum, take \(X\) to be the five left coordinates plus the first three trace coordinates, and require \(|F\cap X|\ge5\) and \(|F\setminus X|\le11\). Two members share at least \(2\cdot5-8=2\) points in \(X\) and omit at least \(28-2\cdot11=6\) common points outside \(X\). The exact size is \(93\sum_{j=0}^{11}\binom{28}{j}=4,305,482,709\), a tie rather than a counterexample.
