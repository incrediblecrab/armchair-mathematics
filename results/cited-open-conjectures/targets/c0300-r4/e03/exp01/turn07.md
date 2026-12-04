REPORT:

No counterexample occurs among the connected tight graphs through 24 vertices. **All 23 isomorphism classes have \(\chi_f(G)=8/3\).** In every case, eight maximum independent sets, counted with multiplicity, cover each vertex exactly three times. Denominator eight was a result, not a restriction on the feasibility test.

| Order | \(\alpha(G)\) | Biconnected classes | Classes with a bridge | Number of maximum sets per graph |
|---:|---:|---:|---:|---:|
| 8 | 3 | 1 | 0 | 12 |
| 16 | 6 | 5 | 1 | 52–119 |
| 24 | 9 | 9 | 7 | 264–1,178 |

The census used planar cubic kernels for the biconnected cases and bridge joins of smaller tight graphs for the rest. For each graph, I checked planarity, triangle-freeness, and maximum degree, enumerated all maximum independent sets, and verified the marginal counts with integer arithmetic.

One reproducible certificate is the unique tight cubic graph of order 24, encoded in graph6 as `Whe?GT?@H??DC??A_G??D?_???g?_O?G???B??OO??__??d`. Choose uniformly from the hexadecimal vertex masks `12aa54 3185a8 4e1432 4e2185 506a4a 8c5145 a15432 a18a89`, with bit \(v\) denoting vertex \(v\). Each mask is one of the graph’s 264 independent sets of size nine, none is larger, and each vertex occurs in exactly three masks.

These certificates rule out **every** proposed weight separator on the tested graphs: for any weights \(w\), the eight set weights sum to \(3\sum_v w(v)\), so \(8\max_I w(I)\ge 3\sum_v w(v)\). The hypothesis is therefore ruled out for this catalogue. The computation does not settle the fractional conjecture for larger tight graphs or for non-tight graphs.
