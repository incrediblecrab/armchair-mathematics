REPORT:
No counterexample was found. At \(k=4\), the smallest residual matching deficiency was **8**. Every order-16 seed that passed the degree-count filter had exactly that deficiency; no order-15 seed passed.

| Order | Greedy seeds tested, repeats included | Fewest degree-5 rows and columns combined | Seeds passing | Residual deficiency |
|---:|---:|---:|---:|---:|
| 15 | 62,000 | 16 | 0 | Not applicable |
| 16 | 62,000 | 16 | 683 | 8 in all 683 |

**An exhaustive subfamily explains the obstruction.** Fix one bag as a bidirected \(K_{4,4}\), designate one side as its four ports, and allow an arbitrary digraph on the other seven or eight vertices. Join the bags by four independent links each way, allowing different incoming and outgoing port sets in the variable bag. Exact cut enumeration and SAT exhausted every port overlap. At order 15, no minimal seed passed the filter. At order 16, the only passing variable bag, up to relabeling, was another bidirected \(K_{4,4}\) with coincident incoming and outgoing port sets. All 24 relative link permutations had deficiency 8.

**Rebuildable certificate.** Use bags \(0,\ldots,7\) and \(8,\ldots,15\), with the first four vertices of each as ports. Within each bag put both arcs between every port and every nonport. For \(0\le i<4\), add \(i\to8+i\) and \(8+i\to\pi(i)\), where \(\pi\) is any permutation of the four ports. Representatives of all five permutation cycle types passed all **697** vertex-deletion checks and had all **72** arcs critical. For an internal arc, its tail has outdegree four or its head has indegree four: delete the other three neighbors on that side. For a link, delete the other three ports in its source bag; the link is then the only arc leaving that bag.

Testing the expansion inequality on every eligible row set gave exactly the eight port diagonals as removable edges of \(I+A(D)\). All eight must therefore be in the new matching. Once they are forced, every remaining row and column has degree five in the original matrix, so every residual pairing is forbidden. The eight nonport rows have **no allowed neighbors**: the maximum residual matching has size zero, certifying \(16-8-0=8\).

Changing the matching is thus ruled out for every sampled seed and for the entire fixed-bag family above. The evidence is consistent with the \((4,4)\)-vertex conclusion, but does not rule out a different seed or settle the general \(k\ge3\) question.
