REPORT:
No counterexample exists for this degree profile. The exact search excluded all **1,168** heavy forests up to part-preserving isomorphism, allowing asymmetric completions and not requiring the forward arcs to form a matching.

| Forward arcs \(q\) | Heavy arcs \(h\) | Forests | Degree impossible | Some heavy arc lacks a candidate private cut | Incident cuts cannot be disjoint | SAT proved infeasible |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 9 | 384 | 43 | 341 | 0 | 0 |
| 4 | 10 | 468 | 70 | 12 | 0 | 386 |
| 5 | 11 | 316 | 59 | 0 | 11 | 246 |

These cases are exhaustive: the degrees give \(h=q+6\), strong 3-connectivity requires \(q\ge3\), and the heavy-forest theorem gives \(h\le11\). At \(q=3\), every degree-compatible forest already has a heavy arc with no possible private cut. At \(q=4,5\), individual cuts can survive that test, but no strongly 3-connected completion realizes them for every heavy arc at once. No solver case remained unresolved.

As a control, the supplied 42-arc digraph passed all **79** vertex-deletion checks and had private cuts for exactly **34** arcs. The exclusion is limited to six \((4,3)\) vertices and six \((3,4)\) vertices; it does not resolve the general \(k=3\) question.
