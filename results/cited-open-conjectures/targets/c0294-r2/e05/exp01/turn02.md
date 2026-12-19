REPORT:

**The local hypothesis is true.** Every orientation of \(K_{2,2,2,2,2}\) with \(W'=3\) has a directed Hamilton cycle. No counterexample to Conjecture 1.2 was found.

| Exceptional minimum semidegrees | Placement and direction types up to symmetry | SAT instances | Independently checked proof additions |
|---|---:|---:|---:|
| One 1 and one 2 | 4 | 32 | 18,676 |
| Three 2s | 5 | 792 | 22,459 |
| **Total** | **9** | **824** | **41,135** |

All **824 instances were UNSAT**. The nine types cover all 1,320 labeled exceptional-degree placements. The encoding used 40 edge variables and forbade all 112,512 cyclic orders with vertex 0 first and adjacent vertices in distinct classes, retaining both directions. After fixing the exceptional vertices’ incident arcs, each instance retained only compatible orders and constrained every other outdegree to \([3,5]\). Independent unit-propagation replay verified a contradiction in every case. The generator and per-case certificates are in `/tmp/fivepartite-w3-lb1j6jft/`.

**Consequence for the conjecture:** Together with the earlier \(W\le2\) certificate, this proves Hamiltonicity whenever \(W'\le3\). In a regular five-partite host, the established bound \(\mathbb E[W']\le15/4\) gives \(\Pr(W'\ge4)\le15/16\). Thus **at least \(1/16\) of all two-per-class vertex sets contain a 2-balanced cycle**, settling \(c=5,\ k=2\) for every \(r\ge2\), but not the full conjecture.
