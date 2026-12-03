REPORT:

The exact maximum is **4 of 11 heavy arcs simultaneously critical**. Every strongly 3-connected completion in this mixed-cut family therefore has at least seven individually removable arcs. The family gives no counterexample; this does not exclude other order-14 digraphs or settle the \(k\ge3\) question.

The 16 marked matching placements reduce to 10 cases under reversal. On each side, call a placement *double* if the matching uses both the marked endpoint and the separator vertex in the five-vertex endpoint pool. The exact maxima were:

| Double sides | Cases up to reversal | Maximum critical heavy arcs in every case |
|---:|---:|---:|
| 0 | 6 | 4 |
| 1 | 3 | 3 |
| 2 | 1 | 2 |

For each case, the SAT search enforced the degrees and required a sole-crossing cut for every heavy arc counted toward the target. Failed connectivity checks supplied empty-cut clauses. Each reported maximum was attained, and asking for one more critical heavy arc was UNSAT.

An attaining graph has outgoing row masks `[262,517,97,112,4192,8272,52,15,3586,3456,2944,12298,8344,5129]`, with bit \(j\) denoting head \(j\). Vertices \(0\)–\(6\) have \((d^+,d^-)=(3,4)\); vertices \(7\)–\(13\) have \((4,3)\). It passed all **106** vertex-deletion checks. Its four critical heavy arcs have these sole-crossing certificates, with \(W=V\setminus(U\cup S)\):

| Arc | \(U\) mask | \(S\) mask |
|---|---:|---:|
| \(7\to1\) | 12540 | 1025 |
| \(7\to3\) | 1923 | 2052 |
| \(8\to1\) | 1792 | 2176 |
| \(12\to4\) | 16259 | 12 |

For contrast, \(7\to0\) has three internally disjoint bypasses: \(7\to1\to0\), \(7\to2\to0\), and \(7\to3\to5\to13\to0\). Thus even this maximizing graph is not minimal.
