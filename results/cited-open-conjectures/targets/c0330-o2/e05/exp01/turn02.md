REPORT:

No counterexample exists in the remaining rooted case. Of **1,631** enumerated hosts with at most \(B+7\) edges, **1,491** were \(K_s\vee P_5\)-free. Every one of those 1,491 had a missing edge **inside \(D=N(v)\)** whose addition still left the host \(K_s\vee P_5\)-free.

| \(s\) | Hosts tested | \(K_s\vee P_5\)-free | Repaired every missing edge in \(D\) |
|---:|---:|---:|---:|
| 4 | 527 | 493 | 0 |
| 5 | 409 | 377 | 0 |
| 6 | 271 | 243 | 0 |
| 7 | 243 | 217 | 0 |
| 8 | 181 | 161 | 0 |
| 9–10 | 0 | 0 | 0 |

The degree, edge-budget, and necessary clique-size filters left 177 cut multisets, all with \(e(G[X])\le5\). For each, the search enumerated seven-vertex graphs on \(X\) up to relabeling compatible with the cut. Containment was tested using an **ordinary**, not induced, five-vertex path in the common neighborhood of an \(s\)-clique. As a positive control, the eight-edge \(P_5\)-saturated host and its join with \(K_4\) both passed all 37 missing-edge repairs.

Together with the supplied root reductions and upper bound, this gives \(\operatorname{sat}(s+10,K_s\vee P_5)=\binom{s}{2}+10s+8\) for every \(s\ge4\). This closes the \(k=5,\ n-s=10\) slice, not the general conjecture.
