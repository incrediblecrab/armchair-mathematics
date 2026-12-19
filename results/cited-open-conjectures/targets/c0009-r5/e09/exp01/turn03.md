REPORT:

**All eight splits were UNSAT.** No coloring of \(K_{28}\) with five consecutive red cliques of sizes \((7,t,9-t,5,7)\), for \(1\le t\le8\), avoids both a red reflective alternating \(P_9\) and a blue monotone \(C_4\).

| \(t\) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Models rejected by red paths | 26 | 44 | 64 | 77 | 72 | 61 | 31 | 20 |
| Red-path clauses added after initialization | 2,365 | 4,165 | 6,860 | 10,411 | 8,610 | 5,289 | 2,202 | 1,186 |

The search left all span-one and span-two interblock colors free. An increasing three-edge blue chain visits four distinct blocks, so an edge spanning at least three block boundaries can close such a chain but cannot be part of one. Setting each such edge blue exactly when no chain joins its endpoints therefore loses no avoiding coloring. Both red path orientations were tested. The hardest split, \(t=5\), reached UNSAT on the longer run after 742,135 conflicts.

**The five-block hypothesis is ruled out.** No candidate survived for exhaustive subset verification. This is consistent with the conjectured value \(28\), but does not establish it for unrestricted colorings.
