REPORT:
No counterexample. Every three-arm hub built from connected simple seeds through 15 vertices, using either the single-vertex join or connected blocks obtained by deleting a vertex from a cubic graph through 16 vertices, admits a 2-quasi-bisection. This holds at **arbitrary recursion depth**. The branching incompatibility hypothesis is ruled out for this family, not for cubic graphs in general.

The exact closure certificate uses two realizable profiles, with a black external parent and bins ordered as \((O,S)\):

- \(L=(\{-1\},\varnothing)\): subdivide one edge of \(K_{3,3}\) and use the subdivision vertex as port.
- \(R=(\{+1\},\{-1\})\): join the ports of two disjoint copies of \(L\) to a new vertex and use that vertex as port.

All 977 nonisomorphic seeds through order 13 contain \(L\) binwise. Of the 7,618 seeds at order 15, exactly one lacks \(-1\) in \(O\): it realizes \(R\). Branching therefore **can** reverse the forced opposite-port imbalance, but the reversed arm also permits \(-1\) at a same-color port.

For each block, I enumerated local colorings with at most one same-color neighbor per vertex, counted the external parent edge at the root, and convolved the signed child weights for all four ordered pairs from \(\{L,R\}\). Across 72,892 connected vertex deletions, every choice of root terminal and child types produced a profile containing \(L\) or \(R\); the single-vertex join did too. Since enlarging either child bin cannot remove an attainable sum, this check proves closure by induction.

Independent exhaustive SAT enumeration on the four representative hubs gave these exact counts:

| Number of \(R\) arms | Vertices | \(D:\text{count}\) with hub black |
|---:|---:|---|
| 0 | 22 | \(-2:8\) |
| 1 | 30 | \(-2:16,\ 0:16\) |
| 2 | 38 | \(0:64,\ 2:32\) |
| 3 | 46 | \(2:192,\ 4:64\) |

Every row hits \(\{-2,0,2\}\), so every triple of containing profiles does too. The all-\(R\) hub is tight but not a counterexample: its unrestricted support is exactly \(\{-4,-2,2,4\}\).
