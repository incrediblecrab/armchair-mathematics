REPORT:
**All 20 color-preserving heavy-forest types were ruled out.** Under the stated forest and leaf bounds, the unplanted \(k=3,\ n=14,\ q=5\) profile contains no counterexample. All five \(A\to B\) entries were free, including placements with repeated endpoints.

| Shard | Types | Empty witness domain after local checks | Additional types ruled out by shore disjointness | Joint SAT infeasible |
|---|---:|---:|---:|---:|
| \(6+8\) | 4 | 0 | 1 | 3 |
| \(7+7\) | 16 | 4 | 10 | 2 |

The five types reaching joint SAT were \(P_6+P_8\), both center colors of the \((1,2,2)\)-claw paired with \(P_8\), \(P_7+P_7\), and two \((1,2,3)\)-claws. In each, every heavy arc still had candidate cuts, but **no single adjacency matrix** met the exact degree constraints and realized sole-crossing cuts for all 12 heavy arcs. All five instances returned UNSAT before producing a matrix, so no SCC cuts were needed and no run timed out.

This rules out the specified profile, not the higher-\(k\) analogue in general. It does not challenge the \(k=2\) theorem.
