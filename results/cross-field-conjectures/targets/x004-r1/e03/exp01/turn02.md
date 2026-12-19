REPORT:

The reachable-cycle hypothesis is **ruled out for both \(m=8\) and \(m=9\)**. No cycle survived dominance pruning, so there was no prefix and loop to test for compatibility with fixed utilities.

| Items | Relative truthful orders | Reachable vertices | Retained edges | Cyclic SCCs | Longest retained path |
|---:|---:|---:|---:|---:|---:|
| 7 (cross-check) | 5,040 | 15,618 | 11,587 | 0 | 15 swaps |
| 8 | 40,320 | 147,932 | 121,408 | 0 | 22 swaps |
| 9 | 362,880 | 1,530,122 | 1,356,065 | 0 | 28 swaps |

I fixed agent 1’s truthful order by relabeling and enumerated every truthful order for agent 2. At each reachable full bid vector, I computed round robin for staying and for every adjacent swap by each agent. A swap was discarded only if it gave the mover her stay bundle or another admissible bid gave her componentwise no-worse sorted true ranks, with at least one rank strictly better. The first case cannot strictly improve utility; the second cannot be a best response for any consistent additive utility. Thus every legal move, including every tied best response with a strict gain over staying, was retained.

Repeated removal of zero-indegree vertices exhausted every graph. Consequently **every legal execution from truth reaches an adjacent-swap PNE within 22 swaps for \(m=8\), and within 28 for \(m=9\)**. These are upper bounds, not claims that one fixed utility profile realizes a longest retained path. Together with the earlier results, the computation supports Conjecture 3.15 through \(m=9\); it does not settle the conjecture for \(m\ge 10\).
