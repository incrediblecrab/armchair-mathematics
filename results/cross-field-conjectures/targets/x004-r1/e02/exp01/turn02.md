REPORT:
**The hypothesis is false at both \(m=6\) and \(m=7\).** No reachable cycle survived dominance pruning. Every execution from truth therefore reaches an adjacent-swap PNE at these sizes, for every consistent additive utility profile and every tie-breaking choice.

| Items | Relative truthful orders | Reachable bid vectors | Retained edges | Graphs with a cycle | Longest retained path |
|---:|---:|---:|---:|---:|---:|
| 6 | 720 | 1,829 | 1,172 | 0 | 11 swaps |
| 7 | 5,040 | 15,618 | 11,587 | 0 | 15 swaps |

The search fixed agent 1’s true order by relabeling and enumerated every true order for agent 2. At each reachable bid vector, it computed round robin for staying and for every adjacent swap by each agent. It discarded a swap only if it yielded the stay bundle or another admissible bid yielded a bundle with componentwise no-worse sorted true ranks and at least one strictly better rank. The latter guarantees strictly higher additive utility, so no strictly profitable best response was lost, including tied best responses.

Repeatedly removing sinks emptied every graph. Thus 11 and 15 are upper bounds on legal execution lengths; no prefix-and-loop utility feasibility check was needed. Together with the reported exclusion at \(m=5\), this leaves **\(m=8\) as the smallest unresolved size**. The evidence supports Conjecture 3.15 but does not settle it for all \(m\).
