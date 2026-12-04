REPORT:

All 1,458 staggered Borda instances converge from truth under every legal choice of mover and tied best response. **The proposed mechanism does occur:** an item stops being safe to postpone, and undoing an earlier swap increases Kendall distance. But no execution returns to an earlier bid vector. This rules out the tested family as a source of counterexamples, not a counterexample elsewhere.

| Pairs \(k\) | Instances | Reachable bid vectors | Legal edges | Distance-increasing edges | Instances with an increase | Longest execution |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 729 | 2,889 | 3,621 | 1,570 | 163 | 15 moves |
| 7 | 729 | 4,305 | 7,243 | 3,688 | 166 | 18 moves |

Counts are summed per instance. At every reachable bid vector, the search computed each agent’s integer RR payoff for staying and for every adjacent swap. It retained every payoff-maximizing swap strictly better than staying. DFS on the full bid vectors found no edge to an active ancestor.

**First distance increase encountered.** For both sizes it occurred with \(d=(0,0,0)\), \(e=(0,2,1)\). At \(k=6\), the truthful rankings are
```
1: a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6
2: a1 b1 b2 b3 a2 a3 a4 b4 b5 b6 a5 a6
```
Each agent values these items at \(11,10,\ldots,0\) in her own truthful order. Swap positions below are one-based in the mover’s **current** bid.

| Step | Mover | Swap position | Stay payoff | Best payoff | All maximizing positions | Kendall distance |
|---:|---:|---:|---:|---:|:---|:---|
| 1 | 1 | 3 | 36 | 37 | 3, 9 | 6 → 5 |
| 2 | 1 | 9 | 37 | 38 | 9 | 5 → 4 |
| 3 | 2 | 4 | 30 | 31 | 4, 10 | 4 → 3 |
| 4 | 1 | 3 | 36 | 37 | 3 | **3 → 4** |

Step 1 postpones \(a_2\). After agent 2 promotes \(a_2\) in step 3, the first four picks are \(a_1,b_1,b_2,a_2\): agent 1 now loses the postponed item. Her unique best response in step 4 undoes the step-1 swap. The picks become \(a_1,b_1,a_2,b_2\), with all later picks unchanged. Agent 2 takes the newly demoted \(b_2\) immediately, on turn 4. This is an exact witness against Kendall distance as a strictly decreasing potential, **not** against Conjecture 3.15.
