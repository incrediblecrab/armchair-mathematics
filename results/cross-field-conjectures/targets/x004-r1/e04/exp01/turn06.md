REPORT:

**No counterexample.** The fixed-cut guard construction cannot produce a cycle from any core of 4–11 items, for any pair of cut masks or consistent additive utilities. Taking all cuts as allowed also establishes convergence for the original game at \(m=10\) and \(m=11\). The smallest size not settled by these computations is \(m=12\).

For each relative truthful order, I started at truth and retained an adjacent swap whenever the mover’s new bundle contained more items than her stay bundle in **at least one prefix of her true ranking**. For equal-size bundles, this is exactly the condition for strict gain under *some* positive utility-gap vector. I did not compare the swap against competing swaps or require the same gaps across steps. Thus every legal execution under every fixed cut mask is a path in the searched graph. Every graph was acyclic.

| Core items | Truthful orders | Reachable vertices | Retained edges | Longest retained path |
|---:|---:|---:|---:|---:|
| 4 | 24 | 37 | 13 | 4 |
| 5 | 120 | 258 | 144 | 6 |
| 6 | 720 | 2,238 | 1,677 | 11 |
| 7 | 5,040 | 23,179 | 21,558 | 18 |
| 8 | 40,320 | 267,986 | 291,409 | 26 |
| 9 | 362,880 | 3,480,521 | 4,303,372 | 35 |
| 10 | 3,628,800 | 48,230,504 | 66,048,372 | 45 |
| 11 | 39,916,800 | 730,156,337 | 1,094,207,683 | 56 |

The guard mechanism itself passed **923,432 exact full-game adjacent-swap allocation checks** across all mask pairs on 4- and 5-item cores, including 85,376 swaps across the end of an agent’s top prefix. Every swap either reproduced the designated core allocation with guards unchanged in ownership or gave the stay allocation. Guards can genuinely change which move is best: in one five-item truthful profile, agent 1’s Borda stay payoff was 6 and her four core swap payoffs were \((9,6,7,6)\); allowing only cut 3 made the gain to 7 best. What failed was finding a loop, not blocking a competing response.

For each size 12–16, I also exhausted the \(2^m-m\) relative truthful orders with at most one ascent, using agent 1’s identity order for item labels. None had a reachable loop. **The evidence supports Conjecture 3.15 but does not settle it for arbitrary \(m\).** No loop survived to the utility-feasibility or lifted-cycle replay stage.
