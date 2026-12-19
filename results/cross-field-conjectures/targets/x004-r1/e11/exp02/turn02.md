REPORT:

No counterexample. Across **19,668 two-row searches**, no feasible execution repeated a labeled bid profile. The same agent-1 swap occurred at two distinct opponent reports in 56 searches, but **never at three**, short of the four-site target.

| Items | Agent 2 utility | Feasible prefixes | Two-row searches | Searches reaching two switch sites |
|---:|:---|---:|---:|---:|
| 12 | Borda | 395 | 4,345 | 20 |
| 12 | Squared Borda | 397 | 4,367 | 16 |
| 13 | Borda | 460 | 5,520 | 10 |
| 13 | Squared Borda | 453 | 5,436 | 10 |

Each size used 128 distinct relative truths with at least two ascents (seeds 315412 and 315413). From every feasible truthful-start prefix of length 0–3, the search tried every adjacent alternative as agent 1’s second row. It retained tied best responses and enforced one exact utility-gap system across the prefix and all switches, comparing each switch against staying and every adjacent cut. The longest two-row suffix was five moves. No search visited more than seven distinct opponent reports, so the 2,000-report cap excluded nothing.

**A row return that is not a cycle:** At \(m=13\), let agent 1’s truth be \(0,1,\ldots,12\), with utilities \((13,11,10,9,8,7,6,5,4,3,2,1,0)\). Give agent 2 truth \((3,1,0,8,7,2,5,12,11,10,4,6,9)\) and Borda utilities \(12,\ldots,0\) in that order. From truth, the one-based `(agent, cut)` moves `(2,1), (1,1), (2,2), (1,1)` give mover scores **44→49, 49→53, 44→48, 47→49**. Each new score is the full-menu maximum; the last ties cut 3. Agent 1 restores her truthful report, but agent 2’s leading triple has changed from \((3,1,0)\) to \((1,0,3)\).

The four-switch hypothesis looks unpromising in this sample. The result favors convergence but does not prove Conjecture 3.15.
