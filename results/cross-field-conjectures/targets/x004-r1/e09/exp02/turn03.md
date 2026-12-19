REPORT:

**No counterexample was found.** All 619 selected entry/window pairs had acyclic reachable graphs, even before requiring a single fixed utility profile or best responses. Thus no consistent additive utilities can produce a cycle that stays within either agent’s selected four-slot window after entry.

| Items | Truths sampled | Entry/window pairs | Reachable vertices / edges | Longest path | Windows with an exact outward braid | Reachable cyclic components |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 128 | 323 | 1,446 / 1,243 | 9 | 8 | 0 |
| 14 | 128 | 296 | 1,058 / 814 | 9 | 6 | 0 |

The samples used seeds 315012 and 315014, respectively. From each entry, the graph retained every in-window swap that increased the mover’s item count in **at least one** true top-\(h\) set. Every strictly profitable swap must pass this test: its gain is the sum of those count changes weighted by positive utility gaps. Acyclicity therefore excludes every period, not just a specified braid length.

**The outward braid itself is realizable.** At \(m=12\), take agent 1’s truth to be \(0,1,\ldots,11\) and agent 2’s to be \(1,7,3,2,6,9,11,0,5,10,8,4\). Give each item utility \(12-\text{rank}\) for its agent, with ranks starting at 1. From truth, use these **one-based** `(agent, cut)` moves:
`(2,2), (1,1), (2,3), (1,2), (2,2)`.
The movers’ stay-to-chosen payoffs are \(41\to48,\ 37\to46,\ 39\to45,\ 38\to46,\ 39\to45\). Each chosen cut is uniquely best among all 11 cuts. Agent 2 reverses \(7,3,2\) by cuts \(2,3,2\), but the full bid pair does not return.

The proposed mechanism succeeds on the outward path and fails on the return in this sample. That favors convergence but does not prove Conjecture 3.15 or exclude cycles using other entries or cuts.
