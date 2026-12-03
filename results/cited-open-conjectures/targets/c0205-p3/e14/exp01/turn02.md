REPORT:

No completion in either tested family gives all 12 heavy arcs blockers. In the \((n,k,p,d,q)=(15,4,0,8,4)\) profile, the exact enumeration gave:

| Heavy forest | Inequivalent \(8:7\) bipartitions | Cases with exceptional vertex marked | Most pivots with an individual blocker option | Cases with options for all 12 |
|---|---:|---:|---:|---:|
| Three paths | 15 | 73 | 6 | 0 |
| Two paths and a subdivided claw | 81 | 451 | 8 | 0 |

For each marked case, the computation tested all 382 nonempty shore subsets in the appropriate orientation. If a subset has \(r\) heavy predecessors, a blocker permits only \(4-r\) same-shore external predecessors, and the pivot tail must enter the subset only at the pivot head. The test also enforced necessary degree and connectivity bounds. It allowed different pivots to use incompatible choices, so the maxima of 6 and 8 are **upper bounds**, not claims of simultaneous attainability.

Even the best claw case lacked options for four required arcs. Thus all 524 marked cases were excluded before a joint gate or matrix solve was needed; no candidate reached the 576 intact deletion checks. This confirms the hypothesis for these families. It does not exhaust order 15 or settle the general joint-degree question.
