REPORT:
**No counterexample: neither order 7 nor order 9 admits a minimally strongly 3-connected cap with the prescribed degree pairs.** Even before splicing, every strongly 3-connected candidate has at least three dispensable arcs. The exact optima are:

| Cap order | Minimum dispensable arcs in cap | Minimum dispensable internal arcs per side after splicing | Maximum critical arcs in a join with its reversal |
|---|---:|---:|---:|
| 7 | 3 | 3 | 36 of 42 |
| 9 | 3 | 4 | 48 of 56 |

The SAT search exhausted all 36 and 317 heavy-arc matrix shapes, respectively, up to independent permutations of the two degree classes. It enforced the exact degrees and a crossing arc for every cut with a two-vertex separator. A heavy arc was certified critical only if it was the unique crossing of such a cut. Applying the stated liftability criterion gave the per-side bounds; no SAT cases remained unresolved.

**Inputs attaining all bounds.** Each entry below lists the out-neighbors of one vertex, in order starting at root 0. For each input, all 36 joins with its reversal attained the tabled result. Every join passed all vertex-deletion checks: 79 sets at order 12 and 137 at order 16.

- **Order 7:** `123, 236, 135, 124, 0356, 0246, 0145`. The dispensable internal arcs are exactly \(4\to3,\ 5\to2,\ 6\to1\), both before and after joining.
- **Order 9:** `234, 234, 147, 146, 235, 1238, 0178, 0568, 0567`. The dispensable arcs before joining are exactly \(5\to1,\ 5\to2,\ 5\to3\). Joining makes **one additional arc**, \(6\to1\), dispensable on this side. In the cap it has the private cut \(P=\{6,7,8\}, S=\{0,5\}, Q=\{1,2,3,4\}\). Here \(P\) contains all three root predecessors and \(Q\) all three root successors; exhaustive cut enumeration found no liftable witness for that arc.

In both joins the other side has exactly the reversed dispensable arcs, and every crossing arc is critical. This rules out the proposed construction at these orders and degrees, not the higher-\(k\) analogue in general.
