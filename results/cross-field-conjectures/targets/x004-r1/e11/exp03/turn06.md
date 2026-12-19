REPORT:

**No counterexample.** The proposed signal is real: one agent can need two independent bundle-score ties on a single truthful-start best-response path. But neither witness cycles. More strongly, for all 2,048 seeded truth profiles, every strictly profitable adjacent-swap execution is acyclic **for every consistent additive utility profile**, not just the sampled utilities.

For each size, I tested 1,024 distinct relative truth rankings, using the same truths for the sampled symmetric utilities and the powers-of-three control. The exact best-response graphs included both movers and every tied maximizer. “Opposed” counts truths where one path required both signs of a bundle difference for the same mover.

| Items | Utilities | Reachable profiles | Edges | Distinct-bundle tie menus | ≥1 opposed axis | ≥2 opposed axes | Longest path |
|---:|---|---:|---:|---:|---:|---:|---:|
| 13 | Sampled | 5,831 | 5,514 | 59 | 10 | 1 | 26 |
| 13 | Control | 5,669 | 5,227 | 21 | 5 | 0 | 26 |
| 15 | Sampled | 6,271 | 6,018 | 50 | 12 | 0 | 30 |
| 15 | Control | 5,877 | 5,430 | 17 | 4 | 0 | 30 |

**Exact two-tie witness, not a cycle.** Label items \(0,\ldots,12\). Agent 1’s truth is the identity; agent 2’s is `(12,2,10,3,4,1,11,5,8,0,7,9,6)`. Their utilities in respective true-rank order are `(34,32,31,26,21,19,17,15,13,8,3,2,0)` and `(36,34,32,29,26,24,18,12,10,7,4,2,0)`. Using one-based `(agent,cut)`, the path is
```
(1,7) (2,7) (1,8) (2,8) (1,2) (1,3) (2,1) (1,1) (2,3) (1,7)
```
Each chosen cut attained the full-menu maximum. The gains over staying were `7,10,5,8,5,5,8,10,3,5`. At steps 3 and 5, agent 1’s chosen-minus-alternative difference is \(\{3,8\}-\{2,9\}\) and its negative; at steps 6 and 10 it is \(\{3,9\}-\{4,8\}\) and its negative. Thus preserving this path requires
\[
v_1(2)-v_1(3)=v_1(8)-v_1(9)=v_1(3)-v_1(4)=5
\]
at the stated values: the two **equalities between gaps** are necessary, not their common value of 5. All 11 labeled profiles are distinct, and no continuation under these utilities reaches an earlier prefix profile.

The signal does not depend on accidental integer-score collisions. Targeting nearby truths found a 17-move path with two independent opposed axes under the powers-of-three control at \(m=13\), with 18 distinct profiles. In both witnesses, a different path reaches the same endpoint with tie-free bundle scores. The ties constrain the **execution**, not the endpoint.

**Why the cycle exclusion is stronger than sampling utilities.** For each adjacent cut I computed \(D_h\), the change in the mover’s number of true top-\(h\) items. Its gain is \(\sum_h (v_h-v_{h+1})D_h\). I retained every cut with any \(D_h>0\), even if it was not best or required different utility gaps from preceding cuts. This graph therefore contains every admissible strictly profitable execution. All 1,024 such graphs at each size topologically sorted: **33,035 vertices / 56,825 edges** at \(m=13\), and **30,689 / 50,760** at \(m=15\), with maximum path lengths 37 and 40. Restricting to mirror-symmetric gaps removed no reachable edge in these samples.

The two-tie hypothesis identifies paths a generic-utility search would miss, but it did not identify a cycle or establish that a cycle would need ties. The evidence favors Conjecture 3.15; the exclusion is exhaustive over utilities for the tested truths, not over truths.
