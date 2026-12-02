REPORT:
**The splice hypothesis is ruled out at the proposed orders.** There are zero minimally strongly 3-connected digraphs of order 7 or 9 with exactly one \((3,3)\) vertex, even when nonroot degrees above 4 are allowed. Thus there are no eligible seed pairs for orders 12, 14, or 16. The minimum number of removable internal arcs over these splices is **undefined**, not zero.

Let \(x,y,p\) count nonroot vertices with only outdegree 3, only indegree 3, or both degrees above 3, respectively. The paper’s cited bound of four vertices of each minimum semidegree gives \(x,y\ge3\), since the root counts toward both. With \(x+y+p=n-1\), the following profiles are exhaustive up to arc reversal:

| Seed order | \((x,y,p)\) | Direct SAT result |
|---|---|---|
| 7 | \((3,3,0)\) | UNSAT |
| 9 | \((3,5,0), (4,4,0), (3,4,1), (3,3,2)\) | UNSAT for all four |

The direct check used one variable per possible nonloop arc and did not assume the heavy-arc forest lemma. It required an arc across every ordered cut after every two-vertex deletion: 630 cut constraints at order 7 and 4,536 at order 9. For each present heavy arc \(u\to v\), it also required at most two vertices, avoiding \(u,v\), whose deletion leaves \(v\) unreachable from \(u\) after removing the arc. Every nonheavy arc is automatically critical by degree. A separate forest-based enumeration found the same zero seed counts.

This excludes the construction at its **seed** stage, independently of the bijections. It supplies no counterexample and does not settle the higher-\(k\) analogue.
