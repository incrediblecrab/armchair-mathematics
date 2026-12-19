REPORT:

**The order-13 hypothesis holds: every minimally strongly 3-connected digraph on 13 vertices has a vertex of indegree and outdegree 3.** No counterexample survived. The computation covered all 14 profiles: 100,461 heavy-forest representatives up to reversal, accounting for 46,232,031,785 labeled profile/forest instances—not completed digraphs. Orbit weights matched independent labeled forest counts, including isolates and the two distinguished copies of an \(R\) vertex.

The decisive pruning rule was **\(m+L\le9\)** for each nontrivial heavy-tree component with \(m\) split vertices and \(L\) leaves. To see why, consider two witnesses with common head \(v\). In \(D-v\), each \(X\) side has at most two external out-neighbors. If the sides overlap, their intersection cannot send an arc to \(v\), so strong 3-connectivity forces it to have at least three external out-neighbors. Submodularity then gives their union at most one. At least two in-neighbors of \(v\) lie outside the union, so deleting \(v\) and that boundary disconnects \(D\). Thus the \(X\) sides are disjoint; dually, common-tail \(Y\) sides are disjoint.

At a split vertex of heavy degree \(d\), these disjoint sides use at most \(8+d\) vertices: they omit the vertex itself and all its nonheavy neighbors in the relevant direction. A leaf improves its budget from 9 to 8. Indeed, for a tail leaf \(u\) on \(u\to v\), if \(X=\{u,w\}\), then \(w\) has outdegree 3 and hence indegree at least 4. To attain outdegree at least 4, \(u\) must send to \(w\), making \(u\to w\) a second heavy arc. Thus \(|X|\ge3\) and \(|Y|\le8\); the head-leaf case is dual. Summing budgets gives \(11(m-1)\le8m+2(m-1)-L\), as claimed.

Only **75** representatives passed that bound. Joint SAT enforced adjacency, degrees, a sole-crossing cut for every heavy arc, and both required neighborhood equalities. Every instance was UNSAT before any lazy connectivity cut was needed.

| Surviving profile \((r,p,q,\ell,h)\) | Representatives | Independently checked RUP additions |
|---|---:|---:|
| \((0,5,8,3,11)\) | 1 | 117 |
| \((0,6,7,3,10)\) | 57 | 20,947 |
| \((0,6,7,3,11)\) | 4 | 208 |
| \((0,6,7,4,11)\) | 4 | 215 |
| \((1,6,6,2,12)\) | 9 | 816 |

All 75 proofs checked, with 22,303 RUP additions in total. Proof-stream SHA-256: `1e2376f483f286daa74645ba231e21d88c26871f15afe924b53f8928b167aa10`.

Together with the reported smaller-order exclusions, this puts any \(k=3\) counterexample at **\(n\ge14\)**. It does not settle the higher-\(k\) question or challenge the \(k=2\) theorem.
