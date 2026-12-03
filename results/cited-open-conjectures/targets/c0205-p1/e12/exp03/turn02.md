REPORT:

**The order-16 Hall plant is ruled out in both shards.** In every strongly 4-connected completion, each of the three arcs \(u_i\to x\) is individually removable. No completion can be a counterexample.

The matching must pair \(x\) with \(c\) to avoid a \((4,4)\) vertex, so each \(u_i c\) becomes an arc \(u_i\to x\). For that edge to be critical, some tight row set \(U\) must have \(u_i\) as its only row adjacent to \(c\). The exact enumeration tested \(\binom{12}{2}2^{10}=67{,}584\) support/set pairs per edge: 66 ways to complete the support of \(c\), then any subset of its ten nonneighbors to join \(u_i\). **Zero were compatible with tightness** for each edge. Indeed, \(x\notin U\) and \(|U|\le11\), so expansion applies to \(U\cup\{x\}\). Since \(N(x)\subseteq N(u_i)\),
\[
|N(U)|=|N(U\cup\{x\})|\ge |U|+5,
\]
whereas tightness requires \(|N(U)|=|U|+4\).

A shard-0 control confirmed the distinction directly: it passed all 697 vertex-deletion checks, and deleting any one of the three \(u_i\to x\) arcs still passed all 697. Exactly 60 of 72 arcs were critical; among the 15 heavy arcs, only the three planted \(u_i h_i\) were critical. The fixed shard-1 control placement was infeasible, but the exclusion above covers every placement in that shard as well. This decides the proposed construction, not the general \(k\ge3\) question.
