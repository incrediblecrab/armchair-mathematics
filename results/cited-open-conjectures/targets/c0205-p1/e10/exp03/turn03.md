REPORT:

**No counterexample exists in the six-backward-arc family.** Every heavy arc is individually removable, regardless of the middle role string or forward span. The smallest number of removable arcs among the tested completions was **18 at order 18** and **19 at order 20**.

The obstruction comes from the six end vertices. In the order \(B_1,B_2,B_3,A_1,A_2,A_3\), the fixed arcs include every forward jump of length at most three. After any two vertex deletions, each surviving \(B_i\) can therefore reach every surviving \(A_j\): consecutive survivors in this order are at most three positions apart.

Now delete any heavy arc \(e\). Its tail had outdegree four and its head had indegree four, so all semidegrees remain at least three. In the **original** vertex order, every vertex outside \(B\) still has at least three forward exits, and every vertex outside \(A\) still has at least three forward entries. After deleting any set \(S\) of at most two vertices, one can thus follow forward arcs from any surviving source until reaching \(B\), and trace forward arcs backward from any surviving target until reaching \(A\). The fixed \(B\)-to-\(A\) path joins these pieces. Hence \((D-e)-S\) is strongly connected. Every nonheavy arc, by contrast, is critical at a degree-three endpoint. **The number of removable arcs is therefore exactly the number of heavy arcs.**

The table gives **proven minima**, not search bounds. For span six, entries are the unchanged alternating middle followed by swaps of middle positions \(i,i+1\), in order from \(i=1\). A dash means no degree completion exists.

| Order | Alternating middle starts | Maximum forward span 6 | Uncapped, unchanged middle |
|---|---|---|---|
| 18 | \(PQ\) | `18 – 18 19 18 19 19 19 18 19 18 –` | 18 |
| 18 | \(QP\) | all 12 infeasible | infeasible |
| 20 | \(PQ\) | `20 – 20 21 19 21 21 20 21 21 19 21 20 –` | 20 |
| 20 | \(QP\) | all 14 infeasible | infeasible |

Exact minimum-cost flow minimized the heavy-arc count; nonnegative residual reduced costs certified each optimum. Each minimizing completion passed all **172** or **211** vertex-deletion checks, respectively. Independently, the shared-arc SAT search found no completion with even one critical heavy arc. This rules out the proposed construction, not the general \(k\ge3\) analogue.
