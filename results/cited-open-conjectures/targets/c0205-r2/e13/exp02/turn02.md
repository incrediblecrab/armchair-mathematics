REPORT:
**The specified \(k=4,n=14\) family is ruled out.** Across all 490 choices of \(H,B,t\), no strongly 4-connected completion had more than **one of the six heavy-arc orbits** critical. An orbit contains at most two arcs, so every strong completion has **at least nine removable heavy arcs** out of eleven. This bound is attained.

| Index graph for \(H\) | Symmetry representatives | Labeled cases with maximum 0 critical orbits | Labeled cases with maximum 1 |
|---|---:|---:|---:|
| \(P_4\sqcup P_3\) | 86 | 81 | 164 |
| \(K_{1,3}\sqcup P_3\) | 55 | 37 | 208 |

Each maximum is over completions of **one shared matrix \(P\)**. The exact SAT test enumerated ordered cuts \((L,S,R)\) with nonempty shores and \(|S|=3\). Strength required an arc from \(L\) to \(R\) on every cut; a witness required the specified heavy arc to be the **only** such arc. This also covers smaller separators: they can be padded to size three while retaining a vertex on each shore, or retaining the arc endpoints for a witness. The fixed arc’s separator was unrestricted.

**Example attaining the bound, not a counterexample:** take index edges \(01,12,23,45,56\), \(B=\{0,1,2,3\}\), and \(t=0\). The seven row masks of \(P\) are \((38,37,88,112,78,89,27)\), with bit \(j\) denoting \(x_i\to x_j\) in row \(i\); use \(P^\top\) on \(Y\) and the prescribed cross-arcs. Every \(x_i\) has \((d^-,d^+)=(5,4)\), and every \(y_i\) has \((4,5)\). Direct reachability verified strength for all **470** vertex deletions of size at most three. Exactly two heavy arcs were critical: \(y_2\to x_3\) with separator \(\{x_2,x_5,y_5\}\), and \(y_3\to x_2\) with separator \(\{y_2,y_5,x_5\}\).

This excludes the proposed family, not the general \(k\ge3\) analogue.
