REPORT:

The guard-pair hypothesis is false for all three masks. In each graph below, the **same robber reply** \(x=6\) survives indefinitely whichever two cops stay on guard, even when the third cop can move anywhere. Neither graph refutes Sivaraman’s conjecture: their unrestricted cop numbers are 2 and 3.

Start with the induced cycle \(0,1,\ldots,5,0\). Append vertices \(6,7,\ldots\) in order; bit \(j\) of each mask specifies an edge to earlier vertex \(j\).

| Mask of \(x\) | Earlier-neighbor masks, starting at vertex 6 | Six-subsets checked | Induced \(P_6\) | \(c(G)\) |
|---|---|---:|---:|---:|
| 34 | `34, 82, 100, 73, 896, 1261, 3154, 1124, 1097` | 5,005 | 0 | 2 |
| 42 | `42, 82, 100, 73, 896, 1590, 1307, 1197, 9298, 5220, 3145` | 12,376 | 0 | 3 |

Both graphs are connected. In each, \(5\) is adjacent to \(x\), and none of \(0,2,4\) is. Reflecting the first cycle by \(i\mapsto 4-i\pmod 6\) fixes \(5\), preserves the pincer placement, and gives mask 40.

**Guarded certificate.** For each guard pair, I computed the component \(R\) of \(x\) outside the guards’ closed neighborhoods. Each \(R\) contains an induced \(C_4\) **through \(x\)**: its opposite vertex is the mobile cop’s starting vertex, and its other two vertices are one of \(7,8,9\) and its false twin. Starting with \(W(u)=R\setminus N[u]\), I repeatedly deleted \(r\in W(u)\) whenever some \(d\in N[u]\) had \(N[r]\cap W(d)=\varnothing\). This allows passes and all off-cycle cop moves. For guard pairs \((0,2),(0,4),(2,4)\), the fixed-point row at the actual mobile start \(4,2,0\), respectively, was **exactly \(\{6,10\}\) in all six tests**.

**Unrestricted certificate.** Applying the same deletion rule to simultaneous cop moves, the 15-vertex graph retained at least five robber vertices per one-cop placement, while the numbers of nonempty two-cop placement rows fell \(120\to97\to0\). On the 17-vertex graph, all 153 two-cop multisets retained at least three robber vertices each at the fixed point, while the nonempty three-cop rows fell \(945\to0\). Thus the stronger example **attains** \(c(G)=6-3\), but does not exceed it.
