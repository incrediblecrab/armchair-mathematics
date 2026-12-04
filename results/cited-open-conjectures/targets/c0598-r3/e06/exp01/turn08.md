REPORT:

**The order-23 parked-cop hypothesis is false.** There is a finite, simple, connected \(P_6\)-free graph in which parking a cop at a maximum-degree vertex lets the robber evade the other two forever. **It is not a counterexample to Sivaraman’s conjecture:** its unrestricted cop number is exactly \(3=6-3\).

**Construction.** On \(R=\{0,\ldots,11\}\), use the following adjacency masks in vertex order, with bit \(j\) denoting adjacency to \(j\):
```text
682, 2437, 3594, 1301, 2472, 3601, 3968, 1107, 602, 357, 236, 118
```
Add \(v=12\) and independent sets \(X=\{13,\ldots,17\}\), \(Y=\{18,\ldots,22\}\). Join \(v\) to \(X\cup Y\), join every vertex of \(X\) to every vertex of \(Y\), and join each vertex of \(X\) to \(\{0,2,4,6\}\). Add no other edges. Then \(\deg(v)=\Delta(G)=10\), and \(G-N[v]\) is precisely the connected graph on \(R\). Exhausting chordless path extensions gave induced \(P_1,\ldots,P_6\) vertex-set counts **\((23,85,506,1044,1106,0)\)**.

**Exact evasion certificate.** For roaming cops at \(a,b\), take
\[
T(a,b)=R\setminus\bigl(N[a]\cup N[b]\bigr).
\]
This covers all **276** unordered initial placements, including coincident cops, with **1,536** placement–robber states. Closure was checked by a stronger local test: for every \(r\in R\) and every unordered pair \(a',b'\ne r\), allowing \(a'=b'\), compute
\[
\bigl|N[r]\cap T(a',b')\bigr|.
\]
The minimum over all **3,036** cases was **1**. From a state in \(T\), neither cop can move onto \(r\) that turn, so their destination pair is among those checked. The robber therefore always has a safe move or pass in \(R\).

The same relation defeats two cops without the parked cop, proving \(c(G)\ge3\). Conversely, **\(\{0,6,13\}\) is a dominating triple**, proving \(c(G)\le3\). The unrestricted three-cop evasion-state counts independently shrank **15,472 → 4,368 → 0**. The choice of maximum-degree vertex matters: on this graph, every maximum-degree vertex *other than* \(12\) permits a winning parked strategy.

**Control and scope.** The order-22 control also produced a parked failure: all **253** roaming-pair placements admitted evasion, yet \(\{6,7,16\}\) dominated that graph. This does not contradict the reported order-22 exclusion for *unrestricted* cops. Across the two surviving 12-vertex residual types, all **509** order-23 parked-failure representatives lost to three unrestricted cops. Other residual sizes were not exhaustively replayed; the explicit witness settles the stated hypothesis, not the conjecture.
