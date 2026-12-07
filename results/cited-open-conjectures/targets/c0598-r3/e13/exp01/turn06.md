REPORT:

**The tested branch is excluded.** Let \(G\) be a finite, simple, connected \(P_6\)-free graph on 24 vertices with \(\Delta(G)=9\). If some degree-nine vertex \(h\) has a vertex \(u\) of degree at least seven in \(R=G-N[h]\), then \(c(G)\le 3\). No counterexample survived, and the exclusion uses no residual-parent census.

| \(d=\deg_R(u)\) | \(|W|\) | Unlabeled \(W\) | \(P_6\)-free | With a component resisting one cop | Relaxation survivors |
|---:|---:|---:|---:|---:|---:|
| 7 | 6 | 156 | 155 | 51 | 0 |
| 8 | 5 | 34 | 34 | 6 | 0 |
| 9 | 4 | 11 | 11 | 1 | 0 |

With \(h,u\) parked, the robber cannot switch components of \(W\) safely. In each of the 58 retained cases, exactly one component \(Q\) resisted one cop, and two cops sufficed inside it. For each \(W\), the SAT test asked whether **any** completion could support evasion from every tested initial triple. It gave the robber an immediate win for any potentially safe exit from \(Q\), and used only cop moves guaranteed by the selected neighborhood types. Thus it favored the robber: an unsatisfiable instance excludes every completion without needing to enumerate them individually.

Guard departures mattered. At \(d=8\), two of the six cores survived the initial departure-and-reset test; neither survived when the departing guard could enter \(Q\) and move alongside the third cop. A second encoding generated legal moves by matching occupied triples. All 58 instances were again unsatisfiable, with **10,555 reverse-unit-propagation steps checked**, including the final contradictions.

This supports the conjecture in the tested regime only. Any order-24, \(\Delta=9\) counterexample at \(k=6\) would have to satisfy \(\Delta(G-N[h])\le 6\) for **every** degree-nine vertex \(h\).
