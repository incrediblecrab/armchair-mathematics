REPORT: Both residual cores realize all the required holes simultaneously. In fact, for every safe choice of two pinned guards and a pinned robber, an induced \(C_6\) **through the robber** survives deletion of both guards’ closed neighborhoods. The connector has length zero. This disproves the hypothesis, not Sivaraman’s conjecture: three cops win on both realizations.

| Core | Vertices | Edges | Safe pinned guard-pair/robber states verified | Induced \(P_6\) sets | Unrestricted three-cop states retained by round |
|---|---:|---:|---:|---:|---|
| Empty | 84 | 854 | 422 of 422 | 0 | 3,876,226 → 1,215,294 → 0 |
| Even | 78 | 1,022 | 222 of 222 | 0 | 2,192,307 → 949,181 → 0 |

**Construction.** Start with the labeled \(C_6\) and append pins using earlier-neighbor masks `[42,64,164,146,137,0]` or `[42,85,242,489,0]`, respectively. Replace each pin by an induced \(C_6\), retaining one vertex as the pin. Between two replacement cycles put all edges if their original pins were adjacent, and none otherwise. Add a clique \(h_0,\ldots,h_6\). Join \(h_0\) to every replacement cycle except the final zero pin’s cycle; join \(h_1\) to that cycle instead. Give each of \(h_2,\ldots,h_6\) one private leaf. Add no other edges.

Whenever the robber pin is safe, its entire replacement cycle is safe from the same two guards. Thus the verified states include every recorded alternative-reply obligation in **one connected graph per core**, not separate extensions. Nevertheless, the unrestricted fixed point leaves no surviving robber for any opening. Neither graph is a counterexample.
