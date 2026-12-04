REPORT: In every finite simple \(P_6\)-free graph, three cops on consecutive vertices \(1,2,3\) of an induced \(C_6=(0,1,2,3,4,5)\) can capture a robber at \(5\) within **13 cop turns**. This confirms the hypothesis for a position that must survive the full game, with no bound on the number of exclusive vertices. No counterexample to Conjecture 1.1 was found; this is a local result, not a proof of the conjecture.

Let \(W_0\) mean the robber is outside the cops’ closed neighborhoods, and \(W_{h+1}\) require a reply in \(W_h\) to every legal cop move. Consider the move to \((0,1,3)\). It covers the whole cycle, so a safe reply \(t\) must be new, adjacent to \(5\), and miss \(0,1,3\). It must also see \(2\): otherwise \(t,5,0,1,2,3\) induces \(P_6\). That leaves exactly two cycle-neighbor masks.

| \(N(t)\cap C_6\) | Legal one-vertex extension masks of \(C_6+t\) | Exact exclusion |
|---|---:|---|
| \(\{2,5\}\) | 88 | Original and reply positions cannot both belong to \(W_{11}\) |
| \(\{2,4,5\}\) | 86 | Original and reply positions cannot both belong to \(W_5\) |

The computation named up to two further distinct vertices, allowing equal masks and either mutual adjacency whenever \(P_6\)-free. It tested all legal moves of cops on named vertices, including the pincer, while allowing unnamed robber replies. An unnamed robber state was deleted only if naming its actual vertex also ruled it out. Thus deletion applies to graphs of arbitrary order. If the original root belonged to \(W_{12}\), the move to \((0,1,3)\) would give a reply in \(W_{11}\), while the original root would itself still belong to \(W_{11}\). Both rows of the table exclude this.

**Restricting the cops to the cycle changes the answer.** Start with the labeled \(C_6\) and append vertices \(6,\ldots,19\) with earlier-neighbor masks `11,77,211,469,726,1817,3802,8165,16358,32553,65514,106476,257010,499700`, bit \(i\) denoting adjacency to \(i\). This connected graph has **zero induced \(P_6\)**. Against cycle-only cops, all six rotated roots survive at the fixed point: 200 initially safe states reduce to 116 and stabilize. In the unrestricted game all 20 one-cop rows survive, but the 203 nonempty two-cop rows all disappear after one deletion, so **\(c(G)=2\)**. Both relays can therefore persist indefinitely under the cycle restriction; it is the unrestricted cop moves that exclude the root.
